import PQZcash.Hinoki.Soundness.Pallas.Gate

/-!
# What `Relation.parse` gives of the conditions on a key

Of the three conditions that the soundness lemmas take of a key, `Relation.parse` gives one,
and for some keys only. A compiled circuit without factored gates that it returns has two forms
in each product, so every product has a form (`Pallas.productsHaveForms_of_parse`).

For a key with factored gates it gives nothing. The reader takes the number of a product's forms
from the bytes there, and it does not refuse zero: `Relation.testFormless` in
`PQZcash/Hinoki/Soundness/KeyConditions/Checks.lean` is such a circuit, which `Relation.parse`
returns. halo2 writes two forms or more for a product, so a reader that refused a smaller number
would refuse no key of halo2's, and the statement here would then hold of every key.

## How the reader is followed

`Relation.read` runs `Reader.relation`, a program that reads the bytes from a position that it
moves. `Reader.Gives x P` says that every value that the reader `x` returns has the property
`P`, whatever the bytes and the position. It passes through `pure`, through `>>=`, and through
the loop of `Reader.many`, which returns as many values as it is asked for, each a value of its
item. `Reader.gives_relation` follows `Reader.relation` step by step with these. The products
are read with a number of forms that is 2 without factored gates, and no later step changes
them.

## What is proved, and what is not

Proved: `Reader.gives_relation`, and from it `Relation.length_forms_of_read`,
`Relation.length_forms_of_parse` and `Pallas.productsHaveForms_of_parse`.

Not proved: anything of a key with factored gates, or of the other two conditions.
`Relation.parse` does not give them: it returns the circuits of the small cases that fail them.
-/

namespace PQZcash.Hinoki.Relation

namespace Reader

/-! ## What a reader returns -/

/-- Every value that the reader returns has the property, whatever the bytes and the position
that it reads from. A reader that fails returns no value. -/
def Gives {α : Type} (x : Reader α) (P : α → Prop) : Prop :=
  ∀ (bytes : ByteArray) (start : ℕ) (value : α) (last : ℕ),
    (x.run bytes).run start = .ok (value, last) → P value

/-- A reader gives a property that every value has. -/
theorem gives_of_forall {α : Type} {x : Reader α} {P : α → Prop} (h : ∀ a, P a) : Gives x P :=
  fun _ _ value _ _ => h value

/-- A reader that gives a property gives every property that follows from it. -/
theorem gives_mono {α : Type} {x : Reader α} {P Q : α → Prop} (hx : Gives x P)
    (h : ∀ a, P a → Q a) : Gives x Q :=
  fun bytes start value last hrun => h value (hx bytes start value last hrun)

/-- The reader that returns a value gives every property of that value. -/
theorem gives_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Gives (pure a) P := by
  intro bytes start value last hrun
  have hpair : (Except.ok (a, start) : Except String (α × ℕ)) = .ok (value, last) := hrun
  rw [Except.ok.injEq, Prod.mk.injEq] at hpair
  exact hpair.1 ▸ h

/-- Two readers in a row: if the first gives `Q`, and the second gives `P` after every value
with `Q`, then the two give `P`. -/
theorem gives_bind {α β : Type} {x : Reader α} {f : α → Reader β} {Q : α → Prop}
    {P : β → Prop} (hx : Gives x Q) (hf : ∀ a, Q a → Gives (f a) P) : Gives (x >>= f) P := by
  intro bytes start value last hrun
  rw [ReaderT.run_bind, StateT.run_bind] at hrun
  cases hfirst : (x.run bytes).run start with
  | error message =>
    rw [hfirst] at hrun
    exact absurd hrun (by simp [bind, Except.bind])
  | ok pair =>
    rw [hfirst] at hrun
    exact hf pair.1 (hx bytes start pair.1 pair.2 hfirst) bytes pair.2 value last hrun

/-- Two readers in a row give what the second gives after every value of the first. -/
theorem gives_bind_any {α β : Type} {x : Reader α} {f : α → Reader β} {P : β → Prop}
    (hf : ∀ a, Gives (f a) P) : Gives (x >>= f) P :=
  gives_bind (gives_of_forall fun _ => trivial) fun a (_ : True) => hf a

/-- The loop of `many`, over any list of indices: it returns the values that it started with
and one more for each index, and each of those is a value of the item. -/
theorem gives_forIn {α : Type} {item : Reader α} {P : α → Prop} (h : Gives item P)
    (indices : List ℕ) (values : Array α) :
    Gives (forIn indices values fun _ values => do
        let value ← item
        pure (ForInStep.yield (values.push value)))
      fun result => result.size = values.size + indices.length
        ∧ ∀ value ∈ result, value ∈ values ∨ P value := by
  induction indices generalizing values with
  | nil =>
    rw [List.forIn_nil]
    exact gives_pure ⟨rfl, fun value hvalue => .inl hvalue⟩
  | cons index indices ih =>
    rw [List.forIn_cons, bind_assoc]
    refine gives_bind h fun value hvalue => ?_
    rw [pure_bind]
    refine gives_mono (ih (values.push value)) fun result hresult => ⟨?_, fun other hother => ?_⟩
    · rw [hresult.1, Array.size_push, List.length_cons]
      omega
    · rcases hresult.2 other hother with hmem | hP
      · rcases Array.mem_push.mp hmem with hmem | rfl
        · exact .inl hmem
        · exact .inr hvalue
      · exact .inr hP

/-- `many count item` returns `count` values, and each has what the item gives. -/
theorem gives_many {α : Type} {count : ℕ} {item : Reader α} {P : α → Prop} (h : Gives item P) :
    Gives (many count item) fun values => values.size = count ∧ ∀ value ∈ values, P value := by
  unfold many
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  refine gives_mono (gives_forIn h _ #[]) fun result hresult => ⟨?_, fun value hvalue => ?_⟩
  · simpa [Std.Legacy.Range.size] using hresult.1
  · rcases hresult.2 value hvalue with hmem | hP
    · simp at hmem
    · exact hP

/-! ## The products of a compiled circuit that is read -/

/-- **A compiled circuit without factored gates is read with two forms in each product.** The
reader takes the number of a product's forms to be 2 unless the bytes have the tag of factored
gates, and what it reads after the products leaves them and the flag as they are. -/
theorem gives_relation :
    Gives relation fun r =>
      r.factored = false → ∀ product ∈ r.products, product.forms.length = 2 := by
  unfold relation
  dsimp only
  -- The eight numbers, the slots and the equations, which are passed over, and the flag.
  iterate 10 refine gives_bind_any fun _ => ?_
  refine gives_bind_any fun factored => ?_
  refine gives_bind
    (Q := fun products => factored = false → ∀ product ∈ products, product.forms.length = 2)
    ?_ fun products hproducts => ?_
  · -- The products: without the flag, each is read with `many 2 form`.
    cases factored with
    | true => exact gives_of_forall fun _ h => absurd h (by simp)
    | false =>
      refine gives_mono (gives_many (P := fun product => product.forms.length = 2) ?_)
        fun products h _ => h.2
      refine gives_bind_any fun equation => ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine gives_bind (Q := (· = 2)) (gives_pure rfl) fun count hcount => ?_
      refine gives_bind (Q := fun forms => forms.size = count)
        (gives_mono (gives_many (gives_of_forall fun _ => trivial)) fun _ h => h.1)
        fun forms hforms => ?_
      refine gives_bind_any fun coefficient => ?_
      exact gives_pure (by rw [Array.length_toList, hforms, hcount])
  · -- The rest: every way through it ends with the flag and the products that were read.
    repeat' first
      | exact gives_pure hproducts
      | refine gives_bind_any fun _ => ?_
      | split

end Reader

/-- A compiled circuit without factored gates that `Relation.read` returns has two forms in each
product. -/
theorem length_forms_of_read {bytes : ByteArray} {r : Relation}
    (h : Relation.read bytes = .ok r) (hfactored : r.factored = false) :
    ∀ product ∈ r.products, product.forms.length = 2 := by
  unfold Relation.read at h
  cases hrun : (Reader.relation.run bytes).run 0 with
  | error message =>
    rw [hrun] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok pair =>
    rw [hrun] at h
    by_cases hlast : pair.2 = bytes.size
    · have hr : pair.1 = r := by
        simpa [bind, Except.bind, hlast, pure, Except.pure] using h
      rw [← hr] at hfactored ⊢
      exact Reader.gives_relation bytes 0 pair.1 pair.2 hrun hfactored
    · exact absurd h
        (by simp [bind, Except.bind, hlast, throw, throwThe, MonadExceptOf.throw])

/-- What `Relation.parse` returns is what `Relation.read` returned. -/
theorem read_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : Relation.read bytes = .ok r := by
  unfold Relation.parse at h
  cases hread : Relation.read bytes with
  | error message =>
    rw [hread] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok relation =>
    rw [hread] at h
    by_cases hrange : relation.inRange = true
    · by_cases hbytes : relation.encode = bytes
      · have hr : relation = r := by
          simpa [bind, Except.bind, hrange, hbytes, pure, Except.pure] using h
        rw [hr]
      · exact absurd h
          (by simp [bind, Except.bind, hrange, hbytes, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hrange, throw, throwThe, MonadExceptOf.throw])

/-- A compiled circuit without factored gates that `Relation.parse` returns has two forms in
each product. -/
theorem length_forms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) (hfactored : r.factored = false) :
    ∀ product ∈ r.products, product.forms.length = 2 :=
  length_forms_of_read (read_of_parse h) hfactored

end PQZcash.Hinoki.Relation

namespace PQZcash.Hinoki.Pallas

/-- **Without factored gates, every product of a compiled circuit that `Relation.parse` returns
has a form.** So the lemma of the third stage needs `ProductsHaveForms` as a hypothesis only
for a key with factored gates. -/
theorem productsHaveForms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) (hfactored : r.factored = false) :
    ProductsHaveForms r := by
  intro product hproduct hforms
  have hlength := Relation.length_forms_of_parse h hfactored product
    (Array.mem_toList_iff.mp hproduct)
  rw [hforms] at hlength
  exact absurd hlength (by simp)

end PQZcash.Hinoki.Pallas
