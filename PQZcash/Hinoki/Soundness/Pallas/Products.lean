import PQZcash.Hinoki.Soundness.Pallas.Batch

/-!
# The check of the products in one batch is sound

A key with four products or more checks the triples of all its products at once, at the end of
the exchange (`checkBatchedProducts` in `Hinoki/Pallas.lean`). A mix from the transcript weighs
the triples, a sumcheck over the products reduces the claim that the mixed third pads are the
mixed products of the first two to one product of two forms in the pads, and that product has
a triple and a sacrifice of its own. This file proves the check sound.

* `productSumcheck` is the honest side of a sumcheck of the products of the entries of two
  tables, with the tables that the challenges leave (`tableAt`). Its polynomials have degree at
  most 2, and it is of a sum (`isSum_productSumcheck`).
* `batchClaim`, `batchLeft` and `batchRight` are the forms of the check, and `eval_batchClaim`,
  `eval_batchLeft` and `eval_batchRight` give their values at the pads as batches of the pads of
  the triples (`triplePad`).
* `of_checkBatchedProducts` follows the loops of `checkBatchedProducts`: its mix, its rounds
  (`claimAfterBatchRounds`), and the six forms that it asks to be zero.
* `triplesAt_or_mem_of_checkBatchedProducts` is the soundness. For pads that the forms of the
  exchange hold of after the check, *either* the triples of all the products are right, *or* a
  coordinate of the mix is in its set (`foldSet` of the triples' errors, at most one element),
  *or* the challenge of a round is in the round's set (`batchRoundSet`), *or* the challenge of the
  last product's sacrifice is in its set (`sacrificeSet`, one element).

The challenges are field elements here. Which state of the transcript gives each is not said.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

variable {O : blake3.Tables}

/-! ## The sumcheck of the products of two tables -/

/-- A sum over an even number of indices, pair by pair. -/
theorem sum_range_two_mul_pairs (f : ℕ → Fp) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- The entry of a folded table, as a polynomial in the challenge. -/
noncomputable def foldPolynomial (table : ℕ → Fp) (j : ℕ) : Polynomial Fp :=
  Polynomial.C (table (2 * j)) * (1 - Polynomial.X)
    + Polynomial.C (table (2 * j + 1)) * Polynomial.X

/-- The value of the polynomial at `x` is the entry of the table folded at `x`. -/
theorem eval_foldPolynomial (table : ℕ → Fp) (j : ℕ) (x : Fp) :
    (foldPolynomial table j).eval x = foldAt x table j := by
  simp only [foldPolynomial, foldAt, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  ring

/-- The entry of a folded table has degree at most 1 in the challenge. -/
theorem natDegree_foldPolynomial_le (table : ℕ → Fp) (j : ℕ) :
    (foldPolynomial table j).natDegree ≤ 1 := by
  rw [foldPolynomial]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- **The sumcheck of the products of the entries of two tables** of `2 ^ bits` entries. After
the challenges so far, the true claim is the sum of the products of the entries of the two
tables that the challenges leave, and the honest polynomial folds both at the next
challenge. -/
noncomputable def productSumcheck (bits : ℕ) (a b : ℕ → Fp) : Sumcheck Fp 2 where
  rounds := bits
  claim := fun rs =>
    ∑ j ∈ Finset.range (2 ^ (bits - rs.length)), tableAt rs a j * tableAt rs b j
  poly := fun rs => ∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
    foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j
  natDegree_poly := by
    intro rs _
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_foldPolynomial_le _ _) (natDegree_foldPolynomial_le _ _))
  eval_poly := by
    intro rs x _
    rw [Polynomial.eval_finsetSum, List.length_append, List.length_singleton, Nat.sub_add_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, eval_foldPolynomial, eval_foldPolynomial, tableAt_append,
      tableAt_append]

/-- The sumcheck of the products is of a sum. -/
theorem isSum_productSumcheck (bits : ℕ) (a b : ℕ → Fp) : (productSumcheck bits a b).IsSum := by
  intro rs hrs
  have hrs' : rs.length < bits := hrs
  show (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
      foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j).eval 0
    + (∑ j ∈ Finset.range (2 ^ (bits - rs.length - 1)),
      foldPolynomial (tableAt rs a) j * foldPolynomial (tableAt rs b) j).eval 1
    = ∑ j ∈ Finset.range (2 ^ (bits - rs.length)), tableAt rs a j * tableAt rs b j
  have hpow : 2 ^ (bits - rs.length) = 2 * 2 ^ (bits - rs.length - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, sum_range_two_mul_pairs, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, eval_foldPolynomial, foldAt]
  ring

/-- With no challenge, the true claim is the sum of the products of the entries. -/
theorem claim_productSumcheck_nil (bits : ℕ) (a b : ℕ → Fp) :
    (productSumcheck bits a b).claim [] = ∑ j ∈ Finset.range (2 ^ bits), a j * b j := by
  show ∑ j ∈ Finset.range (2 ^ (bits - 0)), tableAt [] a j * tableAt [] b j = _
  rw [tableAt_nil, tableAt_nil, Nat.sub_zero]

/-- With all the challenges, the true claim is the product of the batches of the two tables at
the challenges. -/
theorem claim_productSumcheck_all (bits : ℕ) (a b : ℕ → Fp) {point : List Fp}
    (h : point.length = bits) :
    (productSumcheck bits a b).claim point = tableAt point a 0 * tableAt point b 0 := by
  show ∑ j ∈ Finset.range (2 ^ (bits - point.length)), tableAt point a j * tableAt point b j = _
  rw [h, Nat.sub_self, pow_zero, Finset.sum_range_one]

/-! ## The forms of the batch of the products -/

/-- The first pads of the triples of the products. -/
def productStarts (layout : PallasLayout) : Array ℕ :=
  (Array.range layout.products).map layout.productStart

/-- **The claim that the batch of the products starts with**: the third pads of the triples,
with the weights of the mix. -/
def batchClaim (layout : PallasLayout) (mix : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith (fun start weight => { pad := start + 2, weight := weight })
    (productStarts layout) (eqTable mix)

/-- The left form of the batch's last product: the first pads of the triples, with the weights
of the point. -/
def batchLeft (layout : PallasLayout) (point : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith (fun start weight => { pad := start, weight := weight })
    (productStarts layout) (eqTable point)

/-- The right form of the batch's last product: the second pads of the triples, with the
weights of the point times those of the mix. -/
def batchRight (layout : PallasLayout) (mix point : List Fp) : Affine where
  announced := 0
  terms := Array.zipWith
    (fun term mixed => { pad := term.pad + 1, weight := term.weight * mixed })
    (batchLeft layout point).terms (eqTable mix)

/-- The pad at an offset in the triple of a product, and zero past the products. -/
def triplePad (layout : PallasLayout) (pads : ℕ → Fp) (offset : ℕ) : ℕ → Fp :=
  fun j => if j < layout.products then pads (layout.productStart j + offset) else 0

/-- The sum of the list of a function's values below `n` is its sum over the range. -/
theorem sum_map_range (f : ℕ → Fp) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ, List.map_singleton, List.sum_singleton]

/-- A list by index, zipped with a list that is long enough. -/
theorem zipWith_map_range {α β γ : Type} (f : α → β → γ) (s : ℕ → α) (d : β) (n : ℕ)
    (l : List β) (h : n ≤ l.length) :
    List.zipWith f ((List.range n).map s) l = (List.range n).map fun j => f (s j) (l.getD j d)
    := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hi h)]

/-- A sum over the products, with their triples' pads, as a sum over the cube. -/
theorem sum_triplePad (layout : PallasLayout) (pads : ℕ → Fp) (offset : ℕ) (w : ℕ → Fp)
    {bits : ℕ} (h : layout.products ≤ 2 ^ bits) :
    ∑ j ∈ Finset.range layout.products, w j * pads (layout.productStart j + offset)
      = ∑ j ∈ Finset.range (2 ^ bits), w j * triplePad layout pads offset j := by
  have hsub : Finset.range layout.products ⊆ Finset.range (2 ^ bits) :=
    Finset.range_subset_range.mpr h
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [triplePad, Finset.mem_range.mp hj, ↓reduceIte]
  · intro j _ hj
    have hge : ¬j < layout.products := by simpa using hj
    simp only [triplePad, hge, ↓reduceIte, mul_zero]

/-- The first pads of the triples, as a list: the start of each product, in order. -/
theorem toList_productStarts (layout : PallasLayout) :
    (productStarts layout).toList = (List.range layout.products).map layout.productStart := by
  simp [productStarts]

/-- The value of the first claim of the batch: the batch at the mix of the third pads. -/
theorem eval_batchClaim (layout : PallasLayout) (pads : ℕ → Fp) {mix : List Fp}
    (h : layout.products ≤ 2 ^ mix.length) :
    (batchClaim layout mix).eval pads
      = ∑ j ∈ Finset.range (2 ^ mix.length),
        (eqTable mix).getD j 0 * triplePad layout pads 2 j := by
  rw [← sum_triplePad layout pads 2 _ h]
  simp only [Affine.eval, batchClaim, Array.toList_zipWith, toList_productStarts, zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact h),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The value of the left form of the batch's last product: the batch at the point of the first
pads. -/
theorem eval_batchLeft (layout : PallasLayout) (pads : ℕ → Fp) {point : List Fp}
    (h : layout.products ≤ 2 ^ point.length) :
    (batchLeft layout point).eval pads = tableAt point (triplePad layout pads 0) 0 := by
  have hsum := sum_triplePad layout pads 0 (fun j => (eqTable point).getD j 0) h
  simp only [tableAt, Nat.mul_zero, Nat.add_zero] at hsum ⊢
  rw [← hsum]
  simp only [Affine.eval, batchLeft, Array.toList_zipWith, toList_productStarts, zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact h),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The value of the right form of the batch's last product: the batch at the point of the
second pads, each with its weight of the mix. -/
theorem eval_batchRight (layout : PallasLayout) (pads : ℕ → Fp) {mix point : List Fp}
    (hmix : layout.products ≤ 2 ^ mix.length) (hpoint : layout.products ≤ 2 ^ point.length) :
    (batchRight layout mix point).eval pads
      = tableAt point (fun j => (eqTable mix).getD j 0 * triplePad layout pads 1 j) 0 := by
  have hsum := sum_triplePad layout pads 1
    (fun j => (eqTable point).getD j 0 * (eqTable mix).getD j 0) hpoint
  simp only [tableAt, Nat.mul_zero, Nat.add_zero] at hsum ⊢
  have hassoc : ∀ j, (eqTable point).getD j 0 * ((eqTable mix).getD j 0
      * triplePad layout pads 1 j) = (eqTable point).getD j 0 * (eqTable mix).getD j 0
        * triplePad layout pads 1 j := fun j => (mul_assoc _ _ _).symm
  simp only [hassoc]
  rw [← hsum]
  simp only [Affine.eval, batchRight, batchLeft, Array.toList_zipWith, toList_productStarts,
    zero_add]
  rw [zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact hpoint),
    zipWith_map_range _ _ 0 _ _ (by rw [Array.length_toList, size_eqTable]; exact hmix),
    List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-! ## The rounds of the batch of the products -/

/-- **The claim after a round of the batch's sumcheck**, for the claim before it, the two masked
coefficients that the round read and its challenge: what a round of `checkBatchedProducts`
computes. -/
def batchRoundClaim (claim : Affine) (masked : Affine × Affine) (x : Fp) : Affine :=
  ((claim.scale x).addScaled masked.1 (1 - 2 * x)).addScaled masked.2 (x * (x - 1))

/-- **The claim after the rounds of the batch's sumcheck**, for the masked coefficients of each
round and a challenge for each. -/
def claimAfterBatchRounds (claim : Affine) : List (Affine × Affine) → List Fp → Affine
  | masked :: rounds, x :: point =>
    claimAfterBatchRounds (batchRoundClaim claim masked x) rounds point
  | _, _ => claim

/-- One more round takes the claim after the rounds before it to that round's claim at its
challenge. -/
theorem claimAfterBatchRounds_append (claim : Affine) (rounds : List (Affine × Affine))
    (point : List Fp) (h : rounds.length = point.length) (masked : Affine × Affine) (x : Fp) :
    claimAfterBatchRounds claim (rounds ++ [masked]) (point ++ [x])
      = batchRoundClaim (claimAfterBatchRounds claim rounds point) masked x := by
  induction rounds generalizing claim point with
  | nil =>
    cases point with
    | nil => rfl
    | cons y point => simp at h
  | cons first rounds ih =>
    cases point with
    | nil => simp at h
    | cons y point =>
      rw [List.length_cons, List.length_cons, Nat.add_right_cancel_iff] at h
      exact ih _ _ h

/-- The coefficients of the rounds of the batch's sumcheck at the pads. -/
def batchSentAt (pads : ℕ → Fp) (rounds : List (Affine × Affine)) : List (Fp × Fp) :=
  rounds.map fun masked => (masked.1.eval pads, masked.2.eval pads)

/-- **The claim after the rounds of the batch's sumcheck, at the pads**, is the claim after the
rounds of a sumcheck whose polynomials have the two coefficients that a round sends. -/
theorem eval_claimAfterBatchRounds (claim : Affine) (rounds : List (Affine × Affine))
    (point : List Fp) (pads : ℕ → Fp) :
    (claimAfterBatchRounds claim rounds point).eval pads
      = Polynomial.claimAfter quadraticRound (claim.eval pads) (batchSentAt pads rounds) point
    := by
  induction rounds generalizing claim point with
  | nil => cases point <;> rfl
  | cons masked rounds ih =>
    cases point with
    | nil => rfl
    | cons x point =>
      rw [claimAfterBatchRounds, ih, batchRoundClaim, Affine.eval_addScaled,
        Affine.eval_addScaled, Affine.eval_scale,
        ← eval_quadraticRound (claim.eval pads) (masked.1.eval pads, masked.2.eval pads) x]
      rfl

/-- Reading a masked message leaves the products, the layout and the forms. -/
theorem reads_of_maskAt {index : ℕ} {e last : Exchange} {a : Affine}
    (h : (maskAt index).result O e = .ok (a, last)) : Reads e last := by
  unfold maskAt at h
  obtain ⟨sent, state, hread, hpure⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  rw [← hpure.2]
  exact reads_of_read hread

/-- The first pad of the triple of the batch's last product: after the triples of the products
and the pads of the batch's rounds. -/
def batchSacrificeStart (layout : PallasLayout) : ℕ :=
  layout.productStart layout.products + 2 * arity layout.products

/-- **What `checkBatchedProducts` does.** It samples a mix with a coordinate for each bit of a
product's index, runs as many rounds of two masked coefficients and a challenge, and asks six
forms to be zero: the two of the operands of its last product, the three of that product's
sacrifice, and the product less the claim after the rounds. -/
theorem of_checkBatchedProducts {e last : Exchange} {u : Unit}
    (h : checkBatchedProducts.result O e = .ok (u, last)) :
    ∃ (mix point : List Fp) (rounds : List (Affine × Affine)) (x y tau d e' : Fp),
      mix.length = arity e.layout.products ∧ point.length = arity e.layout.products
        ∧ rounds.length = arity e.layout.products
        ∧ last.layout = e.layout ∧ last.products = e.products
        ∧ last.checks = (((e.checks.push
            (operandCheck x (batchSacrificeStart e.layout) (batchLeft e.layout point))).push
            (operandCheck y (batchSacrificeStart e.layout + 1)
              (batchRight e.layout mix point)))
            ++ (sacrificeChecks tau d e' (batchSacrificeStart e.layout)).toArray).push
            ((productForm x y (batchSacrificeStart e.layout)).addScaled
              (claimAfterBatchRounds (batchClaim e.layout mix) rounds point) (-1)) := by
  unfold checkBatchedProducts at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  obtain ⟨mixed, s1, hmix, h⟩ := Step.of_result_bind h
  obtain ⟨⟨after, coordinates⟩, s2, hrounds, h⟩ := Step.of_result_bind h
  obtain ⟨product, s3, hproduct, h⟩ := Step.of_result_bind h
  obtain ⟨_, s4, hsacrifice, h⟩ := Step.of_result_bind h
  have hc := of_constrain h
  obtain ⟨x, y, hformed, hchecks3, hproducts3, hlayout3⟩ := of_maskedProduct hproduct
  obtain ⟨tau, d, e', -, -, hchecks4, hproducts4, hlayout4⟩ := of_sacrifice hsacrifice
  have hmixLoop := result_forIn
    (P := fun passed (b : Array Fp) (s : Exchange) => Reads e s ∧ b.size = passed.length)
    _ _ ?_ ?_ hmix
  · obtain ⟨hreads1, hmixSize⟩ := hmixLoop
    rw [List.length_range'] at hmixSize
    have hroundsLoop := result_forIn
      (P := fun passed (b : Affine × Array Fp) (s : Exchange) => Reads s1 s
        ∧ ∃ rounds : List (Affine × Affine), rounds.length = passed.length
          ∧ b.2.size = passed.length
          ∧ b.1 = claimAfterBatchRounds (batchClaim e.layout mixed.toList) rounds b.2.toList)
      _ _ ?_ ?_ hrounds
    · obtain ⟨hreads2, rounds, hlength, hsize, hafter⟩ := hroundsLoop
      rw [List.length_range'] at hlength hsize
      dsimp only at hafter hsize hc
      have hreads := hreads1.trans hreads2
      refine ⟨mixed.toList, coordinates.toList, rounds, x, y, tau, d, e',
        by rw [Array.length_toList, hmixSize], by rw [Array.length_toList, hsize], hlength,
        ?_, ?_, ?_⟩
      · rw [hc.2.2.2, hlayout4, hlayout3, hreads.layout]
      · rw [hc.2.2.1, hproducts4, hproducts3, hreads.products]
      · rw [hc.1, hchecks4, hchecks3, hreads.checks, hformed, hafter]
        rfl
    · intro passed round b s res s' ⟨hreads, rounds, hlength, hsize, hclaim⟩ hres
      obtain ⟨constant, t1, hconstant, hres⟩ := Step.of_result_bind hres
      obtain ⟨quadratic, t2, hquadratic, hres⟩ := Step.of_result_bind hres
      obtain ⟨coordinate, t3, hcoordinate, hres⟩ := Step.of_result_bind hres
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
      refine ⟨_, hres.1.symm, ?_, rounds ++ [(constant, quadratic)], ?_, ?_, ?_⟩
      · rw [← hres.2]
        exact ((hreads.trans (reads_of_maskAt hconstant)).trans
          (reads_of_maskAt hquadratic)).trans (reads_of_challenge hcoordinate)
      · rw [List.length_append, List.length_append, hlength]
        rfl
      · rw [Array.size_push, hsize, List.length_append]
        rfl
      · dsimp only
        rw [Array.toList_push,
          claimAfterBatchRounds_append _ _ _ (by rw [hlength, ← hsize]; simp), ← hclaim]
        rfl
    · exact ⟨.refl s1, [], rfl, rfl, rfl⟩
  · intro passed a b s res s' ⟨hreads, hsize⟩ hres
    obtain ⟨sampled, t1, hsampled, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    exact ⟨_, hres.1.symm, by rw [← hres.2]; exact hreads.trans (reads_of_challenge hsampled),
      by rw [Array.size_push, hsize, List.length_append]; rfl⟩
  · exact ⟨.refl e, rfl⟩

/-! ## The check of the products in one batch is sound -/

/-- The error of the triple of each product at the pads: the third pad less the product of the
first two, and zero past the products. -/
def tripleErrors (layout : PallasLayout) (pads : ℕ → Fp) : ℕ → Fp :=
  fun j => triplePad layout pads 2 j - triplePad layout pads 0 j * triplePad layout pads 1 j

/-- **The set of a round of the batch's sumcheck**, for the pads, the mix, the masked
coefficients of the rounds and the challenges of the rounds before. -/
noncomputable def batchRoundSet (layout : PallasLayout) (pads : ℕ → Fp) (mix : List Fp)
    (rounds : List (Affine × Affine)) (earlier : List Fp) : Finset Fp :=
  (productSumcheck mix.length (triplePad layout pads 0)
    (fun j => (eqTable mix).getD j 0 * triplePad layout pads 1 j)).roundSet quadraticRound
    ((batchClaim layout mix).eval pads) (batchSentAt pads rounds) earlier

/-- **The check of the products in one batch is sound.** When `checkBatchedProducts` does not
refuse, fix pads that the forms of the exchange hold of after it. Then *either* the triples of
all the products are right, *or* a coordinate of the mix is in its set, *or* the challenge of a
round of the batch's sumcheck is in the round's set, *or* the challenge of the last product's
sacrifice is in its set. -/
theorem triplesAt_or_mem_of_checkBatchedProducts {e last : Exchange} {u : Unit}
    (h : checkBatchedProducts.result O e = .ok (u, last)) :
    ∃ (mix point : List Fp) (rounds : List (Affine × Affine)) (tau : Fp),
      mix.length = arity e.layout.products ∧ point.length = arity e.layout.products
        ∧ rounds.length = arity e.layout.products
        ∧ last.layout = e.layout ∧ last.products = e.products
        ∧ (∃ added : Array Affine, last.checks = e.checks ++ added ∧ added.size = 6)
        ∧ ∀ pads, last.Holds pads →
          TriplesAt e.layout pads 0 e.layout.products
            ∨ (∃ (i : ℕ) (hi : i < mix.length), mix[i] ∈ foldSet (mix.length - i - 1)
              (tableAt (mix.take i) (tripleErrors e.layout pads)))
            ∨ (∃ (i : ℕ) (hi : i < point.length),
              point[i] ∈ batchRoundSet e.layout pads mix rounds (point.take i))
            ∨ tau ∈ sacrificeSet pads (batchSacrificeStart e.layout) := by
  obtain ⟨mix, point, rounds, x, y, tau, d, e', hmix, hpoint, hrounds, hlayout, hproducts,
    hchecks⟩ := of_checkBatchedProducts h
  refine ⟨mix, point, rounds, tau, hmix, hpoint, hrounds, hlayout, hproducts, ?_, ?_⟩
  · refine ⟨(#[operandCheck x (batchSacrificeStart e.layout) (batchLeft e.layout point),
      operandCheck y (batchSacrificeStart e.layout + 1) (batchRight e.layout mix point)]
        ++ (sacrificeChecks tau d e' (batchSacrificeStart e.layout)).toArray).push
        ((productForm x y (batchSacrificeStart e.layout)).addScaled
          (claimAfterBatchRounds (batchClaim e.layout mix) rounds point) (-1)), ?_, ?_⟩
    · rw [hchecks, ← Array.toList_inj]
      simp
    · simp [sacrificeChecks]
  intro pads hholds
  have hx : (operandCheck x (batchSacrificeStart e.layout) (batchLeft e.layout point)).eval pads
      = 0 := hholds _ (by rw [hchecks]; simp)
  have hy : (operandCheck y (batchSacrificeStart e.layout + 1)
      (batchRight e.layout mix point)).eval pads = 0 := hholds _ (by rw [hchecks]; simp)
  have hsacrifice : ∀ check ∈ sacrificeChecks tau d e' (batchSacrificeStart e.layout),
      check.eval pads = 0 := fun check hcheck => hholds _ (by
    rw [hchecks]
    exact Array.mem_push_of_mem _ (Array.mem_append_right _ (List.mem_toArray.mpr hcheck)))
  have hfinal := hholds _ (by rw [hchecks]; exact Array.mem_push_self)
  rcases tripleAt_or_mem_sacrificeSet hsacrifice with htriple | htau
  swap
  · exact .inr (.inr (.inr htau))
  have hle : e.layout.products ≤ 2 ^ mix.length := by
    rw [hmix]
    exact le_two_pow_arity _
  have hle' : e.layout.products ≤ 2 ^ point.length := by
    rw [hpoint]
    exact le_two_pow_arity _
  rw [Affine.eval_addScaled, eval_productForm hx hy htriple, eval_claimAfterBatchRounds,
    eval_batchLeft _ _ hle', eval_batchRight _ _ hle hle',
    ← claim_productSumcheck_all mix.length _ _ (hpoint.trans hmix.symm)] at hfinal
  have hclaim : Polynomial.claimAfter quadraticRound ((batchClaim e.layout mix).eval pads)
      (batchSentAt pads rounds) point
      = (productSumcheck mix.length (triplePad e.layout pads 0)
        (fun j => (eqTable mix).getD j 0 * triplePad e.layout pads 1 j)).claim point := by
    linear_combination (-1 : Fp) * hfinal
  rcases Sumcheck.claim_eq_or_mem_of_sum _ (isSum_productSumcheck _ _ _)
      quadraticRound_zero_add_one
      (by rw [batchSentAt, List.length_map, hrounds, hmix]; rfl)
      (by rw [hpoint, hmix]; rfl) hclaim with hsum | hround
  swap
  · exact .inr (.inr (.inl hround))
  rw [claim_productSumcheck_nil, eval_batchClaim _ _ hle] at hsum
  have hbatch : ∑ i ∈ Finset.range (2 ^ mix.length),
      (eqTable mix).getD i 0 * tripleErrors e.layout pads i = 0 := by
    simp only [tripleErrors, mul_sub, Finset.sum_sub_distrib]
    rw [hsum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rcases zeroBelow_or_mem_of_batch hbatch with hzero | hmem
  swap
  · exact .inr (.inl hmem)
  left
  intro j _ hj
  have herror := hzero j (lt_of_lt_of_le hj hle)
  simp only [tripleErrors, triplePad, hj, ↓reduceIte] at herror
  exact sub_eq_zero.mp herror

end PQZcash.Hinoki.Pallas
