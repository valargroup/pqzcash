module

public import Mathlib.Combinatorics.SetFamily.LYM
public import PQZcash.Hinoki.Bitz.Fingerprint.Factors

@[expose] public section

/-!
# Counting all passing divisors of a BitZ residual

Within one signature, divisors in [2^63, 2^64) form an antichain since
no two distinct integers in this interval divide one another. Each uses
at most six of the part's at most 23 positions. The LYM inequality bounds
the count by the largest possible layer. Charging 375 candidates per bit
of the part's product covers every layer, including in the largest part.
The parts together have fewer than 280 bits to charge.
-/

namespace PQZcash.Hinoki.Bitz.Fingerprint

open Finset

theorem layer_bound {m b i : ℕ} (size : 13 * m ≤ 26 + b) (lo : 63 ≤ b) (hi : b < 280)
    (small : i ≤ 6) : m.choose i ≤ 375 * b := by
  have table : ∀ n : Fin 24, ∀ j : Fin 7,
      n.val.choose j.val ≤ 375 * max 63 (13 * n.val - 26) := by decide +kernel
  exact (table ⟨m, by omega⟩ ⟨i, by omega⟩).trans (Nat.mul_le_mul_left 375
    (show max 63 (13 * m - 26) ≤ b by omega))

theorem antichain_bound {α : Type} [Fintype α] {A : Finset (Finset α)} {c : ℕ}
    (anti : IsAntichain (· ⊆ ·) (A : Set (Finset α))) (pos : 0 < c)
    (le : ∀ u ∈ A, (Fintype.card α).choose u.card ≤ c) : A.card ≤ c := by
  have h := calc
    ∑ _u ∈ A, (c : ℚ)⁻¹
        ≤ ∑ u ∈ A, ((Fintype.card α).choose u.card : ℚ)⁻¹ := by
          gcongr with u hu
          · exact_mod_cast Nat.choose_pos u.card_le_univ
          · exact_mod_cast le u hu
    _ ≤ 1 := lubell_yamamoto_meshalkin_inequality_sum_inv_choose anti
  have hc : 0 < (c : ℚ) := by exact_mod_cast pos
  simpa [mul_inv_le_iff₀ hc] using h

def select (s : Finset Position) (n : ℕ) : Finset s :=
  s.attach.filter fun x => x.val ∈ factors n

theorem select_image {n : ℕ} {s : Finset Position} (h : factors n ⊆ s) :
    (select s n).image Subtype.val = factors n := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hx).2
  · intro hp
    exact mem_image.mpr ⟨⟨p, h hp⟩, mem_filter.mpr ⟨mem_attach _ _, hp⟩, rfl⟩

theorem count_part {s : Finset Position} {t : Finset ℕ}
    (hs : 13 * s.card ≤ 26 + bits s) (hi : bits s < 280)
    (hp : ∀ x ∈ s, 0 < x.1)
    (ht : ∀ n ∈ t, Passes n ∧ factors n ⊆ s) :
    t.card ≤ 375 * bits s := by
  obtain empty | ⟨n, hn⟩ := t.eq_empty_or_nonempty
  · simp [empty]
  have lo : 63 ≤ bits s := by
    obtain ⟨pass, sub⟩ := ht n hn
    apply Nat.le_log_of_pow_le (by decide)
    exact pass.large.trans ((weight_factors pass.ne).ge.trans
      (prod_le_prod_of_subset_of_one_le sub fun _ h _ => hp _ h))
  have comparable : ∀ a ∈ t, ∀ b ∈ t, select s a ⊆ select s b → a = b := by
    intro a ha b hb sub
    obtain ⟨pa, sa⟩ := ht a ha
    obtain ⟨pb, sb⟩ := ht b hb
    have le : factors a ⊆ factors b := by
      rw [← select_image sa, ← select_image sb]
      exact image_mono _ sub
    have dvd : weight (factors a) ∣ weight (factors b) :=
      prod_dvd_prod_of_subset _ _ _ le
    rw [weight_factors pa.ne, weight_factors pb.ne] at dvd
    have h₁ := pa.large
    have h₂ := pb.small
    exact (Nat.eq_of_dvd_of_lt_two_mul pb.ne dvd (by omega)).symm
  have inj : Set.InjOn (select s) (t : Set ℕ) :=
    fun a ha b hb eq => comparable a ha b hb (le_of_eq eq)
  rw [← card_image_of_injOn inj]
  apply antichain_bound _ (by omega)
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have eq : (select s a).card = (factors a).card :=
      (card_image_of_injective _ Subtype.val_injective).symm.trans
        (congrArg Finset.card (select_image (ht a ha).2))
    rw [Fintype.card_coe, eq]
    exact layer_bound hs lo hi (ht a ha).1.card_le
  · intro u hu v hv ne sub
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact ne (congrArg _ (comparable a ha b hb sub))

theorem count {t : Finset ℕ} {r : ℕ} (hr : r ≠ 0) (lt : r < 2 ^ 280)
    (ht : ∀ n ∈ t, Passes n ∧ n ∣ r) : t.card ≤ 105000 := by
  let tags := (pool r).image (fun x => signature x.1)
  have image : ∀ n ∈ t, signature n ∈ tags := by
    intro n hn
    obtain ⟨pass, hd⟩ := ht n hn
    have ne : (factors n).Nonempty := by
      by_contra! empty
      have one := weight_factors pass.ne
      rw [empty, weight, prod_empty] at one
      have := pass.large
      omega
    obtain ⟨x, hx⟩ := ne
    exact mem_image.mpr ⟨x, mem_filter.mp (pass.subset hr hd hx)⟩
  have total : ∑ k ∈ tags, bits (part r k) < 280 := bits_sum hr lt
  calc
    t.card = ∑ k ∈ tags, (t.filter fun n => signature n = k).card := by
      simpa using (sum_fiberwise_of_maps_to image (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ k ∈ tags, 375 * bits (part r k) := by
      refine sum_le_sum fun k hk => count_part (part_size r k)
        (lt_of_le_of_lt (single_le_sum (fun j _ => Nat.zero_le (bits (part r j))) hk) total)
        (fun _ hx => (mem_factors.mp (part_subset r k hx)).1.pos) ?_
      intro n hn
      obtain ⟨mem, eq⟩ := mem_filter.mp hn
      obtain ⟨pass, hd⟩ := ht n mem
      exact ⟨pass, eq ▸ pass.subset hr hd⟩
    _ ≤ 105000 := by rw [← mul_sum]; omega

end PQZcash.Hinoki.Bitz.Fingerprint
