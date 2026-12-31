module

public import PQZcash.Hinoki.ZK.CommonFixedLayout
public import PQZcash.Hinoki.ZK.ZeroSuffixHiding

@[expose] public section

/-!
# Checked interactive hiding for the Common fixed layout

The opening model uses the concrete pad placement and right-aligned data of Common PR #1431.
The full committed message is the occupied prefix followed by zeros. The theorem uses the public
check from the existing interactive game and assumes simulation of the preceding proof steps.
-/

namespace PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout

open CompactS Disclosures Interactive Module

variable {fold : SecondFold} {G : Geometry} {h₀ : G.lanes₀ = 4} {h₁ : G.lanes₁ = fold.log}
  {hregion : padBlocks fold ≤ G.finalWords} {hcapacity : copiedPads fold G.finalWords ≤ 1680}
  {active f : ℕ} (hoccupied : G.finalWords = occupiedBlocks fold active)
  {B : Type*} [Field B] [CharP B 2] [Fintype B] [DecidableEq B]
  {Stmt Wit HC Hd TP TV CS Ab Pub OC : Type*}
  {Γ : PrefixGame B Stmt Wit HC Hd (Fin G.pins → B) TP TV CS Ab Pub (Fin active → B)}
  {τ : Tapes HC TP TV CS} {Satisfies : Stmt → Wit → Prop}

/-- In the checked interactive game, the joint view on the full message with its zero suffix
has the simulator's distribution. The prefix simulator and unit property are assumptions. -/
theorem checked_hvzk_capstone (F : Frame B (G.withFinal f) Hd OC)
    (piv : Fin G.pins → (family fold G h₀ h₁ hregion hcapacity).placement.PadIdx)
    (u : Fin active) (hf : G.finalWords ≤ f) (hsim : Γ.Simulated τ Satisfies) (ν : PMF OC)
    (hunit : ∀ x hd h pub, Γ.SimReachable τ x hd h pub → Γ.query pub (Pi.single u 1) = 1) :
    let D := dataLayout (h₀ := h₀) (h₁ := h₁) (hregion := hregion) (hcapacity := hcapacity)
      active hoccupied
    PerfectHVZK Satisfies
      (realCheckedLaw (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck (checkOf D F.restrict Γ.query)))
      (simulator (Γ.withCoins OC) (msgLayout D F piv u hf Γ.query) (τ.withCoins ν)
        (lateCheck (checkOf D F.restrict Γ.query))) :=
  placementS_message_late_checked_checked_hvzk_capstone _ F piv u hf hsim ν hunit

end PQZcash.Hinoki.ZK.LayoutS.CommonFixedLayout
