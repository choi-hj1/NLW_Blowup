module

public import NLW.Acoustic.FinitePhysicalStrongRestart
public import NLW.Acoustic.FinitePhysicalRebase

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem FiniteAcousticLocalEvolution.continuousWithinAt_right_words
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J a b c s Q : ℝ} {Ω : ℝ × ℝ} (hJ : 4 ≤ J)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {m : ℕ} (hm : 10 ≤ m)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (hcur : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c (m - 5) g G V)
    (hc : 0 < c) (hs : s ∈ Ico a b)
    (hword : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] s)) Q)
    {y : ℝ → List Letter → H}
    (hy : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) :
    ∀ w : List Letter, w.length ≤ m →
      ContinuousWithinAt (fun t => y t w) (Icc s b) s := by
  have hsb : s ≤ b := hs.2.le
  have hsI : s ∈ Icc a b := ⟨hs.1, hsb⟩
  have hreb := hcur.rebase hs.1 hsb (le_refl b)
  have hdata := hcur
  unfold FiniteAcousticLocalEvolution at hdata
  have hpoint := (hdata.2.2.2.2 s hsI).2
  have hD : ∀ x : X, (B s x, G [] s x) ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    fun x => (hpoint x).1
  have hM : ∀ x : X, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
        (B s x, G [] s x)).1 *ᵥ z) := by
    intro x z
    have hp : ∀ u : X,
        ((B s).prodMk (G [] s)) u ∈ finiteAcousticPointDomain mode ε α ℓ γ := hD
    have hcoeff :
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
          ((B s).prodMk (G [] s))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, G [] s x)).1 :=
      congrArg Prod.fst
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
          ((B s).prodMk (G [] s)) hp x)
    rw [← hcoeff]
    exact (hpoint x).2.1 z
  obtain ⟨T, hT, R, _hR, G', V', _M, hnew, _hLip, _hbound, y', hy', hcont⟩ :=
    exists_finiteAcousticNonlinearLocalRestart_strong m hm mode hε α ℓ δ γ Ω hJ B
      F hF hB s (G [] s) hword hD hc hM
  have hd : s < s + T := lt_add_of_pos_right s hT
  have hk : 1 ≤ m - 5 :=
    Nat.le_sub_of_add_le (le_trans (by decide : 1 + 5 ≤ 10) hm)
  have hyRebased : ∀ t ∈ Icc s b, ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w) := by
    intro t ht w hw
    exact hy t ⟨le_trans hs.1 ht.1, ht.2⟩ w hw
  exact continuousWithinAt_of_finiteAcoustic_restart mode hε α ℓ δ γ J Ω
    hs.2 hd hc hk F hF hB hreb hnew hyRebased hy' hcont

end NLW
