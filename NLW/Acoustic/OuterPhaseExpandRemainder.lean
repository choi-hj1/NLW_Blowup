module

public import NLW.Acoustic.OuterPhaseExpandTaper
public import NLW.Acoustic.OuterPhaseExpandPacketWave
import NLW.Acoustic.OuterPhaseExpandFast
import NLW.Acoustic.OuterPhaseExpandSlow
import NLW.Angular.NormalExtension
import NLW.Angular.TaperJets
import NLW.Radial.CutScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The remainder of the inward expansion

Section 3.4, (3.30) and the proof of Theorem 2 (Section 6.4): beyond the radial potential and the
leading waves, the slow coefficients of the inward potential, with the radial cutoff, have small
first two derivatives. The errors are at most a constant of the history times `ε^(1/2)`. The fast
coefficients of higher order are treated in `OuterPhaseExpandFastPart`
(`exists_outerPhaseExpandFastPart_leading`).
-/

public section

noncomputable section

open Filter Set Metric
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The composition with a linear map of norm at most one. -/
theorem OuterPhaseExpandTwo.comp_clm {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {b : ℝ}
    {F : W → X} {p : V} (L : V →L[ℝ] W) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (h : OuterPhaseExpandTwo b F (L p)) :
    OuterPhaseExpandTwo (b * 4) (fun q ↦ F (L q)) p := by
  have h₀ : L p + 0 = L p := add_zero _
  have h₁ := OuterPhaseExpandTwo.comp (G := F) (F := fun q ↦ L q + 0) (p := p) (c := b)
    (by rw [h₀]; exact h) (OuterPhaseExpandTwo.affine zero_le_one
      (fun v ↦ (hL v).trans_eq (one_mul _).symm) 0 p)
  have h₂ := h₁.congr (Filter.Eventually.of_forall fun q ↦ congrArg F (add_zero (L q)).symm)
  exact h₂.mono (by linarith only [h.nonneg])

/-- The radial cutoff at the scale `K ≥ 1` as a function of `κ`, up to two derivatives. -/
theorem exists_outerPhaseExpand_cutoff_scaled : ∃ b ≥ (1 : ℝ), ∀ K ≥ (1 : ℝ), ∀ κ : ℝ, ∀ i ≤ 2,
    |iteratedDeriv i (fun s ↦ inwardRadialCutoff (s / K)) κ| ≤ b := by
  obtain ⟨b, hb, hcut⟩ := exists_outerPhaseExpand_cutoff_two
  refine ⟨b * 4, by linarith only [hb], fun K hK κ i hi ↦ ?_⟩
  let φ : ℝ → ℝ := fun s ↦ inwardRadialCutoff (s / K)
  let L : ℝ →L[ℝ] ℝ := K⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hL (v : ℝ) : ‖L v‖ ≤ ‖v‖ := by
    change ‖K⁻¹ * v‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hK))]
    exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hK)
  have hφ : OuterPhaseExpandTwo (b * 4) φ κ := by
    refine ((hcut (L κ)).2.comp_clm L hL).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    change inwardRadialCutoff (s / K) = inwardRadialCutoff (K⁻¹ * s)
    rw [div_eq_inv_mul]
  have he : deriv φ = fun x ↦ fderiv ℝ φ x 1 := funext fun x ↦ fderiv_apply_one_eq_deriv.symm
  change |iteratedDeriv i φ κ| ≤ _
  interval_cases i
  · rw [iteratedDeriv_zero]
    exact (hcut _).1.trans (by linarith only [hb])
  · rw [iteratedDeriv_one, he]
    simpa only [norm_one, mul_one, Real.norm_eq_abs] using hφ.first 1
  · have h₁ : HasFDerivAt (fun x ↦ fderiv ℝ φ x 1)
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (fderiv ℝ (fderiv ℝ φ) κ)) κ :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp κ
        (OuterPhaseExpandTwo.diff_fderiv hφ.regular).hasFDerivAt
    have h₂ : deriv (deriv φ) κ = fderiv ℝ (fderiv ℝ φ) κ 1 1 := by
      rw [he]
      exact h₁.hasDerivAt.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h₂]
    simpa only [norm_one, mul_one, Real.norm_eq_abs] using hφ.second 1 1

/-- Sums of descriptions without waves. -/
theorem outerPhaseLeading_sum_empty {ι α : Type*} {J ε κ : ℝ} {n : UnitSphere} {w : ι → OuterPhaseWave}
    (s : Finset α) {η : α → ℝ} {E : α → Profile → ℝ}
    (h : ∀ i ∈ s, OuterPhaseLeading J ε (η i) 0 0 ∅ w (E i) κ n) :
    OuterPhaseLeading J ε (∑ i ∈ s, η i) 0 0 ∅ w (fun q ↦ ∑ i ∈ s, E i q) κ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using outerPhaseLeading_zero J ε κ w n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h₁ := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simpa only [add_zero] using h₁

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The powers of `ε` which pay for the losses `D₁ = ε^(-1/128)`. -/
theorem outerPhaseExpand_pow_mul_loss (u : H.Index) {m l : ℕ} {β : ℝ}
    (hβ : β ≤ m - (l : ℝ) / 128) : u.eps ^ m * u.lossScale ^ l ≤ u.eps ^ β := by
  have he := u.eps_pos
  have h₁ : u.lossScale ^ l = u.eps ^ (-(l : ℝ) / 128) := by
    rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
    congr 1
    ring
  rw [h₁, ← Real.rpow_natCast, ← Real.rpow_add he]
  exact Real.rpow_le_rpow_of_exponent_ge he (H.scales u).eps_le_one (by linarith only [hβ])

/-- The slow coefficients with the radial taper, for `κ > 1 - ε^(1/8)`: a description without waves and
with the error `C ε^(1/2)`. -/
theorem exists_outerPhaseExpandSlowPart_leading {ι : Type*} : ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (κ : ℝ),
    u.start < κ → ∀ (n : UnitSphere) (w : ι → OuterPhaseWave),
      OuterPhaseLeading u.radius u.eps (C * u.eps ^ (1 / 2 : ℝ)) 0 0 ∅ w (H.outerPhaseExpandSlowPart u)
        κ n := by
  obtain ⟨b, hb, hcut⟩ := exists_outerPhaseExpand_cutoff_scaled
  obtain ⟨C, hC, -, hslow⟩ := H.weighted 2 0 0 0
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  refine ⟨∑ _j ∈ Finset.range (r + 1), 36 * (b * C), Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun u κ hκ n w ↦ ?_⟩
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  have hK : 1 ≤ radialCut u.eps := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he₁ (by norm_num)
  rw [Finset.sum_mul]
  refine outerPhaseLeading_sum_empty _ fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let V : ℝ × Space → ℝ := sphereJointNormalExtension
    (fun t (y : UnitSphere) ↦ ((H.stage u r).slow () j).value (t, y))
  have hV : ContDiffOn ℝ ∞ V (Ici u.start ×ˢ univ) :=
    contDiffOn_sphereJointNormalExtension ((H.stage u r).slow () j).smooth (fun _ _ _ ↦ rfl)
  have hφ : ContDiff ℝ ∞ fun s ↦ u.eps ^ (j + 2) * inwardRadialCutoff (s / radialCut u.eps) :=
    contDiff_const.mul (contDiff_inwardRadialCutoff.comp (contDiff_id.div_const _))
  have h₁ := outerPhaseLeading_slow (J := u.radius) (ε := u.eps) (b := u.eps ^ (j + 2) * b)
    (X := C * u.lossScale ^ (8 * j + 2)) (η := 36 * (b * C) * u.eps ^ (1 / 2 : ℝ)) w hφ hV hκ
    (n := n) (fun i hi ↦ ?_) (fun l v hl ↦ ?_) he he₁ ?_
  · refine h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change _ * (_ * _) = _ * _ * _
    ring
  · rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hcut _ hK κ i hi) (by positivity)
  · have h₂ : (fun s ↦ scaledSphereWord u.radius v (fun x ↦ V (s, (x : Space))) n) =
        fun s ↦ scaledSphereWord u.radius v
          (fun x : UnitSphere ↦ ((H.stage u r).slow () j).value (s, (x : Space))) n := by
      funext s
      refine congrArg (fun f ↦ scaledSphereWord u.radius v f n) (funext fun x ↦ ?_)
      exact sphereJointNormalExtension_coe _ s x
    rw [h₂, ← scaledSphereWord_iteratedDerivWithin_comm (J := u.radius)
      ((H.stage u r).slow () j).smooth (fun _ _ _ ↦ rfl) l v hκ.le n]
    simpa only [pow_zero, div_one] using hslow r le_rfl u j hj' l v hl κ hκ.le n
  · have h₂ : u.eps ^ (j + 2) * u.lossScale ^ (8 * j + 2) ≤ u.eps ^ (3 / 2 : ℝ) := by
      refine H.outerPhaseExpand_pow_mul_loss u ?_
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      linarith only [this]
    have h₃ : u.eps * u.eps ^ (1 / 2 : ℝ) = u.eps ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' he.le (by norm_num)]
      norm_num
    calc _ = 36 * (b * C) * (u.eps ^ (j + 2) * u.lossScale ^ (8 * j + 2)) := by ring
      _ ≤ 36 * (b * C) * u.eps ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by
        rw [← h₃]
        ring

end SeedTaperHistory

end NLW
