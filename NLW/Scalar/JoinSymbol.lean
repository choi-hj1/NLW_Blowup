module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.SourceSchedule
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The logarithmic joining symbol

The untruncated symbol (9.30) and its two time derivatives use the same frequency transition. A
global extension supplies the pointwise multiplier hypotheses of the terminal iteration on late time
tails.
-/

public section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

/-- The decreasing profile for the logarithmic frequency transition. -/
@[expose] noncomputable def joinCutoff (s : ℝ) : ℝ := 1 - Real.smoothTransition s

/-- The profile is smooth. -/
theorem contDiff_joinCutoff : ContDiff ℝ ∞ joinCutoff :=
  contDiff_const.sub Real.smoothTransition.contDiff

/-- The profile is nonincreasing. -/
theorem antitone_joinCutoff : Antitone joinCutoff :=
  fun _ _ h ↦ sub_le_sub_left (Real.smoothTransition.monotone h) 1

/-- The profile takes values between zero and one. -/
theorem joinCutoff_mem_Icc (s : ℝ) : joinCutoff s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one s),
    sub_le_self _ (Real.smoothTransition.nonneg s)⟩

/-- Below the transition the profile is one. -/
theorem joinCutoff_eq_one {s : ℝ} (hs : s ≤ 0) : joinCutoff s = 1 := by
  rw [joinCutoff, Real.smoothTransition.zero_of_nonpos hs, sub_zero]

/-- Above the transition the profile is zero. -/
theorem joinCutoff_eq_zero {s : ℝ} (hs : 1 ≤ s) : joinCutoff s = 0 := by
  rw [joinCutoff, Real.smoothTransition.one_of_one_le hs, sub_self]

variable {h δ : ℝ}

local notation "L" => (fun a : ℝ ↦ Real.log (sourceScheduleScale h δ a)⁻¹)
local notation "H" => sourceScheduleScale h δ
local notation "λ₀" => japaneseBracket
local notation "ST" => ℝ × Space

/-- The untruncated joining multiplier (9.30). -/
@[expose] noncomputable def joinSymbol (h δ : ℝ) (x : ST) : ℝ :=
  joinCutoff (Real.log (λ₀ x.2) / Real.log (sourceScheduleScale h δ x.1)⁻¹ - 4)

/-- The first actual time derivative of the untruncated joining multiplier. -/
@[expose] noncomputable def joinSymbolDt (h δ : ℝ) (x : ST) : ℝ :=
  deriv (fun a ↦ joinSymbol h δ (a, x.2)) x.1

/-- The second actual time derivative of the untruncated joining multiplier. -/
@[expose] noncomputable def joinSymbolDtt (h δ : ℝ) (x : ST) : ℝ :=
  deriv (fun a ↦ joinSymbolDt h δ (a, x.2)) x.1

/-- The untruncated symbol is jointly smooth where the scale is below one. -/
theorem contDiffOn_joinSymbol (hh : 0 < h) :
    ContDiffOn ℝ ∞ (joinSymbol h δ) {x | H x.1 < 1} := by
  have hlog : ContDiff ℝ ∞ (fun x : ST ↦ Real.log (λ₀ x.2)) :=
    (contDiff_japaneseBracket.comp contDiff_snd).log (fun x ↦ (japaneseBracket_pos x.2).ne')
  have hL : ContDiff ℝ ∞ (fun x : ST ↦ L x.1) :=
    (contDiff_log_inv_sourceScheduleScale hh).comp contDiff_fst
  apply contDiff_joinCutoff.comp_contDiffOn
  refine (hlog.contDiffOn.div hL.contDiffOn ?_).sub contDiffOn_const
  intro x hx
  exact (Real.log_pos ((one_lt_inv₀ (mul_pos hh (Real.exp_pos _))).2 hx)).ne'

/-- The joining multiplier takes values between zero and one at all times. -/
theorem joinSymbol_mem_Icc (x : ST) : joinSymbol h δ x ∈ Icc (0 : ℝ) 1 :=
  joinCutoff_mem_Icc _

private theorem log_inv_pow (y : ℝ) (n : ℕ) :
    Real.log (y ^ n)⁻¹ = (n : ℝ) * Real.log y⁻¹ := by
  rw [← inv_pow, Real.log_pow]

private theorem bracket_le_inv_pow_iff {y : ℝ} (hy : 0 < y) (n : ℕ) (ξ : Space) :
    λ₀ ξ ≤ (y ^ n)⁻¹ ↔ Real.log (λ₀ ξ) ≤ (n : ℝ) * Real.log y⁻¹ := by
  rw [← log_inv_pow y]
  exact (Real.strictMonoOn_log.le_iff_le (japaneseBracket_pos ξ) (inv_pos.mpr (pow_pos hy _))).symm

private theorem inv_pow_le_bracket_iff {y : ℝ} (hy : 0 < y) (n : ℕ) (ξ : Space) :
    (y ^ n)⁻¹ ≤ λ₀ ξ ↔ (n : ℝ) * Real.log y⁻¹ ≤ Real.log (λ₀ ξ) := by
  rw [← log_inv_pow y]
  exact (Real.strictMonoOn_log.le_iff_le (inv_pos.mpr (pow_pos hy _)) (japaneseBracket_pos ξ)).symm

/-- The untruncated symbol equals one through the lower transition endpoint. -/
theorem joinSymbol_eq_one (hh : 0 < h) {x : ST} (hx : 0 < L x.1)
    (hξ : λ₀ x.2 ≤ (H x.1 ^ 4)⁻¹) : joinSymbol h δ x = 1 := by
  apply joinCutoff_eq_one
  exact sub_nonpos.mpr ((div_le_iff₀ hx).2
    ((bracket_le_inv_pow_iff (mul_pos hh (Real.exp_pos _)) 4 _).1 hξ))

/-- The untruncated symbol vanishes from the upper transition endpoint on. -/
theorem joinSymbol_eq_zero (hh : 0 < h) {x : ST} (hx : 0 < L x.1)
    (hξ : (H x.1 ^ 5)⁻¹ ≤ λ₀ x.2) : joinSymbol h δ x = 0 := by
  apply joinCutoff_eq_zero
  have hq : 5 ≤ Real.log (λ₀ x.2) / L x.1 :=
    (le_div_iff₀ hx).2 ((inv_pow_le_bracket_iff (mul_pos hh (Real.exp_pos _)) 5 _).1 hξ)
  linarith only [hq]

private theorem hasDerivAt_joinLog (hh : 0 < h) (a : ℝ) : HasDerivAt L δ a := by
  simp_rw [log_inv_sourceScheduleScale hh]
  simpa only [id_eq, mul_one] using (((hasDerivAt_id a).const_mul δ).add_const (Real.log h⁻¹))

private theorem hasDerivAt_joinArg (hh : 0 < h) {a : ℝ} (ha : L a ≠ 0) (u : ℝ) :
    HasDerivAt (fun t ↦ u / L t - 4) (-(u * δ) / L a ^ 2) a := by
  simpa only [Pi.div_apply, zero_mul, zero_sub] using
    (((hasDerivAt_const a u).div (hasDerivAt_joinLog hh a) ha).sub_const 4)

private theorem hasDerivAt_joinArgDt (hh : 0 < h) {a : ℝ} (ha : L a ≠ 0) (u : ℝ) :
    HasDerivAt (fun t ↦ -(u * δ) / L t ^ 2) (2 * u * δ ^ 2 / L a ^ 3) a := by
  have hd := (hasDerivAt_const a (-(u * δ))).div ((hasDerivAt_joinLog hh a).pow 2)
    (pow_ne_zero 2 ha)
  convert hd using 1
  simp only [Pi.pow_apply, zero_mul, zero_sub, Nat.cast_ofNat]
  have hne : Real.log (H a)⁻¹ ≠ 0 := ha
  generalize Real.log (H a)⁻¹ = l at hne ⊢
  field_simp [hne]
  ring

private theorem contDiff_joinCutoffD : ContDiff ℝ ∞ (deriv joinCutoff) :=
  (contDiff_infty_iff_deriv.mp contDiff_joinCutoff).2

private theorem joinCutoff_differentiable : Differentiable ℝ joinCutoff :=
  contDiff_joinCutoff.differentiable (by simp)

private theorem joinCutoffD_differentiable : Differentiable ℝ (deriv joinCutoff) :=
  contDiff_joinCutoffD.differentiable (by simp)

/-- The first time derivative is the chain-rule derivative of the logarithmic profile. -/
theorem joinSymbolDt_eq (hh : 0 < h) {x : ST} (hx : L x.1 ≠ 0) :
    joinSymbolDt h δ x =
      deriv joinCutoff (Real.log (λ₀ x.2) / L x.1 - 4) *
        (-(Real.log (λ₀ x.2) * δ) / L x.1 ^ 2) := by
  let q := fun a ↦ Real.log (λ₀ x.2) / L a - 4
  have hq : joinCutoff ∘ q = fun a ↦ joinSymbol h δ (a, x.2) := by
    funext a
    simp only [Function.comp_apply, q, joinSymbol]
  rw [joinSymbolDt, ← hq]
  exact ((joinCutoff_differentiable (q x.1)).hasDerivAt.comp x.1
    (hasDerivAt_joinArg hh hx (Real.log (λ₀ x.2)))).deriv

/-- The second time derivative includes both terms of the second-order chain rule. -/
theorem joinSymbolDtt_eq (hh : 0 < h) {x : ST} (hx : L x.1 ≠ 0) :
    joinSymbolDtt h δ x =
      deriv (deriv joinCutoff) (Real.log (λ₀ x.2) / L x.1 - 4) *
        (-(Real.log (λ₀ x.2) * δ) / L x.1 ^ 2) ^ 2 +
      deriv joinCutoff (Real.log (λ₀ x.2) / L x.1 - 4) *
        (2 * Real.log (λ₀ x.2) * δ ^ 2 / L x.1 ^ 3) := by
  let u := Real.log (λ₀ x.2)
  let q := fun a ↦ u / L a - 4
  let v := fun a ↦ -(u * δ) / L a ^ 2
  have heq : (fun a ↦ joinSymbolDt h δ (a, x.2)) =ᶠ[𝓝 x.1]
      (fun a ↦ deriv joinCutoff (q a) * v a) :=
    ((contDiff_log_inv_sourceScheduleScale hh).continuous.continuousAt.eventually_ne hx).mono
      (fun a ha ↦ joinSymbolDt_eq hh (x := (a, x.2)) ha)
  have hd := ((joinCutoffD_differentiable (q x.1)).hasDerivAt.comp x.1
    (hasDerivAt_joinArg hh hx u)).mul (hasDerivAt_joinArgDt hh hx u)
  change deriv (fun a ↦ joinSymbolDt h δ (a, x.2)) x.1 = _
  rw [heq.deriv_eq]
  have hd' := hd.deriv
  have hf : (deriv joinCutoff ∘ q) * v = (fun a ↦ deriv joinCutoff (q a) * v a) := by
    funext a
    rw [Pi.mul_apply, Function.comp_apply]
  change deriv ((deriv joinCutoff ∘ q) * v) x.1 = _ at hd'
  rw [hf] at hd'
  rw [hd']
  dsimp only [Function.comp_apply, q, u]
  ring

private theorem joinCutoff_derivatives_eq_zero {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    deriv joinCutoff s = 0 ∧ deriv (deriv joinCutoff) s = 0 := by
  have heq : ∃ c : ℝ, joinCutoff =ᶠ[𝓝 s] fun _ ↦ c := by
    rcases hs with hs | hs
    · exact ⟨1, (gt_mem_nhds hs).mono fun _ ht ↦ joinCutoff_eq_one ht.le⟩
    · exact ⟨0, (lt_mem_nhds hs).mono fun _ ht ↦ joinCutoff_eq_zero ht.le⟩
  obtain ⟨c, hc⟩ := heq
  exact ⟨hc.deriv_eq.trans (deriv_const s c),
    hc.deriv.deriv_eq.trans (by rw [deriv_const', deriv_const])⟩

private theorem joinSymbol_derivatives_zero_of_arg (hh : 0 < h) {x : ST}
    (hx : L x.1 ≠ 0)
    (hs : Real.log (λ₀ x.2) / L x.1 - 4 < 0 ∨
      1 < Real.log (λ₀ x.2) / L x.1 - 4) :
    joinSymbolDt h δ x = 0 ∧ joinSymbolDtt h δ x = 0 := by
  obtain ⟨hd, hdd⟩ := joinCutoff_derivatives_eq_zero hs
  simp only [joinSymbolDt_eq hh hx, joinSymbolDtt_eq hh hx, hd, hdd, zero_mul, add_zero, and_self]

/-- Both time derivatives vanish outside the closed transition band. -/
theorem joinSymbol_time_derivatives_eq_zero (hh : 0 < h) {x : ST} (hx : 0 < L x.1)
    (hξ : λ₀ x.2 < (H x.1 ^ 4)⁻¹ ∨ (H x.1 ^ 5)⁻¹ < λ₀ x.2) :
    joinSymbolDt h δ x = 0 ∧ joinSymbolDtt h δ x = 0 := by
  apply joinSymbol_derivatives_zero_of_arg hh hx.ne'
  rcases hξ with hξ | hξ
  · have hq : Real.log (λ₀ x.2) / L x.1 < 4 := (div_lt_iff₀ hx).2
      (lt_of_not_ge (fun hn ↦ hξ.not_ge
        ((inv_pow_le_bracket_iff (mul_pos hh (Real.exp_pos _)) 4 _).2 hn)))
    exact Or.inl (sub_neg.mpr hq)
  · have hq : 5 < Real.log (λ₀ x.2) / L x.1 := (lt_div_iff₀ hx).2
      (lt_of_not_ge (fun hn ↦ hξ.not_ge
        ((bracket_le_inv_pow_iff (mul_pos hh (Real.exp_pos _)) 5 _).2 hn)))
    exact Or.inr (by linarith only [hq])

private theorem exists_bound_joinCutoff_derivatives :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖deriv joinCutoff s‖ ≤ M ∧ ‖deriv (deriv joinCutoff) s‖ ≤ M := by
  have hc : ContDiff ℝ ∞ (deriv (deriv joinCutoff)) :=
    (contDiff_infty_iff_deriv.mp contDiff_joinCutoffD).2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    contDiff_joinCutoffD.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuous.continuousOn
  exact ⟨max 0 (max M₁ M₂), le_max_left _ _, fun s hs ↦
    ⟨(hM₁ s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₂ s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

private theorem join_arg_derivative_bounds {l q δ : ℝ} (hl : 1 ≤ l)
    (hq : 0 ≤ q) (hq' : q ≤ 5) :
    ‖-(q * l * δ) / l ^ 2‖ ≤ (5 * |δ|) / l ∧
    ‖(-(q * l * δ) / l ^ 2) ^ 2‖ ≤ (5 * |δ|) ^ 2 / l ∧
    ‖2 * (q * l) * δ ^ 2 / l ^ 3‖ ≤ (10 * δ ^ 2) / l := by
  have hp : 0 < l := zero_lt_one.trans_le hl
  have hv : -(q * l * δ) / l ^ 2 = -(q * δ) / l := by
    field_simp [hp.ne']
  have hw : 2 * (q * l) * δ ^ 2 / l ^ 3 = 2 * q * δ ^ 2 / l ^ 2 := by
    field_simp [hp.ne']
  rw [hv, hw]
  have hA : 0 ≤ 5 * |δ| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hV : ‖-(q * δ) / l‖ ≤ (5 * |δ|) / l := by
    rw [norm_div, norm_neg, norm_mul, Real.norm_of_nonneg hq, Real.norm_eq_abs,
      Real.norm_of_nonneg hp.le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq' (abs_nonneg _)) hp.le
  have hV' : ‖-(q * δ) / l‖ ≤ 5 * |δ| := hV.trans (div_le_self hA hl)
  refine ⟨hV, ?_, ?_⟩
  · rw [norm_pow, pow_two, pow_two, mul_div_assoc]
    exact mul_le_mul hV' hV (norm_nonneg _) hA
  · rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (10 * δ ^ 2) / l ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hq' (sq_nonneg δ)
        linarith only [hm]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hl (by decide))

/-- On the tail `1 ≤ L`, both actual time derivatives are bounded by `C / L`,
uniformly in time and frequency, with one constant for each rate `δ`. -/
theorem exists_joinSymbol_time_derivative_bounds (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ x : ST,
      1 ≤ Real.log (sourceScheduleScale h δ x.1)⁻¹ →
      ‖joinSymbolDt h δ x‖ ≤ C / Real.log (sourceScheduleScale h δ x.1)⁻¹ ∧
      ‖joinSymbolDtt h δ x‖ ≤ C / Real.log (sourceScheduleScale h δ x.1)⁻¹ := by
  obtain ⟨M, hM, hderiv⟩ := exists_bound_joinCutoff_derivatives
  let A := 5 * |δ|
  let B := 10 * δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := M * (A + A ^ 2 + B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun h hh x hx ↦ ?_⟩
  let l := Real.log (sourceScheduleScale h δ x.1)⁻¹
  have hp : 0 < l := zero_lt_one.trans_le hx
  let q := Real.log (λ₀ x.2) / l
  by_cases hs : q - 4 ∈ Icc (0 : ℝ) 1
  · have hq : 0 ≤ q := by linarith only [hs.1]
    have hq' : q ≤ 5 := by linarith only [hs.2]
    have heq : Real.log (λ₀ x.2) = q * l := (div_mul_cancel₀ _ hp.ne').symm
    obtain ⟨hd, hdd⟩ := hderiv _ hs
    obtain ⟨hv, hv2, hw⟩ := join_arg_derivative_bounds hx hq hq' (δ := δ)
    rw [joinSymbolDt_eq hh hp.ne', joinSymbolDtt_eq hh hp.ne']
    change ‖deriv joinCutoff (q - 4) * _‖ ≤ _ ∧
      ‖deriv (deriv joinCutoff) (q - 4) * _ + deriv joinCutoff (q - 4) * _‖ ≤ _
    rw [heq]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      calc
        _ ≤ M * (A / l) := mul_le_mul hd hv (norm_nonneg _) hM
        _ ≤ C / l := by
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hp.le
          exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg A, hB]) hM
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc
        _ ≤ M * (A ^ 2 / l) + M * (B / l) := add_le_add
          (mul_le_mul hdd hv2 (norm_nonneg _) hM) (mul_le_mul hd hw (norm_nonneg _) hM)
        _ ≤ C / l := by
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_add]
          apply div_le_div_of_nonneg_right _ hp.le
          exact mul_le_mul_of_nonneg_left (by linarith only [hA]) hM
  · have hout : q - 4 < 0 ∨ 1 < q - 4 := by
      by_contra! hnot
      exact hs hnot
    obtain ⟨hd, hdd⟩ := joinSymbol_derivatives_zero_of_arg hh hp.ne' hout
    rw [hd, hdd, norm_zero]
    exact ⟨div_nonneg hC hp.le, div_nonneg hC hp.le⟩

private noncomputable def joinDenominator (l : ℝ) : ℝ :=
  l + Real.smoothTransition (2 - l) * (2 - l)

private theorem joinDenominator_eq {l : ℝ} (hl : 2 ≤ l) : joinDenominator l = l := by
  rw [joinDenominator, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl),
    zero_mul, add_zero]

private theorem joinDenominator_of_le_one {l : ℝ} (hl : l ≤ 1) : joinDenominator l = 2 := by
  rw [joinDenominator, Real.smoothTransition.one_of_one_le (by linarith only [hl]), one_mul]
  ring

private theorem le_joinDenominator (l : ℝ) : l ≤ joinDenominator l := by
  rcases le_total 2 l with hl | hl
  · exact (joinDenominator_eq hl).ge
  · exact le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hl))

private theorem joinDenominator_pos (l : ℝ) : 0 < joinDenominator l := by
  rcases le_or_gt l 1 with hl | hl
  · rw [joinDenominator_of_le_one hl]
    norm_num
  · exact (zero_lt_one.trans hl).trans_le (le_joinDenominator l)

private theorem joinDenominator_le_two {l : ℝ} (hl : l ≤ 2) : joinDenominator l ≤ 2 := by
  have hm := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (2 - l))
    (sub_nonneg.mpr hl)
  unfold joinDenominator
  linarith only [hm]

private theorem contDiff_joinDenominator : ContDiff ℝ ∞ joinDenominator :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (contDiff_const.sub contDiff_id))

/-- A smooth global representative of the joining symbol that agrees with the paper formula for `2 ≤
L` and vanishes for `L ≤ -1`. -/
noncomputable def extendedJoinSymbol (h δ : ℝ) (x : ST) : ℝ :=
  Real.smoothTransition (Real.log (sourceScheduleScale h δ x.1)⁻¹ + 1) *
    joinCutoff (Real.log (λ₀ x.2) / joinDenominator (Real.log (sourceScheduleScale h δ x.1)⁻¹) - 4)

/-- The actual time derivative of the smooth global representative. -/
@[expose] noncomputable def extendedJoinSymbolDt (h δ : ℝ) (x : ST) : ℝ :=
  deriv (fun a ↦ extendedJoinSymbol h δ (a, x.2)) x.1

/-- The extension is jointly smooth on the full time–frequency space. -/
theorem contDiff_extendedJoinSymbol (hh : 0 < h) : ContDiff ℝ ∞ (extendedJoinSymbol h δ) := by
  have hl : ContDiff ℝ ∞ (fun x : ST ↦ L x.1) :=
    (contDiff_log_inv_sourceScheduleScale hh).comp contDiff_fst
  have hf : ContDiff ℝ ∞ (fun x : ST ↦ Real.log (λ₀ x.2)) :=
    (contDiff_japaneseBracket.comp contDiff_snd).log (fun x ↦ (japaneseBracket_pos x.2).ne')
  exact (Real.smoothTransition.contDiff.comp (hl.add contDiff_const)).mul
    (contDiff_joinCutoff.comp
      ((hf.div (contDiff_joinDenominator.comp hl)
        (fun x ↦ (joinDenominator_pos (L x.1)).ne')).sub contDiff_const))

/-- The extension agrees pointwise with the paper symbol on the late tail. -/
theorem extendedJoinSymbol_eq (x : ST) (hx : 2 ≤ L x.1) :
    extendedJoinSymbol h δ x = joinSymbol h δ x := by
  rw [extendedJoinSymbol, joinDenominator_eq hx, Real.smoothTransition.one_of_one_le
    (by linarith only [hx]), one_mul, joinSymbol]

/-- The derivative of the extension agrees with the actual paper derivative on the open tail. -/
theorem extendedJoinSymbolDt_eq (hh : 0 < h) (x : ST) (hx : 2 < L x.1) :
    extendedJoinSymbolDt h δ x = joinSymbolDt h δ x := by
  have he : (fun a ↦ extendedJoinSymbol h δ (a, x.2)) =ᶠ[𝓝 x.1]
      (fun a ↦ joinSymbol h δ (a, x.2)) :=
    ((contDiff_log_inv_sourceScheduleScale hh).continuous.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun a ha ↦ extendedJoinSymbol_eq (a, x.2) (le_of_lt ha))
  exact he.deriv_eq

/-- Joint continuity of the actual derivative of the extended symbol. -/
theorem continuous_extendedJoinSymbolDt (hh : 0 < h) :
    Continuous (extendedJoinSymbolDt h δ) := by
  have he (x : ST) : extendedJoinSymbolDt h δ x =
      fderiv ℝ (extendedJoinSymbol h δ) x (1, 0) := by
    have hd := ((contDiff_extendedJoinSymbol (δ := δ) hh).differentiable (by simp) x).hasFDerivAt
    have ht : HasDerivAt (fun a : ℝ ↦ (a, x.2)) (1, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    have hf : extendedJoinSymbol h δ ∘ (fun a : ℝ ↦ (a, x.2)) =
        (fun a ↦ extendedJoinSymbol h δ (a, x.2)) := by
      funext a
      rw [Function.comp_apply]
    rw [extendedJoinSymbolDt, ← hf]
    exact (hd.comp_hasDerivAt x.1 ht).deriv
  rw [show extendedJoinSymbolDt h δ = _ from funext he]
  exact ((contDiff_extendedJoinSymbol hh).continuous_fderiv (by simp)).clm_apply continuous_const

private theorem extendedJoinSymbol_mem_Icc (x : ST) :
    extendedJoinSymbol h δ x ∈ Icc (0 : ℝ) 1 := by
  unfold extendedJoinSymbol
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (joinCutoff_mem_Icc _).1,
    (mul_le_mul (Real.smoothTransition.le_one _) (joinCutoff_mem_Icc _).2
      (joinCutoff_mem_Icc _).1 zero_le_one).trans_eq (one_mul 1)⟩

/-- The extended high-pass symbol vanishes below the original lower threshold,
including at early times on the full time axis. -/
theorem one_sub_extendedJoinSymbol_eq_zero (hh : 0 < h) {x : ST}
    (hξ : λ₀ x.2 < (H x.1 ^ 4)⁻¹) : 1 - extendedJoinSymbol h δ x = 0 := by
  have hl : 0 < L x.1 := by
    have hpos : 0 < H x.1 := mul_pos hh (Real.exp_pos _)
    have hlt : Real.log (λ₀ x.2) < Real.log (H x.1 ^ 4)⁻¹ :=
      Real.strictMonoOn_log (japaneseBracket_pos _) (inv_pos.mpr (pow_pos hpos _)) hξ
    rw [log_inv_pow] at hlt
    change 0 < Real.log (H x.1)⁻¹
    linarith only [hlt, Real.log_nonneg (one_le_japaneseBracket x.2)]
  have harg : Real.log (λ₀ x.2) / joinDenominator (L x.1) - 4 ≤ 0 := by
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (joinDenominator_pos _)).2
    exact ((bracket_le_inv_pow_iff (mul_pos hh (Real.exp_pos _)) 4 _).1 hξ.le).trans
      (mul_le_mul_of_nonneg_left (le_joinDenominator _) (by norm_num))
  rw [extendedJoinSymbol, Real.smoothTransition.one_of_one_le (by linarith only [hl]),
    joinCutoff_eq_one harg, one_mul, sub_self]

private theorem extendedJoinSymbol_zero_of_early {x : ST} (hx : L x.1 ≤ -1) :
    extendedJoinSymbol h δ x = 0 := by
  rw [extendedJoinSymbol, Real.smoothTransition.zero_of_nonpos (by linarith only [hx]), zero_mul]

private theorem extendedJoinSymbol_zero_of_high {x : ST}
    (hx : 5 * joinDenominator (L x.1) ≤ Real.log (λ₀ x.2)) :
    extendedJoinSymbol h δ x = 0 := by
  have hq := (le_div_iff₀ (joinDenominator_pos (L x.1))).2 hx
  rw [extendedJoinSymbol, joinCutoff_eq_zero (by linarith only [hq]), mul_zero]

private theorem extendedJoinSymbol_jet_eq_zero (hh : 0 < h) {x : ST}
    (hx : L x.1 < -1 ∨ Real.log (λ₀ x.2) > 5 * joinDenominator (L x.1)) :
    extendedJoinSymbol h δ x = 0 ∧ extendedJoinSymbolDt h δ x = 0 := by
  have hc : Continuous L := (contDiff_log_inv_sourceScheduleScale hh).continuous
  have he : (fun a ↦ extendedJoinSymbol h δ (a, x.2)) =ᶠ[𝓝 x.1] fun _ ↦ 0 := by
    rcases hx with hx | hx
    · exact (hc.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun a ha ↦ extendedJoinSymbol_zero_of_early (x := (a, x.2)) ha.le
    · have hf : Continuous (fun a ↦ 5 * joinDenominator (L a)) :=
        continuous_const.mul (contDiff_joinDenominator.continuous.comp hc)
      exact (hf.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun a ha ↦ extendedJoinSymbol_zero_of_high (x := (a, x.2)) ha.le
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const _ _)⟩

private theorem extendedJoinSymbol_support_bound (hh : 0 < h) {x : ST}
    (hx : extendedJoinSymbol h δ x ≠ 0 ∨ extendedJoinSymbolDt h δ x ≠ 0) :
    -1 ≤ L x.1 ∧ Real.log (λ₀ x.2) ≤ 5 * joinDenominator (L x.1) := by
  constructor
  · exact le_of_not_gt fun ht ↦ hx.elim
      (fun h₁ ↦ h₁ (extendedJoinSymbol_jet_eq_zero hh (Or.inl ht)).1)
      (fun h₂ ↦ h₂ (extendedJoinSymbol_jet_eq_zero hh (Or.inl ht)).2)
  · exact le_of_not_gt fun ht ↦ hx.elim
      (fun h₁ ↦ h₁ (extendedJoinSymbol_jet_eq_zero hh (Or.inr ht)).1)
      (fun h₂ ↦ h₂ (extendedJoinSymbol_jet_eq_zero hh (Or.inr ht)).2)

private theorem exists_norm_extendedJoinSymbolDt_le (hh : 0 < h) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖extendedJoinSymbolDt h δ x‖ ≤ M := by
  obtain ⟨C, hC, hb⟩ := exists_joinSymbol_time_derivative_bounds δ
  let K := Icc ((-1 - Real.log h⁻¹) / δ) ((2 - Real.log h⁻¹) / δ) ×ˢ
    Metric.closedBall (0 : Space) (Real.exp 10)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_extendedJoinSymbolDt (δ := δ) hh).continuousOn
  refine ⟨max C M, hC.trans (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hl : 2 < L x.1
  · rw [extendedJoinSymbolDt_eq hh x hl]
    have hl₁ : 1 ≤ L x.1 := by linarith only [hl]
    exact ((hb h hh x hl₁).1.trans (div_le_self hC hl₁)).trans (le_max_left _ _)
  · by_cases hz : extendedJoinSymbolDt h δ x = 0
    · rw [hz, norm_zero]
      exact hC.trans (le_max_left _ _)
    · obtain ⟨hlo, hhi⟩ := extendedJoinSymbol_support_bound hh (Or.inr hz)
      have hl' := le_of_not_gt hl
      have hfreq : λ₀ x.2 ≤ Real.exp 10 :=
        (Real.log_le_iff_le_exp (japaneseBracket_pos _)).1
          (hhi.trans (by linarith only [joinDenominator_le_two hl']))
      have ht₁ : -1 ≤ Real.log (H x.1)⁻¹ := hlo
      have ht₂ : Real.log (H x.1)⁻¹ ≤ 2 := hl'
      rw [log_inv_sourceScheduleScale hh] at ht₁ ht₂
      have hxK : x ∈ K := ⟨⟨(div_le_iff₀ hδ).2 (by linarith only [ht₁]),
        (le_div_iff₀ hδ).2 (by linarith only [ht₂])⟩,
        Metric.mem_closedBall.mpr (by
          rw [dist_zero_right]
          exact (norm_le_japaneseBracket _).trans hfreq)⟩
      exact (hM x hxK).trans (le_max_right _ _)

private theorem join_weight_ge_one (hh : 0 < h) {x : ST}
    (hx : extendedJoinSymbol h δ x ≠ 0 ∨ extendedJoinSymbolDt h δ x ≠ 0) (j : ℕ) :
    1 ≤ Real.exp 15 ^ j * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
  obtain ⟨hlo, hhi⟩ := extendedJoinSymbol_support_bound hh hx
  have hlog : Real.log (λ₀ x.2) ≤ 15 + 5 * L x.1 := by
    rcases le_total 2 (L x.1) with hl | hl
    · rw [joinDenominator_eq hl] at hhi
      linarith only [hhi]
    · linarith only [hhi, joinDenominator_le_two hl, hlo]
  have hfreq := (Real.log_le_iff_le_exp (japaneseBracket_pos x.2)).1 hlog
  rw [Real.exp_add] at hfreq
  have hp := pow_le_pow_left₀ (japaneseBracket_pos x.2).le hfreq j
  rw [mul_pow, ← Real.exp_natCast_mul j (5 * L x.1)] at hp
  have hpos : 0 < H x.1 := mul_pos hh (Real.exp_pos _)
  rw [Real.rpow_def_of_pos hpos]
  have he : Real.log (H x.1) * -(5 * (j : ℝ)) =
      (j : ℝ) * (5 * Real.log (H x.1)⁻¹) := by rw [Real.log_inv]; ring
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos _) _), one_mul]
  exact hp

/-- The global representative and its time derivative satisfy the two
pointwise symbol bounds used by the terminal iteration with zero errors. -/
theorem extendedJoinSymbol_terminal_bounds (hh : 0 < h) (hδ : 0 < δ) :
    (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖extendedJoinSymbol h δ x + 0‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖extendedJoinSymbolDt h δ x + 0‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) := by
  obtain ⟨M, hM, hd⟩ := exists_norm_extendedJoinSymbolDt_le hh hδ
  constructor
  · intro j
    refine ⟨Real.exp 15 ^ j, by positivity, fun x ↦ ?_⟩
    by_cases hx : extendedJoinSymbol h δ x = 0
    · rw [hx, add_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x.2).le _))
    · rw [add_zero, Real.norm_of_nonneg (extendedJoinSymbol_mem_Icc x).1]
      exact (extendedJoinSymbol_mem_Icc x).2.trans (join_weight_ge_one hh (Or.inl hx) j)
  · intro j
    refine ⟨M * Real.exp 15 ^ j, by positivity, fun x ↦ ?_⟩
    by_cases hx : extendedJoinSymbolDt h δ x = 0
    · rw [hx, add_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x.2).le _))
    · rw [add_zero, mul_assoc M, mul_assoc M]
      exact (hd x).trans (le_mul_of_one_le_right hM (join_weight_ge_one hh (Or.inr hx) j))

/-- A sufficiently late tail uses the exact paper symbol and its actual first derivative. The global
representatives satisfy the terminal iteration's measurability, high-pass support, and zero-error
conditions. -/
theorem extendedJoinSymbol_terminal_data (hh : 0 < h) (hδ : 0 < δ) :
    Measurable (extendedJoinSymbol h δ) ∧ Measurable (extendedJoinSymbolDt h δ) ∧
    (∀ x, ‖1 - extendedJoinSymbol h δ x‖ ≤ 1) ∧
    (∀ x, λ₀ x.2 < (H x.1 ^ 4)⁻¹ → 1 - extendedJoinSymbol h δ x = 0) ∧
    ∀ b : ℝ, (2 - Real.log h⁻¹) / δ ≤ b →
      ∀ᵐ x ∂sourceTailMeasure b,
        extendedJoinSymbol h δ x = joinSymbol h δ x ∧
        extendedJoinSymbolDt h δ x = joinSymbolDt h δ x := by
  refine ⟨(contDiff_extendedJoinSymbol hh).continuous.measurable,
    (continuous_extendedJoinSymbolDt hh).measurable, ?_,
    fun _ hξ ↦ one_sub_extendedJoinSymbol_eq_zero hh hξ, ?_⟩
  · intro x
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (extendedJoinSymbol_mem_Icc x).2)]
    exact sub_le_self _ (extendedJoinSymbol_mem_Icc x).1
  · intro b hb
    filter_upwards [ae_time_gt_on_late_product volume volume b] with x hx
    have hm := (div_lt_iff₀ hδ).1 (hb.trans_lt hx)
    have ht : 2 < Real.log (H x.1)⁻¹ := by
      rw [log_inv_sourceScheduleScale hh]
      linarith only [hm]
    exact ⟨extendedJoinSymbol_eq x ht.le, extendedJoinSymbolDt_eq hh x ht⟩

/-- Each spatial slice of the untruncated symbol has compact support on the positive log scale. -/
theorem hasCompactSupport_joinSymbol (hh : 0 < h) {a : ℝ} (ha : 0 < L a) :
    HasCompactSupport (fun ξ : Space ↦ joinSymbol h δ (a, ξ)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space) (H a ^ 5)⁻¹)
  intro ξ hξ
  apply joinSymbol_eq_zero hh (x := (a, ξ)) ha
  have hn : (H a ^ 5)⁻¹ < ‖ξ‖ := by
    by_contra! hc
    exact hξ (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hc))
  exact hn.le.trans (norm_le_japaneseBracket ξ)

/-- With the untruncated kernel, the zero smoothing error satisfies every
weighted error estimate in the terminal iteration. -/
theorem joinSymbol_zero_error (h δ b : ℝ) (N j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : ST ∂sourceTailMeasure b,
      ‖(0 : ℝ)‖ ≤ C * sourceScheduleScale h δ x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹ := by
  exact ⟨0, le_rfl, ae_of_all _ fun _ ↦ by simp only [norm_zero, zero_mul, le_refl]⟩

end NLW
