module

public import NLW.Acoustic.GraphJoinedSolution
public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinKernel

import NLW.Scalar.BackwardSmoothWeight
import NLW.Scalar.JoinErrorReal
import NLW.Scalar.SliceMeasurable

/-! # The physical-kernel cutoff in the terminal graph join

The arbitrary spatial localization and the fixed cutoff of the convolution
kernel serve separate roles. The graph symbols use the actual convolution
error on the open logarithmic tail and extend it by zero elsewhere.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "H" => sourceScheduleScale
local notation "λ₀" => japaneseBracket

variable {h δ b : ℝ}

/-- Real part of the actual time jet of the convolution error, extended by
zero off the open logarithmic tail. -/
@[expose] noncomputable def terminalJoinErrorJet (ρ : 𝓢(Space, ℂ))
    (h δ : ℝ) (i : ℕ) (x : ST) : ℝ :=
  if 2 < Real.log (H h δ x.1)⁻¹ then (iteratedDeriv i (fun a ↦ joinError ρ h δ a x.2) x.1).re else 0

private theorem measurable_join_error_extension (ρ : 𝓢(Space, ℂ)) {p : ST → ℝ}
    (hp : Measurable p) :
    Measurable (fun x : ST ↦
      (complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ))) (fun y ↦ (p (x.1, y) : ℂ)) x.2 -
        (p x : ℂ)).re) := by
  have hK : Measurable (Function.uncurry (fun _ : ℝ ↦ (↑(𝓕 ρ : 𝓢(Space, ℂ)) : Space → ℂ))) :=
    (𝓕 ρ : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_snd
  have hpc : Measurable (fun x : ST ↦ (p x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hp
  exact Complex.continuous_re.measurable.comp
    ((measurable_complexConvolution (g := fun a y ↦ (p (a, y) : ℂ)) hK hpc).sub hpc)

private theorem measurableSet_join_tail (hh : 0 < h) :
    MeasurableSet {x : ST | 2 < Real.log (H h δ x.1)⁻¹} :=
  measurableSet_lt measurable_const
    ((contDiff_log_inv_sourceScheduleScale hh).continuous.measurable.comp measurable_fst)

/-- The globally extended order-zero join error is jointly measurable. -/
theorem measurable_terminalJoinErrorJet_zero (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) :
    Measurable (terminalJoinErrorJet ρ h δ 0) := by
  let e (x : ST) : ℝ :=
    (complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ)))
      (fun y ↦ (extendedJoinSymbol h δ (x.1, y) : ℂ)) x.2 - (extendedJoinSymbol h δ x : ℂ)).re
  have hm : Measurable e :=
    measurable_join_error_extension ρ (contDiff_extendedJoinSymbol hh).continuous.measurable
  have hm' : Measurable (fun x : ST ↦ if 2 < Real.log (H h δ x.1)⁻¹ then e x else 0) :=
    Measurable.ite (measurableSet_join_tail hh) hm measurable_const
  convert hm' using 1
  ext x
  by_cases hx : 2 < Real.log (H h δ x.1)⁻¹
  · simp only [terminalJoinErrorJet, ite_eq_left hx, e,
      iteratedDeriv_zero, joinError]
    have he (y : Space) := extendedJoinSymbol_eq (h := h) (δ := δ) (x.1, y) hx.le
    simp_rw [he]
  · simp only [terminalJoinErrorJet, ite_eq_right hx]

/-- The globally extended first derivative of the join error is jointly measurable. -/
theorem measurable_terminalJoinErrorJet_one (ρ : 𝓢(Space, ℂ)) (hh : 0 < h) :
    Measurable (terminalJoinErrorJet ρ h δ 1) := by
  let e (x : ST) : ℝ :=
    (complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ)))
      (fun y ↦ (extendedJoinSymbolDt h δ (x.1, y) : ℂ)) x.2 - (extendedJoinSymbolDt h δ x : ℂ)).re
  have hm : Measurable e :=
    measurable_join_error_extension ρ (continuous_extendedJoinSymbolDt hh).measurable
  have hm' : Measurable (fun x : ST ↦ if 2 < Real.log (H h δ x.1)⁻¹ then e x else 0) :=
    Measurable.ite (measurableSet_join_tail hh) hm measurable_const
  convert hm' using 1
  ext x
  by_cases hx : 2 < Real.log (H h δ x.1)⁻¹
  · simp only [terminalJoinErrorJet, ite_eq_left hx, e]
    rw [iteratedDeriv_joinError_eq ρ hh 1 (one_lt_two.trans hx)]
    have he (y : Space) := extendedJoinSymbolDt_eq (δ := δ) hh (x.1, y) hx
    simp_rw [he, iteratedDeriv_one, joinSymbolDt]
  · simp only [terminalJoinErrorJet, ite_eq_right hx]

/-- Every extended error jet retains arbitrary scale and frequency decay globally. -/
theorem exists_norm_terminalJoinErrorJet_le (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1) (hh : 0 < h) (i N j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖terminalJoinErrorJet ρ h δ i x‖ ≤ C * H h δ x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ i j N
  refine ⟨C, hC, fun x ↦ ?_⟩
  rw [Real.rpow_natCast, terminalJoinErrorJet]
  split
  · rename_i hx
    exact (Complex.abs_re_le_norm _).trans (hbound h x.1 hh (one_lt_two.trans hx) x.2)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
      (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x.2).le _))

/-- The extended error jets obey the global symbol weight of the terminal iteration. -/
theorem exists_norm_terminalJoinErrorJet_le_symbol_weight (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1) (hh : 0 < h) (i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖terminalJoinErrorJet ρ h δ i x‖ ≤
        C * H h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_terminalJoinErrorJet_le (δ := δ) ρ hρ hh i 0 j
  refine ⟨C, hC, fun x ↦ ?_⟩
  by_cases hx : 2 < Real.log (H h δ x.1)⁻¹
  · have hpos : 0 < H h δ x.1 := mul_pos hh (Real.exp_pos _)
    have hinv : 1 < (H h δ x.1)⁻¹ :=
      (Real.log_pos_iff (inv_nonneg.mpr hpos.le)).mp (lt_trans (by norm_num) hx)
    have hle : H h δ x.1 ≤ 1 := ((one_lt_inv₀ hpos).mp hinv).le
    refine (hbound x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos hle ?_) hC)
      (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x.2).le _)))
    simpa only [Nat.cast_zero] using
      (neg_nonpos.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (Nat.cast_nonneg j)))
  · rw [terminalJoinErrorJet, ite_eq_right hx, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
      (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x.2).le _))

/-- The terminal symbol weight is preserved by addition. -/
theorem exists_norm_add_le_join_weight {p e : ST → ℝ} (j : ℕ)
    (hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖p x‖ ≤ C * H h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖e x‖ ≤ C * H h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST,
      ‖p x + e x‖ ≤ C * H h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
  obtain ⟨C, hC, hp⟩ := hp
  obtain ⟨D, hD, he⟩ := he
  refine ⟨C + D, add_nonneg hC hD, fun x ↦ (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]
  exact add_le_add (hp x) (he x)

/-- Terminal graph data for any spatial cutoff χ and any fixed physical
kernel cutoff ρ that equals one near zero. The two error fields are the
actual order-zero and order-one error jets on the open logarithmic tail. -/
@[expose] noncomputable def terminalGraphActualCutoff (χ ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hh : 0 < h) (hδ : 0 < δ) (b : ℝ) : TerminalGraphCutoff (H h δ) b := by
  obtain ⟨hp, hdp, hcompl, hzero, _⟩ := extendedJoinSymbol_terminal_data hh hδ
  obtain ⟨hbound, hdbound⟩ := extendedJoinSymbol_terminal_bounds hh hδ
  refine {
    χ := χ
    ps := extendedJoinSymbol h δ
    es := terminalJoinErrorJet ρ h δ 0
    dps := extendedJoinSymbolDt h δ
    des := terminalJoinErrorJet ρ h δ 1
    measurable_ps := hp
    measurable_es := measurable_terminalJoinErrorJet_zero ρ hh
    measurable_dps := hdp
    measurable_des := measurable_terminalJoinErrorJet_one ρ hh
    complement_bound := ⟨1, hcompl⟩
    corrected_complement_bound := ?_
    complement_eq_zero := hzero
    error_decay := ?_
    symbol_decay := fun j ↦ exists_norm_add_le_join_weight j (by simpa only [add_zero] using hbound j)
      (exists_norm_terminalJoinErrorJet_le_symbol_weight ρ hρ hh 0 j)
    time_symbol_decay := fun j ↦ exists_norm_add_le_join_weight j (by simpa only [add_zero] using hdbound j)
      (exists_norm_terminalJoinErrorJet_le_symbol_weight ρ hρ hh 1 j) }
  · obtain ⟨C, _, hC⟩ := exists_norm_terminalJoinErrorJet_le (δ := δ) ρ hρ hh 0 0 0
    simp only [Nat.cast_zero, Real.rpow_zero, pow_zero, inv_one, mul_one] at hC
    exact ⟨1 + C, Eventually.of_forall fun x ↦
      (norm_sub_le _ _).trans (add_le_add (hcompl x) (hC x))⟩
  · intro N j
    obtain ⟨C, hC, he⟩ := exists_norm_terminalJoinErrorJet_le (δ := δ) ρ hρ hh 0 N j
    exact ⟨C, hC, Eventually.of_forall he⟩

/-- On the open logarithmic tail the corrected graph symbols are exactly the frequency convolutions
of the symbol (9.30) and its time derivative with the Fourier transform of the real even physical
kernel cutoff. -/
theorem terminalGraphActualCutoff_eq_convolution (χ ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (hh : 0 < h) (hδ : 0 < δ) (x : ST) (hx : 2 < Real.log (H h δ x.1)⁻¹) :
    let c := terminalGraphActualCutoff χ ρ hρ hh hδ b
    ((c.ps x + c.es x : ℝ) : ℂ) =
        complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ))) (fun y ↦ (joinSymbol h δ (x.1, y) : ℂ)) x.2 ∧
      ((c.dps x + c.des x : ℝ) : ℂ) =
        complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ))) (fun y ↦ (joinSymbolDt h δ (x.1, y) : ℂ)) x.2 := by
  change
    ((extendedJoinSymbol h δ x + terminalJoinErrorJet ρ h δ 0 x : ℝ) : ℂ) = _ ∧
      ((extendedJoinSymbolDt h δ x + terminalJoinErrorJet ρ h δ 1 x : ℝ) : ℂ) = _
  rw [extendedJoinSymbol_eq x hx.le, extendedJoinSymbolDt_eq hh x hx]
  rcases x with ⟨a, ξ⟩
  simp only [terminalJoinErrorJet, ite_eq_left hx, Complex.ofReal_add]
  rw [ofReal_re_iteratedDeriv_joinError hρeven hρreal 0 ξ,
    ofReal_re_iteratedDeriv_joinError hρeven hρreal 1 ξ,
    iteratedDeriv_joinError_eq ρ hh 1 (one_lt_two.trans hx)]
  simp only [iteratedDeriv_zero, joinError, iteratedDeriv_one, joinSymbolDt, add_sub_cancel, and_self]

/-- Any terminal start at or beyond the logarithmic threshold uses the exact
corrected multiplier and its first time derivative almost everywhere. -/
theorem ae_terminalGraphActualCutoff_eq_convolution (χ ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (hh : 0 < h) (hδ : 0 < δ) (hb : (2 - Real.log h⁻¹) / δ ≤ b) :
    let c := terminalGraphActualCutoff χ ρ hρ hh hδ b
    ∀ᵐ x ∂sourceTailMeasure b,
      ((c.ps x + c.es x : ℝ) : ℂ) =
          complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ))) (fun y ↦ (joinSymbol h δ (x.1, y) : ℂ)) x.2 ∧
        ((c.dps x + c.des x : ℝ) : ℂ) =
          complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ))) (fun y ↦ (joinSymbolDt h δ (x.1, y) : ℂ)) x.2 := by
  filter_upwards [ae_time_gt_on_late_product volume volume b] with x hx
  have ht := (div_lt_iff₀ hδ).mp (hb.trans_lt hx)
  apply terminalGraphActualCutoff_eq_convolution χ ρ hρ hρeven hρreal hh hδ
  rw [log_inv_sourceScheduleScale hh]
  linarith only [ht]

/-- The corrected symbol is the Fourier transform of the inverse kernel
multiplied in physical space by the fixed cutoff. -/
theorem terminalGraphActualCutoff_eq_fourier_kernel (χ ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (hh : 0 < h) (hδ : 0 < δ) (x : ST) (hx : 2 < Real.log (H h δ x.1)⁻¹) :
    let c := terminalGraphActualCutoff χ ρ hρ hh hδ b
    ((c.ps x + c.es x : ℝ) : ℂ) =
      𝓕 (fun y ↦ ρ y * 𝓕⁻ (fun ξ ↦ (joinSymbol h δ (x.1, ξ) : ℂ)) y) x.2 := by
  have hL := (show (0 : ℝ) < 2 by norm_num).trans hx
  have hH : 0 < H h δ x.1 := mul_pos hh (Real.exp_pos _)
  have hscale : H h δ x.1 < 1 := (one_lt_inv₀ hH).mp
    ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).mp hL)
  have hp : ContDiff ℝ ∞ (fun ξ : Space ↦ joinSymbol h δ (x.1, ξ)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_joinSymbol hh).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ hscale)
  have hpc : HasCompactSupport (fun ξ : Space ↦ (joinSymbol h δ (x.1, ξ) : ℂ)) :=
    (hasCompactSupport_joinSymbol hh hL).comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hps : ContDiff ℝ ∞ (fun ξ : Space ↦ (joinSymbol h δ (x.1, ξ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hp
  rw [fourier_mul_fourierInv_eq_join ρ hps hpc]
  exact (terminalGraphActualCutoff_eq_convolution χ ρ hρ hρeven hρreal hh hδ x hx (b := b)).1

end NLW
