module

public import NLW.Oscillator.GapMatrix
public import NLW.Oscillator.GapPlateau
public import NLW.Oscillator.HillPeriod
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases

/-! # Periodic gap form for the normalized Hill evolution

The inverse evolution cancels the twisted shift of the interpolated gap matrix on
the endpoint plateaus. The resulting periodic form has the same germ as the
unextended pullback at every point of the closed period.
-/

public section

open Filter Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

variable {V : ℝ → ℝ} {k σ h t : ℝ}

/-- Pull back the interpolated gap matrix by the inverse normalized Hill transfer
from zero, before extending the form periodically. -/
@[expose] noncomputable def hillGapPullback (k σ h : ℝ) (hV : Continuous V)
    (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  gapPullback (normalizedHillTransfer k hV 0 t)⁻¹
    (gapMatrix σ h (normalizedHillTransfer k hV 0 Real.pi) t)

/-- The real-line periodic form built from the pullback over one Hill period. -/
@[expose] noncomputable def periodicHillForm (k σ h : ℝ) (hV : Continuous V) :
    ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  periodicExtension Real.pi_pos (hillGapPullback k σ h hV)

/-- The unextended pullback agrees with its period translate near zero. -/
theorem hill_gap_pullback_eventuallyEq_seam (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) :
    (fun t => hillGapPullback k σ h hV (t + Real.pi)) =ᶠ[𝓝 (0 : ℝ)]
      hillGapPullback k σ h hV := by
  let M := normalizedHillTransfer k hV 0 Real.pi
  have hM : IsUnit M.det := by
    change IsUnit (normalizedHillTransfer k hV 0 Real.pi).det
    rw [det_normalized_hill_transfer hV hk]
    exact isUnit_one
  filter_upwards [gap_matrix_eventuallyEq_seam σ h M] with u hu
  change gapMatrix σ h M (u + Real.pi) = Mᵀ * gapMatrix σ h M u * M at hu
  change gapPullback (normalizedHillTransfer k hV 0 (u + Real.pi))⁻¹
      (gapMatrix σ h M (u + Real.pi)) = hillGapPullback k σ h hV u
  rw [inv_normalized_hill_transfer_zero_period_shift hV hk hper, hu]
  let P := (normalizedHillTransfer k hV 0 u)⁻¹
  change gapPullback (M⁻¹ * P) (Mᵀ * gapMatrix σ h M u * M) =
    gapPullback P (gapMatrix σ h M u)
  calc
    gapPullback (M⁻¹ * P) (Mᵀ * gapMatrix σ h M u * M) =
        gapPullback (M * (M⁻¹ * P)) (gapMatrix σ h M u) := by
      simp only [gapPullback, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gapPullback P (gapMatrix σ h M u) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- The periodic form has period `π` on the real line. -/
theorem periodic_periodicHillForm (k σ h : ℝ) (hV : Continuous V) :
    Function.Periodic (periodicHillForm k σ h hV) Real.pi :=
  periodic_periodicExtension Real.pi_pos _

/-- The periodic form has the germ of the unextended pullback on the entire
closed period, including at zero and at `π`. -/
theorem periodic_hill_form_eventuallyEq (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) (ht : t ∈ Icc 0 Real.pi) :
    periodicHillForm k σ h hV =ᶠ[𝓝 t] hillGapPullback k σ h hV :=
  periodicExtension_eventuallyEq Real.pi_pos (hill_gap_pullback_eventuallyEq_seam hV hk hper) ht

/-- The unextended Hill pullback is symmetric. -/
theorem isSymm_hillGapPullback (k σ h : ℝ) (hV : Continuous V) (t : ℝ) :
    (hillGapPullback k σ h hV t).IsSymm := by
  let P := (normalizedHillTransfer k hV 0 t)⁻¹
  let R := gapMatrix σ h (normalizedHillTransfer k hV 0 Real.pi) t
  have hR : R.IsSymm := isSymm_gapMatrix _ _ _ _
  change (Pᵀ * R * P)ᵀ = Pᵀ * R * P
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc]

/-- The periodic Hill form is symmetric at every real time. -/
theorem isSymm_periodicHillForm (k σ h : ℝ) (hV : Continuous V) (t : ℝ) :
    (periodicHillForm k σ h hV t).IsSymm := by
  let n := toIcoDiv Real.pi_pos 0 t
  have ht : t - n • Real.pi ∈ Ico 0 Real.pi := by
    rw [self_sub_toIcoDiv_zsmul Real.pi_pos 0 t]
    exact toIcoMod_mem_Ico' Real.pi_pos t
  rw [← (periodic_periodicHillForm k σ h hV).sub_zsmul_eq n (x := t)]
  change (periodicExtension Real.pi_pos (hillGapPullback k σ h hV) (t - n • Real.pi)).IsSymm
  rw [eqOn_periodicExtension_Ico Real.pi_pos (hillGapPullback k σ h hV) ht]
  exact isSymm_hillGapPullback k σ h hV _

private theorem continuous_scaled_hill_generator (k : ℝ) (hV : Continuous V) :
    Continuous (fun t => scaledHillGenerator k (V t)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.sub (hV.div_const k)
  · exact continuous_const

/-- A continuous potential gives a continuously differentiable unextended pullback. -/
theorem contDiff_hillGapPullback (hV : Continuous V) (hk : k ≠ 0) :
    ContDiff ℝ 1 (hillGapPullback k σ h hV) := by
  let P := fun t => (normalizedHillTransfer k hV 0 t)⁻¹
  let R := gapMatrix σ h (normalizedHillTransfer k hV 0 Real.pi)
  let A := fun t => scaledHillGenerator k (V t)
  have hP (u : ℝ) : HasDerivAt P (-(P u * A u)) u :=
    hasDerivAt_inv_normalizedHillTransfer hV hk u
  have hR : ContDiff ℝ ∞ R := contDiff_gapMatrix _ _ _
  have hR' (u : ℝ) : HasDerivAt R (deriv R u) u :=
    (hR.differentiable (by simp) u).hasDerivAt
  have hD (u : ℝ) := hasDerivAt_gap_pullback (hP u) (hR' u)
  change ContDiff ℝ 1 (fun u => gapPullback (P u) (R u))
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (hD u).differentiableAt, ?_⟩
  have heq : deriv (fun u => gapPullback (P u) (R u)) = fun u =>
      gapPullback (P u) (deriv R u) - (A u)ᵀ * gapPullback (P u) (R u) -
        gapPullback (P u) (R u) * A u := funext fun u => (hD u).deriv
  change Continuous (deriv (fun u => gapPullback (P u) (R u)))
  rw [heq]
  simp only [gapPullback]
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun u => (hP u).continuousAt
  have hAc : Continuous A := continuous_scaled_hill_generator k hV
  have hRc := (hPc.matrix_transpose.matrix_mul hR.continuous).matrix_mul hPc
  have hR'c := hR.continuous_deriv (by simp)
  exact (((hPc.matrix_transpose.matrix_mul hR'c).matrix_mul hPc).sub
    (hAc.matrix_transpose.matrix_mul hRc)).sub (hRc.matrix_mul hAc)

/-- Gluing the endpoint germs gives a globally continuously differentiable periodic form. -/
theorem contDiff_periodicHillForm (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) : ContDiff ℝ 1 (periodicHillForm k σ h hV) :=
  contDiff_periodicExtension Real.pi_pos (contDiff_hillGapPullback hV hk)
    (hill_gap_pullback_eventuallyEq_seam hV hk hper)

/-- On the closed period the covariant derivative of the periodic form is
the inverse-transfer pullback of the derivative of the gap matrix. -/
theorem deriv_periodic_hill_form_add (hV : Continuous V) (hk : k ≠ 0)
    (hper : Function.Periodic V Real.pi) (ht : t ∈ Icc 0 Real.pi) :
    deriv (periodicHillForm k σ h hV) t +
        (scaledHillGenerator k (V t))ᵀ * periodicHillForm k σ h hV t +
        periodicHillForm k σ h hV t * scaledHillGenerator k (V t) =
      gapPullback (normalizedHillTransfer k hV 0 t)⁻¹
        (deriv (gapMatrix σ h (normalizedHillTransfer k hV 0 Real.pi)) t) := by
  have hgerm := periodic_hill_form_eventuallyEq (σ := σ) (h := h) hV hk hper ht
  have hderiv : deriv (periodicHillForm k σ h hV) t = deriv (hillGapPullback k σ h hV) t :=
    hgerm.deriv_eq
  have hvalue : periodicHillForm k σ h hV t = hillGapPullback k σ h hV t :=
    hgerm.eq_of_nhds
  rw [hderiv, hvalue]
  exact deriv_gap_pullback_add (hasDerivAt_inv_normalizedHillTransfer hV hk t)
    ((contDiff_gapMatrix σ h _).differentiable (by simp) t).hasDerivAt

/-- A one-period form gap and squared Euclidean norm bounds give the covariant
derivative bound with coefficient `h / 160` on the entire closed period. -/
theorem deriv_periodic_hill_form_quadratic_lower_bound
    (hV : Continuous V) (hk : k ≠ 0) (hper : Function.Periodic V Real.pi)
    (hh : 0 < h)
    (hgap : ∀ y : Fin 2 → ℝ, h / 2 * ‖toLp 2 y‖ ^ 2 ≤
      y ⬝ᵥ (gapForm σ (normalizedHillTransfer k hV 0 Real.pi) *ᵥ y))
    (hlo : ∀ y : Fin 2 → ℝ, ‖toLp 2 y‖ ^ 2 / 4 ≤
      ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2)
    (hhi : ∀ y : Fin 2 → ℝ, ‖toLp 2 (normalizedHillTransfer k hV 0 Real.pi *ᵥ y)‖ ^ 2 ≤
      4 * ‖toLp 2 y‖ ^ 2)
    (ht : t ∈ Icc 0 Real.pi) (x : Fin 2 → ℝ) :
    h / 160 * ‖toLp 2 ((normalizedHillTransfer k hV 0 t)⁻¹ *ᵥ x)‖ ^ 2 ≤
      x ⬝ᵥ ((deriv (periodicHillForm k σ h hV) t +
        (scaledHillGenerator k (V t))ᵀ * periodicHillForm k σ h hV t +
        periodicHillForm k σ h hV t * scaledHillGenerator k (V t)) *ᵥ x) := by
  rw [deriv_periodic_hill_form_add hV hk hper ht, gap_pullback_quadratic]
  exact deriv_gap_matrix_quadratic_lower_bound_norm hh ht.1 ht.2 _
    (hgap _) (hlo _) (hhi _)

end NLW
