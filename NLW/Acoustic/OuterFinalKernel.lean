module

public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
import all NLW.Angular.LayerSphericalOutgoingPrimitive
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One mode of the outgoing primitive as a function of the amplitude

Section 4.1, (4.6). The clock primitive of one outgoing mode depends on the envelope of the packet
only through the value of the envelope at the foot of the characteristic. So it is a fixed function
of the radius, of this value and of the phase. On the range of the capped radius the function and
its derivative are bounded, with a constant which depends on the angular parameters and on the
length of the extension only.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open private outgoingModeKernel outgoingAngularPrimitive_eq_kernel_slice outgoingModeKernel_region
  contDiffAt_outgoingModeKernel contDiff_outgoingFoot outgoingFoot from
  NLW.Angular.LayerSphericalOutgoingPrimitive

variable {N Λ : ℕ} {η : ℝ}

/-- One mode of the clock primitive at the radius `p.1`, for the value `p.2.1` of the envelope at the foot and the phase
`p.2.2`. -/
@[expose] noncomputable def outerFinalKernel (N Λ : ℕ) (i : AngularIndex N) (p : ℝ × ℝ × ℝ) : ℝ :=
  outerGlobalTimeMode N Λ Prod.fst i (p.1,
    (p.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) p.1, p.2.2)

private theorem kernel_eq (i : AngularIndex N) : outerFinalKernel N Λ i = outgoingModeKernel N Λ i := rfl

/-- The mode for an arbitrary envelope is read from the kernel at the foot. -/
theorem outerFinal_timeMode_eq (i : AngularIndex N) (lam : ℝ × ℝ → ℝ) (κ : ℝ) (y : ℝ × ℝ) (φ : ℝ) :
    outerGlobalTimeMode N Λ lam i (κ, y, φ) = outerFinalKernel N Λ i (κ, lam (y -
      outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ), φ) :=
  congrArg (fun b : ℝ ↦ (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) * b)
    (outgoingAngularPrimitive_eq_kernel_slice i lam κ y φ)

/-- The translation of the foot is smooth. -/
theorem outerFinal_contDiff_translation (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) :
    ContDiff ℝ ∞ (outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)) := by
  have h : ContDiff ℝ ∞ fun t : ℝ ↦ -outgoingFoot N Λ i (1, ((t - 1, 0), 0)) :=
    ((contDiff_outgoingFoot hN hΛ i).comp (by fun_prop)).neg
  have h₂ : outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) =
      fun t : ℝ ↦ -outgoingFoot N Λ i (1, ((t - 1, 0), 0)) := funext fun t ↦ by
    have h₁ : (1 : ℝ) + 1 * (t - 1) = t := by ring
    change _ = -((0 : ℝ × ℝ) - outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
      (1 + 1 * (t - 1)))
    rw [h₁, zero_sub, neg_neg]
  rw [h₂]
  exact h

variable (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N) (hΛ : 0 < Λ)

include hadm hN hΛ

private theorem mem_region (i : AngularIndex N) {κ a : ℝ} (hκ : κ < 1 + 3 * η) (ha : a ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    (κ, (a, 0) + outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) κ, φ) ∈
      outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i) (incidentAmplitude N Λ Prod.fst) :=
  outgoingModeKernel_region hN hΛ i (κ, a, φ) (hadm (fun _ ↦ a) contDiff_const (fun _ ↦ ha) i κ hκ (0, 0) φ)

/-- The kernel is smooth for radii below `1 + 3 η` and values of the envelope between zero and one. -/
theorem outerFinal_contDiffAt_kernel (i : AngularIndex N) {κ a : ℝ} (hκ : κ < 1 + 3 * η) (ha : a ∈ Icc (0 : ℝ) 1)
    (φ : ℝ) : ContDiffAt ℝ ∞ (outerFinalKernel N Λ i) (κ, a, φ) :=
  contDiffAt_outgoingModeKernel hN hΛ i (κ, a, φ) (hadm (fun _ ↦ a) contDiff_const (fun _ ↦ ha) i κ hκ (0, 0) φ)

private theorem periodic_near (i : AngularIndex N) {κ a : ℝ} (hκ : κ < 1 + 3 * η) (ha : a ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (κ, a, φ), Function.Periodic (fun φ ↦ outerFinalKernel N Λ i (p.1, p.2.1, φ)) (2 * Real.pi) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ (p.1, (p.2.1, (0 : ℝ)) +
      outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) p.1, (0 : ℝ)) :=
    continuous_fst.prodMk ((((continuous_fst.comp continuous_snd).prodMk continuous_const).add
      ((outerFinal_contDiff_translation hN hΛ i).continuous.comp continuous_fst)).prodMk continuous_const)
  have ho : IsOpen (outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ Prod.fst)) := isOpen_interior
  filter_upwards [hc.continuousAt.eventually (ho.mem_nhds (mem_region hadm hN hΛ i hκ ha 0))] with p hp φ
  have h := periodic_outgoingIncidentPrimitive (A := incidentAmplitude N Λ Prod.fst)
    (outerGlobal_frequencies_pos hN hΛ i).1.ne' ((contDiff_const.mul contDiff_fst).div_const _) hp φ
  exact congrArg (fun b : ℝ ↦ (-2 * outgoingAngularRoot N Λ i p.1 / angularTemporal N i) * b) h

/-- The kernels and their derivatives are bounded on the range of the capped radius. -/
theorem exists_outerFinal_kernel_bound (hη : 0 < η) : ∃ C ≥ (0 : ℝ), ∀ (i : AngularIndex N),
    ∀ κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η), ∀ a ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ,
      |outerFinalKernel N Λ i (κ, a, φ)| ≤ C ∧ ‖fderiv ℝ (outerFinalKernel N Λ i) (κ, a, φ)‖ ≤ C := by
  let S : Set (ℝ × ℝ × ℝ) := Icc (-(1 / 2) - 2 * η) (1 + 2 * η) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hlt {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 2) - 2 * η) (1 + 2 * η)) : κ < 1 + 3 * η :=
    hκ.2.trans_lt (by linarith only [hη])
  have hs (i : AngularIndex N) (p) (hp : p ∈ S) : ContDiffAt ℝ ∞ (outerFinalKernel N Λ i) p :=
    outerFinal_contDiffAt_kernel hadm hN hΛ i (hlt hp.1) hp.2.1 p.2.2
  choose C₁ hC₁ using fun i ↦ hS.exists_bound_of_continuousOn
    (fun p hp ↦ (hs i p hp).continuousAt.continuousWithinAt)
  choose C₂ hC₂ using fun i ↦ hS.exists_bound_of_continuousOn (f := fderiv ℝ (outerFinalKernel N Λ i))
    (fun p hp ↦ ((hs i p hp).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  let C := fun i ↦ max 0 (max (C₁ i) (C₂ i))
  have hC (i) : 0 ≤ C i := le_max_left _ _
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun i κ hκ a ha φ ↦ ?_⟩
  have hle : C i ≤ ∑ i, C i := Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i)
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let m := toIcoDiv hp 0 φ
  let ψ := φ - m • (2 * Real.pi)
  have hψ : ψ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h := sub_toIcoDiv_zsmul_mem_Ico hp 0 φ
    rw [zero_add] at h
    exact Ico_subset_Icc_self h
  have heq : ψ + (m : ℝ) * (2 * Real.pi) = φ := by
    simp only [ψ, zsmul_eq_mul, sub_add_cancel]
  have hmem : ((κ, a, ψ) : ℝ × ℝ × ℝ) ∈ S := ⟨hκ, ha, hψ⟩
  let v : ℝ × ℝ × ℝ := (0, 0, (m : ℝ) * (2 * Real.pi))
  have hv : ((κ, a, ψ) : ℝ × ℝ × ℝ) + v = (κ, a, φ) := by
    refine Prod.ext (add_zero _) (Prod.ext (add_zero _) heq)
  have hper : (fun p ↦ outerFinalKernel N Λ i (p + v)) =ᶠ[𝓝 (κ, a, ψ)] outerFinalKernel N Λ i := by
    filter_upwards [periodic_near hadm hN hΛ i (hlt hκ) ha ψ] with p hp
    have h := hp.int_mul m p.2.2
    refine Eq.trans ?_ h
    refine congrArg (outerFinalKernel N Λ i) (Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl))
  constructor
  · have h := hper.eq_of_nhds
    rw [hv] at h
    rw [h, ← Real.norm_eq_abs]
    exact (hC₁ i _ hmem).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hle)
  · have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hper
    have h₁ : fderiv ℝ (fun p ↦ outerFinalKernel N Λ i (p + v)) (κ, a, ψ) =
        fderiv ℝ (outerFinalKernel N Λ i) ((κ, a, ψ) + v) := fderiv_comp_add_right v
    rw [h₁, hv] at h
    rw [h]
    exact (hC₂ i _ hmem).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hle)

end NLW
