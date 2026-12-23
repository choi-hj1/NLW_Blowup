module

public import NLW.Acoustic.VanishCloseAssembleFaceIdentity
public import NLW.Acoustic.VanishCloseFixedRowsSlices
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointPair
import NLW.Acoustic.VanishCloseFixedRowsFields
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Scalar.CarrierCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The equations of a member on a time slice

Lemmas 8.9 and 8.10: the spatial Fourier transforms of the displacement and of the velocity `D w` of
a test `w` satisfy the equations which are used in `exists_assemble_identity`.

* `assembleSlice_member`: the displacement of a time slice.
* `assemble_velocity_weight`: the velocity is dominated by its saturated part.
* `assemble_member_velocity`, `assemble_member_displacement`: the two equations.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

variable {v : CT → ℂ}

/-- The norm of the gradient on a time slice. -/
@[expose] def assembleGradientNorm (v : CT → ℂ) (t : ℝ) : ℝ :=
  lpNorm (fun x ↦ rowsBracketField v (t, x)) 2 volume

theorem memLp_assemble_bracket (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    Measurable (rowsBracketField v) ∧ (∀ t, MemLp (fun x ↦ rowsBracketField v (t, x)) 2 volume) ∧
      MemLp (rowsBracketField v) 2 MST := by
  have hm := measurable_rowsWeighted (m := fun _ x ↦ Λ x) rowsMultiplier_bracket.measurable hv hc
  have hs (t : ℝ) : MemLp (fun x ↦ rowsBracketField v (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    exact memLp_rowsWeighted_slice (m := fun _ x ↦ Λ x) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t ⟨by linarith, by linarith⟩ x).1) hv hc
  exact ⟨hm, hs, (scalarBracketFrequency_plancherel hv hc).1⟩

/-- The displacement of a time slice of a test. -/
theorem assembleSlice_member (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) {H : ℝ → ℝ} {t : ℝ}
    (hH : 0 < H t) (hH₁ : H t ≤ 1) :
    AssembleSlice (H t) (assembleGradientNorm v t) fun x ↦ assembleDisplacement H v (t, x) := by
  obtain ⟨hm, A, hA⟩ := exists_fixedRows_slice_decay hv hc
  have hi : 0 ≤ (H t)⁻¹ := inv_nonneg.mpr hH.le
  refine ⟨hH, hH₁, (hm t).const_mul (((H t)⁻¹ : ℝ) : ℂ), ⟨(H t)⁻¹ * A, fun x ↦ ?_⟩, ?_⟩
  · rw [assembleDisplacement, norm_mul, Complex.norm_real, Real.norm_of_nonneg hi]
    calc _ = (H t)⁻¹ * (J x ^ 2 * ‖scalarSpatialFourier v (t, x)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (one_le_japaneseBracket x) (by norm_num)) (norm_nonneg _)).trans (hA t x).1) hi
  · have e : (fun x ↦ ((H t * Λ x : ℝ) : ℂ) * assembleDisplacement H v (t, x)) =
        fun x ↦ rowsBracketField v (t, x) := by
      funext x
      have hne : ((H t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
      simp only [rowsBracketField, assembleDisplacement, Complex.real_smul]
      push_cast
      field_simp
    rw [e]
    exact ⟨(memLp_assemble_bracket hv hc).2.1 t, le_rfl⟩

/-- The velocity is dominated by the weighted saturated velocity. -/
theorem assemble_velocity_weight {H : ℝ} (hH : 0 < H) (x : Space) (z : ℂ) :
    ‖z‖ ≤ assembleWeight H x * ‖(√2 * carrierR H (adjointAngularFrequency x) : ℝ) • z‖ := by
  have hJ := japaneseBracket_pos x
  have hΛ : 0 < Λ x := hJ.trans_le (AssembleSlice.bracket_ge x)
  have h₁ := (carrierR_compare hH.le (adjointAngularFrequency x)).1
  rw [← fixedRows_bracket_eq] at h₁
  have hR : 0 ≤ √2 * carrierR H (adjointAngularFrequency x) :=
    (le_min zero_le_one (mul_pos hH hΛ).le).trans h₁
  rw [norm_smul, Real.norm_of_nonneg hR, ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) (le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (zero_le_one.trans (one_le_assembleWeight hH x))))
  rcases le_total 1 (H * Λ x) with h | h
  · rw [min_eq_left h, mul_one]
    exact one_le_assembleWeight hH x
  · rw [min_eq_right h]
    have h₂ : 1 ≤ (H * J x)⁻¹ * (H * Λ x) := by
      rw [inv_mul_eq_div, one_le_div (mul_pos hH hJ)]
      exact mul_le_mul_of_nonneg_left (AssembleSlice.bracket_ge x) hH.le
    rw [assembleWeight, add_mul]
    exact h₂.trans (le_add_of_nonneg_left (by positivity))

section Equations

variable {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {H V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {c : ℝ}

/-- The amplitude of the drift of a member. -/
theorem assembleDriftSum_member (D : Fin 3 → CT → ℝ) (t : ℝ) :
    assembleDriftSum (fun i z ↦ scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, z)) =
      fixedRowsSliceDrift D t := rfl

private theorem fourier_neg_sub {f h : CT → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hh : Continuous h) (hhc : HasCompactSupport h) (z : ST) :
    scalarSpatialFourier (-f - h) z = -scalarSpatialFourier f z - scalarSpatialFourier h z := by
  have e₁ : -f - h = (fun x : CT ↦ (-1 : ℝ) • f x) + fun x : CT ↦ (-1 : ℝ) • h x := by
    funext x
    simp [sub_eq_add_neg]
  have h₁ : Continuous fun x : CT ↦ (-1 : ℝ) • f x := hf.const_smul (-1 : ℝ)
  have h₂ : Continuous fun x : CT ↦ (-1 : ℝ) • h x := hh.const_smul (-1 : ℝ)
  rw [e₁, spatial_fourier_add h₁ (hfc.smul_left (f := fun _ : CT ↦ (-1 : ℝ))) h₂
    (hhc.smul_left (f := fun _ : CT ↦ (-1 : ℝ))), spatial_fourier_time_smul (fun _ ↦ -1) f,
    spatial_fourier_time_smul (fun _ ↦ -1) h]
  simp [sub_eq_add_neg]

/-- (2.18): the equation of the velocity on a time slice. -/
theorem assemble_member_velocity (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hH : Continuous H) (hH₀ : ∀ t, 0 < H t)
    (hV : Continuous V₀) (t : ℝ) (x : Space) :
    scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) (t, x) =
      -assembleDivergence (fixedRowsSlicePotential g t) (H t) (fun x ↦ assembleDisplacement H v (t, x)) x -
        weylFourierOp volume (fixedRowsSliceDrift D t)
          (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) x -
        ((H t)⁻¹ * V₀ t : ℝ) * assembleDisplacement H v (t, x) +
        scalarSpatialFourier (rowsForcing D g H V₀ W₀ c v) (t, x) -
          2 * c * scalarSpatialFourier (scalarTransport D v) (t, x) := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hM := isTest_divergence hg ⟨hv, hc⟩
  have hK := isTest_rowsDrift hD hT.1 hT.2
  have hne : ((H t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH₀ t).ne'
  rw [scalarSpatialFourier_timeDeriv_transport (g := g) (H := H) (V₀ := V₀) (W₀ := W₀) (c := c) hD hg hv hc hH
    (fun t ↦ (hH₀ t).ne') hV (t, x), rowsPrincipal, fourier_neg_sub hM.1.continuous hM.2 hK.1.continuous hK.2,
    scalarSpatialFourier_divergence hg hgc hv hc, scalarSpatialFourier_rowsDrift hD hDc hT.1 hT.2]
  have e : (fun x ↦ ((H t : ℝ) : ℂ) * assembleDisplacement H v (t, x)) =
      fun x ↦ scalarSpatialFourier v (t, x) := by
    funext x
    rw [assembleDisplacement, Complex.ofReal_inv, mul_inv_cancel_left₀ hne]
  have hd : assembleDivergence (fixedRowsSlicePotential g t) (H t) (fun x ↦ assembleDisplacement H v (t, x)) x =
      ∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) * fixedRowsFlux (fixedRowsSlicePotential g t)
        (fun x ↦ scalarSpatialFourier v (t, x)) i x := by
    unfold assembleDivergence
    rw [e]
  rw [← hd]
  generalize assembleDivergence (fixedRowsSlicePotential g t) (H t)
    (fun x ↦ assembleDisplacement H v (t, x)) x = Q
  simp only [assembleDisplacement, Complex.real_smul]
  push_cast
  ring

/-- The equation of the displacement on a time slice. -/
theorem assemble_member_displacement (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (δ t : ℝ) (x : Space) :
    δ * assembleDisplacement H v (t, x) +
        ((H t : ℝ) : ℂ)⁻¹ * scalarSpatialFourier (scalarTimeDeriv v) (t, x) =
      δ * assembleDisplacement H v (t, x) +
        ((H t : ℝ) : ℂ)⁻¹ * scalarSpatialFourier (scalarTransport D v) (t, x) -
          weylFourierOp volume (fixedRowsSliceDrift D t) (fun x ↦ assembleDisplacement H v (t, x)) x := by
  have hv' : ContDiff ℝ ∞ (scalarTimeDeriv v) := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hK := isTest_rowsDrift hD hv hc
  have h₁ := congrFun (spatial_fourier_add hv'.continuous (hc.fderiv_apply ℝ (1, 0)) hK.1.continuous hK.2)
    (t, x)
  rw [← scalarTransport_eq_rowsDrift] at h₁
  have h₂ := scalarSpatialFourier_rowsDrift hD hDc hv hc t x
  have h₃ : weylFourierOp volume (fixedRowsSliceDrift D t) (fun x ↦ assembleDisplacement H v (t, x)) x =
      ((H t : ℝ) : ℂ)⁻¹ * weylFourierOp volume (fixedRowsSliceDrift D t)
        (fun x ↦ scalarSpatialFourier v (t, x)) x := by
    refine Eq.trans ?_ (fixedRows_op_const_mul _ _ _ x)
    simp only [assembleDisplacement, Complex.ofReal_inv]
  rw [h₃, ← h₂, h₁, Pi.add_apply]
  ring

end Equations

end NLW
