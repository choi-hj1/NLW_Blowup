module

public import NLW.Acoustic.VanishCloseLowActualPhysical
public import NLW.Acoustic.VanishCloseLowActualCarrier

import all NLW.Acoustic.VanishCloseLowActualQuantize
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The data of one displacement and the source of lower order

Lemma 8.7. For one displacement of the failure sequence the data are the global metric and drift,
the slow potential, and the sizes of the displacement, of its residual and of its two amplitudes.
The source of lower order is as small as the displacement and the residual, because second
derivatives of the metric are bounded.

* `VanishCloseLowActualData`: the data and their sizes.
* `abs_vanishCloseLowActualHessian_le`: the second derivatives of the metric.
* `VanishCloseLowActualData.source_le`: the size of the source.
* `exists_lowActual_drift_square_symbol`: the two symbols of the system.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

/-- The data of one displacement `w`: the coefficients with uniform jets, the slow potential, and the
sizes. The number `ε` bounds the scale, the displacement, its residual, and the two amplitudes one
order below their bounds. -/
structure VanishCloseLowActualData (K : Set Space) (y₀ : Space) (κ D δ c C₀ : ℝ) (p : ℕ)
    (P g χ : ℝ → ℝ) (A A' : ℝ → Space → Mat) (b : ℝ → Space → Space) (H θ : ℝ → ℝ)
    (B : Fin 3 → CT → ℝ) (G : Fin 3 → Fin 3 → CT → ℝ) (W : CT → ℝ) (w : CT → ℂ) (ε : ℝ) : Prop where
  geometry : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ
  drift_smooth : ∀ i, ContDiff ℝ ∞ (B i)
  drift_eq : ∀ i (y : CT), B i y = b y.1 (WithLp.toLp 2 y.2) i
  metric_eq : ∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i
  symmetric : ∀ i j, G i j = G j i
  potential_continuous : Continuous W
  potential_le : ∀ y, w y ≠ 0 → |W y| ≤ D
  smooth : ContDiff ℝ ∞ w
  compact : HasCompactSupport w
  start : ∀ x ∈ tsupport w, 0 < x.1
  displacement_small : scalarL2Norm w ≤ ε
  displacement_bracket : Le 1 (𝓟 w) C₀
  residual_small : scalarL2Norm (vanishCloseLowActualResidual p P H θ B G W c w) ≤ ε
  first_small : Le 0 (𝓟 (vanishCloseLowActualFirst p P g H θ B c δ w)) ε
  second_small : Le (-1) (𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w)) ε
  first_bound : Le 1 (vanishCloseLowActualCarrier χ H (vanishCloseLowActualFirst p P g H θ B c δ w)) C₀
  second_bound : Le 0 (𝓟 (vanishCloseLowActualSecond p P g H θ B c δ w)) C₀
  scale_le : ∀ t > 0, H t ≤ ε

section Hessian

variable {K : Set Space} {y₀ : Space} {κ D δ : ℝ} {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space}
  {H θ : ℝ → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ}

/-- The entries of the metric are smooth in time and position. -/
theorem contDiff_vanishCloseLowActual_metric (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hGA : ∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i)
    (i j : Fin 3) : ContDiff ℝ ∞ (G i j) := by
  let e : CT ≃L[ℝ] FT := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have h₁ : ContDiff ℝ ∞ fun y : CT ↦ uncurry A (e y) := h.smooth.comp e.contDiff
  have h₂ : ContDiff ℝ ∞ fun y : CT ↦ (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
      (uncurry A (e y) (EuclideanSpace.single j 1)) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (h₁.clm_apply contDiff_const)
  exact (funext (hGA i j) : G i j = _) ▸ h₂

private theorem fderiv_slice {w : CT → ℝ} (hw : Differentiable ℝ w) (a : ℝ) (y : Space)
    (i : Fin 3) : fderiv ℝ (fun y ↦ w (scalarSliceMap a y)) y (EuclideanSpace.single i 1) =
      fderiv ℝ w (scalarSliceMap a y) (scalarSpatialDirection i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  let L := (0 : Space →L[ℝ] ℝ).prod e.toContinuousLinearMap
  have hs : HasFDerivAt (scalarSliceMap a) L y := (hasFDerivAt_const a y).prodMk e.hasFDerivAt
  have hd : L (EuclideanSpace.single i 1) = scalarSpatialDirection i := by
    change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
    rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
  have h := ((hw _).hasFDerivAt.comp y hs).fderiv
  change fderiv ℝ (fun y ↦ w (scalarSliceMap a y)) y = _ at h
  rw [h, ContinuousLinearMap.comp_apply, hd]

/-- The second derivatives of the metric are bounded by its jets. -/
theorem abs_vanishCloseLowActualHessian_le (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hGA : ∀ i j (y : CT), G i j y = A y.1 (WithLp.toLp 2 y.2) (EuclideanSpace.single j 1) i)
    (x : CT) : |vanishCloseLowActualHessian G x| ≤ 9 * D := by
  have hG := contDiff_vanishCloseLowActual_metric h hGA
  have hone (i : Fin 3) : ‖(EuclideanSpace.single i 1 : Space)‖ = 1 := by simp
  have hx : scalarSliceMap x.1 (WithLp.toLp 2 x.2) = x := rfl
  have hij (i j : Fin 3) : |fderiv ℝ (fun y ↦ fderiv ℝ (G i j) y (scalarSpatialDirection j)) x
      (scalarSpatialDirection i)| ≤ D := by
    let f (y : Space) : ℝ := A x.1 y (EuclideanSpace.single j 1) i
    have hf := field_entry h.metric i j
    have hfs : ContDiff ℝ ∞ f := hf.smooth x.1
    have he : f = fun y ↦ G i j (scalarSliceMap x.1 y) := funext fun y ↦ (hGA i j (scalarSliceMap x.1 y)).symm
    have hd : Differentiable ℝ fun y ↦ fderiv ℝ (G i j) y (scalarSpatialDirection j) :=
      (((hG i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
    have h₁ := fderiv_slice hd x.1 (WithLp.toLp 2 x.2) i
    have h₂ : (fun y ↦ fderiv ℝ (G i j) (scalarSliceMap x.1 y) (scalarSpatialDirection j)) =
        fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := by
      funext y
      rw [he, fderiv_slice ((hG i j).differentiable (by simp)) x.1 y j]
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) (WithLp.toLp 2 x.2) :=
      (hfs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
    rw [hx] at h₁
    rw [← h₁, h₂, fderiv_clm_apply hdf (differentiableAt_const _)]
    have h₃ := iteratedFDeriv_two_apply (𝕜 := ℝ) f (WithLp.toLp 2 x.2)
      ![(EuclideanSpace.single i 1 : Space), EuclideanSpace.single j 1]
    have h₄ := (iteratedFDeriv ℝ 2 f (WithLp.toLp 2 x.2)).le_opNorm
      ![(EuclideanSpace.single i 1 : Space), EuclideanSpace.single j 1]
    rw [h₃] at h₄
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, hone, mul_one] at h₄
    simpa using h₄.trans (hf.jets x.1 2 (by norm_num) _)
  rw [vanishCloseLowActualHessian]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hij i j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Hessian

section Symbols

/-- The drift and the square of the metric root are symbols with uniform constants. -/
theorem exists_lowActual_drift_square_symbol (K : Set Space) (y₀ : Space) (D : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A : ℝ → Space → Mat} {b : ℝ → Space → Space},
      VanishCloseLowActualField K y₀ D A → VanishCloseLowActualField K y₀ D b →
      VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualDrift b) ∧
        VanishCloseLowActualSymbol K y₀ 2 M (vanishCloseLowActualSquare A) := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_lowActual_linear_symbol K y₀ D
  obtain ⟨M₂, hM₂, h₂⟩ := exists_lowActual_quadratic_symbol K y₀ D
  refine ⟨M₁ + (‖(1 : ℂ)‖ + M₂), by positivity, fun hA hb ↦ ⟨(h₁ hb).mono ?_, ?_⟩⟩
  · exact le_add_of_nonneg_right (by positivity)
  · exact (((vanishCloseLowActualSymbol_const K y₀ 1).of_le (by norm_num)).add (h₂ hA)).mono
      (le_add_of_nonneg_left hM₁)

end Symbols

section Source

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ ε : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}
  {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {B : Fin 3 → CT → ℝ}
  {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ}

/-- The source is as small as the displacement and the residual. -/
theorem VanishCloseLowActualData.source_le (hP : Continuous P)
    (h : VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ A A' b H θ B G W w ε) :
    Le 0 (𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w))
      ((D + δ ^ 2 / 4 + 1 + 9 * D / 4 + 1) * ε) := by
  have hG := contDiff_vanishCloseLowActual_metric h.geometry h.metric_eq
  have hH := contDiff_vanishCloseLowActual_scale h.geometry.hasDerivAt_scale
  have hθ := contDiff_vanishCloseLowActual_angle hH h.geometry.scale_pos h.geometry.hasDerivAt_angle
  have hD : 0 ≤ D := (norm_nonneg _).trans (h.geometry.metric.jets 0 0 (by norm_num) 0)
  obtain ⟨hr, hrc⟩ := continuous_vanishCloseLowActualResidual (p := p) (c := c) hP hH.continuous
    h.geometry.scale_pos hθ.continuous h.drift_smooth hG h.potential_continuous h.smooth h.compact
  let k (x : CT) : ℝ := W x + δ ^ 2 / 4 - 1 + vanishCloseLowActualHessian G x / 4
  have hk : Continuous k := ((h.potential_continuous.add continuous_const).sub continuous_const).add
    ((continuous_vanishCloseLowActualHessian hG).div_const 4)
  have hkw : Continuous fun x ↦ k x • w x := hk.smul h.smooth.continuous
  have hkc : HasCompactSupport fun x ↦ k x • w x := h.compact.smul_left (f := k)
  let N := D + δ ^ 2 / 4 + 1 + 9 * D / 4
  have hN : 0 ≤ N := by positivity
  have h₁ : scalarL2Norm (fun x ↦ k x • w x) ≤ N * scalarL2Norm w := by
    rw [scalarL2Norm_eq_lpNorm hkw.aestronglyMeasurable,
      scalarL2Norm_eq_lpNorm h.smooth.continuous.aestronglyMeasurable]
    have h₂ : MemLp w 2 (volume : Measure CT) :=
      h.smooth.continuous.memLp_of_hasCompactSupport h.compact
    have h₃ := lpNorm_mono_real (f := fun x ↦ k x • w x) (h₂.norm.const_smul N) fun x ↦ by
      change ‖k x • w x‖ ≤ N • ‖w x‖
      rw [norm_smul, smul_eq_mul]
      by_cases hx : w x = 0
      · rw [hx, norm_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h₄ := abs_le.1 (h.potential_le x hx)
        have h₅ := abs_le.1 (abs_vanishCloseLowActualHessian_le h.geometry h.metric_eq x)
        have h₆ := sq_nonneg δ
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by dsimp only [k, N]; linarith only [h₄.1, h₅.1, h₆],
          by dsimp only [k, N]; linarith only [h₄.2, h₅.2, h₆]⟩
    refine h₃.trans_eq ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hN,
      lpNorm_norm h.smooth.continuous.aestronglyMeasurable]
  have h₂ := ((physicalCarrierAngularProfile_le hkw hkc).mono h₁).add
    (physicalCarrierAngularProfile_le hr hrc).neg
  have he (x : FT) : 𝓟 (vanishCloseLowActualSource p P H θ B G W c δ w) x =
      𝓟 (fun x ↦ k x • w x) x + -𝓟 (vanishCloseLowActualResidual p P H θ B G W c w) x := by
    have h₃ : Continuous (fun y ↦ (-1) * vanishCloseLowActualResidual p P H θ B G W c w y) ∧
        HasCompactSupport (fun y ↦ (-1) * vanishCloseLowActualResidual p P H θ B G W c w y) :=
      ⟨continuous_const.mul hr, hrc.mul_left⟩
    have h₄ : vanishCloseLowActualSource p P H θ B G W c δ w = fun y ↦ k y • w y +
        (-1) * vanishCloseLowActualResidual p P H θ B G W c w y := by
      funext y
      simp only [vanishCloseLowActualSource, k]
      ring
    rw [h₄, physicalCarrierAngularProfile_add hkw hkc h₃.1 h₃.2,
      physicalCarrierAngularProfile_smul (fun _ ↦ -1), neg_one_mul]
  rw [funext he]
  refine h₂.mono ?_
  have h₃ := mul_le_mul_of_nonneg_left h.displacement_small hN
  have h₄ := h.residual_small
  change N * scalarL2Norm w + _ ≤ (N + 1) * ε
  linarith only [h₃, h₄]

end Source

end NLW
