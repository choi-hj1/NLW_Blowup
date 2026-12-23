module

public import NLW.Acoustic.VanishCloseReadoutPaths

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direction cosines of a controlled ray and the motion of a scalar coordinate

The first equations of (7.12) and (7.25).

Let `H` be a function of the phase and the position, for example the hyperbolic radius or the null
radial coordinate `r`. Along a ray with control `v` it moves with speed `|∇H|_b n - v D H`, where
`n` is the cosine, in the inverse metric `b` of the limiting symbols, of the angle between the
covector and `∇H`, and `D = ∂_τ + B · ∇` is the unit timelike derivative. This is exact, and `|n| ≤
1` is exact. Hence the motion estimates of `VanishClosePathEstimates` are estimates on the two
scalars `|∇H|_b` and `D H`.

* `GraphJoinPlateauLimitSymbols.pathGradient`, `pathGradientSq`, `pathClock`, `pathCosine`.
* `GraphJoinPlateauLimitSymbols.abs_pathCosine_le_one`.
* `GraphJoinPlateauLimitSymbols.fderiv_path_velocity`: the motion of `H`.
* `GraphJoinPlateauLimitSymbols.contDiffAt_pathCosine`: regularity of the cosine.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space

variable {R : ℝ}

namespace GraphJoinPlateauLimitSymbols

/-- The spatial gradient of a function of the phase and the position. -/
@[expose] def pathGradient (H : Base → ℝ) (w : Base) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm
    ((fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ TorusPhase Space))

theorem inner_pathGradient (H : Base → ℝ) (w : Base) (x : Space) :
    ⟪pathGradient H w, x⟫_ℝ = fderiv ℝ H w (0, x) :=
  InnerProductSpace.toDual_symm_apply

variable (L : GraphJoinPlateauLimitSymbols R)

/-- The square of the spatial gradient in the inverse metric of the limiting symbols. -/
@[expose] def pathGradientSq (H : Base → ℝ) (w : Base) : ℝ :=
  ⟪L.b (L.p₀, w) (pathGradient H w), pathGradient H w⟫_ℝ

/-- The derivative `D H = ∂_τ H + B · ∇ H` along the unit timelike direction. -/
@[expose] def pathClock (H : Base → ℝ) (w : Base) : ℝ :=
  fderiv ℝ H w (torusAngularVelocity L.Ω w.1, L.B (L.p₀, w))

/-- The cosine of the angle between the covector and the gradient of `H`, in the inverse
metric of the limiting symbols. -/
@[expose] def pathCosine (H : Base → ℝ) (q : RayT) : ℝ :=
  ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, pathGradient H (q.1, q.2.1)⟫_ℝ /
    (L.k q * Real.sqrt (L.pathGradientSq H (q.1, q.2.1)))

/-- The inverse metric is nonnegative on every vector over the ball of the symbols. -/
theorem inner_metric_pos {θ : TorusPhase} (hθ : θ ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) R) {u : Space} (hu : u ≠ 0) :
    0 < ⟪L.b (L.p₀, θ, y) u, u⟫_ℝ := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := L.metric_pos θ hθ y hy (‖u‖⁻¹ • u) (mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private theorem inner_metric_nonneg {θ : TorusPhase} (hθ : θ ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) R) (u : Space) : 0 ≤ ⟪L.b (L.p₀, θ, y) u, u⟫_ℝ := by
  by_cases hu : u = 0
  · rw [hu, inner_zero_right]
  · exact (L.inner_metric_pos hθ hy hu).le

/-- The Cauchy–Schwarz inequality for the inverse metric. -/
theorem inner_metric_sq_le {θ : TorusPhase} (hθ : θ ∈ torusPhaseSet) {y : Space}
    (hy : y ∈ closedBall (0 : Space) R)
    (hsym : ∀ u v, ⟪L.b (L.p₀, θ, y) u, v⟫_ℝ = ⟪u, L.b (L.p₀, θ, y) v⟫_ℝ) (u v : Space) :
    ⟪L.b (L.p₀, θ, y) u, v⟫_ℝ ^ 2 ≤
      ⟪L.b (L.p₀, θ, y) u, u⟫_ℝ * ⟪L.b (L.p₀, θ, y) v, v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvv := L.inner_metric_pos hθ hy hv
  set A := ⟪L.b (L.p₀, θ, y) u, u⟫_ℝ with hA
  set C := ⟪L.b (L.p₀, θ, y) v, v⟫_ℝ with hC
  set D := ⟪L.b (L.p₀, θ, y) u, v⟫_ℝ with hD
  have hD' : ⟪L.b (L.p₀, θ, y) v, u⟫_ℝ = D := by rw [hsym, real_inner_comm]
  have h := L.inner_metric_nonneg hθ hy (C • u - D • v)
  have e : ⟪L.b (L.p₀, θ, y) (C • u - D • v), C • u - D • v⟫_ℝ = C * (A * C - D ^ 2) := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hD', ← hA, ← hC, ← hD]
    ring
  rw [e] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hvv)

/-- The cosine takes values in `[-1, 1]`. -/
theorem abs_pathCosine_le_one {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R)
    (hsym : ∀ u v, ⟪L.b (L.p₀, q.1, q.2.1) u, v⟫_ℝ = ⟪u, L.b (L.p₀, q.1, q.2.1) v⟫_ℝ)
    (H : Base → ℝ) : |L.pathCosine H q| ≤ 1 := by
  have h := L.inner_metric_sq_le hθ hy hsym q.2.2 (pathGradient H (q.1, q.2.1))
  have hk : 0 ≤ L.k q * Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [pathCosine, abs_div, abs_of_nonneg hk]
  refine div_le_one_of_le₀ (abs_le_of_sq_le_sq ?_ hk) hk
  rw [mul_pow]
  have h₁ : L.k q ^ 2 = ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ :=
    Real.sq_sqrt (L.inner_metric_nonneg hθ hy _)
  have h₂ : Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) ^ 2 =
      L.pathGradientSq H (q.1, q.2.1) := Real.sq_sqrt (L.inner_metric_nonneg hθ hy _)
  rw [h₁, h₂]
  exact h

private def basePart : RayT →L[ℝ] Base :=
  (ContinuousLinearMap.fst ℝ TorusPhase (Space × Space)).prod
    ((ContinuousLinearMap.fst ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space)))

/-- The derivative of a function of the phase and the position ignores the covector. -/
theorem fderiv_comp_base {H : Base → ℝ} {q : RayT} (hH : DifferentiableAt ℝ H (q.1, q.2.1))
    (z : RayT) :
    fderiv ℝ (fun q : RayT ↦ H (q.1, q.2.1)) q z = fderiv ℝ H (q.1, q.2.1) (z.1, z.2.1) := by
  have h : HasFDerivAt (fun q : RayT ↦ H (q.1, q.2.1))
      ((fderiv ℝ H (q.1, q.2.1)).comp basePart) q :=
    hH.hasFDerivAt.comp q basePart.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The motion of a scalar coordinate along a ray: the first equations of (7.12) and (7.25), before
any approximation. -/
theorem fderiv_path_velocity {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hζ : q.2.2 ≠ 0)
    (hsym : ∀ u v, ⟪L.b (L.p₀, q.1, q.2.1) u, v⟫_ℝ = ⟪u, L.b (L.p₀, q.1, q.2.1) v⟫_ℝ)
    {H : Base → ℝ} (hH : DifferentiableAt ℝ H (q.1, q.2.1)) (δ v : ℝ) :
    fderiv ℝ (fun q : RayT ↦ H (q.1, q.2.1)) q (torusRayVelocity L.k L.mom L.Ω δ q v) =
      Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) * L.pathCosine H q -
        v * L.pathClock H (q.1, q.2.1) := by
  have hpos := L.inner_metric_pos hθ hy hζ
  have hbd : DifferentiableAt ℝ (fun w : Base ↦ L.b (L.p₀, w)) (q.1, q.2.1) :=
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hBd : DifferentiableAt ℝ (fun w : Base ↦ L.B (L.p₀, w)) (q.1, q.2.1) :=
    (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hkg : torusRayFiberGrad L.k q = (L.k q)⁻¹ • L.b (L.p₀, q.1, q.2.1) q.2.2 :=
    torus_ray_fiberGrad_graph_hamiltonianK hbd hsym hpos
  have hmg : torusRayFiberGrad L.mom q = L.B (L.p₀, q.1, q.2.1) :=
    torus_ray_fiberGrad_graph_hamiltonianM hBd
  have hk : 0 < L.k q := graph_hamiltonianK_pos hpos
  rw [fderiv_comp_base hH, torusRayVelocity_apply, hkg, hmg]
  set D := fderiv ℝ H (q.1, q.2.1) with hD
  have hsplit : ((-v • torusAngularVelocity L.Ω q.1,
      (L.k q)⁻¹ • L.b (L.p₀, q.1, q.2.1) q.2.2 - v • L.B (L.p₀, q.1, q.2.1)) : Base) =
      (L.k q)⁻¹ • ((0, L.b (L.p₀, q.1, q.2.1) q.2.2) : Base) -
        v • ((torusAngularVelocity L.Ω q.1, L.B (L.p₀, q.1, q.2.1)) : Base) := by
    ext <;> simp
  have h1 : D ((0, L.b (L.p₀, q.1, q.2.1) q.2.2) : Base) =
      ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, pathGradient H (q.1, q.2.1)⟫_ℝ := by
    rw [real_inner_comm, inner_pathGradient]
  change D (-v • torusAngularVelocity L.Ω q.1,
      (L.k q)⁻¹ • L.b (L.p₀, q.1, q.2.1) q.2.2 - v • L.B (L.p₀, q.1, q.2.1)) = _
  rw [hsplit, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul]
  change _ - v * L.pathClock H (q.1, q.2.1) = _
  congr 1
  by_cases hg : pathGradient H (q.1, q.2.1) = 0
  · simp [pathCosine, hg]
  · have hs : 0 < Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) :=
      Real.sqrt_pos.mpr (L.inner_metric_pos hθ hy hg)
    rw [pathCosine]
    field_simp

/-- The motion estimate used in both regions: if the gradient has length `g₀` up to `e₁` and
the timelike derivative is `β` up to `e₂`, the coordinate moves with speed `g₀ n - v β` up to
`e₁ + C₀ e₂`. -/
theorem abs_path_motion_le {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hζ : q.2.2 ≠ 0)
    (hsym : ∀ u v, ⟪L.b (L.p₀, q.1, q.2.1) u, v⟫_ℝ = ⟪u, L.b (L.p₀, q.1, q.2.1) v⟫_ℝ)
    {H : Base → ℝ} (hH : DifferentiableAt ℝ H (q.1, q.2.1)) {s g₀ β e₁ e₂ C₀ : ℝ} (δ : ℝ)
    {v : ℝ} (hv : |v| ≤ C₀)
    (h₁ : |s * Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) - g₀| ≤ e₁)
    (h₂ : |s * L.pathClock H (q.1, q.2.1) - β| ≤ e₂) :
    |s * fderiv ℝ (fun q : RayT ↦ H (q.1, q.2.1)) q (torusRayVelocity L.k L.mom L.Ω δ q v) -
      (g₀ * L.pathCosine H q - v * β)| ≤ e₁ + C₀ * e₂ := by
  rw [L.fderiv_path_velocity hθ hy hζ hsym hH]
  have e : s * (Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) * L.pathCosine H q -
      v * L.pathClock H (q.1, q.2.1)) - (g₀ * L.pathCosine H q - v * β) =
      (s * Real.sqrt (L.pathGradientSq H (q.1, q.2.1)) - g₀) * L.pathCosine H q -
        v * (s * L.pathClock H (q.1, q.2.1) - β) := by ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (L.abs_pathCosine_le_one hθ hy hsym H)).trans h₁
  · rw [abs_mul]
    exact mul_le_mul hv h₂ (abs_nonneg _) ((abs_nonneg _).trans hv)

/-- The cosine is continuously differentiable where the gradient does not vanish. -/
theorem contDiffAt_pathCosine {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hζ : q.2.2 ≠ 0) {H : Base → ℝ}
    (hH : ContDiffAt ℝ 2 H (q.1, q.2.1)) (hg : pathGradient H (q.1, q.2.1) ≠ 0) :
    ContDiffAt ℝ 1 (L.pathCosine H) q := by
  have hπ : ContDiffAt ℝ 1 (fun q : RayT ↦ ((q.1, q.2.1) : Base)) q := basePart.contDiff.contDiffAt
  have hb : ContDiffAt ℝ 1 (fun q : RayT ↦ L.b (L.p₀, q.1, q.2.1)) q :=
    ((L.smooth_metric.of_le (by norm_num)).comp
      (contDiff_const.prodMk basePart.contDiff)).contDiffAt
  have hG' : ContDiffAt ℝ 1 (pathGradient H) (q.1, q.2.1) :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.contDiffAt.comp _
      ((hH.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const)
  have hG : ContDiffAt ℝ 1 (fun q : RayT ↦ pathGradient H (q.1, q.2.1)) q :=
    ContDiffAt.comp (g := pathGradient H) (f := fun q : RayT ↦ ((q.1, q.2.1) : Base)) q hG' hπ
  have hζ' : ContDiffAt ℝ 1 (fun q : RayT ↦ q.2.2) q := contDiffAt_snd.comp q contDiffAt_snd
  have hS : ContDiffAt ℝ 1 (fun q : RayT ↦ L.pathGradientSq H (q.1, q.2.1)) q :=
    (hb.clm_apply hG).inner ℝ hG
  have hgp : 0 < L.pathGradientSq H (q.1, q.2.1) := L.inner_metric_pos hθ hy hg
  have hkp := L.inner_metric_pos hθ hy hζ
  have hk : ContDiffAt ℝ 1 L.k q := (contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt hkp).of_le (by norm_num)
  exact ((hb.clm_apply hζ').inner ℝ hG).div (hk.mul (hS.sqrt hgp.ne'))
    (mul_pos (graph_hamiltonianK_pos hkp) (Real.sqrt_pos.mpr hgp)).ne'

/-- Two cosines at the same state differ by at most the length of the difference of the
normalized gradients. This is used on the overlap of the core and the outer chart. -/
theorem abs_pathCosine_sub_le {q : RayT} (hθ : q.1 ∈ torusPhaseSet)
    (hy : q.2.1 ∈ closedBall (0 : Space) R) (hζ : q.2.2 ≠ 0)
    (hsym : ∀ u v, ⟪L.b (L.p₀, q.1, q.2.1) u, v⟫_ℝ = ⟪u, L.b (L.p₀, q.1, q.2.1) v⟫_ℝ)
    (H₁ H₂ : Base → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : let w : Base := (q.1, q.2.1)
      let u := (Real.sqrt (L.pathGradientSq H₁ w))⁻¹ • pathGradient H₁ w -
        (Real.sqrt (L.pathGradientSq H₂ w))⁻¹ • pathGradient H₂ w
      ⟪L.b (L.p₀, w) u, u⟫_ℝ ≤ Δ ^ 2) :
    |L.pathCosine H₁ q - L.pathCosine H₂ q| ≤ Δ := by
  set u := (Real.sqrt (L.pathGradientSq H₁ (q.1, q.2.1)))⁻¹ • pathGradient H₁ (q.1, q.2.1) -
    (Real.sqrt (L.pathGradientSq H₂ (q.1, q.2.1)))⁻¹ • pathGradient H₂ (q.1, q.2.1) with hu
  have hpos := L.inner_metric_pos hθ hy hζ
  have hk : 0 < L.k q := graph_hamiltonianK_pos hpos
  have e : L.pathCosine H₁ q - L.pathCosine H₂ q =
      ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, u⟫_ℝ / L.k q := by
    rw [hu, inner_sub_right, real_inner_smul_right, real_inner_smul_right, pathCosine, pathCosine]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hkk : L.k q ^ 2 = ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ := Real.sq_sqrt hpos.le
  rw [e, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hΔ hk.le)
  refine (L.inner_metric_sq_le hθ hy hsym q.2.2 u).trans ?_
  rw [mul_pow, hkk, mul_comm]
  exact mul_le_mul_of_nonneg_right h hpos.le

end GraphJoinPlateauLimitSymbols

end NLW
