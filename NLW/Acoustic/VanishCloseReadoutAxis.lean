module

public import NLW.Acoustic.VanishCloseReadoutControl
public import NLW.Acoustic.VanishCloseSymbolsZeroSheet
public import NLW.Acoustic.GraphJoinPathGeometry

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passage of a controlled ray through the axis

Section 7.5, for the limiting symbols and for measurable controls bounded by a numerical `C₀`.

At the center the spatial velocity is close to the unit vector along the covector, because the drift
is small there. The estimate is quantitative: the cone opening is an explicit multiple of the drift
and of the deviation of the metric from the identity, so the cosine threshold `n₀` can be fixed
before the geometric parameters, as in the paper.

* `graphHighJetMetric_center_apply`, `graphHighJetDrift_center_apply`: the metric and
  drift at the center in terms of the phase jet.
* `GraphJoinPlateauLimitSymbols.center_velocity_sub_le`: the velocity estimate at the
  center for controls bounded by `C₀`.
* `GraphJoinPlateauLimitSymbols.axis_jumps`: the sign change of every coordinate which is
  close to the Cartesian cosine near the axis.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space

section Center

private theorem center_component_zero (d : ST →L[ℝ] ℝ) (v : ST) :
    graphCoordinateComponent 0 (graphHighJetVector d 0 v) = v.1 - d (0, v.2) := by
  simp [graphCoordinateComponent, graphHighJetVector]

private theorem center_component_succ (d : ST →L[ℝ] ℝ) (i : Fin 3) (v : ST) :
    graphCoordinateComponent i.succ (graphHighJetVector d 0 v) = (1 + d (1, 0)) * v.2 i := by
  simp [graphCoordinateComponent, graphHighJetVector]

private theorem center_basis (i k : Fin 3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ k) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.basisFun_apply]

/-- The mixed principal entries at the center are the slope times the spatial jet. -/
theorem graphHighJetPrincipal_center_mixed (d : ST →L[ℝ] ℝ) (i : Fin 3) :
    graphHighJetPrincipal d 0 i.succ 0 =
      (1 + d (1, 0)) * d (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  simp only [graphHighJetPrincipal, center_component_zero, center_component_succ, center_basis,
    PiLp.zero_apply, mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro k _ hk
    simp only [ite_eq_right (Ne.symm hk), mul_zero, zero_mul]
  · simp

/-- The spatial principal entries at the center. -/
theorem graphHighJetPrincipal_center_spatial (d : ST →L[ℝ] ℝ) (i j : Fin 3) :
    graphHighJetPrincipal d 0 i.succ j.succ =
      -((1 + d (1, 0)) ^ 2 * (if i = j then 1 else 0)) := by
  simp only [graphHighJetPrincipal, center_component_succ, center_basis,
    PiLp.zero_apply, mul_zero, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, eq_comm (a := j)]
    ring
  · intro k _ hk
    simp only [ite_eq_right (Ne.symm hk), mul_zero, zero_mul]
  · simp

/-- The drift at the center. -/
theorem graphHighJetDrift_center_apply {d : ST →L[ℝ] ℝ} {margin : ℝ} {χ : Space → ℝ}
    (hm : 0 < margin) (hP : margin ≤ graphHighJetPrincipal d 0 0 0) (hχ : χ 0 = 1) (i : Fin 3) :
    graphHighJetDrift margin χ d 0 i =
      (1 + d (1, 0)) * d (0, EuclideanSpace.basisFun (Fin 3) ℝ i) /
        graphHighJetPrincipal d 0 0 0 := by
  change χ 0 * (graphHighJetPrincipal d 0 i.succ 0 *
    graphHighPrincipalInv margin (graphHighJetPrincipal d 0 0 0)) = _
  rw [hχ, one_mul, graph_high_principal_inv_eq hm hP, graphHighJetPrincipal_center_mixed,
    div_eq_mul_inv]

/-- At the center the inverse metric is a multiple of the identity plus the square of
the drift. -/
theorem graphHighJetMetric_center_apply {d : ST →L[ℝ] ℝ} {margin : ℝ} {χ : Space → ℝ}
    (hm : 0 < margin) (hP : margin ≤ graphHighJetPrincipal d 0 0 0) (hχ : χ 0 = 1) (ξ : Space) :
    graphHighJetMetric margin χ d 0 ξ =
      ⟪graphHighJetDrift margin χ d 0, ξ⟫_ℝ • graphHighJetDrift margin χ d 0 +
        ((1 + d (1, 0)) ^ 2 / graphHighJetPrincipal d 0 0 0) • ξ := by
  let P := fun i j ↦ graphHighJetPrincipal d 0 i j
  let B := graphHighJetDrift margin χ d 0
  have hB (i : Fin 3) : P i.succ 0 * (P 0 0)⁻¹ = B i := by
    rw [show B i = _ from graphHighJetDrift_center_apply hm hP hχ i, ← div_eq_mul_inv]
    exact congrArg (· / _) (graphHighJetPrincipal_center_mixed d i)
  have hin : ⟪B, ξ⟫_ℝ = ∑ j : Fin 3, B j * ξ j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  ext i
  have h : graphHighJetMetric margin χ d 0 ξ i = ∑ j : Fin 3,
      ((if i = j then 1 else 0) + χ 0 *
        ((P i.succ 0 * graphHighPrincipalInv margin (P 0 0)) *
          (P j.succ 0 * graphHighPrincipalInv margin (P 0 0)) -
            P i.succ j.succ * graphHighPrincipalInv margin (P 0 0) -
              (if i = j then 1 else 0))) * ξ j := rfl
  have hinv := graph_high_principal_inv_eq hm (show margin ≤ P 0 0 from hP)
  rw [h]
  simp only [hχ, one_mul, hinv, hB, add_sub_cancel]
  have hs (j : Fin 3) : P i.succ j.succ = -((1 + d (1, 0)) ^ 2 * (if i = j then 1 else 0)) :=
    graphHighJetPrincipal_center_spatial d i j
  have hsum : ∑ j : Fin 3, (B i * B j - P i.succ j.succ * (P 0 0)⁻¹) * ξ j =
      (∑ j : Fin 3, B j * ξ j) * B i + (1 + d (1, 0)) ^ 2 / P 0 0 * ξ i := by
    have e (j : Fin 3) : (B i * B j - P i.succ j.succ * (P 0 0)⁻¹) * ξ j =
        B j * ξ j * B i + (if i = j then (1 + d (1, 0)) ^ 2 / P 0 0 * ξ j else 0) := by
      rw [hs j]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul]
  rw [hsum, ← hin]
  rfl

end Center

section Cone

/-- For an inverse metric `B ⊗ B + W` with `B` and `W - 1` of size at most `β`, the
velocity `H_k - v H_𝔪` at a unit covector is within `(4 + C₀) β` of that covector. -/
private theorem center_velocity_algebra {B ξ : Space} {W β C₀ v k : ℝ} (hβ : β ≤ 1 / 4)
    (hB : ‖B‖ ≤ β) (hW : |W - 1| ≤ β) (hξ : ‖ξ‖ = 1) (hv : |v| ≤ C₀) (hk : 0 < k)
    (hk₂ : k ^ 2 = ⟪B, ξ⟫_ℝ ^ 2 + W) :
    ‖(k⁻¹ • (⟪B, ξ⟫_ℝ • B + W • ξ) - v • B) - ξ‖ ≤ (4 + C₀) * β := by
  have hβ₀ : 0 ≤ β := (norm_nonneg B).trans hB
  set m := ⟪B, ξ⟫_ℝ with hm
  have hmβ : |m| ≤ β := by
    have h := abs_real_inner_le_norm B ξ
    rw [hξ, mul_one] at h
    exact h.trans hB
  have hW' := abs_le.mp hW
  have hWpos : 0 < W := by linarith only [hW'.1, hβ]
  have hmk : |m| ≤ k := abs_le_of_sq_le_sq (by linarith only [hk₂, hWpos]) hk.le
  have hm₂ : m ^ 2 ≤ β * (1 / 4) := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hmβ (hmβ.trans hβ) (abs_nonneg _) hβ₀
  have hk34 : 3 / 4 ≤ k := by
    by_contra! h
    have h2 : k ^ 2 < 3 / 4 := by nlinarith only [h, hk]
    linarith only [h2, hk₂, sq_nonneg m, hW'.1, hβ]
  have hk1 : |k - 1| ≤ β * (5 / 4) := by
    have he : |k - 1| * (k + 1) = |k ^ 2 - 1| := by
      rw [show k ^ 2 - 1 = (k - 1) * (k + 1) by ring, abs_mul,
        abs_of_pos (show 0 < k + 1 by linarith only [hk])]
    have h1 : |k - 1| ≤ |k - 1| * (k + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hk])
    refine h1.trans (he.le.trans (abs_le.mpr ⟨?_, ?_⟩))
    · linarith only [hk₂, sq_nonneg m, hW'.1, hβ₀]
    · linarith only [hk₂, hm₂, hW'.2]
  have hWk : |k⁻¹ * W - 1| ≤ 3 * β := by
    have e : k⁻¹ * W - 1 = (W - k) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk, div_le_iff₀ hk]
    have h1 : |W - k| ≤ |W - 1| + |k - 1| := by
      have := abs_sub_le W 1 k
      rwa [abs_sub_comm 1 k] at this
    have h2 : β * (9 / 4) ≤ 3 * β * k := by nlinarith only [hk34, hβ₀]
    linarith only [h1, h2, hW, hk1]
  have hmk' : |k⁻¹ * m| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hk, inv_mul_le_iff₀ hk, mul_one]
    exact hmk
  have heq : (k⁻¹ • (m • B + W • ξ) - v • B) - ξ =
      (k⁻¹ * m - v) • B + (k⁻¹ * W - 1) • ξ := by
    module
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hξ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |k⁻¹ * m - v| ≤ 1 + C₀ := (abs_sub _ _).trans (add_le_add hmk' hv)
  have h2 := mul_le_mul h1 hB (norm_nonneg _) ((abs_nonneg _).trans h1)
  linarith only [h2, hWk]

variable {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)

/-- Lemma 7.6, step 5 of the proof: at the center, for every control bounded by `C₀`, the spatial
velocity of a unit covector is within `(4 + C₀) β` of that covector, where `β` bounds the drift and
the deviation of the metric factor from one. -/
theorem GraphJoinPlateauLimitSymbols.center_velocity_sub_le (hR : 0 ≤ R) {δ β C₀ : ℝ}
    (hβ : β ≤ 1 / 4) {W : TorusPhase → ℝ}
    (hform : ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, L.b (L.p₀, θ, 0) ξ =
      ⟪L.B (L.p₀, θ, 0), ξ⟫_ℝ • L.B (L.p₀, θ, 0) + W θ • ξ)
    (hB : ∀ θ ∈ torusPhaseSet, ‖L.B (L.p₀, θ, 0)‖ ≤ β)
    (hW : ∀ θ ∈ torusPhaseSet, |W θ - 1| ≤ β)
    {θ : TorusPhase} (hθ : θ ∈ torusPhaseSet) {ξ : Space} (hξ : ‖ξ‖ = 1) {v : ℝ}
    (hv : |v| ≤ C₀) :
    ‖(torusRayVelocity L.k L.mom L.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ (4 + C₀) * β := by
  let q : RayT := (θ, 0, ξ)
  have hpos : 0 < ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ :=
    L.metric_pos θ hθ 0 (mem_closedBall_self hR) ξ (mem_sphere_zero_iff_norm.mpr hξ)
  have hbd : DifferentiableAt ℝ (fun w : TorusPhase × Space ↦ L.b (L.p₀, w)) (q.1, q.2.1) :=
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hBd : DifferentiableAt ℝ (fun w : TorusPhase × Space ↦ L.B (L.p₀, w)) (q.1, q.2.1) :=
    (L.smooth_drift.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hsym (u w : Space) : ⟪L.b (L.p₀, θ, 0) u, w⟫_ℝ = ⟪u, L.b (L.p₀, θ, 0) w⟫_ℝ := by
    rw [hform θ hθ, hform θ hθ, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (L.B (L.p₀, θ, 0)) u]
    ring
  have hk₂ : L.k q ^ 2 = ⟪L.B (L.p₀, θ, 0), ξ⟫_ℝ ^ 2 + W θ := by
    change Real.sqrt ⟪L.b (L.p₀, θ, 0) ξ, ξ⟫_ℝ ^ 2 = _
    rw [Real.sq_sqrt hpos.le, hform θ hθ, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hξ]
    ring
  have hkg : torusRayFiberGrad L.k q = (L.k q)⁻¹ • L.b (L.p₀, θ, 0) ξ :=
    torus_ray_fiberGrad_graph_hamiltonianK hbd hsym hpos
  have hmg : torusRayFiberGrad L.mom q = L.B (L.p₀, θ, 0) :=
    torus_ray_fiberGrad_graph_hamiltonianM hBd
  rw [torusRayVelocity_apply]
  change ‖torusRayFiberGrad L.k q - v • torusRayFiberGrad L.mom q - ξ‖ ≤ _
  rw [hkg, hmg, hform θ hθ]
  exact center_velocity_algebra hβ (hB θ hθ) (hW θ hθ) hξ hv (graph_hamiltonianK_pos hpos) hk₂

private theorem axis_fiberGrad_continuousAt {f : RayT → ℝ} {q : RayT}
    (hf : ContDiffAt ℝ 2 f q) : ContinuousAt (torusRayFiberGrad f) q := by
  unfold torusRayFiberGrad
  exact (InnerProductSpace.toDual ℝ Space).symm.continuous.continuousAt.comp
    ((hf.fderiv_right_succ (n := 1)).continuousAt.clm_comp continuousAt_const)

/-- A cone estimate at the center extends to an open set of states containing every
state on the axis with nonzero covector, with any larger opening. -/
theorem GraphJoinPlateauLimitSymbols.exists_axis_cone (hR : 0 ≤ R) {δ C₀ e e' : ℝ}
    (he : e < e')
    (hcenter : ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity L.k L.mom L.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ e) :
    ∃ A : Set RayT, IsOpen A ∧
      (∀ q : RayT, q.1 ∈ torusPhaseSet → q.2.1 = 0 → q.2.2 ≠ 0 → q ∈ A) ∧
      ∀ q ∈ A, q.2.2 ≠ 0 ∧ ∀ v : ℝ, |v| ≤ C₀ →
        ‖(torusRayVelocity L.k L.mom L.Ω δ q v).2.1 - graphBandAxisDirection q‖ ≤ e' := by
  let T : Set RayT := {q | q.2.2 ≠ 0 ∧ ∀ v : ℝ, |v| ≤ C₀ →
    ‖(torusRayVelocity L.k L.mom L.Ω δ q v).2.1 - graphBandAxisDirection q‖ ≤ e'}
  refine ⟨interior T, isOpen_interior, ?_, fun q hq ↦ interior_subset hq⟩
  intro q hθ hx hζ
  have hn : 0 < ‖q.2.2‖ := norm_pos_iff.mpr hζ
  have hu : ‖graphBandAxisDirection q‖ = 1 := by
    rw [graphBandAxisDirection, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hqr : q = (q.1, 0, q.2.2) := Prod.ext rfl (Prod.ext hx rfl)
  have hunit : 0 < ⟪L.b (L.p₀, q.1, q.2.1) (graphBandAxisDirection q),
      graphBandAxisDirection q⟫_ℝ := by
    rw [hx]
    exact L.metric_pos _ hθ 0 (mem_closedBall_self hR) _ (mem_sphere_zero_iff_norm.mpr hu)
  have hpos : 0 < ⟪L.b (L.p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ := by
    rw [graphBandAxisDirection, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc] at hunit
    exact pos_of_mul_pos_right hunit (by positivity)
  have hk₂ : ContDiffAt ℝ 2 L.k q := contDiffAt_graph_hamiltonianK
    (L.smooth_metric.comp (contDiff_const.prodMk contDiff_id)).contDiffAt hpos
  have hm₂ : ContDiffAt ℝ 2 L.mom q := L.contDiff_momentum.contDiffAt
  have hq (v : ℝ) (hv : |v| ≤ C₀) :
      ‖(torusRayVelocity L.k L.mom L.Ω δ q v).2.1 - graphBandAxisDirection q‖ ≤ e := by
    have hh := (torus_ray_velocity_error_fiberScale L.Ω δ v q (inv_pos.mpr hn)
      (graph_hamiltonianK_pos_homogeneous _) (graph_hamiltonianM_pos_homogeneous _)
      (hk₂.differentiableAt (by norm_num)) (hm₂.differentiableAt (by norm_num))).1
    have h1 : (torusRayVelocity L.k L.mom L.Ω δ q v).2.1 =
        (torusRayVelocity L.k L.mom L.Ω δ (q.1, q.2.1, graphBandAxisDirection q) v).2.1 :=
      (congrArg (fun z : RayT ↦ z.2.1) hh).symm
    rw [h1, hx]
    exact hcenter q.1 hθ _ hu v hv
  let Φ : RayT → Space := fun z ↦ torusRayFiberGrad L.k z - graphBandAxisDirection z
  let Ψ : RayT → Space := torusRayFiberGrad L.mom
  have hdir : ContinuousAt graphBandAxisDirection q :=
    (continuous_snd.snd.norm.continuousAt.inv₀ hn.ne').smul continuous_snd.snd.continuousAt
  have hΦ : ContinuousAt Φ q := (axis_fiberGrad_continuousAt hk₂).sub hdir
  have hΨ : ContinuousAt Ψ q := axis_fiberGrad_continuousAt hm₂
  have hh : ContinuousAt (fun z ↦ ‖Φ z - Φ q‖ + C₀ * ‖Ψ z - Ψ q‖) q :=
    (hΦ.sub continuousAt_const).norm.add (continuousAt_const.mul (hΨ.sub continuousAt_const).norm)
  have hsmall := hh.eventually (Iio_mem_nhds (show ‖Φ q - Φ q‖ + C₀ * ‖Ψ q - Ψ q‖ < e' - e by
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using sub_pos.mpr he))
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hsmall, (isOpen_ne.preimage continuous_snd.snd).mem_nhds hζ] with z hz hz₀
  refine ⟨hz₀, fun v hv ↦ ?_⟩
  have e1 (x : RayT) : (torusRayVelocity L.k L.mom L.Ω δ x v).2.1 - graphBandAxisDirection x =
      Φ x - v • Ψ x := by
    rw [torusRayVelocity_apply]
    exact sub_right_comm _ _ _
  have h2 := hq v hv
  rw [e1] at h2 ⊢
  have e2 : Φ z - v • Ψ z = (Φ q - v • Ψ q) + ((Φ z - Φ q) - v • (Ψ z - Ψ q)) := by module
  have h3 : ‖(Φ z - Φ q) - v • (Ψ z - Ψ q)‖ ≤ ‖Φ z - Φ q‖ + C₀ * ‖Ψ z - Ψ q‖ := by
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  rw [e2]
  have h4 : ‖Φ z - Φ q‖ + C₀ * ‖Ψ z - Ψ q‖ < e' - e := hz
  linarith only [norm_add_le (Φ q - v • Ψ q) ((Φ z - Φ q) - v • (Ψ z - Ψ q)), h2, h3, h4]

/-- Lemma 7.6, step 5 of the proof: along a complete ray with a measurable control bounded by `C₀`,
a coordinate within `τ` of the Cartesian cosine near the axis is at most `-(n₀ - τ)` just before a
passage through the axis and at least `n₀ - τ` just after it. The threshold `n₀` is any number
allowed by the cone opening `e'`. -/
theorem GraphJoinPlateauLimitSymbols.axis_jumps (hR : 0 ≤ R) {δ C₀ e e' n₀ τ ρ : ℝ}
    (he : e < e') (hn₀ : 0 < n₀) (hne : n₀ * (1 + e') < 1 - e') (hρ : 0 < ρ)
    (hcenter : ∀ θ ∈ torusPhaseSet, ∀ ξ : Space, ‖ξ‖ = 1 → ∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity L.k L.mom L.Ω δ (θ, 0, ξ) v).2.1 - ξ‖ ≤ e)
    {S : Set RayT} {κ : RayT → ℝ} {Cp : ℝ} {y : ℝ → RayT} {v N : ℝ → ℝ}
    (hS : ∀ q ∈ S, q.1 ∈ torusPhaseSet ∧ q.2.2 ≠ 0)
    (hy : single_band_admissible_path S κ Cp C₀ (torusRayVelocity L.k L.mom L.Ω δ) y v)
    (hN : ∀ t, (y t).2.1 ≠ 0 → ‖(y t).2.1‖ < ρ →
      |N t - graphBandCartesianCosine (y t)| ≤ τ) :
    IsClosed {t | (y t).2.1 = 0} ∧ ∀ z, (y z).2.1 = 0 →
      (∃ l < z, ∀ t ∈ Ioo l z, N t ≤ -(n₀ - τ)) ∧ (∃ r > z, ∀ t ∈ Ioo z r, n₀ - τ ≤ N t) := by
  obtain ⟨A, hA, hmem, hvel⟩ := L.exists_axis_cone hR he hcenter
  have hyac := hy.2.2.2.1
  have hyc : Continuous y := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have h₁ : t - 1 < t := sub_lt_self _ zero_lt_one
    have h₂ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
    have h := (hyac (t - 1) (t + 1)).continuousOn
    rw [uIcc_of_le (h₁.trans h₂).le] at h
    exact h.continuousAt (Icc_mem_nhds h₁ h₂)
  let P : RayT →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space Space).comp
    (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))
  have haxis {t : ℝ} (ht : (y t).2.1 = 0) : y t ∈ A :=
    hmem _ (hS _ (hy.1 (mem_univ t))).1 ht (hS _ (hy.1 (mem_univ t))).2
  have hunit {q : RayT} (hq : q.2.2 ≠ 0) : ‖graphBandAxisDirection q‖ = 1 := by
    rw [graphBandAxisDirection, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  obtain ⟨hclosed, hj⟩ := graph_ray_axis_jumps (x := fun t ↦ (y t).2.1)
    (u := fun t ↦ graphBandAxisDirection (y t)) (n := graphBandCartesianCosine ∘ y)
    (dx := fun t ↦ (torusRayVelocity L.k L.mom L.Ω δ (y t) (v t)).2.1)
    (speed := fun _ ↦ 1) (U := y ⁻¹' A) (m := 1) (η := e') (n₀ := n₀)
    (fun a b ↦ P.lipschitzWith.comp_absolutelyContinuousOnInterval (hyac a b))
    hyc.snd.fst (hA.preimage hyc) (fun _ ht ↦ haxis ht)
    (fun z hz ↦ ((continuous_snd.snd.norm.continuousAt.inv₀
      (norm_ne_zero_iff.mpr (hvel _ (haxis hz)).1)).smul
        continuous_snd.snd.continuousAt).comp hyc.continuousAt)
    (fun _ ht ↦ hunit (hvel _ ht).1) (fun _ _ _ ↦ rfl) one_pos hn₀ hne (by
      filter_upwards [hy.2.2.2.2.1, hy.2.2.2.2.2] with t hd hv ht
      refine ⟨hd.snd.fst, le_rfl, ?_⟩
      rw [one_smul, mul_one]
      exact (hvel _ ht).2 _ hv)
  refine ⟨hclosed, fun z hz ↦ ?_⟩
  obtain ⟨⟨l, hl, hleft⟩, ⟨r, hr, hright⟩⟩ := hj z hz
  have hnear : {t | ‖(y t).2.1‖ < ρ} ∈ 𝓝 z :=
    hyc.continuousAt.snd.fst.norm.eventually (Iio_mem_nhds (by simpa only [hz, norm_zero] using hρ))
  obtain ⟨l', r', hz', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have hoff {t : ℝ} (ht : graphBandCartesianCosine (y t) ≠ 0) : (y t).2.1 ≠ 0 := fun h ↦ ht (by
    rw [graphBandCartesianCosine, h, norm_zero, div_zero])
  refine ⟨⟨max l l', max_lt hl hz'.1, fun t ht ↦ ?_⟩, ⟨min r r', lt_min hr hz'.2, fun t ht ↦ ?_⟩⟩
  · have h1 : graphBandCartesianCosine (y t) ≤ -n₀ :=
      hleft t ⟨(le_max_left l l').trans_lt ht.1, ht.2⟩
    have h2 := (abs_le.mp (hN t (hoff (by linarith only [h1, hn₀] :
      graphBandCartesianCosine (y t) < 0).ne)
      (hsub ⟨(le_max_right l l').trans_lt ht.1, ht.2.trans hz'.2⟩))).2
    linarith only [h1, h2]
  · have h1 : n₀ ≤ graphBandCartesianCosine (y t) :=
      hright t ⟨ht.1, ht.2.trans_le (min_le_left r r')⟩
    have h2 := (abs_le.mp (hN t (hoff (by linarith only [h1, hn₀] :
      0 < graphBandCartesianCosine (y t)).ne')
      (hsub ⟨hz'.1.trans ht.1, ht.2.trans_le (min_le_right r r')⟩))).1
    linarith only [h1, h2]

end Cone

end NLW
