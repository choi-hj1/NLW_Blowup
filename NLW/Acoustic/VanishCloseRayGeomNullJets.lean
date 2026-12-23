module

public import NLW.Acoustic.VanishCloseRayGeomLight
public import NLW.Acoustic.VanishClosePathEstJet

import all NLW.Acoustic.GraphSignedNullArc
import all NLW.Acoustic.GraphSignedNullTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # (7.8) in terms of the first jet of the frozen phase

Proof of Lemma 7.3. Let `w` be the slope and `g` the spatial gradient of the frozen phase at a
similarity position `y`, let `T` be the remaining time and `N = (1 - ⟪g, y⟫)² - ‖g‖²`. The physical
derivatives of the phase are `(1 - ⟪g, y⟫) / (T w)` and `-g / (T w)`, hence the quotient of (7.7)
for a unit vector `e` equals `T w |1 - ⟪g, y⟫ + ⟪e, g⟫| / N`. The estimates (7.8) are therefore
inequalities for the first jet at each position, without the time.

* `physicalGraphPhase_components`: the physical derivatives.
* `graphNullExcursionGeometry_of_jets`: (7.8) from inequalities for the jets.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- The physical time derivative and gradient of the phase at a point of the graph. -/
theorem physicalGraphPhase_components {ψ : ST → ℝ} {R : ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hw : ∀ z : ST, z.2 ∈ Metric.ball (0 : Space) R → 0 < phaseGraphSlope 1 ψ z) {z : ST}
    (hz : z.2 ∈ Metric.ball (0 : Space) R) :
    let T := Real.exp (-(z.1 + ψ z))
    let w := phaseGraphSlope 1 ψ z
    let g := gradient (fun x ↦ ψ (z.1, x)) z.2
    let n := lightCovectorComponents (fderiv ℝ (physicalGraphPhase ψ) (physicalGraphMap ψ z))
    n.1 = (1 - ⟪g, z.2⟫_ℝ) / (T * w) ∧ n.2 = -((T * w)⁻¹ • g) := by
  intro T w g n
  obtain ⟨Φ, hforward, hinv, hsource, hΦ, hInv⟩ := exists_nullChart one_le_two (by simp) hψ hw
  have hzS : z ∈ Φ.source := by rw [hsource]; exact hz
  have hi : DifferentiableAt ℝ Φ.symm (Φ z) :=
    (hInv.contDiffAt (Φ.open_target.mem_nhds (Φ.map_source hzS))).differentiableAt two_ne_zero
  have hψd : DifferentiableAt ℝ ψ z := hψ.differentiable two_ne_zero z
  have hg (u : Space) : fderiv ℝ ψ z (0, u) = ⟪g, u⟫_ℝ := by
    rw [inner_gradient_left]
    have h := hψd.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    change _ = fderiv ℝ (ψ ∘ Prod.mk z.1) z.2 u
    rw [h.fderiv]
    rfl
  have hphase : HasFDerivAt (physicalGraphPhase ψ)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (fderiv ℝ Φ.symm (Φ z))) (Φ z) := by
    have h := hi.hasFDerivAt.fst
    have he : (fun q : ST ↦ (Φ.symm q).1) = physicalGraphPhase ψ := by rw [hinv]; rfl
    rwa [he] at h
  have hn (v : ST) : fderiv ℝ (physicalGraphPhase ψ) (physicalGraphMap ψ z) v =
      (v.1 - ⟪g, v.2 + v.1 • z.2⟫_ℝ) / (T * w) := by
    rw [← hforward, hphase.fderiv, ← hg]
    exact congrArg Prod.fst
      (nullChart_fderiv_symm Φ hzS hi hforward hinv hψd (hw z hz).ne' v)
  constructor
  · have h := hn (1, 0)
    rw [light_covector_apply_eq] at h
    simpa only [mul_one, inner_zero_right, add_zero, zero_add, one_smul] using h
  · refine ext_inner_right ℝ fun u ↦ ?_
    have h := hn (0, u)
    rw [light_covector_apply_eq] at h
    simp only [mul_zero, zero_add, zero_smul, add_zero, zero_sub] at h
    rw [h, inner_neg_left, real_inner_smul_left, neg_div, div_eq_inv_mul]

/-- The quotient of (7.7) at a point of the graph. -/
theorem highLightQuotient_physicalGraph {T w A : ℝ} (hT : 0 < T) (hw : 0 < w) (e g : Space) :
    highLightQuotient (A / (T * w)) e (-((T * w)⁻¹ • g)) =
      T * (w * |A + ⟪e, g⟫_ℝ| / (A ^ 2 - ‖g‖ ^ 2)) := by
  have hTw : 0 < T * w := mul_pos hT hw
  have h₁ : A / (T * w) - ⟪e, -((T * w)⁻¹ • g)⟫_ℝ = (T * w)⁻¹ * (A + ⟪e, g⟫_ℝ) := by
    rw [inner_neg_right, real_inner_smul_right]
    ring
  have h₂ : (A / (T * w)) ^ 2 - ‖-((T * w)⁻¹ • g)‖ ^ 2 = ((T * w)⁻¹) ^ 2 * (A ^ 2 - ‖g‖ ^ 2) := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTw)]
    ring
  rw [highLightQuotient, h₁, h₂, abs_mul, abs_of_pos (inv_pos.mpr hTw)]
  rcases eq_or_ne (A ^ 2 - ‖g‖ ^ 2) 0 with h | h
  · rw [h, mul_zero, div_zero, div_zero, mul_zero]
  · field_simp

/-- (7.8), from inequalities for the first jets of the frozen phase over the torus: a bound of the
phase, the comparison of `w |1 - ⟪g, y⟫ + ⟪e, g⟫| / N` with `z + L u` up to `κ = K`, and the bound
of the extremal null derivatives beyond `K`. -/
theorem graphNullExcursionGeometry_of_jets {F : ℝ × (TorusPhase × Space) → ℝ} {Ω : ℝ × ℝ}
    {δ R α L K B D : ℝ} (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F)
    (hw : ∀ p ∈ torusPhaseSet, ∀ y ∈ Metric.ball (0 : Space) R,
      0 < 1 + graphHighPhaseJet F δ Ω (0, p, y) (1, 0))
    (hB : ∀ p ∈ torusPhaseSet, ∀ y ∈ Metric.ball (0 : Space) R, -(1 / 8) ≤ graphNullRadius α L y →
      |F (0, p, y)| ≤ B)
    (houter : ∀ p ∈ torusPhaseSet, ∀ y ∈ Metric.ball (0 : Space) R, ∀ e : Space, ‖e‖ = 1 →
      let κ := graphNullRadius α L y
      let w := 1 + graphHighPhaseJet F δ Ω (0, p, y) (1, 0)
      let g := gradient (fun x ↦ F (0, p, x)) y
      let Q := 1 - ⟪e, radialDirection y⟫_ℝ + L * (1 + max κ 0)
      let q := w * |1 - ⟪g, y⟫_ℝ + ⟪e, g⟫_ℝ| / pathJetRadicand g y;
      -(1 / 8) ≤ κ → κ ≤ K → Q ≤ D * q ∧ q ≤ D * Q)
    (hcore : ∀ p ∈ torusPhaseSet, ∀ y ∈ Metric.ball (0 : Space) R,
      let w := 1 + graphHighPhaseJet F δ Ω (0, p, y) (1, 0)
      let g := gradient (fun x ↦ F (0, p, x)) y
      K < graphNullRadius α L y → (1 - ⟪g, y⟫_ℝ + ‖g‖) / w ≤ D / (L * K)) :
    GraphNullExcursionGeometry F Ω R α L K B D := by
  have hF₀ : ContDiff ℝ 2 (fun p : TorusPhase × Space ↦ F (0, p)) :=
    (hF.of_le le_self_add).comp (contDiff_const.prodMk contDiff_id)
  have hcomp (p : TorusPhase) (hp : p ∈ torusPhaseSet) (z : ST)
      (hz : z.2 ∈ Metric.ball (0 : Space) R) :
      let ψ := fun w : ST ↦ F (0, graphSignedTorusOrbit Ω p w.1, w.2)
      let T := Real.exp (-(z.1 + ψ z))
      let w := 1 + graphHighPhaseJet F δ Ω (0, graphSignedTorusOrbit Ω p z.1, z.2) (1, 0)
      let g := gradient (fun x ↦ F (0, graphSignedTorusOrbit Ω p z.1, x)) z.2
      let n := lightCovectorComponents (fderiv ℝ (physicalGraphPhase ψ) (physicalGraphMap ψ z))
      n.1 = (1 - ⟪g, z.2⟫_ℝ) / (T * w) ∧ n.2 = -((T * w)⁻¹ • g) := by
    intro ψ T w g n
    have hψ : ContDiff ℝ 2 ψ := hF₀.comp
      ((((contDiff_graph_signed_torus_orbit Ω p).of_le (by simp)).comp contDiff_fst).prodMk
        contDiff_snd)
    have hslope (z : ST) : phaseGraphSlope 1 ψ z =
        1 + graphHighPhaseJet F δ Ω (0, graphSignedTorusOrbit Ω p z.1, z.2) (1, 0) := by
      simp only [phaseGraphSlope, one_mul]
      rw [show fderiv ℝ ψ z = _ from fderiv_signed_torus_graph_profile (δ := δ) hF p z]
    have h := physicalGraphPhase_components hψ (fun z hz ↦ (hslope z).symm ▸
      hw _ (graph_signed_torus_orbit_mem Ω hp z.1) _ hz) hz
    dsimp only at h
    rw [hslope z] at h
    exact h
  refine ⟨fun p hp z hz hκ ↦ hB _ (graph_signed_torus_orbit_mem Ω hp z.1) _ hz hκ,
    fun p hp z hz e he ↦ ?_, fun p hp z hz ↦ ?_⟩
  · intro κ ψ P T n Q hκ hκK
    have hT : 0 < T := Real.exp_pos _
    have hp' := graph_signed_torus_orbit_mem Ω hp z.1
    obtain ⟨h₁, h₂⟩ := hcomp p hp z hz
    have hQ : radialDirection P.2 = radialDirection z.2 := by
      change ‖T • z.2‖⁻¹ • T • z.2 = ‖z.2‖⁻¹ • z.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ hT.ne', one_mul]
    have hn : highLightQuotient n.1 e n.2 = _ :=
      (congrArg₂ (fun b g ↦ highLightQuotient b e g) h₁ h₂).trans
        (highLightQuotient_physicalGraph hT (hw _ hp' _ hz) e _)
    obtain ⟨hlo, hhi⟩ := houter _ hp' _ hz e he hκ hκK
    rw [hn]
    dsimp only [Q]
    rw [hQ]
    constructor
    · exact (mul_le_mul_of_nonneg_left hlo hT.le).trans_eq (mul_left_comm _ _ _)
    · exact (mul_le_mul_of_nonneg_left hhi hT.le).trans_eq (mul_left_comm _ _ _)
  · intro ψ P T n hκ
    have hT : 0 < T := Real.exp_pos _
    have hp' := graph_signed_torus_orbit_mem Ω hp z.1
    have hw' := hw _ hp' _ hz
    obtain ⟨h₁, h₂⟩ := hcomp p hp z hz
    have h := hcore _ hp' _ hz hκ
    have e₁ : n.1 + ‖n.2‖ = _ := congrArg₂ (fun b g : ℝ ↦ b + g) h₁ (congrArg norm h₂)
    rw [e₁, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hT hw')),
      mul_assoc T L K, ← div_div _ T, ← div_div, ← div_eq_inv_mul, ← div_div, ← add_div, ← add_div,
      add_div, ← add_div, div_right_comm, div_right_comm D]
    exact div_le_div_of_nonneg_right h hT.le

end NLW
