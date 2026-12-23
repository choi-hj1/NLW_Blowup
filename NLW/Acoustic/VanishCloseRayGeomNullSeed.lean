module

public import NLW.Acoustic.VanishCloseRayGeomNullCore

import NLW.Acoustic.VanishCloseSlopeFields
import NLW.Angular.ConeSurface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bound of the phase and the core estimate of (7.8) for the glued seed

Proof of Lemma 7.3.

* `RayGeomSeed.abs_base_le`: the phase of the glued seed is bounded by `20` on `-1/4 ≤ κ`, when the
  background is normalized at `κ = 1`.
* `glued_core_null_bound`: for `κ > K` the remaining time `T` times the extremal null derivative of
  the phase is at most `1100 / (L K)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

variable {ι : Type*} {n : ℕ} {α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)

include hs in
/-- The variation of the profile in the null coordinate. -/
theorem RayGeomSeed.abs_profile_sub_le (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hK₁ : 1 ≤ K) (θ : Angles)
    (m : UnitSphere) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) :
    |Gc (θ, κ, (m : Space)) - Gc (θ, K, (m : Space))| ≤ C * (K + 1) := by
  let S := rayGeomSlice rate θ Gc
  have hd : ∀ x ∈ Icc (-(1 / 4 : ℝ)) K, HasDerivWithinAt (fun x ↦ S (0, x, (m : Space)))
      (fderiv ℝ S (0, x, (m : Space)) (0, 1, 0)) (Icc (-(1 / 4 : ℝ)) K) x := by
    intro x hx
    have h₁ := (hs.phase.slice_regular θ hx m).differentiableAt (by norm_num)
    have h₂ : HasDerivAt (fun x : ℝ ↦ ((0, x, (m : Space)) : Profile)) (0, 1, 0) x :=
      (hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x _))
    exact (h₁.hasFDerivAt.comp_hasDerivAt x h₂).hasDerivWithinAt
  have hb : ∀ x ∈ Icc (-(1 / 4 : ℝ)) K, ‖fderiv ℝ S (0, x, (m : Space)) (0, 1, 0)‖ ≤ C := by
    intro x hx
    obtain ⟨h₁, h₂, -⟩ := hs.phase.radial hC hΛ θ hx m
    change 1 / (C * max 2 x) ≤ 2 * fderiv ℝ S (0, x, (m : Space)) (0, 1, 0) at h₁
    change 2 * fderiv ℝ S (0, x, (m : Space)) (0, 1, 0) ≤ C at h₂
    have h₃ : 0 ≤ 1 / (C * max 2 x) := by
      have : (0 : ℝ) ≤ max 2 x := zero_le_two.trans (le_max_left _ _)
      positivity
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [h₁, h₃, hC], by linarith only [h₁, h₂, h₃, hC]⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (⟨by linarith only [hK₁], le_rfl⟩ : K ∈ Icc (-(1 / 4 : ℝ)) K) hκ
  have e (x : ℝ) : S (0, x, (m : Space)) = Gc (θ, x, (m : Space)) := by
    change Gc ((0 : ℝ) • rate + θ, x, (m : Space)) = _
    rw [zero_smul, zero_add]
  rw [e, e, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hC]))
  rw [abs_le]
  exact ⟨by linarith only [hκ.1], by linarith only [hκ.2, hK₁]⟩

include hs hα hL hK hscale in
/-- The bound (7.9): the phase of the glued seed is bounded by `20`, when the background is
normalized at `κ = 1`. -/
theorem RayGeomSeed.abs_base_le (hα₁ : α < 1) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hK₁ : 1 ≤ K)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hnorm : g (radialXi α L 1) = radialXi α L 1)
    (hξ : α * radialXi α L 1 ≤ 1) (hαK : α * (C * (K + 1)) ≤ 1) (θ : Angles) {y : Space}
    (hy : ‖y‖ ≤ 2) (hκ : -(1 / 4) ≤ graphNullRadius α L y) :
    |graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc (θ, y)| ≤ 20 := by
  rcases le_or_gt ‖y‖ (interiorSimilarityRadius α L K) with h | h
  · exact (hs.abs_base_core_le hα hL hK hscale hα₁ hK₁ hε hε₁ hnorm hξ θ h).trans (by norm_num)
  set rK := interiorSimilarityRadius α L K with hrK
  have hr₀ : 0 < rK := div_pos (by linarith only [hscale]) (by positivity)
  have hr₁ : rK < 1 := interiorSimilarityRadius_lt_one hα hL hK
  let m := sphereNormalize y
  let z : Space := rK • (m : Space)
  have hz : ‖z‖ = rK := by
    rw [norm_smul, Real.norm_of_nonneg hr₀.le, mem_sphere_zero_iff_norm.mp m.property, mul_one]
  have hzκ : (nullPlaneCoords (α * L) 1 ‖z‖).2 = K := by
    rw [hz]
    exact nullPlaneCoords_interiorSimilarityRadius hα hL hK
  have h₁ := hs.abs_base_core_le hα hL hK hscale hα₁ hK₁ hε hε₁ hnorm hξ θ hz.le
  rw [hs.base_outer hα hL hK hscale θ
    (Or.inr (hzκ.symm ▸ ⟨by linarith only [hK], by linarith only [hK]⟩)), hzκ,
    sphereNormalize_pos_smul m hr₀, hz] at h₁
  have hκK : (nullPlaneCoords (α * L) 1 ‖y‖).2 ≤ K := by
    change (1 - ‖y‖) / (α * L * (1 + ‖y‖)) ≤ K
    rw [hrK, interiorSimilarityRadius, div_lt_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  have h₂ := hs.abs_profile_sub_le hC hΛ hK₁ θ m ⟨hκ, hκK⟩
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hα.le).trans hαK
  rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα, mul_sub] at h₃
  rw [hs.base_outer hα hL hK hscale θ (Or.inl h)]
  have hlog {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.log (1 + r) ∧ Real.log (1 + r) ≤ r :=
    ⟨Real.log_nonneg (by linarith only [hr]),
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)⟩
  obtain ⟨a₁, a₂⟩ := hlog hr₀.le
  obtain ⟨a₃, a₄⟩ := hlog (norm_nonneg y)
  obtain ⟨b₁, b₂⟩ := abs_le.mp h₁
  obtain ⟨b₃, b₄⟩ := abs_le.mp h₃
  change α * Gc (θ, graphNullRadius α L y, (m : Space)) - _ ≤ 1 at b₄
  change -1 ≤ α * Gc (θ, graphNullRadius α L y, (m : Space)) - _ at b₃
  change |α * Gc (θ, graphNullRadius α L y, (m : Space)) + _| ≤ 20
  rw [abs_le]
  exact ⟨by linarith only [b₁, b₃, a₂, a₃, hr₁], by linarith only [b₂, b₄, a₁, a₄, hy]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) {base : E → ℝ} {corr : ℕ → E → ℝ}
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)

include hs hα hL hK hscale hf hbase in
/-- (7.8) for `κ > K`: the remaining time times the extremal null derivative of the phase of the
glued seed, in terms of the first jet of the base over a torus angle. -/
theorem glued_core_null_bound (hα₁ : α ≤ 1 / 1028) (hLK : L * K ≤ 1) (hε : 0 ≤ ε)
    {B : ℝ} (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B) (hεB : ε * B ≤ 1) (θ : Angles) {y : Space}
    (hy : K < graphNullRadius α L y) :
    let w := phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y)
    let p := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
    (1 - ⟪p, y⟫_ℝ + ‖p‖) / w ≤ 1100 / (L * K) := by
  intro w p
  have hLK₀ : 0 < L * K := mul_pos hL hK
  have hB₀ : 0 ≤ B := (pow_nonneg hε n).trans hB
  have hyr : ‖y‖ < interiorSimilarityRadius α L K := by
    change K < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) at hy
    rw [lt_div_iff₀ (by positivity)] at hy
    rw [interiorSimilarityRadius, lt_div_iff₀ (by positivity)]
    linarith only [hy]
  have hy₁ : ‖y‖ < 1 := hyr.trans (interiorSimilarityRadius_lt_one hα hL hK)
  have hρ : α * (L * K) ≤ 1 - ‖y‖ := by
    rw [interiorSimilarityRadius, lt_div_iff₀ (by positivity)] at hyr
    have h := mul_nonneg (by positivity : 0 ≤ α * L * K) (norm_nonneg y)
    linarith only [hyr, h]
  have hr₂ : interiorSimilarityRadius α L K < interiorSimilarityRadius α L (K / 2) :=
    interiorSimilarityRadius_lt hα hL (half_pos hK) (half_lt_self hK)
  have hr₃ : interiorSimilarityRadius α L K < interiorSimilarityRadius α L (3 * K / 4) :=
    interiorSimilarityRadius_lt hα hL (by positivity) (by linarith only [hK])
  set e := α * ε / 2 * B with he
  have he₀ : 0 ≤ e := by positivity
  have heρ : e ≤ 1 / (L * K) * (1 - ‖y‖) := by
    have h₁ : e ≤ α := by
      have h := mul_le_mul_of_nonneg_left hεB hα.le
      rw [he]
      linarith only [h, hα]
    calc e ≤ α := h₁
      _ = 1 / (L * K) * (α * (L * K)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)
  have he₁ : e ≤ 1 / 2 := by
    have h₁ : α * (ε * B) ≤ α * 1 := mul_le_mul_of_nonneg_left hεB hα.le
    rw [he]
    linarith only [h₁, hα₁]
  have h1LK : 1 ≤ 1 / (L * K) := one_le_one_div hLK₀ hLK
  have hgoal (hw : |w - 1| ≤ e) (hp : 1 - ⟪p, y⟫_ℝ + ‖p‖ ≤ 514 / (L * K) + 2 + 2 * (1 / (L * K))) :
      (1 - ⟪p, y⟫_ℝ + ‖p‖) / w ≤ 1100 / (L * K) := by
    have hw' : 1 / 2 ≤ w := by linarith only [(abs_le.mp hw).1, he₁]
    rw [div_le_iff₀ (by linarith only [hw'])]
    have h₂ : 514 / (L * K) = 514 * (1 / (L * K)) := by ring
    have h₃ : 1100 / (L * K) = 1100 * (1 / (L * K)) := by ring
    have h₄ := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 1100 * (1 / (L * K)))
    rw [h₃]
    linarith only [hp, h₂, h₄, h1LK]
  obtain ⟨hψ, hslope, hgrad⟩ := glued_interior_jet_eq eG rate hf hbase hα hL hK hscale hs.matching
    (hyr.trans hr₂) θ
  rcases eq_or_ne y 0 with rfl | hy₀
  · have hα' : α * ε * B / 2 = e := by rw [he]; ring
    obtain ⟨h₁, h₂⟩ := glued_center_jet_le eG rate hf hbase hα hL hK hscale hε
      (hs.smooth.of_le (by simp)) hs.even hs.matching (B := B) (fun θ ↦ by
        have hz : similarityToHyperboloid (0 : Space) = 0 := smul_zero _
        have h := hs.ball_budget hB hBr θ (y := 0) (by
          rw [norm_zero]
          exact div_nonneg (by linarith only [hscale, mul_pos (mul_pos hα hL) hK]) (by positivity))
        dsimp only at h
        rw [hz] at h
        exact ⟨(contDiff_hyperboloidReferenceHeight hs.smooth hs.even).differentiable (by simp) _,
          h⟩) θ
    rw [hα'] at h₁ h₂
    refine hgoal ?_ ?_
    · have h₃ : w - 1 =
          fderiv ℝ (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, 0) (1, 0) := by
        change 1 + 1 * _ - 1 = _
        ring
      rw [h₃]
      exact h₂
    · rw [inner_zero_right, sub_zero]
      have h₃ : ‖p‖ ≤ 1 := h₁.trans (he₁.trans (by norm_num))
      have h₄ : 0 ≤ 514 / (L * K) := by positivity
      linarith only [h₃, h₄, h1LK]
  · obtain ⟨h₁, h₂, h₃⟩ := hs.ball_budget hB hBr θ (hyr.trans hr₃).le
    obtain ⟨V, O, hV₁, hV₂, hV₃, -, hO, hw⟩ := interior_jet_components hy₀ hy₁ hα.le hε hB₀
      (hs.smooth.of_le (by simp)) h₁ h₂ h₃ hψ
    have hdef := hs.deficit_core hα hα₁ hL hK hscale (norm_nonneg y) hyr.le
    have hv : deriv g (vanishCloseHyperbolic ‖y‖) ≤ 1 := by
      have h₆ := hs.speed_gap hα (hα₁.trans (by norm_num))
        (vanishCloseHyperbolic_nonneg (norm_nonneg y) hy₁)
      exact (pow_le_one_iff_of_nonneg h₆.1 two_ne_zero).1 (by linarith only [h₆.2, hα])
    refine hgoal ?_ ?_
    · change |phaseGraphSlope 1 _ _ - 1| ≤ e
      rw [hslope]
      exact hw
    · change 1 - ⟪gradient _ y, y⟫_ℝ + ‖gradient _ y‖ ≤ _
      rw [hgrad]
      exact core_null_algebra hy₀ hy₁ hV₁ hV₂ hV₃ hO hv hdef heρ

end NLW
