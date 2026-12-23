module

public import NLW.Radial.WaveActualCoefficientPoint
public import NLW.Radial.WaveActualCoefficientNormalize
public import NLW.Acoustic.SeedTaperCover

import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tapered layer potential in the large coefficient

Corollary 4.4 and Section 6.1. The tapered layer potential is given in each chart of an atlas as a
function of the scaled null coordinate, the chart position and the translated angles, with
derivatives of order `ε⁴`. These bounds give the bounds `WaveActualLayer` in the variables `(x, R y,
θ)` of the sphere.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

/-- The chart coordinates `((x, y), θ + M^t y / ε)` as a linear function of `(x, R y, θ)`. -/
private noncomputable def chart (p : UnitSphere) (μ ε : ℝ) : InwardSpherePoint →L[ℝ] Lift :=
  let x : InwardSpherePoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))
  let Y : InwardSpherePoint →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let θ : InwardSpherePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  (x.prod (ε • (frameProjectionCLM p).comp Y)).prod (θ + μ • (frameProjectionCLM p).comp Y)

private theorem chart_apply (p : UnitSphere) (μ ε : ℝ) (w : InwardSpherePoint) :
    chart p μ ε w = ((w.1, ε • frameProjection p w.2.1), w.2.2 + μ • frameProjection p w.2.1) := rfl

private theorem norm_chart_le (p : UnitSphere) (μ : ℝ) {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖chart p μ ε‖ ≤ 1 + |μ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hx : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hθ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
  have hY : ‖frameProjection p w.2.1‖ ≤ ‖w‖ := by
    rw [← frameProjectionCLM_apply]
    exact ((frameProjectionCLM p).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_frameProjectionCLM_le_one p)).trans ((norm_fst_le w.2).trans (norm_snd_le w)))
  have h₀ : ‖w‖ ≤ (1 + |μ|) * ‖w‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg μ))
  have h₁ : ‖ε • frameProjection p w.2.1‖ ≤ (1 + |μ|) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hε).trans (hY.trans h₀)
  rw [chart_apply]
  refine max_le (max_le (hx.trans h₀) h₁) ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add hθ (mul_le_mul_of_nonneg_left hY (abs_nonneg _))

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

private theorem coverChart_eq {k : K} {R : ℝ} (hR : R * A.eps (A.base k) = A.radius (A.base k))
    (w : InwardSpherePoint) :
    A.coverChart k (waveActualCover (A.eps (A.base k)) R w) =
      chart (A.center k) A.shear (A.eps (A.base k)) (waveActualProject R w) := by
  have hε := (A.eps_pos (A.base k)).ne'
  set ε := A.eps (A.base k)
  set n : Space := (sphereNormalize (R⁻¹ • w.2.1) : Space)
  have h₁ (c : ℝ) : frameProjection (A.center k) (c • n) = c • frameProjection (A.center k) n := by
    rw [← frameProjectionCLM_apply, map_smul, frameProjectionCLM_apply]
  have h₂ : A.coverPosition k (R⁻¹ • w.2.1) = ε • frameProjection (A.center k) (R • n) := by
    change frameProjection (A.center k) (A.radius (A.base k) • n) = _
    rw [← hR, h₁, h₁, smul_smul, mul_comm R]
  rw [chart_apply]
  change (((waveActualKappa ε w - 1) / ε, A.coverPosition k (R⁻¹ • w.2.1)),
    w.2.2 + (A.shear / ε) • A.coverPosition k (R⁻¹ • w.2.1)) = _
  rw [h₂, smul_smul, div_mul_cancel₀ _ hε]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change (1 + ε * w.1 - 1) / ε = w.1
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε]

/-- The bounds of a layer potential from its bounds in the charts of an atlas. In the chart `k` the
potential of the parameter `i` is a function `F k` of the scaled null coordinate, the chart position
and the translated angles, and the derivatives of `F k` of order at most `m` are at most `c ε⁴`. The
constant `C` depends on `m` and the coefficient of the translation of the angles only. -/
theorem exists_waveActualLayer_of_charts (m : ℕ) (μ : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ {ι K : Type*} (A : SeedTaperAtlas ι K), A.shear = μ → ∀ {F : K → Lift → ℝ} {c : ℝ}, 0 ≤ c →
      (∀ k, ∀ p : Lift, p.1.2 ∈ A.disk k → ContDiffAt ℝ ∞ (F k) p ∧
        LayerMovingJetLE m p (F k) (c * A.eps (A.base k) ^ 4)) →
      ∀ {Q : ι → Cover → ℝ}, (∀ k (θ : Angles) (κ : ℝ) (v : UnitSphere),
        A.radius (A.base k) • (v : Space) ∈
          frameChartHemisphere (A.center k) (A.radius (A.base k)) →
        frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k →
          Q (A.base k) =ᶠ[𝓝 (θ, κ, (v : Space))] F k ∘ A.coverChart k) →
      ∀ i {R K' : ℝ}, 1 ≤ R → R * A.eps i = A.radius i →
        (∀ θ κ (y : UnitSphere), Q i (θ + (2 * Real.pi, 0), κ, y) = Q i (θ, κ, y)) →
        (∀ θ κ (y : UnitSphere), Q i (θ + (0, 2 * Real.pi), κ, y) = Q i (θ, κ, y)) →
        WaveActualLayer m (C * c) (A.eps i) R K' (Q i) := by
  obtain ⟨C, hC, h⟩ := exists_waveActualJet_comp_project m
  refine ⟨C * (1 + |μ|) ^ m, by positivity, ?_⟩
  intro ι K A hμ F c hc hF Q hQ i R K' hR hRi h₁ h₂
  refine ⟨h₁, h₂, fun w hw _ _ => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let v : UnitSphere := ⟨R⁻¹ • w.2.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, hw, norm_inv, Real.norm_of_nonneg hR₀.le,
      inv_mul_cancel₀ hR₀.ne']⟩
  obtain ⟨k, rfl, hv, hvd⟩ := A.cover i v
  have hε : |A.eps (A.base k)| ≤ 1 := by
    rw [abs_of_pos (A.eps_pos _)]
    exact A.eps_le_one _
  have hpt : waveActualProject R w = w := by
    have h₃ : (sphereNormalize (R⁻¹ • w.2.1) : Space) = R⁻¹ • w.2.1 :=
      congrArg Subtype.val (sphereNormalize_coe v)
    rw [waveActualProject, h₃, smul_inv_smul₀ hR₀.ne']
  have hcov : waveActualCover (A.eps (A.base k)) R w =
      (w.2.2, waveActualKappa (A.eps (A.base k)) w, (v : Space)) := rfl
  have hmem : (chart (A.center k) A.shear (A.eps (A.base k)) w).1.2 ∈ A.disk k := by
    have h₃ := congrArg (fun q : Lift => q.1.2) (coverChart_eq A hRi w)
    rw [hpt] at h₃
    change A.coverPosition k (R⁻¹ • w.2.1) = _ at h₃
    rw [← h₃]
    change frameProjection _ (_ • (sphereNormalize (v : Space) : Space)) ∈ _
    rwa [sphereNormalize_coe]
  have h₄ : WaveActualJet m (F k) (chart (A.center k) A.shear (A.eps (A.base k)) w + 0)
      (c * A.eps (A.base k) ^ 4) := by
    rw [add_zero]
    refine ⟨?_, (hF k _ hmem).2⟩
    have h₅ : ∀ᶠ p : Lift in 𝓝 (chart (A.center k) A.shear (A.eps (A.base k)) w),
        p.1.2 ∈ A.disk k :=
      (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hmem)
    exact h₅.mono fun p hp => (hF k p hp).1
  have h₅ : WaveActualJet m (fun w => F k (chart (A.center k) A.shear (A.eps (A.base k)) w)) w
      ((1 + |μ|) ^ m * (c * A.eps (A.base k) ^ 4)) := by
    refine h₄.comp_affine (le_add_of_nonneg_right (abs_nonneg μ))
      (hμ ▸ norm_chart_le (A.center k) A.shear hε) (Eventually.of_forall fun u =>
        congrArg (F k) (add_zero _).symm)
  have h₆ := h hR hw h₅
  refine (h₆.congr ?_).mono (le_of_eq (by ring))
  have hcont : ContinuousAt (waveActualCover (A.eps (A.base k)) R) w := by
    unfold waveActualCover waveActualKappa
    fun_prop
  filter_upwards [hcont.eventually
    (hcov ▸ hQ k w.2.2 (waveActualKappa (A.eps (A.base k)) w) v hv hvd)] with u hu
  rw [hu, Function.comp_apply, coverChart_eq A hRi]

private theorem scaledLift_periodic {A : SeedTaperAtlas ι K} {B S : K → Lift → ℝ}
    (hB : SeedTaperReg A.toSeedTaperWindow B) (hS : SeedTaperReg A.toSeedTaperWindow S)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} {p : Lift}
    (hp : p.1.2 ∈ A.disk k) :
    A.scaledLift B S k (p.1, p.2 + (2 * Real.pi, 0)) = A.scaledLift B S k p ∧
      A.scaledLift B S k (p.1, p.2 + (0, 2 * Real.pi)) = A.scaledLift B S k p := by
  have h₁ {F : K → Lift → ℝ} (hF : SeedTaperReg A.toSeedTaperWindow F) {r : ℝ}
      (hr : r ∈ Ioo (A.lo k) A.hi) :
      F k ((r, p.1.2), p.2 + (2 * Real.pi, 0)) = F k ((r, p.1.2), p.2) ∧
        F k ((r, p.1.2), p.2 + (0, 2 * Real.pi)) = F k ((r, p.1.2), p.2) := by
    constructor
    · rw [show p.2 + (2 * Real.pi, 0) = (p.2.1 + 2 * Real.pi, p.2.2) from Prod.ext rfl (add_zero _)]
      exact hF.per₁ k (r, p.1.2) ⟨hr, hp⟩ p.2.2 p.2.1
    · rw [show p.2 + (0, 2 * Real.pi) = (p.2.1, p.2.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
      exact hF.per₂ k (r, p.1.2) ⟨hr, hp⟩ p.2.1 p.2.2
  constructor
  · exact seedTaperLift_congr (fun r hr => (h₁ hB hr).1) (fun r hr => (h₁ hS hr).1)
      (SeedTaperAtlas.strictAntiOn_line hB hneg (p := (p.1, p.2 + (2 * Real.pi, 0))) hp).injOn _
  · exact seedTaperLift_congr (fun r hr => (h₁ hB hr).2) (fun r hr => (h₁ hS hr).2)
      (SeedTaperAtlas.strictAntiOn_line hB hneg (p := (p.1, p.2 + (0, 2 * Real.pi))) hp).injOn _

/-- Corollary 4.4 and Section 6.1: a function `Q` on the cover which is in every chart the lift of a
family `S` from the graphs `κ = B` satisfies `WaveActualLayer`, if the derivatives of the lifts
through order `m` are at most `c ε⁴`. The families are periodic in the angles and smooth on the
charts (`SeedTaperReg`), and the graphs are strictly decreasing in the radius. The bounds of the
lifts and the chart identity are those of `SeedTaperTraces.exists_interior_approximation`;
`SeedTaperReg` of `B`, `S` and the decrease of the graphs are supplied by `height_good`,
`trace_good`, `seedPot_good` and `height_neg` (as used in `WaveActualCoefficientTransition`). -/
theorem exists_waveActualLayer_of_seedTaper (m : ℕ) (μ : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ {ι K : Type*} (A : SeedTaperAtlas ι K), A.shear = μ → ∀ {B S : K → Lift → ℝ},
      SeedTaperReg A.toSeedTaperWindow B → SeedTaperReg A.toSeedTaperWindow S →
      (∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) → ∀ {c : ℝ}, 0 ≤ c →
      (∀ k, ∀ p : Lift, p.1.2 ∈ A.disk k → ContDiffAt ℝ ∞ (A.scaledLift B S k) p ∧
        LayerMovingJetLE m p (A.scaledLift B S k) (c * A.eps (A.base k) ^ 4)) →
      ∀ {Q : ι → Cover → ℝ}, (∀ k (θ : Angles) (κ : ℝ) (v : UnitSphere),
        A.radius (A.base k) • (v : Space) ∈
          frameChartHemisphere (A.center k) (A.radius (A.base k)) →
        frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k →
          Q (A.base k) =ᶠ[𝓝 (θ, κ, (v : Space))] A.scaledLift B S k ∘ A.coverChart k) →
      ∀ i {R K' : ℝ}, 1 ≤ R → R * A.eps i = A.radius i →
        WaveActualLayer m (C * c) (A.eps i) R K' (Q i) := by
  obtain ⟨C, hC, h⟩ := exists_waveActualLayer_of_charts m μ
  refine ⟨C, hC, fun {ι K} A hμ {B S} hB hS hneg {c} hc hF {Q} hQ i {R K'} hR hRi => ?_⟩
  have hper (θ : Angles) (κ : ℝ) (y : UnitSphere) :
      Q i (θ + (2 * Real.pi, 0), κ, y) = Q i (θ, κ, y) ∧
        Q i (θ + (0, 2 * Real.pi), κ, y) = Q i (θ, κ, y) := by
    obtain ⟨k, rfl, hv, hvd⟩ := A.cover i y
    have h₁ (θ : Angles) : Q (A.base k) (θ, κ, (y : Space)) =
        A.scaledLift B S k (A.coverChart k (θ, κ, (y : Space))) := (hQ k θ κ y hv hvd).self_of_nhds
    have h₂ (θ' : Angles) : A.coverChart k (θ + θ', κ, (y : Space)) =
        ((A.coverChart k (θ, κ, (y : Space))).1, (A.coverChart k (θ, κ, (y : Space))).2 + θ') :=
      Prod.ext rfl (add_right_comm _ _ _)
    have hp : (A.coverChart k (θ, κ, (y : Space))).1.2 ∈ A.disk k := by
      change frameProjection _ (_ • (sphereNormalize (y : Space) : Space)) ∈ _
      rwa [sphereNormalize_coe]
    rw [h₁, h₁, h₁, h₂, h₂]
    exact scaledLift_periodic hB hS hneg hp
  exact h A hμ hc hF hQ i hR hRi (fun θ κ y => (hper θ κ y).1) fun θ κ y => (hper θ κ y).2

end NLW
