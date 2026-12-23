module

public import NLW.Acoustic.OuterSlowStartSmall
public import NLW.Acoustic.OuterOverlapQuietTraces
public import NLW.Acoustic.OuterOverlapQuietFamilies
import NLW.Acoustic.OuterSlowStartTorus
import all NLW.Acoustic.OuterExactQuietCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition approximation away from the packets

Proposition 4.3(iv). At the directions with chord distance at least `(d / 10 + 3) / radius` from all
packets, the comparison potential of the transition and its velocity on a graph `s = ε² r` are equal
to their means over the angles up to `ε ^ n`, if the residual of the layer equation has at least the
order `n + 1`, under the hypotheses of `exists_outerOverlap_quiet`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily SeedTaperAtlas

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint

/-- A flat family differs from its mean over the angles by at most a constant times `ε ^ a`, for radii
`r ≥ 0` of the window. -/
private theorem exists_sub_mean_le {ι K K' : Type*} {A : SeedTaperAtlas ι K} {W : SeedTaperWindow K'} {j : K' → K}
    {F : K → Lift → ℝ} {a : ℕ} (hF : OuterOverlapSubFlat A W j a F) : ∃ C ≥ (0 : ℝ), ∀ k, ∀ q ∈ W.dom k, 0 ≤ q.1.1 →
      |F (j k) q - seedTaperMean F (j k) q| ≤ C * A.eps (A.base (j k)) ^ a := by
  obtain ⟨C, hC, b, hb⟩ := (OuterOverlapFlat.sub_mean A.time_pos hF 0).exists_abs_le
  refine ⟨C * (1 + W.hi) ^ b, mul_nonneg hC (pow_nonneg (by linarith only [W.hi_pos]) _), fun k q hq hq₀ ↦ ?_⟩
  have hε := pow_pos (A.eps_pos (A.base (j k))) a
  have h₁ := hb k q hq
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε, mul_comm] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (W.one_le_wt hq)) ?_ b) hC) hε.le)
  unfold SeedTaperWindow.wt
  linarith only [hq₀]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r₀ : ℕ}

/-- Proposition 4.3(iv), for a history `H` with `d > 0`, `L₀ > 0`, traces `T` with its inward
potential, outgoing primitive, charge and velocity, and a relative velocity `w` with residual of
order `J ≥ n + 1`. For `0 < r < hi - 5 / 2` there is a bound for `ε`, which depends on all of these.
Below it, at every direction `y` with chord distance at least `(d / 10 + 3) / radius` from all
packets, the comparison potential of the transition and twice its height derivative differ on the
graph `s = ε² r` from their means over the angles by at most `ε ^ n`. The height is smooth and
periodic and, over the sphere for `0 < r < hi - 5 / 2`, equal to the graph height with some
correction `e`. -/
theorem exists_outerOverlap_quiet (H : SeedTaperHistory hN hΛ aStar d r₀) (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar)
    {T : SeedTaperTraces H.family.atlas} (hT : T.inward = H.potential) (hTr : H.OuterExactQuietTraces T 0) {M hi ε₀ : ℝ}
    {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {n J : ℕ} (hJ : n + 1 ≤ J)
    (hres : ∃ G, (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good G ∧
      ∀ k, ∀ q ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).dom k,
        hs.coeff.res w k q = H.family.atlas.eps (H.family.atlas.base k.1) ^ J * G k q)
    {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : r ∈ Ioo 0 (hi - 5 / 2)) : ∃ ε₁ > (0 : ℝ),
    ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
      AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
          (i.1.eps ^ 2 * r, θ, (y : Space))) →
      ∀ y : UnitSphere, (∀ c q, q ∈ (H.packet i.1).packets c → (d / 10 + 3) / i.1.radius ≤ dist y q) →
        OuterSlowStartQuietAt i.1.eps (i.1.eps ^ 2 * r) n height (H.seedInnerReference hs hw i) y := by
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  obtain ⟨δ, hδ, hflat⟩ := H.exists_outerOverlap_traceFlat hd hℓ
  obtain ⟨h, hone⟩ := hflat T hT hTr
  have hwf := h.layer hs hw hres
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_sub_mean_le (h.outerSlowStartPot hs hwf (hone J))
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_sub_mean_le (h.outerChartVel hs hwf)
  obtain ⟨ε₁, hε₁, hread⟩ := H.exists_outerSlowStart_read hℓ hT hTr.outgoing_eq hs hw hη
  obtain ⟨ε₂, hε₂, htorus⟩ := H.exists_outerSlowStart_torus hℓ hT hTr.outgoing_eq hs hw hη
  refine ⟨min (min ε₁ ε₂) (min δ (C₁ + C₂ + 1)⁻¹), by positivity, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq y hfar θ
  have hi₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hi₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hi₃ := hi'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₄ := hi'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := i.1.eps_pos
  have hεle : i.1.eps ≤ 1 := (H.scales i.1).eps_le_one
  -- A chart about the direction and a disk of the quiet window.
  obtain ⟨⟨u, κ⟩, hk₀, hhem, hdisk⟩ := H.family.atlas.cover i.1 y
  have hu : u = i.1 := hk₀
  subst hu
  let k₀ : H.family.ChartIndex := ⟨i.1, κ⟩
  obtain ⟨k₁, hk₁, hwin⟩ := exists_window (H := H) (k := k₀) hi₃ hhem hdisk hfar
  let k₂ : {k : H.family.OuterExactQuietIndex δ //
      H.family.atlas.eps (H.family.atlas.base (H.outerOverlapQuietChart δ k)) ≤ ε₀} := ⟨k₁, by
    change H.family.atlas.eps (H.family.atlas.base k₁.1.1) ≤ ε₀
    rw [hk₁]
    exact i.2⟩
  let k := outerOverlapLayerChart H.family.atlas (H.outerOverlapQuietChart δ) ε₀ k₂
  have hk : k.1 = k₀ := hk₁
  have hkb : 𝔸.base k = i := Subtype.ext (congrArg H.family.atlas.base hk)
  have hkε : 𝔸.eps (𝔸.base k) = i.1.eps := congrArg 𝔸.eps hkb
  have hhem' : i.1.radius • (y : Space) ∈ frameChartHemisphere (H.family.atlas.center k.1) i.1.radius := by
    rw [hk]
    exact hhem
  have hdisk' : frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space)) ∈ H.family.atlas.disk k.1 := by
    rw [hk]
    exact hdisk
  obtain ⟨hq₀, hP, hV⟩ := htorus i hi₂ hlink hh hhp heq k (congrArg H.family.atlas.base hk) y hhem' hdisk' r hr
  -- The point of the chart.
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hrad : 𝔸.radius (𝔸.base k) = i.1.radius := congrArg 𝔸.radius hkb
  have hpos : 𝔸.coverPosition k (y : Space) = frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space)) := by
    unfold SeedTaperAtlas.coverPosition
    rw [sphereNormalize_coe, hrad]
    rfl
  have hz : ((r, (θ, (y : Space))) : Phys) ∈ 𝔸.seedInnerDom k (Ioo 0 (hi - 5 / 2)) := by
    refine ⟨hr, norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero), ?_, ?_⟩
    · change 𝔸.radius (𝔸.base k) • (sphereNormalize (y : Space) : Space) ∈ frameChartHemisphere _ (𝔸.radius (𝔸.base k))
      rw [sphereNormalize_coe, hrad]
      exact hhem'
    · change 𝔸.coverPosition k (y : Space) ∈ _
      rw [hpos]
      exact hdisk'
  obtain ⟨hq, hP', hV'⟩ := hread i hi₁ hlink hh hhp heq k hkb θ y r hz
  let q := 𝔸.seedInnerChart k (r, (θ, (y : Space)))
  have hq₁ : q.1 = (r, frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space))) := Prod.ext rfl hpos
  have hqW : q ∈ (outerOverlapLayerWindow H.family.atlas (H.family.outerExactQuietWindow δ) (H.outerOverlapQuietChart δ)
      M hi ε₀ hM hhi hε₀).dom k₂ := by
    refine ⟨⟨hq.1.1, ?_⟩, mem_univ _⟩
    rw [hq₁]
    have h₁ := (hwin 0).1.2
    change frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space)) ∈
      (H.family.outerExactQuietWindow δ).disk k₁
    rw [hk]
    exact h₁
  have hmean (F : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ) : seedTaperMean F k q =
      seedTaperMean F k ((r, frameProjection (H.family.atlas.center k.1) (i.1.radius • (y : Space))), 0) := by
    unfold seedTaperMean
    rw [hq₁]
  have hsmall {C : ℝ} (hC : 0 ≤ C) (hCle : C ≤ C₁ + C₂) : C * i.1.eps ^ J ≤ i.1.eps ^ n := by
    have h₁ : i.1.eps * (C₁ + C₂ + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hi₄ (by positivity : 0 ≤ C₁ + C₂ + 1)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have h₂ : C * i.1.eps ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show C ≤ C₁ + C₂ + 1 by linarith only [hCle]) hε.le
      linarith only [this, h₁]
    calc C * i.1.eps ^ J ≤ C * i.1.eps ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hεle hJ) hC
      _ = (C * i.1.eps) * i.1.eps ^ n := by ring
      _ ≤ 1 * i.1.eps ^ n := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hε.le _)
      _ = _ := one_mul _
  have h₁ := hb₁ k₂ q hqW hr.1.le
  have h₂ := hb₂ k₂ q hqW hr.1.le
  change |T.outerSlowStartPot hs w k q - seedTaperMean (T.outerSlowStartPot hs w) k q| ≤ C₁ * 𝔸.eps (𝔸.base k) ^ J at h₁
  change |hs.graph.outerChartVel w k q - seedTaperMean (hs.graph.outerChartVel w) k q| ≤ C₂ * 𝔸.eps (𝔸.base k) ^ J at h₂
  rw [hkε, hmean] at h₁ h₂
  constructor
  · rw [hP', hP]
    exact h₁.trans (hsmall hC₁ (le_add_of_nonneg_right hC₂))
  · rw [hV', hV]
    exact h₂.trans (hsmall hC₂ (le_add_of_nonneg_left hC₁))

end SeedTaperHistory

end NLW
