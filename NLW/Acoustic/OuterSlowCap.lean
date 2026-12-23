module

public import NLW.Acoustic.OuterSlowPoint
public import NLW.Acoustic.OuterSlowEntryWords
public import NLW.Acoustic.OuterSlowRetract
public import NLW.Acoustic.OuterSlowBackground
import NLW.Acoustic.OuterSlowGlue
public import NLW.Acoustic.OuterExactLocalize
import all NLW.Acoustic.OuterSlowHeight
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow reference in a cap of the net

(6.9) (Section 6.3) on the slow disks for the background read in a cap at a smooth retraction, as in
`outerExactComparison_of_pointBounds`. The comparison function agrees near the point with the
potential of Lemma 4.7. This file holds auxiliary lemmas only.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

variable {ε c₀ ℓ J J' a b : ℝ} {k : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ}

/-- The velocity of the comparison function at the fixed angle `θ`, in the slow time. -/
private noncomputable def readVelocity (ε c₀ : ℝ) (θ : Angles) (G : Phys → ℝ) (p : ℝ × Space) : ℝ :=
  2 * fderiv ℝ G (roundSlowPacketTime ε c₀ p.1, (θ, p.2)) (1, 0)

private theorem time_time (ε c₀ x : ℝ) :
    roundSlowPacketTime ε c₀ (roundSlowPacketTime ε c₀ x) = x := by
  unfold roundSlowPacketTime
  ring

/-- The radial derivative of the comparison function is half the slow velocity. -/
private theorem radial_eq (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P) {G : Phys → ℝ}
    {κ : ℝ} {θ : Angles} {y : UnitSphere} (hy : y ∈ D) (hG : Differentiable ℝ G)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, θ, (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    fderiv ℝ G (κ, (θ, (y : Space))) (1, 0) = V (roundSlowPacketTime ε c₀ κ, (y : Space)) / 2 := by
  have h₁ : HasDerivAt (fun x ↦ G (x, (θ, (y : Space)))) (fderiv ℝ G (κ, (θ, (y : Space))) (1, 0)) κ :=
    (hG _).hasFDerivAt.comp_hasDerivAt κ ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ _))
  have hc : Continuous (roundSlowPacketTime ε c₀) := by
    unfold roundSlowPacketTime
    fun_prop
  have hn : roundSlowPacketTime ε c₀ ⁻¹' Icc a b ∈ 𝓝 κ :=
    hc.continuousAt.preimage_mem_nhds (Icc_mem_nhds hκ.1 hκ.2)
  have h₂ := (h.radial_equation (Ioo_subset_Icc_self hκ) hy).1.hasDerivAt hn
  have hev : (fun x ↦ G (x, (θ, (y : Space)))) =ᶠ[𝓝 κ]
      fun x ↦ P (roundSlowPacketTime ε c₀ x, (y : Space)) := by
    have hcc : ContinuousAt (fun x : ℝ ↦ ((x, (θ, (y : Space))) : Phys)) κ := by fun_prop
    exact (hcc.eventually he).mono fun x hx ↦ hx (mem_sphere_zero_iff_norm.mp y.2)
  exact h₁.unique (h₂.congr_of_eventuallyEq hev)

private theorem hasDerivAt_radial {G : Phys → ℝ} (hG : ContDiff ℝ ∞ G) (κ : ℝ) (x : E) :
    HasDerivAt (fun r ↦ fderiv ℝ G (r, x) (1, 0)) (fderiv ℝ (fderiv ℝ G) (κ, x) (1, 0) (1, 0)) κ := by
  have h₁ := ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (κ, x)).hasFDerivAt
  have h₂ := (h₁.comp_hasDerivAt κ ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ x))).hasFDerivAt
  have h₃ := (h₁.comp_hasDerivAt κ ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ x)))
  exact (h₃.clm_apply (hasDerivAt_const κ ((1, 0) : Phys))).congr_deriv (by simp)

/-- The second radial derivative of the comparison function does not depend on the angles. -/
private theorem second_eq (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P) {G : Phys → ℝ}
    {κ : ℝ} {θ θ' : Angles} {y : UnitSphere} (hy : y ∈ D) (hG : ContDiff ℝ ∞ G)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, θ, (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2))
    (he' : ∀ᶠ q : Phys in 𝓝 (κ, θ', (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    fderiv ℝ (fderiv ℝ G) (κ, (θ, (y : Space))) (1, 0) (1, 0) =
      fderiv ℝ (fderiv ℝ G) (κ, (θ', (y : Space))) (1, 0) (1, 0) := by
  have hc : Continuous (roundSlowPacketTime ε c₀) := by
    unfold roundSlowPacketTime
    fun_prop
  have hn : ∀ᶠ r in 𝓝 κ, roundSlowPacketTime ε c₀ r ∈ Ioo a b :=
    hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hκ)
  have key {η : Angles} (hη : ∀ᶠ q : Phys in 𝓝 (κ, η, (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
      (fun r ↦ fderiv ℝ G (r, (η, (y : Space))) (1, 0)) =ᶠ[𝓝 κ]
        fun r ↦ V (roundSlowPacketTime ε c₀ r, (y : Space)) / 2 := by
    have hcc : ContinuousAt (fun x : ℝ ↦ ((x, (η, (y : Space))) : Phys)) κ := by fun_prop
    filter_upwards [hn, hcc.eventually hη.eventually_nhds] with r hr hr'
    exact radial_eq h hy (hG.differentiable (by simp)) hr hr'
  exact (hasDerivAt_radial hG κ _).unique
    ((hasDerivAt_radial hG κ _).congr_of_eventuallyEq ((key he).trans (key he').symm))

/-- The velocity, its radial derivative and the residual of the model equation, read from the
cap background at a point near which the comparison function is the slow potential. -/
private theorem background_read (h : OuterSlowSolution ε c₀ ℓ (ε * J') a b k D Ri Gi V P)
    (hk : 1 ≤ k) (hD : IsOpen D) (Ω : Angles) {height G : Phys → ℝ} (hG : ContDiff ℝ ∞ G)
    {pole : UnitSphere} {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (θ : Angles) (z : ℝ × E) (hcap : (ρ z.2.2 : Space) ∈ acousticSphericalCap pole r)
    (hy : ρ z.2.2 ∈ D)
    (hκ : roundSlowPacketTime ε c₀ (height (z.1, z.2.1, (ρ z.2.2 : Space))) ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (height (z.1, z.2.1, (ρ z.2.2 : Space)), z.2.1, (ρ z.2.2 : Space)),
      ‖q.2.2‖ = 1 → G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2))
    (he' : ∀ᶠ q : Phys in 𝓝 (height (z.1, z.2.1, (ρ z.2.2 : Space)), θ, (ρ z.2.2 : Space)),
      ‖q.2.2‖ = 1 → G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    let B := outerExactCapBackground .outgoing ε J' Ω height G pole ρ z
    let v := fun p : ℝ × Space ↦ readVelocity ε c₀ θ G (p.1, (ρ p.2 : Space))
    let σ := z.1 + (1 + ε ^ 2 * c₀ - z.1 - B.1.1.1.2)
    σ = roundSlowPacketTime ε c₀ (height (z.1, z.2.1, (ρ z.2.2 : Space))) ∧
      B.2.1.1.1 = v (σ, z.2.2) ∧ B.2.1.2 0 = -fderiv ℝ v (σ, z.2.2) (1, 0) ∧
      outerSlowModelEntry (ε ^ 2 * ℓ) B = 0 := by
  intro B v σ
  set κ := height (z.1, z.2.1, (ρ z.2.2 : Space)) with hκdef
  have hσ : σ = roundSlowPacketTime ε c₀ κ := by
    change z.1 + (1 + ε ^ 2 * c₀ - z.1 - κ) = 1 + ε ^ 2 * c₀ - κ
    ring
  obtain ⟨h₁, h₂, -⟩ := h.capBackground_modelRhs hk hD rfl .outgoing Ω (height := height) (G := G)
    (pole := pole) hcap hy hκ (hG.contDiffAt.of_le (by simp)) he
  have hback : roundSlowPacketTime ε c₀ σ = κ := by rw [hσ, time_time]
  refine ⟨hσ, ?_, ?_, ?_⟩
  · refine h₂.trans ?_
    change _ = 2 * fderiv ℝ G (roundSlowPacketTime ε c₀ σ, (θ, (ρ z.2.2 : Space))) (1, 0)
    rw [hback, radial_eq h hy (hG.differentiable (by simp)) hκ he']
    ring
  · have h₃ : B.2.1.2 0 = 2 * fderiv ℝ (fderiv ℝ G) (κ, (z.2.1, (ρ z.2.2 : Space))) (1, 0) (1, 0) := by
      change 2 * acousticPhysicalProfileHessian ε J' Ω G (κ, (z.2.1, (ρ z.2.2 : Space)))
        ((1, 0), 0) ((1, 0), 0) = _
      simp [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric,
        acousticPhysicalAngularProjection, acousticPhysicalProfileDirections]
      rfl
    have hv : HasDerivAt (fun s ↦ v (s, z.2.2))
        (-(2 * fderiv ℝ (fderiv ℝ G) (κ, (θ, (ρ z.2.2 : Space))) (1, 0) (1, 0))) σ := by
      have h₄ := hasDerivAt_radial hG (roundSlowPacketTime ε c₀ σ) (θ, (ρ z.2.2 : Space))
      have h₅ : HasDerivAt (roundSlowPacketTime ε c₀) (-1) σ :=
        (hasDerivAt_id σ).const_sub (1 + ε ^ 2 * c₀)
      refine ((h₄.comp σ h₅).const_mul 2).congr_deriv ?_
      rw [hback]
      ring
    have hvs : ContDiff ℝ ∞ v := by
      have h₆ : ContDiff ℝ ∞ (fun p : ℝ × Space ↦
          ((roundSlowPacketTime ε c₀ p.1, (θ, (ρ p.2 : Space))) : Phys)) :=
        (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.prodMk (hρ.comp contDiff_snd))
      exact contDiff_const.mul (((hG.fderiv_right (m := ∞) (by simp)).comp h₆).clm_apply contDiff_const)
    have h₈ : HasDerivAt (fun s : ℝ ↦ (s, z.2.2)) ((1 : ℝ), (0 : Space)) σ :=
      (hasDerivAt_id σ).prodMk (hasDerivAt_const σ z.2.2)
    have hf : HasFDerivAt v (fderiv ℝ v (σ, z.2.2)) (σ, z.2.2) :=
      (hvs.differentiable (by simp) (σ, z.2.2)).hasFDerivAt
    have h₇ := hf.comp_hasDerivAt σ h₈
    rw [h₃, h₇.unique hv, neg_neg, second_eq h hy hG hκ he he']
  · rw [ScaledAcousticJet.modelRhs] at h₁
    rw [outerSlowModelEntry, outerSlowTimeEntry]
    refine Eq.trans ?_ h₁
    simp only [acousticOuterJet, ScaledAcousticJet.lapG, zero_mul, add_zero]
    change _ = B.2.1.2 1 + (B.1.1.1.2 - 1 / B.2.1.1.1) * B.2.1.2 0 +
      (B.2.1.2 7 + B.2.1.2 9) / 2 + 2 * (ε ^ 2 * ℓ)
    ring

private theorem contDiff_readVelocity (ε c₀ : ℝ) (θ : Angles) {G : Phys → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (readVelocity ε c₀ θ G) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ ((roundSlowPacketTime ε c₀ p.1, (θ, p.2)) : Phys)) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  exact contDiff_const.mul (((hG.fderiv_right (m := ∞) (by simp)).comp h).clm_apply contDiff_const)

/-- The mixed bounds of Lemma 4.7 for the velocity of the comparison function. -/
private theorem mixedAt_readVelocity {Γ C₀ R₀ : ℝ} {n : ℕ}
    (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C₀ R₀ J a b n D V P) (hD : IsOpen D) {G : Phys → ℝ}
    (hG : ContDiff ℝ ∞ G) {κ : ℝ} {θ : Angles} {y : UnitSphere} (hy : y ∈ D)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b)
    (he : ∀ᶠ q : Phys in 𝓝 (κ, θ, (y : Space)), ‖q.2.2‖ = 1 →
      G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
    readVelocity ε c₀ θ G (roundSlowPacketTime ε c₀ κ, (y : Space)) =
        V (roundSlowPacketTime ε c₀ κ, (y : Space)) ∧
      OuterSlowMixedAt ε C₀ J n (readVelocity ε c₀ θ G) (roundSlowPacketTime ε c₀ κ) y := by
  set s := roundSlowPacketTime ε c₀ κ with hs
  have hc : Continuous (roundSlowPacketTime ε c₀) := by
    unfold roundSlowPacketTime
    fun_prop
  have hread {s' : ℝ} {y' : UnitSphere} (hs' : s' ∈ Ioo a b) (hy' : y' ∈ D)
      (he' : ∀ᶠ q : Phys in 𝓝 (roundSlowPacketTime ε c₀ s', θ, (y' : Space)), ‖q.2.2‖ = 1 →
        G q = P (roundSlowPacketTime ε c₀ q.1, q.2.2)) :
      readVelocity ε c₀ θ G (s', (y' : Space)) = V (s', (y' : Space)) := by
    have h₁ := radial_eq h hy' (hG.differentiable (by simp)) (by rwa [time_time]) he'
    change 2 * fderiv ℝ G _ _ = _
    rw [h₁, time_time]
    ring
  have hbase : ((roundSlowPacketTime ε c₀ s, θ, (y : Space)) : Phys) = (κ, θ, (y : Space)) := by
    rw [hs, time_time]
  have hcont : ContinuousAt (fun p : ℝ × UnitSphere ↦
      ((roundSlowPacketTime ε c₀ p.1, θ, (p.2 : Space)) : Phys)) (s, y) :=
    ((hc.comp continuous_fst).prodMk (continuous_const.prodMk
      (continuous_subtypeVal.comp continuous_snd))).continuousAt
  have hev : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (s, y),
      readVelocity ε c₀ θ G (p.1, (p.2 : Space)) = V (p.1, (p.2 : Space)) := by
    have h₁ : ∀ᶠ p : ℝ × UnitSphere in 𝓝 (s, y), p ∈ Ioo a b ×ˢ D :=
      (isOpen_Ioo.prod hD).mem_nhds ⟨hκ, hy⟩
    have h₂ := hcont.eventually (hbase ▸ he.eventually_nhds)
    filter_upwards [h₁, h₂] with p hp hp' using hread hp.1 hp.2 hp'
  refine ⟨hev.self_of_nhds, fun j w hw₀ hw ↦ ?_⟩
  have h₁ := hb.mixed_le j w hw₀ hw s (Ioo_subset_Icc_self hκ) y hy
  have h₂ : (fun t ↦ scaledSphereWord J w (fun z ↦ readVelocity ε c₀ θ G (t, (z : Space))) y) =ᶠ[𝓝 s]
      fun t ↦ scaledSphereWord J w (fun z ↦ V (t, (z : Space))) y := by
    filter_upwards [hev.curry_nhds] with t ht using (scaledSphereWord_congr_nhds ht J w).eq_of_nhds
  have h₃ : iteratedDerivWithin j (fun t ↦ scaledSphereWord J w (fun z ↦ V (t, (z : Space))) y)
      (Icc a b) s = iteratedDeriv j
        (fun t ↦ scaledSphereWord J w (fun z ↦ V (t, (z : Space))) y) s := by
    have hset : Icc a b =ᶠ[𝓝 s] (univ : Set ℝ) :=
      Filter.eventuallyEqSet_univ.mpr (Icc_mem_nhds hκ.1 hκ.2)
    rw [iteratedDerivWithin, iteratedFDerivWithin_congr_set hset, iteratedFDerivWithin_univ]
    rfl
  rw [(h₂.iteratedDeriv_eq j), ← h₃]
  exact h₁

end NLW
