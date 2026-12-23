module

public import NLW.Acoustic.SeedInnerClose
public import NLW.Acoustic.SeedInnerFinalLayer
public import NLW.Acoustic.OuterPhaseExpandJoinLayer
import NLW.Acoustic.OuterExactGerm
import NLW.Acoustic.OuterExactWords
import NLW.Radial.WaveActualCoefficientShell
import all NLW.Angular.InwardSpherePatch
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingSeedBase
import all NLW.Acoustic.GraphTrialSeedBackground
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The seed is close to the tapered inward potential

Sections 6.1 and 6.4. Over the sphere the phase of the seed is the tapered inward potential plus the
layer potential with its interior taper, plus `ε / 2` times the field in the ball. The layer
potential is small above its taper. So for `start < κ ≤ K` the phase is close to the tapered inward
potential in the sense of `OuterPhaseExpandClose`, under the hypotheses of
`exists_seedInnerFinal_seed_close`. The smallness of the field is one of them. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space
local notation "Slow" => Angles × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The words of a multiple of a function. -/
private theorem word_const_mul (J c : ℝ) (F : Phys → ℝ) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ c * F z) w = fun z ↦ c * dampingAmbientWord J F w z := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    funext z
    change fderiv ℝ (dampingAmbientWord J (fun z ↦ c * F z) w) z (dampingVelocity J l z) = _
    rw [ih]
    change fderiv ℝ (c • dampingAmbientWord J F w) z _ = _
    rw [fderiv_const_smul_field]
    rfl

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- The tapered inward potential with angles of period one is smooth at all points with `κ > start`,
for `ℓ > 0`. -/
theorem contDiffAt_seedInnerFinal_tapered (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) {κ : ℝ}
    (hκ : u.start < κ) (θ : Angles) (y : Space) :
    ContDiffAt ℝ ∞ (H.outerPhaseExpandTapered u) (κ, (θ, y)) := by
  have h₁ : ContDiffAt ℝ ∞ (H.slabPotential u) (κ, u.radius • y, (2 * Real.pi) • θ) := by
    refine (H.slabPotential_contDiffOn hℓ u).contDiffAt ?_
    have h₂ : {x : InwardSpherePoint | u.start < x.1} ∈ 𝓝 ((κ, u.radius • y, (2 * Real.pi) • θ) : InwardSpherePoint) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hκ
    exact Filter.mem_of_superset h₂ fun x hx ↦ ⟨le_of_lt hx, mem_univ _⟩
  exact ContDiffAt.comp (g := H.slabPotential u)
    (f := fun z : Phys ↦ ((z.1, u.radius • z.2.2, (2 * Real.pi) • z.2.1) : InwardSpherePoint)) _ h₁
      (contDiffAt_fst.prodMk ((contDiffAt_snd.snd.const_smul _).prodMk (contDiffAt_snd.fst.const_smul _)))

/-- Sections 6.1 and 6.4: the phase of the seed near a point over the sphere with `start < κ ≤ K`,
for small `ε`. If the field `R` in the ball is of class `C²` at the point in the variables of the
section, and its words through order two, with the rotations divided by the radius of the sphere,
are at most `ε^5`, then the phase is of class `C²` and close to the tapered inward potential.
Hypotheses: `ℓ > 0`, the gap of the traces is at most `D`, `hi > 3`, `ε₀ > 0` and `9 < M₁ / D`; the
radial background `g` is smooth, even, solves the radial equation and is normalized at `κ = 1`. -/
theorem exists_seedInnerFinal_seed_close (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) (hℓ : 0 < seedTaperEll N Λ aStar) {D M₁ : ℝ} (hD : 0 < D)
    (hM₁ : 0 < M₁) (hΓ : ∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) (hhi₃ : 3 < hi) (hpos : 0 < ε₀)
    (hl : 9 < M₁ / D) :
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g →
      (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
      g (radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1) = radialXi u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 1 →
      ∀ {R : Slow → ℝ} {κ : ℝ} {θ : Angles} {y : UnitSphere}, u.start < κ → κ ≤ radialCut u.eps →
        let f : Phys → ℝ := fun z ↦ R (dampingBallMap u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) z)
        ContDiffAt ℝ 2 f (κ, (θ, (y : Space))) →
        (∀ v : List MixedLetter, v.length ≤ 2 → |dampingAmbientWord u.radius f v (κ, (θ, (y : Space)))| ≤ u.eps ^ 5) →
        ContDiffAt ℝ 2 (dampingSeedPhase (H.seedInnerSeed hs hw M₁ u g R)) (κ, (θ, (y : Space))) ∧
          OuterPhaseExpandClose u.radius u.eps (dampingSeedPhase (H.seedInnerSeed hs hw M₁ u g R))
            (H.outerPhaseExpandTapered u) (κ, (θ, (y : Space))) := by
  obtain ⟨η₁, hη₁, hword⟩ := H.exists_seedInnerFinal_layer_word_le hs hw hD hM₁ hΓ hhi₃ hpos (l := 6)
    (by push_cast; linarith only [hl])
  obtain ⟨η₂, hη₂, hsmooth⟩ := hs.exists_seedSourceLayer_smooth hw hM₁ hhi₃ hpos
  obtain ⟨η₃, hη₃, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_radialCut_atTop.eventually (eventually_ge_atTop (12 : ℝ)))
  refine ⟨min (min η₁ η₂) (min η₃ (1 / 2)), by
    have : (0 : ℝ) < η₃ := hη₃
    positivity, ?_⟩
  intro u hu g hg hge hode hg₁ R κ θ y hκ hκK f hf hfw
  have hu₁ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₂ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu₃ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₄ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hK : 12 ≤ radialCut u.eps := hcut ⟨hε, hu₃⟩
  have hK₀ : 0 < radialCut u.eps := by linarith only [hK]
  have hκ₀ : 0 < κ := by linarith only [hκ, (H.start_mem u).1]
  have hy₁ : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hy : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero)
  let x : Phys := (κ, (θ, (y : Space)))
  let q : Phys → ℝ := fun z ↦ seedSourceCover (hs.seedSourceLayer hw M₁ u) (z.2.1, z.1, z.2.2)
  let E : Phys → ℝ := fun z ↦ q z + u.eps / 2 * f z
  let Φ : Phys → ℝ := dampingSeedPhase (H.seedInnerSeed hs hw M₁ u g R)
  have hGb := H.seedInner_background_eq hℓ u hg hge hode hg₁
  -- Smoothness of the pieces.
  have hnorm : ContDiffAt ℝ ∞ (fun z : Phys ↦ (((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space)) : Cover)) x := by
    refine (contDiffAt_snd.fst.const_smul (2 * Real.pi)).prodMk (contDiffAt_fst.prodMk ?_)
    exact ContDiffAt.comp (g := fun z : Space ↦ (sphereNormalize z : Space)) (f := fun z : Phys ↦ z.2.2) x
      (contDiffAt_sphereNormalize hy) contDiffAt_snd.snd
  have hnx : (((2 * Real.pi) • x.2.1, x.1, (sphereNormalize x.2.2 : Space)) : Cover) = ((2 * Real.pi) • θ, κ, (y : Space)) := by
    change (((2 * Real.pi) • θ, κ, (sphereNormalize (y : Space) : Space)) : Cover) = _
    rw [sphereNormalize_coe]
  have hlay := hsmooth u hu₂ ((2 * Real.pi) • θ) κ y
  have hq : ContDiffAt ℝ ∞ q x := by
    refine ContDiffAt.comp (g := hs.seedSourceLayer hw M₁ u) x ?_ hnorm
    rw [hnx]
    exact hlay.1.self_of_nhds
  have hsum : ContDiffAt ℝ ∞ (fun z : Phys ↦ seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u)) (z.2.1, z.1, z.2.2)) x := by
    refine ContDiffAt.comp (g := H.seedSourceSum u (hs.seedSourceLayer hw M₁ u)) x ?_ hnorm
    rw [hnx]
    exact H.seedSourceSum_contDiffAt hℓ hκ hlay.1.self_of_nhds
  have hE : ContDiffAt ℝ (2 : ℕ) E x := (hq.of_le (by simp)).add (contDiffAt_const.mul hf)
  have htap : ContDiffAt ℝ ∞ (H.outerPhaseExpandTapered u) x := H.contDiffAt_seedInnerFinal_tapered hℓ u hκ θ y
  have hramp : ContDiff ℝ ∞ (acousticRamp (radialCut u.eps / 4) (radialCut u.eps / 2)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hrad : ContDiffAt ℝ ∞ (H.radialPotential u) κ :=
    (H.radialPotential_contDiffOn hℓ u).contDiffAt (Ici_mem_nhds hκ)
  -- The phase with the background of the history.
  have hΦ : Φ =ᶠ[𝓝 x] fun z ↦ H.radialPotential u z.1 +
      (1 - acousticRamp (radialCut u.eps / 4) (radialCut u.eps / 2) z.1) *
        seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u)) (z.2.1, z.1, z.2.2) + u.eps / 2 * f z := by
    have hpos' : ∀ᶠ z : Phys in 𝓝 x, 0 < z.1 := continuous_fst.continuousAt.eventually (Ioi_mem_nhds hκ₀)
    filter_upwards [hpos'] with z hz
    change (seedRadialPotential _ _ g z.1 + _ * _ + u.eps / 2 * R (z.2.1, _)) = _
    rw [hGb z.1 hz]
    rfl
  have hΦs : ContDiffAt ℝ (2 : ℕ) Φ x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hΦ
    have h₁ : ContDiffAt ℝ ∞ (fun z : Phys ↦ H.radialPotential u z.1) x :=
      ContDiffAt.comp (g := H.radialPotential u) (f := fun z : Phys ↦ z.1) x hrad contDiffAt_fst
    have h₂ : ContDiffAt ℝ ∞ (fun z : Phys ↦ 1 - acousticRamp (radialCut u.eps / 4) (radialCut u.eps / 2) z.1) x :=
      contDiffAt_const.sub (hramp.contDiffAt.comp x contDiffAt_fst)
    exact ((h₁.add (h₂.mul hsum)).of_le (by simp)).add (contDiffAt_const.mul hf)
  refine ⟨hΦs, htap.of_le (by simp), fun v hv₀ hv ↦ ?_⟩
  -- Near the point the taper does not act on the layer.
  have hcutq : ∀ᶠ z in 𝓝 x, inwardRadialCutoff (z.1 / radialCut u.eps) * q z = q z := by
    rcases lt_or_ge κ (radialCut u.eps / 4) with h₁ | h₁
    · have h₂ : ∀ᶠ z : Phys in 𝓝 x, z.1 < radialCut u.eps / 4 := continuous_fst.continuousAt.eventually (Iio_mem_nhds h₁)
      filter_upwards [h₂] with z hz
      rw [inwardRadialCutoff_eq_one (by rw [div_le_iff₀ hK₀]; linarith only [hz]), one_mul]
    · have h₂ := hlay.2 (by linarith only [h₁, hK])
      rw [← hnx] at h₂
      filter_upwards [hnorm.continuousAt.eventually h₂] with z hz
      change _ * hs.seedSourceLayer hw M₁ u _ = hs.seedSourceLayer hw M₁ u _
      rw [hz, mul_zero]
  -- The difference vanishes over the sphere.
  let Δ : Phys → ℝ := fun z ↦ (Φ z - H.outerPhaseExpandTapered u z) - E z
  have hΔs : ContDiffAt ℝ (2 : ℕ) Δ x := (hΦs.sub (htap.of_le (by simp))).sub hE
  have hΔ : ∀ᶠ z in 𝓝 x, ‖z.2.2‖ = 1 → Δ z = 0 := by
    filter_upwards [hΦ, hcutq] with z hz hzq hz₁
    have hzy : z.2.2 ≠ 0 := norm_ne_zero_iff.mp (hz₁.trans_ne one_ne_zero)
    have hn : (sphereNormalize z.2.2 : Space) = z.2.2 := by
      rw [coe_sphereNormalize_of_ne_zero hzy, hz₁, inv_one, one_smul]
    have h₁ : H.outerPhaseExpandTapered u z = H.radialPotential u z.1 + inwardRadialCutoff (z.1 / radialCut u.eps) *
        seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps ((2 * Real.pi) • z.2.1, z.1, z.2.2) := rfl
    have h₂ : seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u)) (z.2.1, z.1, z.2.2) =
        seedInwardCorrection (H.packet u) (H.stage u r) (incidentLabels hN hΛ) r u.eps ((2 * Real.pi) • z.2.1, z.1, z.2.2) + q z := by
      change seedInwardCorrection _ _ _ _ _ ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space)) + q z = _
      rw [hn]
    change Φ z - H.outerPhaseExpandTapered u z - (q z + u.eps / 2 * f z) = 0
    rw [hz, h₁, h₂, waveActual_one_sub_acousticRamp hK₀, mul_add, hzq]
    ring
  -- The words of the difference.
  have hsplit : (fun z ↦ Φ z - H.outerPhaseExpandTapered u z) = fun z ↦ Δ z + E z :=
    funext fun z ↦ (sub_add_cancel _ _).symm
  have e₁ := (seedInner_word_eq_zero hΔs hΔ u.radius v hv).self_of_nhds hy₁
  have e₂ := (outerExactWord_add_germ (J := u.radius) hΔs hE v hv).eq_of_nhds
  have e₃ := (outerExactWord_add_germ (J := u.radius) (hq.of_le (by simp) : ContDiffAt ℝ (2 : ℕ) q x)
    (contDiffAt_const.mul hf : ContDiffAt ℝ (2 : ℕ) (fun z ↦ u.eps / 2 * f z) x) v hv).eq_of_nhds
  have e₄ := hword u hu₁ (c := 1) (J := u.radius) one_pos le_rfl (H.packet u).radius_ge_one (one_mul _) hκ hκK θ y v hv
  have e₅ := hfw v hv
  rw [hsplit, Real.norm_eq_abs]
  refine (congrArg abs (e₂.trans ((congrArg (· + _) e₁).trans ((zero_add _).trans e₃)))).trans_le ?_
  rw [word_const_mul]
  have e₆ : |u.eps / 2 * dampingAmbientWord u.radius f v x| ≤ u.eps / 2 * u.eps ^ 5 := by
    rw [abs_mul, abs_of_pos (half_pos hε)]
    exact mul_le_mul_of_nonneg_left e₅ (half_pos hε).le
  refine (abs_add_le _ _).trans ((add_le_add e₄ e₆).trans ?_)
  calc u.eps ^ 6 + u.eps / 2 * u.eps ^ 5 = 3 / 2 * u.eps * u.eps ^ 5 := by ring
    _ ≤ 1 * u.eps ^ 5 := mul_le_mul_of_nonneg_right (by linarith only [hu₄]) (pow_pos hε 5).le
    _ = _ := one_mul _

end SeedTaperHistory

end NLW
