module

public import NLW.Acoustic.GraphTrialSeedGluing
public import NLW.Acoustic.FinitePhysicalSlabAgreement
public import NLW.Acoustic.FinitePhysicalTimeAgreement
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # Seed gluing: agreement on the overlap

Proposition 6.1 and Corollary 6.4. This module discharges the overlap field `hUover` of
`gluedSeedCorrectionData_of_patch_evolutions` (`GraphTrialSeedGluing`) by uniqueness of the acoustic
continuation:

* `seedBallOuterReadout` names the interior ball profile read in the outer
  chart `Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, sinh (radialXi α L κ) • y)`;
* `finiteAcousticPatchEvolutionOfLocal` packages a regular
  `FiniteAcousticLocalEvolution` on a smooth periodic ambient background with
  a compact core inside an open region as a `FiniteAcousticPatchEvolution`;
* `seedOuter_potential_row_of_pullback`, `seedOuter_firstJet_of_pullback` and
  `seedOuter_gradient_of_patch_evolution` specialize the readback lemmas of
  `GraphTrialOuterSections` to a section pullback;
* `seedOuter_overlap_of_same_background` proves `hUover` via
  `FiniteAcousticLocalEvolution.agree_initial` (`FinitePhysicalTimeAgreement`)
  when both solutions evolve on the same background from the same trace;
* `seedOuter_overlap_of_buffered_caps` proves `hUover` via
  `finiteAcousticPatchEvolution_agree_on_buffered_caps`
  (`FinitePhysicalSlabAgreement`) when the outer continuation and the ball
  readout are each represented by families of patch evolutions sharing the same
  initial trace `(potential, velocity)` on their overlaps;
* `gluedSeedCorrectionData_of_patch_evolutions_and_overlap` plugs
  `seedOuter_overlap_of_buffered_caps` directly into
  `gluedSeedCorrectionData_of_patch_evolutions`.
-/

public section

open Metric Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "Slow" => Angles × Space
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "PhysPt" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- The interior ball field read in the outer coordinates
`(θ, κ, y) ↦ Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, sinh (radialXi α L κ) • y)`. -/
@[expose] noncomputable def seedBallOuterReadout (α L ε : ℝ) (Gb : ℝ → ℝ)
    {L₁ L₂ : ℝ} (ball : Torus[L₁,L₂] × Space → ℝ) (q : Cover) : ℝ :=
  Gb q.2.1 + (ε / 2) * graphTrialSeedLift ball (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2)

private theorem potentialVariationScale_ne_zero_seedOverlap
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) :
    mode.potentialVariationScale ε ≠ 0 := by
  cases mode
  · exact pow_ne_zero _ hε
  · exact neg_ne_zero.mpr hε

private theorem eq_of_potentialVariationScale_inv_mul_sub_eq
    (mode : FiniteGraphNormalization) {ε a b p : ℝ} (hε : ε ≠ 0)
    (h : (mode.potentialVariationScale ε)⁻¹ * (a - p) =
      (mode.potentialVariationScale ε)⁻¹ * (b - p)) : a = b :=
  sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero
    (potentialVariationScale_ne_zero_seedOverlap mode hε)) h)

private theorem exists_mem_Icc_overlap_height_eq {a b K : ℝ} (hab : a ≤ b)
    (height : PhysPt → ℝ) (hh : Continuous height) (θ : Angles) (y : UnitSphere)
    (ha : 2 * K ≤ height (a, θ, y)) (hb : height (b, θ, y) ≤ K / 2)
    {κ : ℝ} (hκ : κ ∈ Ioo (K / 2) (2 * K)) :
    ∃ t ∈ Icc a b, height (t, θ, y) = κ := by
  have hc : Continuous (fun t : ℝ => height (t, θ, (y : Space))) :=
    hh.comp (continuous_id.prodMk continuous_const)
  exact intermediate_value_Icc' hab hc.continuousOn
    ⟨hb.trans hκ.1.le, hκ.2.le.trans ha⟩

private theorem exists_outerTorus_lift (x : X) :
    ∃ (θ : Angles) (y : UnitSphere),
      x = (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x.1.1
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective x.1.2
  exact ⟨(u, v), x.2, Prod.ext (Prod.ext hu.symm hv.symm) rfl⟩

/-- Package a regular `FiniteAcousticLocalEvolution` on a smooth periodic
ambient background with a compact core inside an open region as a
`FiniteAcousticPatchEvolution`. -/
def finiteAcousticPatchEvolutionOfLocal
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α L δ γ J a b μ : ℝ} {Ω : Angles} {k : ℕ}
    (hab : a < b) (hμ : 0 < μ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (ambient : ℝ × (Angles × Space) → FiniteAcousticBackground)
    (hamb : ContDiff ℝ ∞ ambient)
    (hBeq : ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = ambient (t, (θ, y)))
    (g : C(X, Vec)) (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec))
    (he : FiniteAcousticLocalEvolution mode hε α L δ γ J Ω B a b μ k g G V)
    (core region : Set UnitSphere) (hcore : IsCompact core) (hreg : IsOpen region)
    (hsub : core ⊆ region) :
    FiniteAcousticPatchEvolution mode hε α L δ γ J Ω a k where
  stop := b
  time_pos := hab
  margin := μ
  margin_pos := hμ
  background := B
  ambient := ambient
  ambient_smooth := hamb
  background_eq := hBeq
  initial := g
  words := G
  velocity := V
  equation := he
  core := core
  core_compact := hcore
  region := region
  region_open := hreg
  core_subset_region := hsub

/-- **The phase across the light cone** (Sections 6.2 and 6.3): for a differentiable profile pulled
back along the height function, the normalized perturbation potential satisfies the acoustic
potential row at every section point. -/
theorem seedOuter_potential_row_of_pullback
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (height interior profile : PhysPt → ℝ) (x : PhysPt)
    (hh : DifferentiableAt ℝ height x)
    (hU : DifferentiableAt ℝ interior (height x, x.2))
    (hF : DifferentiableAt ℝ profile (height x, x.2)) :
    let Q := interior - profile
    let p := (height x, x.2)
    let σ := mode.potentialVariationScale ε
    let h := fun z : PhysPt => σ⁻¹ * Q (height z, z.2)
    let u := (mode.velocityVariationScale ε)⁻¹ * (2 * fderiv ℝ Q p (1, (0, 0), 0))
    fderiv ℝ h x (1, (0, 0), 0) =
      mode.b ε (acousticPhysicalHeightSpeed mode ε height x) * u :=
  acousticPhysical_trace_potential_row mode hε height interior profile x hh hU hF

/-- **The phase across the light cone** (Sections 6.2 and 6.3): first-jet readback for a height
pullback of a profile in the outer chart. -/
theorem seedOuter_firstJet_of_pullback
    (mode : FiniteGraphNormalization) {ε J R : ℝ} (hε : ε ≠ 0) (hR : R = ε * J)
    (Ω θ : Angles) (t : ℝ) (y pole : UnitSphere)
    {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (height profile U : PhysPt → ℝ) (z : Vec)
    (hh : DifferentiableAt ℝ height (t, θ, y))
    (hnz : fderiv ℝ height (t, θ, y) (1, (0, 0), 0) ≠ 0)
    (hf : DifferentiableAt ℝ profile (height (t, θ, y), θ, y))
    (hU : DifferentiableAt ℝ U (height (t, θ, y), θ, y)) :
    let x : PhysPt := (t, θ, y)
    let κ := height x
    let σ := mode.potentialVariationScale ε
    let h := fun s : PhysPt => σ⁻¹ * (U - profile) (height s, s.2)
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * z i.succ.succ
    let v := finitePhysicalJetV (mode.b ε (acousticPhysicalHeightSpeed mode ε height x))
      (z 1 - mode.eta ε * q 0) q
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile x), z)
    (∀ i, fderiv ℝ h x (acousticPhysicalSectionGenerators J Ω (y : Space) i) = v i) →
    finiteAcousticPointJet mode ε 0 p = acousticOuterFirst (scaledAcousticGraphJet R
      (fun s : Chart => U (s.2.1, s.1 • (ε⁻¹ • Ω) + θ, s.2.2)) 0 κ y
      (acousticCapBasis pole y hcap)) :=
  finiteAcousticPointJet_eq_scaledAcousticGraphJet_of_pullback mode hε hR Ω θ t y pole hcap
    height profile U z hh hnz hf hU

/-- **The phase across the light cone** (Sections 6.2 and 6.3): a `FiniteAcousticPatchEvolution`
with scalar Cauchy initial data and physical cap background has compatible gradient rows on every
section of its slab. -/
theorem seedOuter_gradient_of_patch_evolution
    {mode : FiniteGraphNormalization} {ε α L δ J a b μ : ℝ} {hε : ε ≠ 0} {Ω : Angles}
    {k : ℕ} (P : FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k)
    (hab : a ≤ b) (hb : b ≤ P.stop) (hk : 2 ≤ k) (hJ : J ≠ 0) (hμ : 0 < μ)
    (hmass : μ ≤ P.margin)
    (height profile potential velocity : PhysPt → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hp : ContDiff ℝ ∞ potential)
    (hinit : ∀ (θ : Angles) (y : UnitSphere),
      P.initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hB : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ∃ pole : UnitSphere,
      P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y))) :
    ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere) (i : Fin 4),
      (finiteGraphWeight ε i)⁻¹ *
        P.words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (P.words [] t) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2 := by
  have he : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω P.background a b μ k
      P.initial P.words P.velocity := by
    have hr := P.equation.shorten hb
    refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, fun t ht => ?_⟩
    obtain ⟨hV, hEq⟩ := hr.2.2.2.2 t ht
    refine ⟨hV, fun x => ?_⟩
    obtain ⟨hdom, hm, hsys⟩ := hEq x
    exact ⟨hdom, fun z => (mul_le_mul_of_nonneg_right hmass
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hm z), hsys⟩
  exact he.physical_gradient_of_initial_array hab hk hJ hμ height profile potential velocity
    hh hhp hp hinit hB

/-- **Agreement on the overlap, same background** (Corollary 6.4): if the continued outer profile
`graphTrialSeedLift Uo` and the ball readout `seedBallOuterReadout α L ε Gb ball` give
`FiniteAcousticLocalEvolution`s on the same smooth periodic background `B` with the same initial
trace `g` at `t = a`, then `FiniteAcousticLocalEvolution.agree_initial` gives `hUover` for every `K
/ 2 < κ < 2 * K`. -/
theorem seedOuter_overlap_of_same_background
    (mode : FiniteGraphNormalization) {α L K ε δ J a b₁ b₂ c₁ c₂ L₁ L₂ : ℝ}
    {Ω : Angles} {Gb : ℝ → ℝ} {ball : Torus[L₁,L₂] × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hε : ε ≠ 0) (hab : a < min b₁ b₂) (hc₁ : 0 < c₁) {k : ℕ} (hk : 1 ≤ k)
    (height : PhysPt → ℝ) (hh : Continuous height) (profile : Cover → ℝ)
    (ha : ∀ (θ : Angles) (y : UnitSphere), 2 * K ≤ height (a, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (min b₁ b₂, θ, y) ≤ K / 2)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × (Angles × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω B a b₁ c₁ k g G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω B a b₂ c₂ k g G₂ V₂)
    (hread₁ : ∀ t ∈ Icc a (min b₁ b₂), ∀ (θ : Angles) (y : UnitSphere),
      G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (graphTrialSeedLift Uo (θ, height (t, θ, y), (y : Space)) -
            profile (θ, height (t, θ, y), (y : Space))))
    (hread₂ : ∀ t ∈ Icc a (min b₁ b₂), ∀ (θ : Angles) (y : UnitSphere),
      G₂ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
            profile (θ, height (t, θ, y), (y : Space)))) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      graphTrialSeedLift Uo (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • (ang : Space)) := by
  have hag := (FiniteAcousticLocalEvolution.agree_initial mode hε α L δ 0 J Ω hab hc₁ hk
    F hF hB h₁ h₂).1 [] (Nat.zero_le k)
  intro θ κ hκ ang
  obtain ⟨t, ht, hκeq⟩ := exists_mem_Icc_overlap_height_eq hab.le height hh θ ang
    (ha θ ang) (hb θ ang) hκ
  have heq : G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) 0 =
      G₂ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) 0 :=
    congrArg (fun f : C(X, Vec) => f (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) 0)
      (hag ht)
  rw [hread₁ t ht θ ang, hread₂ t ht θ ang, hκeq] at heq
  exact eq_of_potentialVariationScale_inv_mul_sub_eq mode hε heq

/-- **Agreement on the overlap via buffered caps** (Corollary 6.4): if the continued outer profile
`graphTrialSeedLift Uo` and the ball readout `seedBallOuterReadout α L ε Gb ball` are each
represented by families of `FiniteAcousticPatchEvolution`s covering the sphere on the common slab
`[ε ^ 2 * Rstart, b]`, sharing the same initial trace `(potential, velocity)` on their regions, then
`finiteAcousticPatchEvolution_agree_on_buffered_caps` proves `hUover` for every `K / 2 < κ < 2 * K`.
-/
theorem seedOuter_overlap_of_buffered_caps
    {ι₁ ι₂ : Type*} (mode : FiniteGraphNormalization)
    {α L K ε δ J Rstart Kreach C b R L₁ L₂ : ℝ} {Ω : Angles} {kw : ℕ}
    {Gb : ℝ → ℝ} {ball : Torus[L₁,L₂] × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hkw : 1 ≤ kw)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hKreach : 16 ≤ Kreach) (hKC : 3 * C ≤ Kreach)
    (hab : ε ^ 2 * Rstart ≤ b)
    (height profile potential velocity : PhysPt → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (profileCover : Cover → ℝ)
    (ha : ∀ (θ : Angles) (y : UnitSphere), 2 * K ≤ height (ε ^ 2 * Rstart, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ K / 2)
    (A₁ : ι₁ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω (ε ^ 2 * Rstart) kw)
    (A₂ : ι₂ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω (ε ^ 2 * Rstart) kw)
    (hstop₁ : ∀ i, b ≤ (A₁ i).stop) (hstop₂ : ∀ j, b ≤ (A₂ j).stop)
    (pole₁ : ι₁ → UnitSphere) (pole₂ : ι₂ → UnitSphere)
    (ρ₁ : ι₁ → ℝ) (ρ₂ : ι₂ → ℝ) (r₁ : ι₁ → ℝ) (r₂ : ι₂ → ℝ)
    (hregion₁ : ∀ i, Metric.ball (pole₁ i) (ρ₁ i / J) ⊆ (A₁ i).region)
    (hregion₂ : ∀ j, Metric.ball (pole₂ j) (ρ₂ j / J) ⊆ (A₂ j).region)
    (hcov₁ : ∀ y : UnitSphere, ∃ i, y ∈ Metric.ball (pole₁ i) ((ρ₁ i - R) / J))
    (hcov₂ : ∀ y : UnitSphere, ∃ j, y ∈ Metric.ball (pole₂ j) ((ρ₂ j - R) / J))
    (hcap₁ : ∀ i (y : UnitSphere), y ∈ (A₁ i).region →
      (y : Space) ∈ acousticSphericalCap (pole₁ i) (r₁ i))
    (hcap₂ : ∀ j (y : UnitSphere), y ∈ (A₂ j).region →
      (y : Space) ∈ acousticSphericalCap (pole₂ j) (r₂ j))
    (hB₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₁ i).region →
      (A₁ i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole₁ i) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)))
    (hB₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₂ j).region →
      (A₂ j).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole₂ j) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)))
    (hinit₁ : ∀ i (θ : Angles) (y : UnitSphere), y ∈ (A₁ i).region →
      (A₁ i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hinit₂ : ∀ j (θ : Angles) (y : UnitSphere), y ∈ (A₂ j).region →
      (A₂ j).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hprincipal₁ : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A₁ i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((A₁ i).background t x, (A₁ i).words [] t x))
    (hprincipal₂ : ∀ j, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A₂ j).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((A₂ j).background t x, (A₂ j).words [] t x))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach Kreach ε Rstart t ≤ R)
    (hread₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₁ i).region →
      (A₁ i).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (graphTrialSeedLift Uo (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space))))
    (hread₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₂ j).region →
      (A₂ j).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space)))) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      graphTrialSeedLift Uo (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • (ang : Space)) := by
  let A : ι₁ ⊕ ι₂ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω
      (ε ^ 2 * Rstart) kw := Sum.elim A₁ A₂
  let pole : ι₁ ⊕ ι₂ → UnitSphere := Sum.elim pole₁ pole₂
  let ρ : ι₁ ⊕ ι₂ → ℝ := Sum.elim ρ₁ ρ₂
  let r : ι₁ ⊕ ι₂ → ℝ := Sum.elim r₁ r₂
  have hstop : ∀ i, b ≤ (A i).stop := Sum.rec hstop₁ hstop₂
  have hregion : ∀ i, Metric.ball (pole i) (ρ i / J) ⊆ (A i).region := Sum.rec hregion₁ hregion₂
  have hcap : ∀ i (y : UnitSphere), y ∈ (A i).region →
      (y : Space) ∈ acousticSphericalCap (pole i) (r i) := Sum.rec hcap₁ hcap₂
  have hB : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A i).region →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)) :=
    Sum.rec hB₁ hB₂
  have hprincipal : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((A i).background t x, (A i).words [] t x) := Sum.rec hprincipal₁ hprincipal₂
  have hinit : ∀ i j : ι₁ ⊕ ι₂, ∀ x : X, x.2 ∈ (A i).region → x.2 ∈ (A j).region →
      (A i).initial x = (A j).initial x := by
    intro i j x
    obtain ⟨θ, y, rfl⟩ := exists_outerTorus_lift x
    intro hi hj
    cases i <;> cases j
    · exact (hinit₁ _ θ y hi).trans (hinit₁ _ θ y hj).symm
    · exact (hinit₁ _ θ y hi).trans (hinit₂ _ θ y hj).symm
    · exact (hinit₂ _ θ y hi).trans (hinit₁ _ θ y hj).symm
    · exact (hinit₂ _ θ y hi).trans (hinit₂ _ θ y hj).symm
  have hframe := finiteAcousticPatchEvolution_overlap_frame_of_tensorBackground A pole r
    (acousticPhysicalTensorBackground mode ε J Ω height profile)
    (fun x u v => acousticPhysicalProfileHessian_symmetric ε J Ω hf (height x, x.2) u v)
    hcap hB
  have hagree := finiteAcousticPatchEvolution_agree_on_buffered_caps hε hJ hkw hRstart hC
    hKreach hKC A hstop pole ρ hregion hinit hframe hprincipal hreach
  intro θ κ hκ ang
  obtain ⟨t, ht, hκeq⟩ := exists_mem_Icc_overlap_height_eq hab height hh.continuous θ ang
    (ha θ ang) (hb θ ang) hκ
  obtain ⟨i, hi⟩ := hcov₁ ang
  obtain ⟨j, hj⟩ := hcov₂ ang
  have hR_nonneg : 0 ≤ R :=
    (outgoingReach_nonneg ((by norm_num : (0 : ℝ) ≤ 16).trans hKreach) hε hRstart
      (show ε ^ 2 * Rstart ≤ ε ^ 2 * Rstart from le_rfl)).trans
      (hreach (ε ^ 2 * Rstart) ⟨le_rfl, hab⟩)
  have hi_reg : ang ∈ (A₁ i).region := hregion₁ i (ball_subset_ball
    (div_le_div_of_nonneg_right (sub_le_self (ρ₁ i) hR_nonneg) hJ.le) hi)
  have hj_reg : ang ∈ (A₂ j).region := hregion₂ j (ball_subset_ball
    (div_le_div_of_nonneg_right (sub_le_self (ρ₂ j) hR_nonneg) hJ.le) hj)
  have heq : (A₁ i).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) 0 =
      (A₂ j).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) 0 :=
    congrArg (fun v : Vec => v 0) (hagree (Sum.inl i) (Sum.inr j) t ht
      (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ang) hi hj)
  rw [hread₁ i t ht θ ang hi_reg, hread₂ j t ht θ ang hj_reg, hκeq] at heq
  exact eq_of_potentialVariationScale_inv_mul_sub_eq mode (ne_of_gt hε) heq

/-- **Seed fields of group (A) with overlap discharged** (Proposition 6.1 and Corollary 6.4):
discharges the `hUover` hypothesis of `gluedSeedCorrectionData_of_patch_evolutions` using
`seedOuter_overlap_of_buffered_caps`. -/
theorem gluedSeedCorrectionData_of_patch_evolutions_and_overlap
    {ι₁ ι₂ : Type*} (mode : FiniteGraphNormalization)
    {α L K ε δ B m M Am L₁ L₂ k J μ r b Rstart Kreach C R : ℝ}
    {Ω : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {ball : Torus[L₁,L₂] × Space → ℝ} {shell : Torus[L₁,L₂] × ℝ × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : 0 < ε) (hδ : 0 < δ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hd : ∀ κ, d κ ≠ 0) (hk : k ≤ K / 2)
    (hball_reg : ∀ z : Slow, ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift ball)
        (z.1, similarityToHyperboloid z.2))
    (hbudget : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
      let x := similarityToHyperboloid y
      ‖hyperboloidDualVector x (gradient (fun u ↦ corr (0, u)) x)‖ ≤ B ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ B)
    (hres : ∀ θ : Angles, ∀ y : Space, y ≠ 0 → ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ b : OrthonormalBasis (Fin 3) ℝ Space,
        let corr := fun z : ℝ × Space ↦ graphTrialSeedLift ball (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let g := seedBallGraph α ε gb corr
        acousticInteriorResidual α δ (acousticInteriorCartesianFirst b g (0, x))
          (acousticInteriorCartesianSecond b g (0, x)) = 0)
    (hUreg : ∀ q : Cover, q.2.2 ≠ 0 →
      ContDiffAt ℝ ((trialWaveBallOrder 2 + 3 : ℕ) : ℕ∞ω) (graphTrialSeedLift Uo) q)
    (hUbudget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := fun q : ℝ × ℝ × Space ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      DifferentiableAt ℝ G (0, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (0, κ, (ang : Space)) ∧
      phaseGraphRadial G (0, κ, (ang : Space)) ≤ M ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ ang‖ ≤ Am ∧
      α * |fderiv ℝ G (0, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2)
    (hJ : 0 < J) (hμ : 0 < μ)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hKreach : 16 ≤ Kreach) (hKC : 3 * C ≤ Kreach)
    (height profile potential velocity : PhysPt → ℝ) (profileCover : Cover → ℝ)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hf : ContDiff ℝ ∞ profile) (hp : ContDiff ℝ ∞ potential)
    (hnz : ∀ x : PhysPt, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (ha : ∀ (θ : Angles) (y : UnitSphere), 2 * K ≤ height (ε ^ 2 * Rstart, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    (hab : ε ^ 2 * Rstart < b) {kw : ℕ} (hkw : 2 ≤ kw)
    (Ev : ι₁ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω (ε ^ 2 * Rstart) kw)
    (EvB : ι₂ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω (ε ^ 2 * Rstart) kw)
    (D : ι₁ → Set UnitSphere) (hD : ∀ i, IsOpen (D i))
    (hcover : ∀ y, ∃ i, y ∈ D i)
    (hstop : ∀ i, b ≤ (Ev i).stop) (hstopB : ∀ j, b ≤ (EvB j).stop)
    (hmass : ∀ i, μ ≤ (Ev i).margin)
    (pole : ι₁ → UnitSphere) (poleB : ι₂ → UnitSphere)
    (ρ : ι₁ → ℝ) (ρB : ι₂ → ℝ) (rB : ι₂ → ℝ)
    (hregion : ∀ i, Metric.ball (pole i) (ρ i / J) ⊆ (Ev i).region)
    (hregionB : ∀ j, Metric.ball (poleB j) (ρB j / J) ⊆ (EvB j).region)
    (hcov₁ : ∀ y : UnitSphere, ∃ i, y ∈ Metric.ball (pole i) ((ρ i - R) / J))
    (hcov₂ : ∀ y : UnitSphere, ∃ j, y ∈ Metric.ball (poleB j) ((ρB j - R) / J))
    (hcapD : ∀ i (y : UnitSphere), y ∈ D i →
      (y : Space) ∈ acousticSphericalCap (pole i) r)
    (hcap₁ : ∀ i (y : UnitSphere), y ∈ (Ev i).region →
      (y : Space) ∈ acousticSphericalCap (pole i) r)
    (hcap₂ : ∀ j (y : UnitSphere), y ∈ (EvB j).region →
      (y : Space) ∈ acousticSphericalCap (poleB j) (rB j))
    (hBD : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere), y ∈ D i →
      (Ev i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hB₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (Ev i).region →
      (Ev i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hB₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (EvB j).region →
      (EvB j).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (poleB j) y (acousticPhysicalTensorBackground mode ε J Ω height profile
          (t, θ, y)))
    (hinitD : ∀ i (θ : Angles) (y : UnitSphere), y ∈ D i →
      (Ev i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hinit₁ : ∀ i (θ : Angles) (y : UnitSphere), y ∈ (Ev i).region →
      (Ev i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hinit₂ : ∀ j (θ : Angles) (y : UnitSphere), y ∈ (EvB j).region →
      (EvB j).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hprincipal₁ : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (Ev i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((Ev i).background t x, (Ev i).words [] t x))
    (hprincipal₂ : ∀ j, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (EvB j).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((EvB j).background t x, (EvB j).words [] t x))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach Kreach ε Rstart t ≤ R)
    (hread₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (Ev i).region →
      (Ev i).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (graphTrialSeedLift Uo (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space))))
    (hread₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (EvB j).region →
      (EvB j).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space))))
    (hoverlap : ∀ i j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ D i → x.2 ∈ D j →
      (Ev i).words [] t x = (Ev j).words [] t x)
    (hjets : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere) (hy : y ∈ D i),
      let κ := height (t, θ, y)
      κ ∈ Ioo (-(1 / 4 : ℝ)) K →
      let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
      let p : FiniteAcousticPoint := ((Ev i).background t x, (Ev i).words [] t x)
      let W := finiteAcousticClockDirections Ω (fun j => (Ev i).words [j] t x)
      let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun q : Chart ↦ graphTrialSeedLift Uo (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ y
          (acousticCapBasis (pole i) y (hcapD i y hy))
      finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
        seedOuterPhysicalSecondJet mode ε p ((Ev i).velocity t x) W = acousticOuterSecond j) :
    GluedSeedCorrectionData α L K ε δ B m M Am L₁ L₂ Ω H d Gb gb (graphTrialSeedLift ball)
      (graphTrialSeedLift Uo) (graphTrialSeedLift (graphTrialSeedPolar α L k ε Ω H d ball shell)) := by
  have hUover := seedOuter_overlap_of_buffered_caps mode hε hJ (by omega : 1 ≤ kw) hRstart hC
    hKreach hKC hab.le height profile potential velocity hh hf profileCover ha
    (fun θ y => (hb θ y).trans (show -(1 / 4 : ℝ) ≤ K / 2 by linarith only [hK]))
    Ev EvB hstop hstopB pole poleB ρ ρB (fun _ => r) rB hregion hregionB hcov₁ hcov₂ hcap₁ hcap₂
    hB₁ hB₂ hinit₁ hinit₂ hprincipal₁ hprincipal₂ hreach hread₁ hread₂
  exact gluedSeedCorrectionData_of_patch_evolutions mode hα hL hK hscale (ne_of_gt hε) hδ hL₁ hL₂
    hd hk hball_reg hbudget hres hUreg hUover hUbudget (ne_of_gt hJ) hμ height profile potential
    velocity hh hhp hp hnz (fun θ y => (show K ≤ 2 * K by linarith only [hK]).trans (ha θ y))
    hb hab hkw Ev D hD hcover hstop hmass pole hcapD hBD hinitD hoverlap hjets

end NLW
