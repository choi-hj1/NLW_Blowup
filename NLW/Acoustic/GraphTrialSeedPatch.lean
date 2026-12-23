module

public import NLW.Acoustic.GraphTrialSeedOverlap
import all NLW.Acoustic.FinitePhysicalTensorSolution

/-! # Seed gluing: ball readout as a patch evolution

Proposition 6.1 and Corollary 6.4. This module realizes the interior ball readout
`seedBallOuterReadout` in the outer chart on the overlap `K / 2 < κ < 2 * K` as a
`FiniteAcousticPatchEvolution` (and families of them) with its actual Cauchy trace, symmetric tensor
background, readback lemmas, and uniform word bounds from continuity on the compact slab.

* `seedBallOuterReadout_contDiffAt_on_overlap` transfers `ContDiffAt`
  regularity from the ball profile to `seedBallOuterReadout` on the overlap;
* `seedBallPatch_tensorBackground_symmetric` and
  `seedBallPatch_tensorBackground_periodic` expose the symmetry and angle
  periodicity of the physical tensor background used on the overlap;
* `seedBallPatch_initialArray_of_readout`, `seedBallPatch_potential_row`, and
  `seedBallPatch_firstJet` record the actual Cauchy trace and first-jet
  readback for the ball readout pulled back along the height function;
* `seedBallPatch_word_norm_bound_on_compact` and
  `seedBallPatch_velocity_norm_bound_on_compact` prove uniform norm bounds on
  the compact slab `Icc a b × (OuterTorus × UnitSphere)` for all words of
  length at most `k` and the normal velocity;
* `seedBallOuterReadout_patchEvolution` packages a local evolution of the ball
  readout as a `FiniteAcousticPatchEvolution` (with the same fields as
  `finiteAcousticPatchEvolutionOfLocal`), recording its initial trace, cap
  background, readout identity, and uniform word and velocity bounds;
* `seedBallPatch_overlap_frame` checks frame compatibility across overlapping
  patches built from the symmetric tensor background;
* `seedBallOuterReadout_overlap_of_family` feeds a family of such ball-readout
  patch evolutions into `seedOuter_overlap_of_buffered_caps` to discharge the
  overlap hypothesis of `gluedSeedCorrectionData_of_patch_evolutions_and_overlap`.
-/

public section

open Metric Set
open scoped ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "PhysPt" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

private local instance instCompactSpaceUnitSphere_GraphTrialSeedPatch :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- **The exact phase inside the cone** (Section 6.1): on the overlap `K / 2 < κ < 2 * K`,
`ContDiffAt` regularity of `Gb`, `radialXi α L`, and the ball lift at `(θ, sinh (radialXi α L κ) •
y)` gives `ContDiffAt` regularity of `seedBallOuterReadout`. -/
theorem seedBallOuterReadout_contDiffAt_on_overlap
    {α L K ε L₁ L₂ : ℝ} {n : ℕ∞ω} {Gb : ℝ → ℝ}
    {ball : Torus[L₁,L₂] × Space → ℝ} {q : Cover}
    (hκ : q.2.1 ∈ Ioo (K / 2) (2 * K))
    (hGb : ContDiffAt ℝ n Gb q.2.1)
    (hxi : ContDiffAt ℝ n (radialXi α L) q.2.1)
    (hball : ContDiffAt ℝ n (graphTrialSeedLift ball)
      (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2)) :
    let _ := hκ
    ContDiffAt ℝ n (seedBallOuterReadout α L ε Gb ball) q := by
  dsimp only
  change ContDiffAt ℝ n
    (fun r : Cover =>
      Gb r.2.1 + (ε / 2) * graphTrialSeedLift ball (r.1, Real.sinh (radialXi α L r.2.1) • r.2.2)) q
  have h1 : ContDiffAt ℝ n (fun r : Cover => Gb r.2.1) q :=
    hGb.comp q contDiffAt_snd.fst
  have hsinh : ContDiffAt ℝ n (fun r : Cover => Real.sinh (radialXi α L r.2.1)) q :=
    Real.contDiff_sinh.contDiffAt.comp q (hxi.comp q contDiffAt_snd.fst)
  have hmap : ContDiffAt ℝ n
      (fun r : Cover => (r.1, Real.sinh (radialXi α L r.2.1) • r.2.2)) q :=
    contDiffAt_fst.prodMk (hsinh.smul contDiffAt_snd.snd)
  exact h1.add ((contDiffAt_const (c := ε / 2)).mul
    (ContDiffAt.comp q (g := graphTrialSeedLift ball) hball hmap))

/-- **The phase across the light cone** (Sections 6.2 and 6.3): for a smooth profile, the Hessian of
`acousticPhysicalTensorBackground` is symmetric at every section point. -/
theorem seedBallPatch_tensorBackground_symmetric
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    (height : PhysPt → ℝ) {profile : PhysPt → ℝ} (hf : ContDiff ℝ ∞ profile)
    (x : PhysPt) (u v : AcousticPhysicalDirection) :
    (acousticPhysicalTensorBackground mode ε J Ω height profile x).prevHessian u v =
      (acousticPhysicalTensorBackground mode ε J Ω height profile x).prevHessian v u :=
  acousticPhysicalProfileHessian_symmetric ε J Ω hf (height x, x.2) u v

/-- **The phase across the light cone** (Sections 6.2 and 6.3): the physical tensor background
inherits angle periodicity from the height and profile functions. -/
theorem seedBallPatch_tensorBackground_periodic
    (mode : FiniteGraphNormalization) (ε J : ℝ) (Ω : Angles)
    {height profile : PhysPt → ℝ}
    (hh : AcousticPhysicalPeriodic height) (hf : AcousticPhysicalPeriodic profile) :
    AcousticPhysicalPeriodic (acousticPhysicalTensorBackground mode ε J Ω height profile) :=
  acousticPhysicalTensorBackground_periodic mode ε J Ω hh hf

/-- **The phase across the light cone** (Sections 6.2 and 6.3): the ball readout pulled back along
the height function satisfies the acoustic potential row at every differentiable point of the
overlap. -/
theorem seedBallPatch_potential_row
    (mode : FiniteGraphNormalization) {α L ε L₁ L₂ : ℝ} (hε : ε ≠ 0)
    (Gb : ℝ → ℝ) (ball : Torus[L₁,L₂] × Space → ℝ)
    (height profile : PhysPt → ℝ) (x : PhysPt)
    (hh : DifferentiableAt ℝ height x)
    (hU : DifferentiableAt ℝ
      (fun z : PhysPt => seedBallOuterReadout α L ε Gb ball (z.2.1, z.1, z.2.2))
      (height x, x.2))
    (hF : DifferentiableAt ℝ profile (height x, x.2)) :
    let U : PhysPt → ℝ := fun z => seedBallOuterReadout α L ε Gb ball (z.2.1, z.1, z.2.2)
    let Q := U - profile
    let p := (height x, x.2)
    let σ := mode.potentialVariationScale ε
    let h := fun z : PhysPt => σ⁻¹ * Q (height z, z.2)
    let u := (mode.velocityVariationScale ε)⁻¹ * (2 * fderiv ℝ Q p (1, (0, 0), 0))
    fderiv ℝ h x (1, (0, 0), 0) =
      mode.b ε (acousticPhysicalHeightSpeed mode ε height x) * u :=
  seedOuter_potential_row_of_pullback mode hε height
    (fun z : PhysPt => seedBallOuterReadout α L ε Gb ball (z.2.1, z.1, z.2.2))
    profile x hh hU hF

/-- **The phase across the light cone** (Sections 6.2 and 6.3): components of the actual Cauchy
trace array built from the normalized ball readout potential and its radial velocity.
-/
theorem seedBallPatch_initialArray_of_readout
    (mode : FiniteGraphNormalization) (ε J a : ℝ) (Ω : Angles)
    (potential velocity : PhysPt → ℝ) (x : Angles × Space) :
    let q := acousticPhysicalSectionGradient J Ω potential (a, x)
    let arr := acousticPhysicalInitialArray mode ε J Ω a potential velocity x
    arr 0 = potential (a, x) ∧
    arr 1 = velocity (a, x) + mode.eta ε * q 0 ∧
    ∀ i : Fin 4, arr i.succ.succ = finiteGraphWeight ε i * q i := by
  refine ⟨rfl, rfl, fun i => rfl⟩

/-- **The phase across the light cone** (Sections 6.2 and 6.3): first-jet readback for the ball
readout pulled back along the height function in a spherical cap. -/
theorem seedBallPatch_firstJet
    (mode : FiniteGraphNormalization) {α L ε J R L₁ L₂ : ℝ}
    (hε : ε ≠ 0) (hR : R = ε * J)
    (Gb : ℝ → ℝ) (ball : Torus[L₁,L₂] × Space → ℝ)
    (Ω θ : Angles) (t : ℝ) (y pole : UnitSphere)
    {r : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (height profile : PhysPt → ℝ) (z : Vec)
    (hh : DifferentiableAt ℝ height (t, θ, y))
    (hnz : fderiv ℝ height (t, θ, y) (1, (0, 0), 0) ≠ 0)
    (hf : DifferentiableAt ℝ profile (height (t, θ, y), θ, y))
    (hU : DifferentiableAt ℝ
      (fun s : PhysPt => seedBallOuterReadout α L ε Gb ball (s.2.1, s.1, s.2.2))
      (height (t, θ, y), θ, y)) :
    let U : PhysPt → ℝ := fun s => seedBallOuterReadout α L ε Gb ball (s.2.1, s.1, s.2.2)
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
  seedOuter_firstJet_of_pullback mode hε hR Ω θ t y pole hcap height profile
    (fun s : PhysPt => seedBallOuterReadout α L ε Gb ball (s.2.1, s.1, s.2.2))
    z hh hnz hf hU

/-- **The phase across the light cone** (Sections 6.2 and 6.3): every word of length at most `k` of
a `FiniteAcousticLocalEvolution` is uniformly bounded on the compact slab `Icc a b × (OuterTorus ×
UnitSphere)`. -/
theorem seedBallPatch_word_norm_bound_on_compact
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α L δ γ J a b μ : ℝ} {Ω : Angles} {k : ℕ}
    {B : ℝ → C(X, FiniteAcousticBackground)}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (he : FiniteAcousticLocalEvolution mode hε α L δ γ J Ω B a b μ k g G V)
    (w : List Letter) (hw : w.length ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : X, ‖G w t x‖ ≤ C := by
  have hmaps : MapsTo (Prod.fst : ℝ × X → ℝ) (Icc a b ×ˢ univ) (Icc a b) := fun _ hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × X => G w p.1 p.2) (Icc a b ×ˢ univ) := by
    have hG : ContinuousOn (fun p : ℝ × X => (G w p.1, p.2)) (Icc a b ×ˢ univ) :=
      ((he.2.2.1 w hw).comp continuousOn_fst hmaps).prodMk continuousOn_snd
    exact continuous_eval.comp_continuousOn hG
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right C 0, fun t ht x => ?_⟩
  exact (hC (t, x) ⟨ht, mem_univ x⟩).trans (le_max_left C 0)

/-- **The phase across the light cone** (Sections 6.2 and 6.3): the normal velocity of a
`FiniteAcousticLocalEvolution` is uniformly bounded on the compact slab `Icc a b × (OuterTorus ×
UnitSphere)`. -/
theorem seedBallPatch_velocity_norm_bound_on_compact
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α L δ γ J a b μ : ℝ} {Ω : Angles} {k : ℕ}
    {B : ℝ → C(X, FiniteAcousticBackground)}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (he : FiniteAcousticLocalEvolution mode hε α L δ γ J Ω B a b μ k g G V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : X, ‖V t x‖ ≤ C := by
  have hmaps : MapsTo (Prod.fst : ℝ × X → ℝ) (Icc a b ×ˢ univ) (Icc a b) := fun _ hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × X => V p.1 p.2) (Icc a b ×ˢ univ) := by
    have hV : ContinuousOn (fun p : ℝ × X => (V p.1, p.2)) (Icc a b ×ˢ univ) :=
      (he.2.1.comp continuousOn_fst hmaps).prodMk continuousOn_snd
    exact continuous_eval.comp_continuousOn hV
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right C 0, fun t ht x => ?_⟩
  exact (hC (t, x) ⟨ht, mem_univ x⟩).trans (le_max_left C 0)

/-- **The phase across the light cone** (Sections 6.2 and 6.3): overlapping patches built from
`acousticPhysicalTensorBackground` with a smooth profile satisfy the orthogonal frame compatibility
required by full-slab uniqueness. -/
theorem seedBallPatch_overlap_frame
    {ι : Type*} {mode : FiniteGraphNormalization} {ε α L δ J a b : ℝ} {hε : ε ≠ 0}
    {Ω : Angles} {k : ℕ} (A : ι → FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k)
    (pole : ι → UnitSphere) (radius : ι → ℝ)
    (height : PhysPt → ℝ) {profile : PhysPt → ℝ} (hf : ContDiff ℝ ∞ profile)
    (hcap : ∀ i (y : UnitSphere), y ∈ (A i).region →
      (y : Space) ∈ acousticSphericalCap (pole i) (radius i))
    (hread : ∀ i, ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ (A i).region →
      (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole i) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y))) :
    ∀ i j, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ (A i).region → x.2 ∈ (A j).region → ∀ z : Vec,
      ∃ O : Matrix (Fin 2) (Fin 2) ℝ, Oᵀ * O = 1 ∧
        ((A i).background t x, z) = finiteAcousticPointChangeFrame O ((A j).background t x, z) :=
  finiteAcousticPatchEvolution_overlap_frame_of_tensorBackground A pole radius
    (acousticPhysicalTensorBackground mode ε J Ω height profile)
    (fun x u v => seedBallPatch_tensorBackground_symmetric mode ε J Ω height hf x u v)
    hcap hread

/-- **Seed, ball readout as a patch evolution** (Section 6.1): package a
`FiniteAcousticLocalEvolution` of the ball readout in the outer chart as a
`FiniteAcousticPatchEvolution` (with the same fields as `finiteAcousticPatchEvolutionOfLocal`),
recording its Cauchy trace, cap tensor background, readout identity on the region, and uniform word
and velocity bounds on the compact slab. -/
theorem seedBallOuterReadout_patchEvolution
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α L δ J a b μ L₁ L₂ : ℝ} {Ω : Angles} {k : ℕ}
    {Gb : ℝ → ℝ} {ball : Torus[L₁,L₂] × Space → ℝ}
    (hab : a < b) (hμ : 0 < μ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (ambient : ℝ × (Angles × Space) → FiniteAcousticBackground)
    (hamb : ContDiff ℝ ∞ ambient)
    (hBeq : ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = ambient (t, (θ, y)))
    (g : C(X, Vec)) (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec))
    (he : FiniteAcousticLocalEvolution mode hε α L δ 0 J Ω B a b μ k g G V)
    (core region : Set UnitSphere) (hcore : IsCompact core) (hreg : IsOpen region)
    (hsub : core ⊆ region) (pole : UnitSphere)
    (height profile potential velocity : PhysPt → ℝ) (profileCover : Cover → ℝ)
    (hBreg : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ region →
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground pole y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)))
    (hinit : ∀ (θ : Angles) (y : UnitSphere), y ∈ region →
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))
    (hread : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ region →
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space)))) :
    ∃ P : FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k,
      P.stop = b ∧
      P.margin = μ ∧
      P.core = core ∧
      P.region = region ∧
      (∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ P.region →
        P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticCapBackground pole y
            (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y))) ∧
      (∀ (θ : Angles) (y : UnitSphere), y ∈ P.region →
        P.initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
      (∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), y ∈ P.region →
        P.words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
          (mode.potentialVariationScale ε)⁻¹ *
            (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
              profileCover (θ, height (t, θ, y), (y : Space)))) ∧
      (∀ w : List Letter, w.length ≤ k →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : X, ‖P.words w t x‖ ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ x : X, ‖P.velocity t x‖ ≤ C) := by
  let P : FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k := {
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
  }
  refine ⟨P, rfl, rfl, rfl, rfl, hBreg, hinit, hread,
    fun w hw => seedBallPatch_word_norm_bound_on_compact he w hw,
    seedBallPatch_velocity_norm_bound_on_compact he⟩

/-- **Seed, overlap discharge from ball-readout local evolutions** (Corollary 6.4): packages a
family of local evolutions of `seedBallOuterReadout` into patch evolutions (with the same fields as
`finiteAcousticPatchEvolutionOfLocal`) and applies `seedOuter_overlap_of_buffered_caps` to obtain
the overlap identity on `K / 2 < κ < 2 * K`. -/
theorem seedBallOuterReadout_overlap_of_family
    {ι₁ ι₂ : Type*} (mode : FiniteGraphNormalization)
    {α L K ε δ J Rstart Kreach C b R L₁ L₂ : ℝ} {Ω : Angles} {kw : ℕ}
    {Gb : ℝ → ℝ} {ball : Torus[L₁,L₂] × Space → ℝ}
    {Uo : Torus[L₁,L₂] × ℝ × Space → ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hkw : 1 ≤ kw)
    (hRstart : 0 < Rstart) (hC : 0 ≤ C) (hKreach : 16 ≤ Kreach) (hKC : 3 * C ≤ Kreach)
    (hab : ε ^ 2 * Rstart < b)
    (height profile potential velocity : PhysPt → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (profileCover : Cover → ℝ)
    (ha : ∀ (θ : Angles) (y : UnitSphere), 2 * K ≤ height (ε ^ 2 * Rstart, θ, y))
    (hb : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ K / 2)
    (A₁ : ι₁ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω (ε ^ 2 * Rstart) kw)
    (hstop₁ : ∀ i, b ≤ (A₁ i).stop)
    (pole₁ : ι₁ → UnitSphere) (ρ₁ r₁ : ι₁ → ℝ)
    (hregion₁ : ∀ i, Metric.ball (pole₁ i) (ρ₁ i / J) ⊆ (A₁ i).region)
    (hcov₁ : ∀ y : UnitSphere, ∃ i, y ∈ Metric.ball (pole₁ i) ((ρ₁ i - R) / J))
    (hcap₁ : ∀ i (y : UnitSphere), y ∈ (A₁ i).region →
      (y : Space) ∈ acousticSphericalCap (pole₁ i) (r₁ i))
    (hB₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₁ i).region →
      (A₁ i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole₁ i) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)))
    (hinit₁ : ∀ i (θ : Angles) (y : UnitSphere), y ∈ (A₁ i).region →
      (A₁ i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hprincipal₁ : ∀ i, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ (A₁ i).region →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        ((A₁ i).background t x, (A₁ i).words [] t x))
    (hread₁ : ∀ i, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ (A₁ i).region →
      (A₁ i).words [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (graphTrialSeedLift Uo (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space))))
    (μ₂ : ι₂ → ℝ) (hμ₂ : ∀ j, 0 < μ₂ j)
    (B₂ : ι₂ → ℝ → C(X, FiniteAcousticBackground))
    (amb₂ : ι₂ → ℝ × (Angles × Space) → FiniteAcousticBackground)
    (hamb₂ : ∀ j, ContDiff ℝ ∞ (amb₂ j))
    (hBeq₂ : ∀ j (t : ℝ) (θ : Angles) (y : UnitSphere),
      B₂ j t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = amb₂ j (t, (θ, y)))
    (g₂ : ι₂ → C(X, Vec))
    (G₂ : ι₂ → List Letter → ℝ → C(X, Vec))
    (V₂ : ι₂ → ℝ → C(X, Vec))
    (he₂ : ∀ j, FiniteAcousticLocalEvolution mode (ne_of_gt hε) α L δ 0 J Ω (B₂ j)
      (ε ^ 2 * Rstart) b (μ₂ j) kw (g₂ j) (G₂ j) (V₂ j))
    (core₂ region₂ : ι₂ → Set UnitSphere)
    (hcore₂ : ∀ j, IsCompact (core₂ j)) (hreg₂ : ∀ j, IsOpen (region₂ j))
    (hsub₂ : ∀ j, core₂ j ⊆ region₂ j)
    (pole₂ : ι₂ → UnitSphere) (ρ₂ r₂ : ι₂ → ℝ)
    (hregion₂ : ∀ j, Metric.ball (pole₂ j) (ρ₂ j / J) ⊆ region₂ j)
    (hcov₂ : ∀ y : UnitSphere, ∃ j, y ∈ Metric.ball (pole₂ j) ((ρ₂ j - R) / J))
    (hcap₂ : ∀ j (y : UnitSphere), y ∈ region₂ j →
      (y : Space) ∈ acousticSphericalCap (pole₂ j) (r₂ j))
    (hB₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ region₂ j →
      B₂ j t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticCapBackground (pole₂ j) y
          (acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)))
    (hinit₂ : ∀ j (θ : Angles) (y : UnitSphere), y ∈ region₂ j →
      g₂ j (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω (ε ^ 2 * Rstart) potential velocity (θ, y))
    (hprincipal₂ : ∀ j, ∀ t ∈ Ioo (ε ^ 2 * Rstart) b, ∀ x : X, x.2 ∈ region₂ j →
      FiniteAcousticOutgoingPrincipalBounds mode ε α L 0 C t
        (B₂ j t x, G₂ j [] t x))
    (hread₂ : ∀ j, ∀ t ∈ Icc (ε ^ 2 * Rstart) b, ∀ (θ : Angles) (y : UnitSphere),
      y ∈ region₂ j →
      G₂ j [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) 0 =
        (mode.potentialVariationScale ε)⁻¹ *
          (seedBallOuterReadout α L ε Gb ball (θ, height (t, θ, y), (y : Space)) -
            profileCover (θ, height (t, θ, y), (y : Space))))
    (hreach : ∀ t ∈ Icc (ε ^ 2 * Rstart) b, outgoingReach Kreach ε Rstart t ≤ R) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      graphTrialSeedLift Uo (θ, κ, (ang : Space)) =
        Gb κ + (ε / 2) * graphTrialSeedLift ball (θ, Real.sinh (radialXi α L κ) • (ang : Space)) := by
  let A₂ : ι₂ → FiniteAcousticPatchEvolution mode (ne_of_gt hε) α L δ 0 J Ω
      (ε ^ 2 * Rstart) kw := fun j => {
    stop := b
    time_pos := hab
    margin := μ₂ j
    margin_pos := hμ₂ j
    background := B₂ j
    ambient := amb₂ j
    ambient_smooth := hamb₂ j
    background_eq := hBeq₂ j
    initial := g₂ j
    words := G₂ j
    velocity := V₂ j
    equation := he₂ j
    core := core₂ j
    core_compact := hcore₂ j
    region := region₂ j
    region_open := hreg₂ j
    core_subset_region := hsub₂ j
  }
  exact seedOuter_overlap_of_buffered_caps mode hε hJ hkw hRstart hC hKreach hKC hab.le
    height profile potential velocity hh hf profileCover ha hb A₁ A₂ hstop₁
    (fun _ => le_rfl) pole₁ pole₂ ρ₁ ρ₂ r₁ r₂ hregion₁ hregion₂ hcov₁ hcov₂ hcap₁ hcap₂
    hB₁ hB₂ hinit₁ hinit₂ hprincipal₁ hprincipal₂ hreach hread₁ hread₂

end NLW
