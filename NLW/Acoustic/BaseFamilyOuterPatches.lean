module

public import NLW.Acoustic.OutgoingTwoLevelBootstrap
public import NLW.Acoustic.FiniteNonlinearGluing
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteNonlinearTrace

/-! # Outgoing patch evolutions through `3/2`

Section 4.4, (4.26) and the continuation to `3/2`, and Section 6.3, the region beyond `s₀`. A patch
evolution of `BaseFamilyOuterSlab` needs `stop ≥ 3/2`. Local existence
(`exists_finiteAcousticNonlinearLocalSolution`) supplies the initial words through the energy order,
and the two-level bootstrap (`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`) continues
the evolution of smooth periodic ambient data to `3/2`. The compact set of admissible points
demanded by the bootstrap is built here from a pointwise domain and mass condition on a ball of
states of radius `r` above the ambient background; the energy estimate of Section 4.4 is the named
hypothesis `BaseFamilyOuterTwoLevelEstimate`.

This is a conditional theorem for use at fixed parameters (the limit `δ → 0` in Corollary 6.4): the
tube radius contains `√(4πJ²)` and the generator radius `J` is exponentially large in `1/ε`, so
`Kword` has to be chosen small after `J`, with the exact undamped solution as reference. It does not
treat differences of size `ε ^ B` against an approximate reference.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Ambient" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure

local instance instCompactSpaceUnitSphereBaseFamilyOuterPatches : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 4.4, (4.31) and (4.26), on `[ε² R₀, 3/2]`: for every local evolution on a prefix `[ε²
R₀, b]` with the margin `c / 4` and every choice of its words there are continuous normalized
energies `X`, `Y`, strictly below the allowance initially, satisfying the two prefix inequalities,
and dominating the word norm through order `m - 1` with constant `Kword`. This is the a priori
estimate consumed by `exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`.
-/
@[expose] def BaseFamilyOuterTwoLevelEstimate (ι κ : Type*) [Fintype ι] [Fintype κ]
    (j : ℕ) (C ε R₀ : ℝ) (hε : 0 < ε) (m : ℕ) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (g : C(X, Vec)) (c Kword : ℝ) : Prop :=
  ∀ b : ℝ, ε ^ 2 * R₀ < b → b ≤ 3 / 2 →
    ∀ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
    FiniteAcousticLocalEvolution .outgoing hε.ne' α ℓ δ γ J Ω B (ε ^ 2 * R₀) b (c / 4)
      (m - 5) g G V →
    ∀ (d : ℝ → List Letter → WordL2),
      (∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ w, w.length ≤ m →
        HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (d t w)) →
      ∃ (Xe : ι → ℝ → ℝ) (Y : κ → ℝ → ℝ),
        (∀ i, ContinuousOn (Xe i) (Icc (ε ^ 2 * R₀) b)) ∧
        (∀ k, ContinuousOn (Y k) (Icc (ε ^ 2 * R₀) b)) ∧
        (∀ i, Xe i (ε ^ 2 * R₀) < outgoingBootstrapCap j ε R₀ (ε ^ 2 * R₀)) ∧
        (∀ k, Y k (ε ^ 2 * R₀) < outgoingBootstrapCap j ε R₀ (ε ^ 2 * R₀)) ∧
        (∀ t ∈ Ioc (ε ^ 2 * R₀) b,
          (∀ s ∈ Icc (ε ^ 2 * R₀) t,
            (∀ i, Xe i s ≤ outgoingBootstrapCap j ε R₀ s) ∧
              (∀ k, Y k s ≤ outgoingBootstrapCap j ε R₀ s)) →
          (∀ i, Xe i t ≤ C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) +
            outgoingBootstrapRemainder j C ε R₀ t) ∧
          (∀ k, Y k t ≤ C * (1 + Real.log R₀) ^ (j + 2) *
              outgoingBootstrapLog ε R₀ t ^ ((j + 1) ^ 2) +
            outgoingBootstrapRemainder j C ε R₀ t)) ∧
        (∀ t ∈ Icc (ε ^ 2 * R₀) b,
          √(∑ w ∈ graphWordsThrough Letter (m - 1), ‖d t w‖ ^ 2) ≤
            Kword * ((∑ i, Xe i t) + ∑ k, Y k t))

/-- The tube radius of the two-level bootstrap at `3/2`. -/
@[expose] def baseFamilyOuterTubeRadius (ι κ : Type*) [Fintype ι] [Fintype κ]
    (j : ℕ) (ε R₀ J Kword : ℝ) : ℝ :=
  536 * √(4 * Real.pi * J ^ 2) *
    (Kword * ((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * outgoingBootstrapCap j ε R₀ (3 / 2))

/-- Local existence supplies the initial word bound through any order `m`
for smooth periodic ambient data with admissible initial points. -/
theorem exists_finiteAcousticWordBound_of_periodic_initial
    (m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × Ambient → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Vec)) (f : Ambient → Vec) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (x : X) (z : Vec), c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ Q : ℝ, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q := by
  obtain ⟨T, hT, G, V, he⟩ := exists_finiteAcousticNonlinearLocalSolution (m + 10) (by omega)
    mode hε α ℓ δ γ Ω hJ B F hF hB a g f hf hg hD hc hM
  have ha : a ∈ Icc a (a + T) := ⟨le_rfl, by linarith only [hT]⟩
  refine ⟨_, fun w ↦ shiftedAcousticArrayToL2 (G w a), fun w hw ↦ ?_, le_rfl⟩
  have h := he.hasShiftedAcousticTangentialWord ha w (by omega)
  rwa [he.1] at h

/-- Section 4.4, continuation of the outgoing solution to `3/2`, for one patch: smooth periodic
ambient background `F` and initial data `f`, admissible with mass `c` at every state within distance
`r` of the background on `[ε² R₀, 3/2]`, where `r` exceeds the bootstrap tube radius and bounds the
initial data, give a patch evolution with `stop = 3/2` and margin `c` under the two-level estimate,
whose state stays within `r` of the background. The thresholds depend only on `j` and `C`.

This is a conditional theorem for use at fixed parameters (the limit `δ → 0` in Corollary 6.4): the
tube radius contains `√(4πJ²)` and the generator radius `J` is exponentially large in `1/ε`, so
`Kword` has to be chosen small after `J`, with the exact undamped solution as reference. It does not
treat differences of size `ε ^ B` against an approximate reference. -/
theorem exists_outgoingPatchEvolution_threeHalves
    {ι κ : Type*} [Fintype ι] [Fintype κ] (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ),
    ∀ {R₀ ε : ℝ}, Rmin ≤ R₀ → (hε : 0 < ε) → ε < εmax → ε ^ 2 * R₀ < 3 / 2 →
    ∀ (m : ℕ), 12 ≤ m → ∀ (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ), 4 ≤ J →
    ∀ (F : ℝ × Ambient → FiniteAcousticBackground), ContDiff ℝ ∞ F →
    (∀ (t s : ℝ) (y : UnitSphere), Function.Periodic (fun r ↦ F (t, ((r, s), y))) 1) →
    (∀ (t r : ℝ) (y : UnitSphere), Function.Periodic (fun s ↦ F (t, ((r, s), y))) 1) →
    ∀ (f : Ambient → Vec), ContDiff ℝ ∞ f →
    (∀ (s : ℝ) (y : UnitSphere), Function.Periodic (fun r ↦ f ((r, s), y)) 1) →
    (∀ (r : ℝ) (y : UnitSphere), Function.Periodic (fun s ↦ f ((r, s), y)) 1) →
    ∀ {c Kword r : ℝ}, 0 < c → 0 ≤ Kword →
    baseFamilyOuterTubeRadius ι κ j ε R₀ J Kword ≤ r →
    (∀ (θ : ℝ × ℝ) (y : UnitSphere), ‖f (θ, y)‖ ≤ r) →
    (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : ℝ × ℝ) (y : UnitSphere) (u : Vec), ‖u‖ ≤ r →
      (F (t, (θ, y)), u) ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ ∧
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ
          (F (t, (θ, y)), u)).1 *ᵥ z)) →
    (∀ (B : ℝ → C(X, FiniteAcousticBackground)) (g : C(X, Vec)),
      (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) →
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) →
      BaseFamilyOuterTwoLevelEstimate ι κ j C ε R₀ hε m α ℓ δ γ J Ω B g c Kword) →
    ∀ (core region : Set UnitSphere), IsCompact core → IsOpen region → core ⊆ region →
    ∃ P : FiniteAcousticPatchEvolution .outgoing hε.ne' α ℓ δ γ J Ω (ε ^ 2 * R₀) (m - 5),
      P.stop = 3 / 2 ∧ P.margin = c ∧ P.core = core ∧ P.region = region ∧
      (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        P.background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) ∧
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        P.initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y)) ∧
      ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ x : X, ‖P.words [] t x‖ ≤ r := by
  obtain ⟨Rmin, hRmin, εmax, hεmax, hboot⟩ :=
    exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget (ι := ι) (κ := κ) j C hC
  refine ⟨Rmin, hRmin, εmax, hεmax, ?_⟩
  intro R₀ ε hR hε hεs haD m hm α ℓ δ γ J Ω hJ F hF hF₁ hF₂ f hf hf₁ hf₂ c Kword r hc hKw hr
    hfr hpt hEst core region hcore hreg hsub
  set a := ε ^ 2 * R₀ with ha_def
  obtain ⟨B, hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous hF₁ hF₂
  obtain ⟨g, hg⟩ := exists_shiftedAcousticTrace_of_periodic f hf.continuous hf₁ hf₂
  have hBc : Continuous B := (finiteAcousticBackground_regular_of_ambient 4 B F hF hB).1.continuous
  have hBj : Continuous (fun q : ℝ × X ↦ B q.1 q.2) :=
    ContinuousEval.continuous_eval.comp (hBc.prodMap continuous_id)
  let K : Set FiniteAcousticPoint :=
    (fun q : ℝ × X × Vec ↦ (B q.1 q.2.1, q.2.2)) ''
      (Icc a (3 / 2) ×ˢ (univ : Set X) ×ˢ closedBall (0 : Vec) r)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))).image ?_
    exact (hBj.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have hmem (t : ℝ) (ht : t ∈ Icc a (3 / 2)) (x : X) (u : Vec) (hu : ‖u‖ ≤ r) :
      (B t x, u) ∈ K :=
    ⟨(t, x, u), ⟨ht, mem_univ _, by simpa using hu⟩, rfl⟩
  have hK' (p : FiniteAcousticPoint) (hp : p ∈ K) :
      p ∈ finiteAcousticPointDomain .outgoing ε α ℓ γ ∧
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ γ p).1 *ᵥ z) := by
    obtain ⟨⟨t, x, u⟩, ⟨ht, -, hu⟩, rfl⟩ := hp
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hx := hB t θ y
    change B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = _ at hx
    have h := hpt t ht θ y u (by simpa using hu)
    rw [← hx] at h
    exact h
  have hgr (x : X) : ‖g x‖ ≤ r := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    change ‖g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)‖ ≤ r
    rw [hg θ y]
    exact hfr θ y
  have haI : a ∈ Icc a (3 / 2) := ⟨le_rfl, haD.le⟩
  have hInitial (x : X) : (B a x, g x) ∈ K := hmem a haI x (g x) (hgr x)
  obtain ⟨Q, hQ⟩ := exists_finiteAcousticWordBound_of_periodic_initial m .outgoing hε.ne'
    α ℓ δ γ Ω hJ B F hF hB a g f hf hg (fun x ↦ (hK' _ (hInitial x)).1) hc
    (fun x z ↦ (hK' _ (hInitial x)).2 z)
  obtain ⟨R, G, V, he, htube⟩ := hboot hR hε hεs haD m hm α ℓ δ γ Ω hJ B F hF hB g hQ hc hKw hK
    (fun p hp ↦ (hK' p hp).1) hInitial (fun p hp ↦ (hK' p hp).2)
    (fun t ht x u hu ↦ hmem t ht x u (hu.trans hr)) (hEst B g hB hg)
  let P : FiniteAcousticPatchEvolution .outgoing hε.ne' α ℓ δ γ J Ω a (m - 5) :=
    { stop := 3 / 2
      time_pos := haD
      margin := c
      margin_pos := hc
      background := B
      ambient := F
      ambient_smooth := hF
      background_eq := hB
      initial := g
      words := G
      velocity := V
      equation := he
      core := core
      core_compact := hcore
      region := region
      region_open := hreg
      core_subset_region := hsub }
  refine ⟨P, rfl, rfl, rfl, rfl, hB, hg, fun t ht x ↦ ?_⟩
  obtain ⟨⟨t', x', u⟩, ⟨-, -, hu⟩, he'⟩ := (htube t ht).2 x
  have hu' : u = G [] t x := congrArg Prod.snd he'
  rw [← hu']
  simpa using hu

/-- The compact hemisphere core of a cap of radius `r < 1` lies in the open
cap. -/
theorem acousticPhysicalChartCore_subset_cap (pole : UnitSphere) {r : ℝ} (hr : 0 < r)
    (hr₁ : r < 1) :
    acousticPhysicalChartCore pole r ⊆
      {y : UnitSphere | (y : Space) ∈ acousticSphericalCap pole r} := by
  intro y hy
  apply (mem_acousticSphericalCap_iff hr hr₁).mpr
  have hs := (sq_lt_sq₀ (half_pos hr).le hr.le).mpr (half_lt_self hr)
  have h₁ : 0 ≤ 1 - r ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [one_pow] using ((sq_le_sq₀ hr.le zero_le_one).mpr hr₁.le)
  exact (Real.sqrt_lt_sqrt h₁ (sub_lt_sub_left hs 1)).trans_le hy

/-- Section 6.3, the outgoing patches through `3/2` on the caps of radius `1/4` about finitely many
poles. The background of each patch is the common physical tensor background read in the cap frame,
its initial array is the physical initial array of `potential` and `velocity` at `ε² R₀`, both on
the open cap; outside, both are clamped through a smooth retraction `ρ i` of the sphere into the cap
of radius `1/2`. Admissibility with mass `c` is required on the caps of radius `1/2` for all states
within `r` of the background, and the energy estimate `BaseFamilyOuterTwoLevelEstimate` for each
clamped evolution. These patches supply the fields `patch_stop`, `patch_mass`, `patch_background`
and `patch_initial` of `BaseFamilyOuterSlab`.

This is a conditional theorem for use at fixed parameters (the limit `δ → 0` in Corollary 6.4): the
tube radius contains `√(4πJ²)` and the generator radius `J` is exponentially large in `1/ε`, so
`Kword` has to be chosen small after `J`, with the exact undamped solution as reference. It does not
treat differences of size `ε ^ B` against an approximate reference. -/
theorem exists_outgoingCapPatches_threeHalves
    {ι κ : Type*} [Fintype ι] [Fintype κ] (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Rmin ≥ (1 : ℝ), ∃ εmax > (0 : ℝ),
    ∀ {R₀ ε : ℝ}, Rmin ≤ R₀ → (hε : 0 < ε) → ε < εmax → ε ^ 2 * R₀ < 3 / 2 →
    ∀ (m : ℕ), 12 ≤ m → ∀ (α ℓ δ : ℝ) {J : ℝ} (Ω : ℝ × ℝ), 4 ≤ J →
    ∀ (height reference potential velocity : Phys → ℝ),
    ContDiff ℝ ∞ height → ContDiff ℝ ∞ reference → ContDiff ℝ ∞ potential →
    ContDiff ℝ ∞ velocity → AcousticPhysicalPeriodic height →
    AcousticPhysicalPeriodic reference → AcousticPhysicalPeriodic potential →
    AcousticPhysicalPeriodic velocity →
    (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
    (∀ (p y : UnitSphere) (θ : ℝ × ℝ), (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      acousticPhysicalInitialPoint .outgoing ε J Ω (ε ^ 2 * R₀) height reference potential
        velocity p y θ ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0) →
    ∀ {c : ℝ}, 0 < c →
    (∀ (p y : UnitSphere) (θ : ℝ × ℝ), (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients .outgoing ε α ℓ δ 0
          (acousticPhysicalInitialPoint .outgoing ε J Ω (ε ^ 2 * R₀) height reference potential
            velocity p y θ) y).1 *ᵥ z)) →
    ∀ {n : ℕ} (pole : Fin n → UnitSphere) (ρ : Fin n → Space → UnitSphere),
    (∀ i, ContDiff ℝ ∞ (fun y ↦ (ρ i y : Space))) →
    (∀ i y, (ρ i y : Space) ∈ acousticSphericalCap (pole i) (1 / 2)) →
    (∀ i (y : UnitSphere), (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) → ρ i y = y) →
    ∀ {Kword r : ℝ}, 0 ≤ Kword → baseFamilyOuterTubeRadius ι κ j ε R₀ J Kword ≤ r →
    (∀ i (θ : ℝ × ℝ) (y : UnitSphere),
      ‖acousticPhysicalInitialArray .outgoing ε J Ω (ε ^ 2 * R₀) potential velocity
        (θ, (ρ i y : Space))‖ ≤ r) →
    (∀ i, ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap (pole i) (1 / 2) → ∀ u : Vec, ‖u‖ ≤ r →
      let p : FiniteAcousticPoint := (acousticCapBackground (pole i) y
        (acousticPhysicalTensorBackground .outgoing ε J Ω height reference (t, θ, y)), u)
      p ∈ finiteAcousticPointDomain .outgoing ε α ℓ 0 ∧
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients .outgoing ε α ℓ δ 0 p).1 *ᵥ z)) →
    (∀ i (B : ℝ → C(X, FiniteAcousticBackground)) (g : C(X, Vec)),
      (∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticCapBackground (pole i) (ρ i y)
            (acousticPhysicalTensorBackground .outgoing ε J Ω height reference
              (t, θ, (ρ i y : Space)))) →
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray .outgoing ε J Ω (ε ^ 2 * R₀) potential velocity
            (θ, (ρ i y : Space))) →
      BaseFamilyOuterTwoLevelEstimate ι κ j C ε R₀ hε m α ℓ δ 0 J Ω B g c Kword) →
    ∃ P : Fin n → FiniteAcousticPatchEvolution .outgoing hε.ne' α ℓ δ 0 J Ω (ε ^ 2 * R₀) (m - 5),
      (∀ i, (P i).stop = 3 / 2) ∧ (∀ i, (P i).margin = c) ∧
      (∀ i, (P i).region = {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)}) ∧
      (∀ i t (θ : ℝ × ℝ) (y : UnitSphere), y ∈ (P i).region →
        (P i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticCapBackground (pole i) y
            (acousticPhysicalTensorBackground .outgoing ε J Ω height reference (t, θ, y))) ∧
      (∀ i (θ : ℝ × ℝ) (y : UnitSphere), y ∈ (P i).region →
        (P i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray .outgoing ε J Ω (ε ^ 2 * R₀) potential velocity (θ, y)) ∧
      ∀ i, ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ x : X, ‖(P i).words [] t x‖ ≤ r := by
  obtain ⟨Rmin, hRmin, εmax, hεmax, hpatch⟩ :=
    exists_outgoingPatchEvolution_threeHalves (ι := ι) (κ := κ) j C hC
  refine ⟨Rmin, hRmin, εmax, hεmax, ?_⟩
  intro R₀ ε hR hε hεs haD m hm α ℓ δ J Ω hJ height reference potential velocity hh href hp hv
    hhp hrp hpp hvp hrate hdom c hc hM n pole ρ hρ hρs hρr Kword r hKw hr hfr hpt hEst
  set a := ε ^ 2 * R₀ with ha_def
  obtain ⟨g₀, A, hg₀, hread, hrad, -⟩ :=
    exists_finiteAcousticCharts_of_periodicScalarData .outgoing hε.ne' J Ω α ℓ δ a height
      reference potential velocity hh href hp hv hhp hrp hpp hvp hrate hdom c hc hM
  have hout (i : Fin n) (y : Space) : (ρ i y : Space) ∈ acousticSphericalCap (pole i)
      (A (pole i)).outerRadius := by
    rw [(hrad (pole i)).2]
    exact hρs i y
  have hinit (i : Fin n) (θ : ℝ × ℝ) (y : Space) :
      (A (pole i)).initial (θ, ρ i y) =
        acousticPhysicalInitialArray .outgoing ε J Ω a potential velocity (θ, (ρ i y : Space)) :=
    ((A (pole i)).initial_eq θ (ρ i y) (hout i y)).symm.trans (hg₀ θ (ρ i y))
  have hlocal (i : Fin n) := by
    let Ai := A (pole i)
    let F : ℝ × Ambient → FiniteAcousticBackground :=
      fun q ↦ Ai.background (q.1, (q.2.1, ρ i q.2.2))
    let f : Ambient → Vec := fun q ↦ Ai.initial (q.1, ρ i q.2)
    have hF : ContDiff ℝ ∞ F := Ai.smooth_background.comp_contDiff
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((hρ i).comp contDiff_snd.snd)))
      (fun q ↦ hout i q.2.2)
    have hf : ContDiff ℝ ∞ f := Ai.smooth_initial.comp_contDiff
      (contDiff_fst.prodMk ((hρ i).comp contDiff_snd)) (fun q ↦ hout i q.2)
    have hFe (t : ℝ) (θ : ℝ × ℝ) (y : Space) : F (t, (θ, y)) =
        acousticCapBackground (pole i) (ρ i y)
          (acousticPhysicalTensorBackground .outgoing ε J Ω height reference
            (t, θ, (ρ i y : Space))) :=
      hread (pole i) (t, (θ, ρ i y))
    have hfe (θ : ℝ × ℝ) (y : Space) : f (θ, y) =
        acousticPhysicalInitialArray .outgoing ε J Ω a potential velocity (θ, (ρ i y : Space)) :=
      hinit i θ y
    have hper₁ (v : ℝ) (y : UnitSphere) : Function.Periodic (fun u ↦ f ((u, v), y)) 1 := by
      intro u
      change Ai.initial ((u + 1, v), ρ i y) = Ai.initial ((u, v), ρ i y)
      rw [← Ai.initial_eq _ _ (hout i y), ← Ai.initial_eq _ _ (hout i y), AddCircle.coe_add,
        AddCircle.coe_period, add_zero]
    have hper₂ (u : ℝ) (y : UnitSphere) : Function.Periodic (fun v ↦ f ((u, v), y)) 1 := by
      intro v
      change Ai.initial ((u, v + 1), ρ i y) = Ai.initial ((u, v), ρ i y)
      rw [← Ai.initial_eq _ _ (hout i y), ← Ai.initial_eq _ _ (hout i y), AddCircle.coe_add,
        AddCircle.coe_period, add_zero]
    have hlt : (1 / 4 : ℝ) < 1 := by norm_num
    exact hpatch hR hε hεs haD m hm α ℓ δ 0 Ω hJ F hF
      (fun t v y ↦ Ai.background_periodic₁ t v (ρ i y) (hout i y))
      (fun t u y ↦ Ai.background_periodic₂ t u (ρ i y) (hout i y))
      f hf hper₁ hper₂ hc hKw hr
      (fun θ y ↦ (hfe θ y).symm ▸ hfr i θ y)
      (fun t ht θ y u hu ↦ (hFe t θ y).symm ▸ hpt i t ht θ (ρ i y) (hρs i y) u hu)
      (fun B g hB hg ↦ hEst i B g (fun t θ y ↦ (hB t θ y).trans (hFe t θ y))
        (fun θ y ↦ (hg θ y).trans (hfe θ y)))
      (acousticPhysicalChartCore (pole i) (1 / 4))
      {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)}
      (isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)).isCompact
      (continuous_subtypeVal.isOpen_preimage _ (isOpen_acousticSphericalCap _ _))
      (acousticPhysicalChartCore_subset_cap (pole i) (by norm_num) hlt)
  choose P hstop hmargin _ hregion hbg hin htube using hlocal
  refine ⟨P, hstop, hmargin, hregion, ?_, ?_, htube⟩
  · intro i t θ y hy
    rw [hregion i] at hy
    rw [hbg i t θ y]
    exact (hread (pole i) (t, (θ, ρ i y))).trans (by rw [hρr i y hy])
  · intro i θ y hy
    rw [hregion i] at hy
    rw [hin i θ y]
    exact (hinit i θ y).trans (by rw [hρr i y hy])

end NLW
