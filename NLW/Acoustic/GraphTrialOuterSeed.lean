module

public import NLW.Acoustic.GraphTrialSeedInputs
public import NLW.Acoustic.OuterPhysicalPhaseBounds
public import NLW.Acoustic.FinitePhysicalHessian
import all NLW.Acoustic.FiniteNonlinearGalerkin
public import NLW.Acoustic.ScaledModelEstimate

/-! # Reading the continued seed in the endpoint charts

The continuation is constructed in independent slow angles. The seed notation
uses a translated and rescaled lift, whereas the physical derivative estimates
are on the unshifted null profile. We give the exact encoding and transfer the
comparison bounds to the endpoint budget. -/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- Encode an unshifted continued profile in the seed lift, subtracting the
radial background and the tapered comparison before changing the clock. -/
@[expose] noncomputable def seedOuterLift (K ε : ℝ) (Ω : Angles)
    (H d Gb : ℝ → ℝ) (P U : Cover → ℝ) (q : Cover) : ℝ :=
  let κ := q.2.1
  let p := (q.1 - (H κ / ε) • Ω, q.2)
  d κ * (2 / ε) * (U p - Gb κ - (1 - acousticRamp (K / 4) (K / 2) κ) * P p)

/-- The encoding recovers the actual continued profile on any orbit, not just
on its time-zero slice. -/
theorem seedOuterGraph_seedOuterLift {ε : ℝ} (hε : ε ≠ 0) (K : ℝ) (Ω : Angles)
    (Θ : ℝ → Angles) (H d Gb : ℝ → ℝ) (P U : Cover → ℝ) (hd : ∀ κ, d κ ≠ 0) :
    seedOuterGraph K ε Ω Θ H d Gb (fun q ↦ P (Θ q.1, q.2))
      (seedOuterLift K ε Ω H d Gb P U) = fun q ↦ U (Θ q.1, q.2) := by
  funext q
  simp only [seedOuterGraph, seedOuterLift, add_sub_cancel_right]
  field_simp [hε, hd q.2.1]
  ring

/-- **Continuation of the exact phase** (Corollary 6.4): regularity of an ambient continuation in
unshifted null coordinates supplies `hv` in `graphTrialFrozenBase_endpoint_inputs`. No regularity at
the polar axis is needed for the outer branch. -/
theorem seed_outer_chart_regular {n : ℕ∞ω} {α L K ε : ℝ} {Ω : Angles}
    {H d Gb : ℝ → ℝ} {P U : Cover → ℝ}
    (hn : n ≤ ∞) (hαL : 0 < α * L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hε : ε ≠ 0) (hd : ∀ κ, d κ ≠ 0)
    (hU : ∀ q : Cover, q.2.2 ≠ 0 → ContDiffAt ℝ n U q) :
    ∀ z : Slow, interiorSimilarityRadius α L K < ‖z.2‖ →
      ContDiffAt ℝ n (fun z : Slow ↦ outerSimilarityGraph α L
        (seedOuterGraph K ε Ω (fun _ ↦ z.1) H d Gb (fun q ↦ P (z.1, q.2))
          (seedOuterLift K ε Ω H d Gb P U)) (0, z.2)) z := by
  intro z hz
  have hr : 0 < interiorSimilarityRadius α L K := by
    unfold interiorSimilarityRadius
    exact div_pos (by linarith only [hscale]) (by positivity)
  have hy : z.2 ≠ 0 := norm_pos_iff.mp (hr.trans hz)
  have hnorm : ContDiffAt ℝ n (fun p : Slow ↦ ‖p.2‖) z :=
    (contDiffAt_norm ℝ hy).fun_comp z contDiffAt_snd
  have hk : ContDiffAt ℝ n (fun p : Slow ↦ (nullPlaneCoords (α * L) 1 ‖p.2‖).2) z := by
    change ContDiffAt ℝ n (fun p : Slow ↦ (1 - ‖p.2‖) / (α * L * (1 + ‖p.2‖))) z
    exact (contDiffAt_const.sub hnorm).div
      (contDiffAt_const.mul (contDiffAt_const.add hnorm)) (by positivity)
  have ha : ContDiffAt ℝ n (fun p : Slow ↦ (sphereNormalize p.2 : Space)) z :=
    ((contDiffAt_sphereNormalize hy).of_le hn).fun_comp z contDiffAt_snd
  let φ (p : Slow) : Cover :=
    (p.1, (nullPlaneCoords (α * L) 1 ‖p.2‖).2, (sphereNormalize p.2 : Space))
  have hφ : ContDiffAt ℝ n φ z := contDiffAt_fst.prodMk (hk.prodMk ha)
  have hnonzero : (φ z).2.2 ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp (sphereNormalize z.2).property).trans_ne one_ne_zero)
  have he : (fun p : Slow ↦ outerSimilarityGraph α L
        (seedOuterGraph K ε Ω (fun _ ↦ p.1) H d Gb (fun q ↦ P (p.1, q.2))
          (seedOuterLift K ε Ω H d Gb P U)) (0, p.2)) =
      fun p : Slow ↦ α * U (φ p) + Real.log (1 + ‖p.2‖) := by
    funext p
    rw [seedOuterGraph_seedOuterLift hε K Ω _ H d Gb P U hd]
    rfl
  rw [he]
  exact (contDiffAt_const.mul ((hU _ hnonzero).fun_comp z hφ)).add
    ((contDiffAt_const.add hnorm).log (by positivity))

/-- **Continuation of the exact phase** (Corollary 6.4): a cover by comparison profiles with
controlled errors supplies the exact endpoint outer budget. The radial error measures the derivative
of the potential, which is half the error in the radial velocity. -/
theorem seed_outer_budget_of_comparison_cover
    {ι : Type*} {α L K ε a₀ B T A m M eB eT eA eR : ℝ} {Ω : Angles}
    {H d Gb : ℝ → ℝ} {P F : Cover → ℝ}
    (hα : 0 ≤ α) (heA : 0 ≤ eA) (hr : 2 * eR ≤ m) (ht : α * (T + eT) ≤ 1 / 2)
    (D : Angles → ℝ → ι → Set UnitSphere) (cover : ∀ θ κ y, ∃ i, y ∈ D θ κ i)
    (hlocal : ∀ (θ : Angles) (κ : ℝ), κ ∈ Icc (-(1 / 4 : ℝ)) K →
      ∀ i, ∀ y ∈ D θ κ i, ∃ V : Chart → ℝ,
        let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
          (fun q ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
        let p : Chart := (0, κ, (y : Space))
        let J := nullSphereRadius (α * L)
        DifferentiableAt ℝ V p ∧ DifferentiableAt ℝ (G - V) p ∧
        |V p| ≤ B ∧ |fderiv ℝ V p (1, 0, 0)| ≤ T ∧
        ‖phaseGraphAngularGradient J V 0 κ y‖ ≤ A ∧
        2 * m ≤ phaseGraphRadial V p ∧ phaseGraphRadial V p ≤ M ∧
        |(G - V) p| ≤ eB ∧ |fderiv ℝ (G - V) p (1, 0, 0)| ≤ eT ∧
        (∀ v : Space, inner ℝ (y : Space) v = 0 →
          |fderiv ℝ (G - V) p (0, 0, J⁻¹ • v)| ≤ eA * ‖v‖) ∧
        |fderiv ℝ (G - V) p (0, 1, 0)| ≤ eR) :
    ∀ θ : Angles, ∀ t > a₀, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F
      DifferentiableAt ℝ G (t, κ, (ang : Space)) ∧
      m ≤ phaseGraphRadial G (t, κ, (ang : Space)) ∧
      phaseGraphRadial G (t, κ, (ang : Space)) ≤ M + 2 * eR ∧
      ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G t κ ang‖ ≤ A + eA ∧
      α * |fderiv ℝ G (t, κ, (ang : Space)) (1, 0, 0)| ≤ 1 / 2 := by
  have h0 (θ : Angles) (κ : ℝ) (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) :=
    outer_phase_bounds_on_slice_of_comparison_cover (D θ κ) (cover θ κ) heA hr
      (hlocal θ κ hκ)
  intro θ t _
  apply seed_outer_budget_of_timeZero (α := α) (L := L) (m := m) (M := M + 2 * eR)
    (A := A + eA) (P := P) (F := F) _ θ t
  intro θ' κ hκ y
  obtain ⟨hd, _, hT, hA, hm, hM⟩ := h0 θ' κ hκ y
  exact ⟨hd, hm, hM, hA, (mul_le_mul_of_nonneg_left hT hα).trans ht⟩

open scoped Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The second jet read from the finite system, adding the comparison jet to
the physical Hessian of the potential perturbation. -/
@[expose] noncomputable def seedOuterPhysicalSecondJet (mode : FiniteGraphNormalization)
    (ε : ℝ) (p : FiniteAcousticPoint) (V : Vec) (W : Fin 4 → Vec) : AcousticOuterSecondJet :=
  let η := mode.eta ε
  let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * p.2 i.succ.succ
  let u := p.2 1 - η * q 0
  let pt : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * V i.succ.succ
  let ut := V 1 - η * pt 0
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i k => (finiteGraphWeight ε k)⁻¹ * W i k.succ.succ
  let Yu : Fin 4 → ℝ := fun i => W i 1 - η * P i 0
  let b := mode.b ε p.speed
  let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
  let v := finitePhysicalJetV b u q
  let H := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
  let K := S * H * Sᵀ + Matrix.of fun i k => p.connection i k ⬝ᵥ v
  p.prevSecond + mode.potentialVariationScale ε •
    ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3]

/-- Read the scalar null equation from a compatible physical section of the
finite system. The two jet identities specify the coordinate identification of
the recovered potential, independently of any equation for that potential. -/
theorem scaledAcousticGraphRhs_eq_zero_of_physical_section
    (mode : FiniteGraphNormalization) {ε J α L δ : ℝ} (Ω : Angles)
    (hε : ε ≠ 0) (hJ : J ≠ 0)
    (height profile : AcousticPhysicalSectionPoint → ℝ)
    (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : AcousticPhysicalSectionPoint, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (g : List Letter → C(X, Vec))
    (hG : ∀ w : List Letter, w.length < 2 → ∀ j : Letter,
      HasDerivAt (fun u => (g w).comp (finiteAcousticTangentialFlow J j u)) (g (j :: w)) 0)
    (hgrad : ∀ (θ : Angles) (y : UnitSphere) (j : Fin 4),
      (finiteGraphWeight ε j)⁻¹ *
        g [] (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) j.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (g []) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2)
    (t : ℝ) (θ : Angles) (y pole : UnitSphere) (V : Vec)
    {r μ : ℝ} (hcap : (y : Space) ∈ acousticSphericalCap pole r) (hμ : 0 < μ)
    {G : Chart → ℝ} {a κ : ℝ}
    (hs : ContDiffAt ℝ 2 G (a, κ, (y : Space))) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let p : FiniteAcousticPoint :=
      (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
        (t, θ, y)), g [] x)
    let W : Fin 4 → Vec := finiteAcousticClockDirections Ω (fun j => g [j] x)
    let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ y
      (acousticCapBasis pole y hcap)
    p ∈ finiteAcousticPointDomain mode ε α L 0 →
    (∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w)) →
    Matrix.of C.1 *ᵥ V + (∑ i, Matrix.of (C.2.1 i) *ᵥ W i) =
      Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 →
    p.height = κ → finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j →
    seedOuterPhysicalSecondJet mode ε p V W = acousticOuterSecond j →
    scaledAcousticGraphRhs α L δ G a κ y = 0 := by
  intro x p W C j hdom hmass hsys hκ hfirst hsecond
  have hz := finiteAcousticPhysicalPoint_local_residual_of_height mode hε hJ α L δ Ω
    height profile g hG hgrad t θ y pole V hμ hh hnz hcap hdom hmass hsys
  change acousticOuterResidual α L p.height δ (finiteAcousticPointJet mode ε 0 p)
    (seedOuterPhysicalSecondJet mode ε p V W) = 0 at hz
  rw [hκ, hfirst, hsecond, acousticOuterResidual, acousticOuterJet_split] at hz
  have hseg : p.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L p.height ≠ 0 ∧
      acousticOuterNumerator α L p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 := hdom
  have he := hseg.2 1 (right_mem_Icc.mpr zero_le_one)
  rw [AffineMap.lineMap_apply_one, hκ, hfirst] at he
  have hw : phaseGraphSlope α G (a, κ, (y : Space)) ≠ 0 := he.2.2
  rwa [← scaledAcousticGraphJet_scaledRhs_eq (acousticCapBasis_apply pole y hcap 0) hs he.1 hw]

/-- **Continuation of the exact phase** (Corollary 6.4): the physical matrix system on sections
covering the open null slab supplies `hcontinued` for the encoded seed. The first and second jet
identifications are required at the section that reads each null point. -/
theorem seed_outer_continued_of_physical_sections
    (mode : FiniteGraphNormalization) {α L K ε δ J μ r : ℝ} {Ω : Angles}
    {H d Gb : ℝ → ℝ} {P U : Cover → ℝ}
    (hε : ε ≠ 0) (hJ : J ≠ 0) (hμ : 0 < μ) (hd : ∀ κ, d κ ≠ 0)
    (hU : ∀ (θ : Angles) (κ : ℝ), κ ∈ Ioo (-(1 / 4 : ℝ)) K → ∀ y : UnitSphere,
      ContDiffAt ℝ 2 U (θ, κ, (y : Space)))
    (height profile : AcousticPhysicalSectionPoint → ℝ)
    (hh : ContDiff ℝ ∞ height)
    (hnz : ∀ x : AcousticPhysicalSectionPoint, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (g : ℝ → List Letter → C(X, Vec)) (V : ℝ → X → Vec)
    (hsections : ∀ (θ : Angles) (κ : ℝ), κ ∈ Ioo (-(1 / 4 : ℝ)) K → ∀ y : UnitSphere,
      ∃ (t : ℝ) (pole : UnitSphere) (hcap : (y : Space) ∈ acousticSphericalCap pole r),
        let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
        let p : FiniteAcousticPoint :=
          (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile
            (t, θ, y)), g t [] x)
        let W : Fin 4 → Vec := finiteAcousticClockDirections Ω (fun j => g t [j] x)
        let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
        let j := scaledAcousticGraphJet (nullSphereRadius (α * L))
          (fun q : Chart ↦ U (q.1 • (ε⁻¹ • Ω) + θ, q.2)) 0 κ y (acousticCapBasis pole y hcap)
        (∀ w : List Letter, w.length < 2 → ∀ j : Letter,
          HasDerivAt (fun u => (g t w).comp (finiteAcousticTangentialFlow J j u))
            (g t (j :: w)) 0) ∧
        (∀ (θ' : Angles) (y' : UnitSphere) (i : Fin 4),
          (finiteGraphWeight ε i)⁻¹ *
            g t [] (((θ'.1 : UnitAddCircle), (θ'.2 : UnitAddCircle)), y') i.succ.succ =
            fderiv ℝ (fun z => finiteAcousticAmbientLift (g t []) z 0) (θ', y')
              (acousticPhysicalSectionGenerators J Ω (y' : Space) i.succ).2) ∧
        p ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        (∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w)) ∧
        (Matrix.of C.1 *ᵥ V t x + (∑ i, Matrix.of (C.2.1 i) *ᵥ W i) =
          Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2) ∧
        p.height = κ ∧ finiteAcousticPointJet mode ε 0 p = acousticOuterFirst j ∧
        seedOuterPhysicalSecondJet mode ε p (V t x) W = acousticOuterSecond j) :
    ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ ang : UnitSphere,
      let G := seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
        (fun q ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) (seedOuterLift K ε Ω H d Gb P U)
      ContDiffAt ℝ 2 G (0, κ, (ang : Space)) ∧
      scaledAcousticGraphRhs α L δ G 0 κ ang = 0 := by
  intro θ κ hκ y
  dsimp only
  rw [seedOuterGraph_seedOuterLift hε K Ω _ H d Gb P U hd]
  let f (q : Chart) : Cover := (q.1 • (ε⁻¹ • Ω) + θ, q.2)
  have hf : ContDiff ℝ 2 f := by
    exact ((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd
  have h0 : f (0, κ, (y : Space)) = (θ, κ, (y : Space)) := by simp [f]
  have hs : ContDiffAt ℝ 2 (U ∘ f) (0, κ, (y : Space)) :=
    ((h0.symm ▸ hU θ κ hκ y : ContDiffAt ℝ 2 U (f (0, κ, (y : Space))))).comp _ hf.contDiffAt
  refine ⟨hs, ?_⟩
  obtain ⟨t, pole, hcap, hG, hgrad, hdom, hmass, hsys, hheight, hfirst, hsecond⟩ :=
    hsections θ κ hκ y
  exact scaledAcousticGraphRhs_eq_zero_of_physical_section mode Ω hε hJ height profile
    hh hnz (g t) hG hgrad t θ y pole (V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    hcap hμ hs hdom hmass hsys hheight hfirst hsecond

/-- On the untapered side of the matching region, agreement with the interior
null profile preserves the original interior lift. This is pointwise, so it
can be used on an entire overlap as well as on the matching sphere. -/
theorem seedOuterLift_eq_on_overlap {K ε : ℝ} {Ω : Angles} {H d Gb : ℝ → ℝ}
    {P U F : Cover → ℝ} {q : Cover}
    (hK : 0 < K) (hε : ε ≠ 0) (hd : d q.2.1 ≠ 0) (hq : K / 2 ≤ q.2.1)
    (hmatch : U (q.1 - (H q.2.1 / ε) • Ω, q.2) =
      Gb q.2.1 + (ε / 2) * ((d q.2.1)⁻¹ * F q)) :
    seedOuterLift K ε Ω H d Gb P U q = F q := by
  have hr : acousticRamp (K / 4) (K / 2) q.2.1 = 1 :=
    acousticRamp_eq_one (by linarith only [hK]) hq
  simp only [seedOuterLift, hmatch, hr,
    sub_self, zero_mul, sub_zero, add_sub_cancel_left]
  field_simp [hε, hd]

/-- A value trace at the matching sphere does not determine even the radial
velocity of a smooth extension. The continuation needs normal Cauchy data. -/
theorem exists_same_outer_trace_different_radial (K : ℝ) :
    ∃ U V : Chart → ℝ, ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧
      (∀ a : ℝ, ∀ y : Space, U (a, K, y) = V (a, K, y)) ∧
      ∀ a : ℝ, ∀ y : Space, phaseGraphRadial U (a, K, y) ≠ phaseGraphRadial V (a, K, y) := by
  refine ⟨fun _ ↦ 0, fun q ↦ q.2.1 - K, contDiff_const, contDiff_snd.fst.sub contDiff_const,
    fun _ _ ↦ (sub_self K).symm, ?_⟩
  intro a y
  have hV : HasFDerivAt (fun q : Chart ↦ q.2.1 - K)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
      (a, K, y) := (hasFDerivAt_fst.comp _ hasFDerivAt_snd).sub_const K
  rw [phaseGraphRadial, phaseGraphRadial, hV.fderiv]
  norm_num [ContinuousLinearMap.comp_apply]

end NLW
