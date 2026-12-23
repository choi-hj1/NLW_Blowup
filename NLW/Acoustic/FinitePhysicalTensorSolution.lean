module

public import NLW.Acoustic.FinitePhysicalFrames
public import NLW.Acoustic.ShiftedPhysicalCompletion
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Tensor fields of a periodic moving acoustic section -/

public section

namespace NLW

noncomputable section

open ContinuousLinearMap Filter Matrix Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => AcousticPhysicalDirection
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ

/-- Period-one translations of the two independent angle coordinates on the lift. -/
def acousticPhysicalAnglePeriod (i : Fin 2) : P :=
  (0, Fin.cases (1, 0) (fun _ => (0, 1)) i, 0)

/-- Periodicity on the lifted torus, with height and the ambient sphere argument fixed. -/
def AcousticPhysicalPeriodic {A : Type*} (f : P → A) : Prop :=
  ∀ i, Function.Periodic f (acousticPhysicalAnglePeriod i)

theorem AcousticPhysicalPeriodic.fderiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : P → A} (hf : AcousticPhysicalPeriodic f) :
    AcousticPhysicalPeriodic (fderiv ℝ f) := by
  intro i x
  rw [← fderiv_comp_add_right (acousticPhysicalAnglePeriod i)]
  exact congrArg (fun F : P → A => _root_.fderiv ℝ F x) (funext (hf i))

/-- The unscaled outward speed is recovered from the derivative of the actual
height in the chosen continuation time. -/
def acousticPhysicalHeightSpeed (mode : FiniteGraphNormalization) (ε : ℝ)
    (height : P → ℝ) (x : P) : ℝ :=
  match mode with
  | .transition => -(fderiv ℝ height x (1, (0, 0), 0)) / ε ^ 2
  | .outgoing => -(fderiv ℝ height x (1, (0, 0), 0))

theorem heightRate_acousticPhysicalHeightSpeed (mode : FiniteGraphNormalization) {ε : ℝ}
    (hε : ε ≠ 0) (height : P → ℝ) (x : P) :
    mode.heightRate ε (acousticPhysicalHeightSpeed mode ε height x) =
      fderiv ℝ height x (1, (0, 0), 0) := by
  cases mode
  · simp only [FiniteGraphNormalization.heightRate, acousticPhysicalHeightSpeed]
    field_simp
  · simp [FiniteGraphNormalization.heightRate, acousticPhysicalHeightSpeed]

/-- The four components of a section differential along the actual clock and
three divided rotations. -/
def acousticPhysicalSectionGradient (J : ℝ) (Ω : ℝ × ℝ)
    (f : P → ℝ) (x : P) (i : Fin 4) : ℝ :=
  fderiv ℝ f x (acousticPhysicalSectionGenerators J Ω x.2.2 i.succ)

private def acousticPhysicalAngularProjection : E →L[ℝ] Space :=
  ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space

/-- A fixed physical direction in the lift of a fixed-height scalar profile.
Its first component is height, its middle pair is the change in the two
angles, and the angular metric is measured at radius `ε * J`. -/
def acousticPhysicalProfileDirections (ε J : ℝ) (Ω : ℝ × ℝ) : E →L[ℝ] P :=
  let scalars := ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space
  let radial := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp scalars
  let clock := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp scalars
  radial.prod ((clock.smulRight (ε⁻¹ • Ω)).prod ((ε * J)⁻¹ • acousticPhysicalAngularProjection))

/-- First physical tensor of the scalar comparison on the fixed-height
chart, at the moving section point. -/
def acousticPhysicalProfileDifferential (ε J : ℝ) (Ω : ℝ × ℝ)
    (profile : P → ℝ) (x : P) : E →L[ℝ] ℝ :=
  (fderiv ℝ profile x).comp (acousticPhysicalProfileDirections ε J Ω)

private def acousticPhysicalAngularMetric : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).bilinearComp
    acousticPhysicalAngularProjection acousticPhysicalAngularProjection

/-- The covariant second tensor is the ambient second derivative with the
round-sphere normal derivative subtracted. -/
def acousticPhysicalProfileHessian (ε J : ℝ) (Ω : ℝ × ℝ)
    (profile : P → ℝ) (x : P) : E →L[ℝ] E →L[ℝ] ℝ :=
  let V := acousticPhysicalProfileDirections ε J Ω
  (fderiv ℝ (fderiv ℝ profile) x).bilinearComp V V -
    ((ε * J)⁻¹ ^ 2 * fderiv ℝ profile x (0, (0, 0), x.2.2)) • acousticPhysicalAngularMetric

theorem acousticPhysicalProfileHessian_symmetric (ε J : ℝ) (Ω : ℝ × ℝ)
    {profile : P → ℝ} (hf : ContDiff ℝ ∞ profile) (x : P) (u v : E) :
    acousticPhysicalProfileHessian ε J Ω profile x u v =
      acousticPhysicalProfileHessian ε J Ω profile x v u := by
  have hk := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (acousticPhysicalProfileDirections ε J Ω u) (acousticPhysicalProfileDirections ε J Ω v)
  simp only [acousticPhysicalProfileHessian, acousticPhysicalAngularMetric, sub_apply,
    smul_apply, smul_eq_mul, bilinearComp_apply, innerSL_apply_apply]
  rw [hk, real_inner_comm]

/-- The actual unweighted finite system takes its geometry from the moving
height, its (b_1) derivatives from that height speed, and its comparison
jets from one scalar fixed-height profile. -/
def acousticPhysicalTensorBackground (mode : FiniteGraphNormalization)
    (ε J : ℝ) (Ω : ℝ × ℝ) (height profile : P → ℝ) (x : P) :
    AcousticPhysicalBackgroundPoint :=
  let speed := acousticPhysicalHeightSpeed mode ε height
  let b := fun z => mode.b ε (speed z)
  let shear := acousticPhysicalSectionGradient J Ω height
  let q := (height x, x.2)
  ⟨speed x, height x, shear x, acousticPhysicalSectionGradient J Ω b x,
    fderiv ℝ b x (1, (0, 0), 0), 1,
    acousticPhysicalProfileDifferential ε J Ω profile q,
    acousticPhysicalProfileHessian ε J Ω profile q,
    acousticPhysicalConnection mode ε J Ω speed shear x⟩

private theorem acousticPhysicalAnglePeriod_components (i : Fin 2) (x : P) :
    (x + acousticPhysicalAnglePeriod i).1 = x.1 ∧
    (x + acousticPhysicalAnglePeriod i).2.2 = x.2.2 := by
  constructor <;> simp [acousticPhysicalAnglePeriod]

theorem acousticPhysicalHeightSpeed_periodic (mode : FiniteGraphNormalization) (ε : ℝ)
    {height : P → ℝ} (h : AcousticPhysicalPeriodic height) :
    AcousticPhysicalPeriodic (acousticPhysicalHeightSpeed mode ε height) := by
  intro i x
  cases mode <;> simp only [acousticPhysicalHeightSpeed, h.fderiv i x]

theorem acousticPhysicalSectionGradient_periodic (J : ℝ) (Ω : ℝ × ℝ)
    {f : P → ℝ} (h : AcousticPhysicalPeriodic f) :
    AcousticPhysicalPeriodic (acousticPhysicalSectionGradient J Ω f) := by
  intro i x
  funext j
  simp only [acousticPhysicalSectionGradient, h.fderiv i x,
    (acousticPhysicalAnglePeriod_components i x).2]

private theorem acousticPhysicalConnection_periodic (mode : FiniteGraphNormalization)
    (ε J : ℝ) (Ω : ℝ × ℝ) {speed : P → ℝ} {shear : P → Fin 4 → ℝ}
    (hd : AcousticPhysicalPeriodic speed) (hs : AcousticPhysicalPeriodic shear) (b : Fin 5) :
    AcousticPhysicalPeriodic (fun x => acousticPhysicalConnection mode ε J Ω speed shear x b) := by
  have hF : AcousticPhysicalPeriodic
      (fun x => acousticPhysicalSignedColumns mode ε (speed x) (shear x) x.2.2 b) := by
    intro i x
    dsimp only
    rw [hd i x, hs i x, (acousticPhysicalAnglePeriod_components i x).2]
  intro i x
  have hF' := hF.fderiv i x
  dsimp only at hF' ⊢
  simp only [acousticPhysicalConnection, acousticPhysicalConnectionTensor, hF', hd i x, hs i x,
    (acousticPhysicalAnglePeriod_components i x).2]

/-- The tensor background inherits the two angle periods from the graph and
the scalar comparison, including derivatives used in the connection. -/
theorem acousticPhysicalTensorBackground_periodic (mode : FiniteGraphNormalization)
    (ε J : ℝ) (Ω : ℝ × ℝ) {height profile : P → ℝ}
    (hh : AcousticPhysicalPeriodic height) (hf : AcousticPhysicalPeriodic profile) :
    AcousticPhysicalPeriodic (acousticPhysicalTensorBackground mode ε J Ω height profile) := by
  let speed := acousticPhysicalHeightSpeed mode ε height
  let b := fun x : P => mode.b ε (speed x)
  let shear := acousticPhysicalSectionGradient J Ω height
  have hd : AcousticPhysicalPeriodic speed := acousticPhysicalHeightSpeed_periodic mode ε hh
  have hb : AcousticPhysicalPeriodic b := fun i x => congrArg (mode.b ε) (hd i x)
  have hs : AcousticPhysicalPeriodic shear := acousticPhysicalSectionGradient_periodic J Ω hh
  have hbgrad := acousticPhysicalSectionGradient_periodic J Ω hb
  have hΓ (i : Fin 2) (x : P) :
      acousticPhysicalConnection mode ε J Ω speed shear (x + acousticPhysicalAnglePeriod i) =
        acousticPhysicalConnection mode ε J Ω speed shear x := by
    funext j
    exact acousticPhysicalConnection_periodic mode ε J Ω hd hs j i x
  intro i x
  have hq : (height (x + acousticPhysicalAnglePeriod i), (x + acousticPhysicalAnglePeriod i).2) =
      (height x, x.2) + acousticPhysicalAnglePeriod i := by
    apply Prod.ext
    · simpa [acousticPhysicalAnglePeriod] using hh i x
    · rfl
  have hD : AcousticPhysicalPeriodic (acousticPhysicalProfileDifferential ε J Ω profile) := by
    intro j y
    simp only [acousticPhysicalProfileDifferential, hf.fderiv j y]
  have hH : AcousticPhysicalPeriodic (acousticPhysicalProfileHessian ε J Ω profile) := by
    intro j y
    simp only [acousticPhysicalProfileHessian, hf.fderiv.fderiv j y, hf.fderiv j y,
      (acousticPhysicalAnglePeriod_components j y).2]
  change AcousticPhysicalBackgroundPoint.mk (speed (x + acousticPhysicalAnglePeriod i))
    (height (x + acousticPhysicalAnglePeriod i)) (shear (x + acousticPhysicalAnglePeriod i))
    (acousticPhysicalSectionGradient J Ω b (x + acousticPhysicalAnglePeriod i))
    (fderiv ℝ b (x + acousticPhysicalAnglePeriod i) (1, (0, 0), 0)) 1
    (acousticPhysicalProfileDifferential ε J Ω profile
      (height (x + acousticPhysicalAnglePeriod i), (x + acousticPhysicalAnglePeriod i).2))
    (acousticPhysicalProfileHessian ε J Ω profile
      (height (x + acousticPhysicalAnglePeriod i), (x + acousticPhysicalAnglePeriod i).2))
    (acousticPhysicalConnection mode ε J Ω speed shear (x + acousticPhysicalAnglePeriod i)) = _
  rw [hd i x, hh i x, hs i x, hbgrad i x, hb.fderiv i x, hΓ i x]
  rw [hh i x] at hq
  rw [hq, hD i _, hH i _]
  rfl

private theorem contDiff_acousticPhysicalSectionGenerators (J : ℝ) (Ω : ℝ × ℝ) (i : Fin 5) :
    ContDiff ℝ ∞ (fun x : P => acousticPhysicalSectionGenerators J Ω x.2.2 i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ∞ (fun x : P =>
      ((0 : ℝ), ((0, 0) : ℝ × ℝ), J⁻¹ • acousticOuterRotationVector x.2.2 k))
    exact contDiff_const.prodMk (contDiff_const.prodMk ((contDiff_const (c := J⁻¹)).smul
      ((contDiff_acousticOuterRotationVector k).comp contDiff_snd.snd)))

theorem contDiff_acousticPhysicalSectionGradient (J : ℝ) (Ω : ℝ × ℝ)
    {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (acousticPhysicalSectionGradient J Ω f) := by
  apply contDiff_pi.2
  intro i
  exact (hf.fderiv_right (by simp)).clm_apply (contDiff_acousticPhysicalSectionGenerators J Ω i.succ)

theorem contDiff_acousticPhysicalHeightSpeed (mode : FiniteGraphNormalization) (ε : ℝ)
    {height : P → ℝ} (hh : ContDiff ℝ ∞ height) :
    ContDiff ℝ ∞ (acousticPhysicalHeightSpeed mode ε height) := by
  have h := (hh.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := ((1, (0, 0), 0) : P)))
  cases mode
  · exact h.neg.div_const _
  · exact h.neg

theorem contDiff_acousticPhysicalProfileDifferential (ε J : ℝ) (Ω : ℝ × ℝ)
    {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (acousticPhysicalProfileDifferential ε J Ω f) :=
  (hf.fderiv_right (by simp)).clm_comp contDiff_const

theorem contDiff_acousticPhysicalProfileHessian (ε J : ℝ) (Ω : ℝ × ℝ)
    {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (acousticPhysicalProfileHessian ε J Ω f) := by
  let V := acousticPhysicalProfileDirections ε J Ω
  let S := (ContinuousLinearMap.compL ℝ E P ℝ).flip V
  have hD := hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have hK := hD.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  have h := (contDiff_const (c := S)).clm_comp (hK.clm_comp (contDiff_const (c := V)))
  have hx : ContDiff ℝ ∞ (fun x : P => ((0, (0, 0), x.2.2) : P)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd.snd)
  have hn := (contDiff_const (c := (ε * J)⁻¹ ^ 2)).mul (hD.clm_apply hx)
  exact h.sub (hn.smul contDiff_const)

/-- The normalized initial six-vector, with the velocity correction
and scaled gradient taken from the prescribed potential. -/
def acousticPhysicalInitialArray (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (a : ℝ) (potential velocity : P → ℝ) (x : (ℝ × ℝ) × Space) : Vec :=
  let q := acousticPhysicalSectionGradient J Ω potential (a, x)
  Fin.cases (potential (a, x))
    (Fin.cases (velocity (a, x) + mode.eta ε * q 0)
      (fun i => finiteGraphWeight ε i * q i))

theorem contDiff_acousticPhysicalInitialArray (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (a : ℝ) {potential velocity : P → ℝ}
    (hf : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity) :
    ContDiff ℝ ∞ (acousticPhysicalInitialArray mode ε J Ω a potential velocity) := by
  have hq := contDiff_pi.mp (contDiff_acousticPhysicalSectionGradient J Ω hf)
  have hsec : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × Space => ((a, x) : P)) :=
    contDiff_const.prodMk contDiff_id
  apply contDiff_pi.2
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact hf.comp hsec
  · exact (hv.comp hsec).add ((contDiff_const (c := mode.eta ε)).mul ((hq 0).comp hsec))
  · exact (contDiff_const (c := finiteGraphWeight ε k)).mul ((hq k).comp hsec)

private theorem acousticPhysicalPeriodic_firstAngle {A : Type*} {f : P → A}
    (h : AcousticPhysicalPeriodic f) (t v : ℝ) (y : Space) :
    Function.Periodic (fun u => f (t, (u, v), y)) 1 := by
  intro u
  simpa [acousticPhysicalAnglePeriod] using h 0 (t, (u, v), y)

private theorem acousticPhysicalPeriodic_secondAngle {A : Type*} {f : P → A}
    (h : AcousticPhysicalPeriodic f) (t u : ℝ) (y : Space) :
    Function.Periodic (fun v => f (t, (u, v), y)) 1 := by
  intro v
  simpa [show acousticPhysicalAnglePeriod 1 = ((0, (0, 1), 0) : P) from rfl] using h 1 (t, (u, v), y)

theorem exists_acousticPhysicalInitialTrace (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (a : ℝ) {potential velocity : P → ℝ}
    (hf : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hp : AcousticPhysicalPeriodic potential) (hq : AcousticPhysicalPeriodic velocity) :
    ∃ g : C(X, Vec), ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y) := by
  let f := acousticPhysicalInitialArray mode ε J Ω a potential velocity
  let G (x : P) := acousticPhysicalInitialArray mode ε J Ω x.1 potential velocity x.2
  have hx : AcousticPhysicalPeriodic G := by
    intro i x
    change acousticPhysicalInitialArray mode ε J Ω (x + acousticPhysicalAnglePeriod i).1
      potential velocity (x + acousticPhysicalAnglePeriod i).2 =
      acousticPhysicalInitialArray mode ε J Ω x.1 potential velocity x.2
    have he : ((x + acousticPhysicalAnglePeriod i).1, (x + acousticPhysicalAnglePeriod i).2) =
        x + acousticPhysicalAnglePeriod i := rfl
    simp only [acousticPhysicalInitialArray, he, Prod.eta, hp i x, hq i x,
      acousticPhysicalSectionGradient_periodic J Ω hp i x]
  exact exists_shiftedAcousticTrace_of_periodic f
    (contDiff_acousticPhysicalInitialArray mode ε J Ω a hf hv).continuous
    (fun v y => acousticPhysicalPeriodic_firstAngle hx a v y)
    (fun u y => acousticPhysicalPeriodic_secondAngle hx a u y)

/-- The three scalar denominators give the open domain for the full secant. -/
theorem finiteAcousticPointDomain_of_scalarMargins (mode : FiniteGraphNormalization)
    (ε α ℓ γ : ℝ) (p : FiniteAcousticPoint) (hs : p.speed ≠ 0)
    (hκ : α * ℓ * p.height < 1)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      let q := AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε γ p) s
      let angular := ScaledAcousticJet.angularCoeff α ℓ p.height
      α * (p.height * q.1 ^ 2 + angular * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2)) < 2 * q.1 ∧
      -(α * q.2.1) < 1) :
    p ∈ finiteAcousticPointDomain mode ε α ℓ γ := by
  refine ⟨hs, ?_⟩
  intro s hs'
  obtain ⟨hN, hw⟩ := hseg s hs'
  refine ⟨sub_pos.mpr hκ |>.ne', ?_, ?_⟩
  · simp only [secantSegment, finiteAcousticPointSecant, acousticOuterNumerator,
      acousticOuterJet, ScaledAcousticJet.numerator, ScaledAcousticJet.gradSq]
    apply ne_of_gt
    simp only [mul_add, ← mul_assoc, pow_two] at hN ⊢
    linarith only [hN]
  · simp only [secantSegment, finiteAcousticPointSecant, acousticOuterSlope,
      acousticOuterJet, ScaledAcousticJet.slope]
    linarith only [hw]

/-- Read the pointwise state from the actual graph, scalar comparison and
initial potential and velocity. -/
def acousticPhysicalInitialPoint (mode : FiniteGraphNormalization) (ε J : ℝ)
    (Ω : ℝ × ℝ) (a : ℝ) (height profile potential velocity : P → ℝ)
    (pole y : UnitSphere) (θ : ℝ × ℝ) : FiniteAcousticPoint :=
  (acousticCapBackground pole y (acousticPhysicalTensorBackground mode ε J Ω height profile (a, θ, y)),
    acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y))

/-- The completed mass bound for physical cap data follows from the
tangential principal coefficient estimates. -/
theorem finiteAcousticPhysicalMass_lower_from_tangent (mode : FiniteGraphNormalization)
    {ε d₀ α ℓ δ γ μ C_A C_B ρ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀)
    (pole y : UnitSphere) {r : ℝ} (hy : (y : Space) ∈ acousticSphericalCap pole r)
    (B : AcousticPhysicalBackgroundPoint) (u : Vec)
    (hd : d₀ ≤ B.speed) :
    let p : FiniteAcousticPoint := (acousticCapBackground pole y B, u)
    let coords := acousticCapRotationCoordinates pole y
    let R := finiteGraphCompletedFrame coords (shiftedRotationKernel (y : Space))
    let D := acousticOuterPhysicalSignedPrincipal mode ε B.speed α ℓ B.height
      (finiteAcousticPointJet mode ε γ p) B.shear coords
    let g := acousticOuterTangentHeight B.shear coords
    μ ≤ D.1 → |D.1| ≤ C_A → (∀ i, |g i| ≤ C_B * ε ^ 2) →
    (∀ i : Fin 3, |(R *ᵥ D.2.1) i.castSucc -
      Fin.cases (B.speed / ε) (fun j => -(B.speed * g j) / (2 * ε ^ 2)) i| ≤ ρ) →
    (∀ i j : Fin 3, |(R * D.2.2 * Rᵀ) i.castSucc j.castSucc -
      (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ) →
    ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8 →
    ∀ z : Vec, min μ (1 / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ γ p y).1 *ᵥ z) := by
  intro p coords R D g hμ hA hB hT hM hsmall
  let e := acousticCapBasis pole y hy
  have he : e 0 = (y : Space) := acousticCapBasis_apply pole y hy 0
  have hX : acousticOuterRotationCoordinates (y : Space) e = coords := by
    ext i j
    simp only [coords, acousticOuterRotationCoordinates, acousticCapRotationCoordinates,
      Matrix.of_apply, e, acousticCapBasis_apply, Fin.cases_succ]
  have hm := acoustic_outer_completed_mass_lower mode (α := α) (L := ℓ) (κ := B.height)
    (a := μ) (C_A := C_A) (C_B := C_B) (ρ := ρ) hε hε₁ hd₀ hd
    (finiteAcousticPointJet mode ε γ p) B.shear y e he
  simp only [hX] at hm
  exact hm hμ hA hB hT hM hsmall

/-- Construct admissible physical charts directly from periodic scalar data.
Only the physical initial margins and the nonvanishing height derivative
are required from the chosen section. -/
theorem exists_finiteAcousticCharts_of_periodicScalarData
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (J : ℝ) (Ω : ℝ × ℝ)
    (α ℓ δ a : ℝ) (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hfp : AcousticPhysicalPeriodic profile)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hdom : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ ∈
        finiteAcousticPointDomain mode ε α ℓ 0)
    (c : ℝ) (hc : 0 < c)
    (hM : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) → ∀ z : Vec,
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0
          (acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ) y).1 *ᵥ z)) :
    ∃ g : C(X, Vec), ∃ A : ∀ pole : UnitSphere, FiniteAcousticPhysicalChart mode ε α ℓ δ 0 a g pole,
      (∀ (θ : ℝ × ℝ) (y : UnitSphere),
        g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
      (∀ p x, (A p).background x =
        acousticCapBackground p x.2.2 (acousticPhysicalTensorBackground mode ε J Ω height profile x)) ∧
      (∀ p, (A p).innerRadius = 1 / 4 ∧ (A p).outerRadius = 1 / 2) ∧
      ∀ (p q : UnitSphere) (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        (y : Space) ∈ acousticSphericalCap p (A p).innerRadius →
        (y : Space) ∈ acousticSphericalCap q (A q).innerRadius →
        ∀ z : Vec, ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Qᵀ * Q = 1 ∧
          ((A p).background (t, (θ, y)), z) =
            finiteAcousticPointChangeFrame Q ((A q).background (t, (θ, y)), z) := by
  let B := acousticPhysicalTensorBackground mode ε J Ω height profile
  let f := acousticPhysicalInitialArray mode ε J Ω a potential velocity
  let d := acousticPhysicalHeightSpeed mode ε height
  let b := fun x => mode.b ε (d x)
  let shear := acousticPhysicalSectionGradient J Ω height
  have hd : ContDiff ℝ ∞ d := contDiff_acousticPhysicalHeightSpeed mode ε hh
  have hs : ContDiff ℝ ∞ shear := contDiff_acousticPhysicalSectionGradient J Ω hh
  have hb : ContDiff ℝ ∞ b := by
    unfold b
    cases mode <;> simp only [FiniteGraphNormalization.b] <;> fun_prop
  have hg := contDiff_acousticPhysicalSectionGradient J Ω hb
  have ht := (hb.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiff_const (c := ((1, (0, 0), 0) : P)))
  have hq : ContDiff ℝ ∞ (fun x : P => (height x, x.2)) := hh.prodMk contDiff_snd
  have hD := (contDiff_acousticPhysicalProfileDifferential ε J Ω hf).comp hq
  have hH := (contDiff_acousticPhysicalProfileHessian ε J Ω hf).comp hq
  have hΓ (j : Fin 5) : ContDiff ℝ ∞
      (fun x => acousticPhysicalConnection mode ε J Ω d shear x j) := by
    apply contDiffOn_univ.mp
    apply contDiffOn_acousticPhysicalConnection mode ε J Ω isOpen_univ hd.contDiffOn hs.contDiffOn
    intro x _
    exact (heightRate_acousticPhysicalHeightSpeed mode hε height x).trans_ne (hrate x)
  have hsym (x : P) := acousticPhysicalProfileHessian_symmetric ε J Ω hf (height x, x.2)
  have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω hhp hfp
  obtain ⟨g, hg₀⟩ := exists_acousticPhysicalInitialTrace mode ε J Ω a hp hv hpp hvp
  have hf₀ : ContDiff ℝ ∞ f := contDiff_acousticPhysicalInitialArray mode ε J Ω a hp hv
  obtain ⟨A, hread, hr, hframe⟩ := exists_finiteAcousticPhysicalCharts_of_tensorData
    mode ε α ℓ δ 0 a B g f hf₀ hg₀ hd hh hs hg ht contDiff_const hD hH hΓ hsym
    (fun t v y => acousticPhysicalPeriodic_firstAngle hper t v y)
    (fun t u y => acousticPhysicalPeriodic_secondAngle hper t u y)
    (fun p θ y hy => hdom p y θ hy) c hc (fun p θ y hy => hM p y θ hy)
  exact ⟨g, A, hg₀, hread, hr, hframe⟩

/-- Along a signed section direction the height differential is exactly
the radial component. The correction by the tangential shear cancels. -/
theorem acousticPhysicalSectionVelocity_height (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) {x : P}
    (hheight : fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (v : E) :
    fderiv ℝ height x
      (acousticPhysicalSectionVelocity mode ε J Ω (acousticPhysicalHeightSpeed mode ε height x)
        (acousticPhysicalSectionGradient J Ω height x) x.2.2 v) = v.1.1 := by
  let h := fderiv ℝ height x (1, (0, 0), 0)
  let T := acousticPhysicalTangentialColumns ε x.2.2
  let Y := acousticPhysicalSectionGradient J Ω height x
  have hsum : (∑ i, (Y i) * T i v) = ∑ i, T i v * Y i := by
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  unfold acousticPhysicalSectionVelocity
  simp only [FunLike.coe_sum, Finset.sum_apply, smulRight_apply, map_sum, map_smul, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  simp only [acousticPhysicalSignedColumns, Fin.cases_zero, Fin.cases_succ, FunLike.coe_smul,
    sub_apply, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ((mode.heightRate ε (acousticPhysicalHeightSpeed mode ε height x))⁻¹ *
    (v.1.1 - ∑ i, Y i * T i v)) * h + (∑ i, T i v * Y i) = v.1.1
  rw [heightRate_acousticPhysicalHeightSpeed mode hε, hsum,
    show h⁻¹ * (v.1.1 - ∑ i, T i v * Y i) * h =
      (h⁻¹ * h) * (v.1.1 - ∑ i, T i v * Y i) by ring,
    inv_mul_cancel₀ hheight, one_mul, sub_add_cancel]

/-- A global angular solution on a positive time interval for the periodic
physical data and the prescribed two-frequency clock. -/
theorem exists_finiteAcousticPhysicalSolution_of_periodicScalarData
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (α ℓ δ a : ℝ) (height profile potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hfp : AcousticPhysicalPeriodic profile)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (hdom : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ ∈
        finiteAcousticPointDomain mode ε α ℓ 0)
    (c : ℝ) (hc : 0 < c)
    (hM : ∀ (p y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap p (1 / 2) → ∀ z : Vec,
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0
          (acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity p y θ) y).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ s : Finset UnitSphere,
      ∃ (G : List ShiftedAcousticTangentialLetter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        let I := Icc a (a + T)
        univ ⊆ ⋃ p ∈ s, interior (acousticPhysicalChartCore p (1 / 4)) ∧
        (∀ (θ : ℝ × ℝ) (y : UnitSphere),
          G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
        Continuous V ∧ (∀ w, Continuous (G w)) ∧
        (∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t) ∧
        (∀ t ∈ I, ∀ w : List ShiftedAcousticTangentialLetter, w.length < m - 5 →
          ∀ (j : ShiftedAcousticTangentialLetter) (u : ℝ),
          HasDerivAt (fun r => (G w t).comp (finiteAcousticTangentialFlow J j r))
            ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j u)) u) ∧
        ∀ pole ∈ s, ∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
          y ∈ interior (acousticPhysicalChartCore pole (1 / 4)) →
          let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
          let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
          let p : FiniteAcousticPoint := (acousticCapBackground pole y B, G [] t x)
          let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
          p ∈ finiteAcousticPointDomain mode ε α ℓ 0 ∧
          (∀ z : Vec, c' * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
          Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
            finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
            Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2 := by
  obtain ⟨g, A, htrace, hread, hrad, hframe⟩ := exists_finiteAcousticCharts_of_periodicScalarData
    mode hε J Ω α ℓ δ a height profile potential velocity hh hf hp hv hhp hfp hpp hvp
    hrate hdom c hc hM
  obtain ⟨T, hT, b, hb, s, G, V, hcover, hinit, hV, hG, htime, hspace, heq⟩ :=
    exists_finiteAcousticGlobalPhysicalSolution m hm mode hε α ℓ δ 0 Ω hJ a g A hframe
  refine ⟨T, hT, b, hb, s, G, V, ?_, ?_, hV, hG, htime, hspace, ?_⟩
  · simpa only [(hrad _).1] using hcover
  · intro θ y
    rw [hinit]
    exact htrace θ y
  · intro pole hpole t ht θ y hy
    have h := heq pole hpole t ht θ y (by simpa only [(hrad pole).1] using hy)
    simpa only [hread] using h

end

end NLW
