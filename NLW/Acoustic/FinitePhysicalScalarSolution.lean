module

public import NLW.Acoustic.FinitePhysicalHessian
public import NLW.Acoustic.FinitePhysicalScalarMargins
import all NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearCauchy

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- The periodic scalar margins give a physical gradient solution whose scalar
residual vanishes at every interior point of each chart in the cover. -/
theorem exists_finiteAcousticPhysicalScalarSolution_of_periodicScalarMargins
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (α ℓ δ a : ℝ) (height profile potential velocity : AcousticPhysicalSectionPoint → ℝ)
    (hh : ContDiff ℝ ∞ height) (hf : ContDiff ℝ ∞ profile)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hfp : AcousticPhysicalPeriodic profile)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (d₀ μ C_A C_B ρ : ℝ) (hd₀ : 0 < d₀) (hμ : 0 < μ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (hscalar : ∀ (pole y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      let p := acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity pole y θ
      α * ℓ * p.height < 1 ∧
        (∀ s ∈ Icc (0 : ℝ) 1,
          let q := AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s
          let angular := ScaledAcousticJet.angularCoeff α ℓ p.height
          α * (p.height * q.1 ^ 2 + angular * (q.2.2.1 ^ 2 + q.2.2.2 ^ 2)) < 2 * q.1 ∧
          -(α * q.2.1) < 1))
    (htangent : ∀ (pole y : UnitSphere) (θ : ℝ × ℝ),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
      let B := acousticPhysicalTensorBackground mode ε J Ω height profile (a, θ, y)
      let p := acousticPhysicalInitialPoint mode ε J Ω a height profile potential velocity pole y θ
      let coords := acousticCapRotationCoordinates pole y
      let R := finiteGraphCompletedFrame coords (shiftedRotationKernel (y : Space))
      let D := acousticOuterPhysicalSignedPrincipal mode ε B.speed α ℓ B.height
        (finiteAcousticPointJet mode ε 0 p) B.shear coords
      let g := acousticOuterTangentHeight B.shear coords
      d₀ ≤ B.speed ∧ μ ≤ D.1 ∧ |D.1| ≤ C_A ∧ (∀ i, |g i| ≤ C_B * ε ^ 2) ∧
        (∀ i : Fin 3, |(R *ᵥ D.2.1) i.castSucc -
          Fin.cases (B.speed / ε) (fun j => -(B.speed * g j) / (2 * ε ^ 2)) i| ≤ ρ) ∧
        (∀ i j : Fin 3, |(R * D.2.2 * Rᵀ) i.castSucc j.castSucc -
          (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)) :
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
        (∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere) (i : Fin 4),
          (finiteGraphWeight ε i)⁻¹ *
            G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
            fderiv ℝ (fun z => finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
              (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) ∧
        ∀ pole ∈ s, ∀ t ∈ I, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
          y ∈ interior (acousticPhysicalChartCore pole (1 / 4)) →
          let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
          let B := acousticPhysicalTensorBackground mode ε J Ω height profile (t, θ, y)
          let p : FiniteAcousticPoint := (acousticCapBackground pole y B, G [] t x)
          let W : Fin 4 → Vec := finiteAcousticClockDirections Ω (fun j => G [j] t x)
          let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
          p ∈ finiteAcousticPointDomain mode ε α ℓ 0 ∧
          (∀ z : Vec, c' * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
          (Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
            Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2) ∧
          let η := mode.eta ε
          let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * p.2 i.succ.succ
          let u := p.2 1 - η * q 0
          let pt : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * V t x i.succ.succ
          let ut := V t x 1 - η * pt 0
          let P : Matrix (Fin 4) (Fin 4) ℝ :=
            Matrix.of fun i j => (finiteGraphWeight ε j)⁻¹ * W i j.succ.succ
          let Yu : Fin 4 → ℝ := fun i => W i 1 - η * P i 0
          let b := mode.b ε p.speed
          let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
          let v := finitePhysicalJetV b u q
          let J := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
          let K := S * J * Sᵀ + Matrix.of fun i j => p.connection i j ⬝ᵥ v
          acousticOuterResidual α ℓ p.height δ (finiteAcousticPointJet mode ε 0 p)
            (p.prevSecond + mode.potentialVariationScale ε •
              ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3,
                K 2 2, K 2 3, K 3 3]) = 0 := by
  obtain ⟨T, hT, c', hc', s, G, V, hcover, hinit, hVc, hGc, hV, hG, hgrad, hlocal⟩ :=
    exists_finiteAcousticPhysicalGradientSolution_of_periodicScalarMargins
      m hm mode hε hε₁ Ω hJ α ℓ δ a height profile potential velocity
      hh hf hp hv hhp hfp hpp hvp hrate d₀ μ C_A C_B ρ hd₀ hμ hsmall hscalar htangent
  refine ⟨T, hT, c', hc', s, G, V, hcover, hinit, hVc, hGc, hV, hG, hgrad, ?_⟩
  intro pole hpole t ht θ y hy
  obtain ⟨hdom, hmass, hsys⟩ := hlocal pole hpole t ht θ y hy
  refine ⟨hdom, hmass, hsys, ?_⟩
  have hJ0 : J ≠ 0 := by linarith
  have hG0 : ∀ w : List Letter, w.length < 2 → ∀ j : Letter,
      HasDerivAt (fun u => (G w t).comp (finiteAcousticTangentialFlow J j u))
        (G (j :: w) t) 0 := by
    intro w hw j
    have hw' : w.length < m - 5 := by omega
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hG t ht w hw' j 0
  have hcap : (y : Space) ∈ acousticSphericalCap pole (1 / 4) := by
    have hyCore : y ∈ acousticPhysicalChartCore pole (1 / 4) := interior_subset hy
    have hr : 0 < (1 / 4 : ℝ) := by norm_num
    have hr₁ : (1 / 4 : ℝ) < 1 := by norm_num
    apply (mem_acousticSphericalCap_iff hr hr₁).mpr
    have hhalf : (1 / 4 : ℝ) / 2 < 1 / 4 := half_lt_self hr
    have hs := (sq_lt_sq₀ (half_pos hr).le hr.le).mpr hhalf
    have h₁ : 0 ≤ 1 - (1 / 4 : ℝ) ^ 2 := by
      apply sub_nonneg.mpr
      simpa only [one_pow] using ((sq_le_sq₀ hr.le zero_le_one).mpr hr₁.le)
    exact (Real.sqrt_lt_sqrt h₁ (sub_lt_sub_left hs 1)).trans_le hyCore
  exact finiteAcousticPhysicalPoint_local_residual_of_height
    mode hε.ne' hJ0 α ℓ δ Ω height profile (fun w => G w t) hG0 (hgrad t ht)
    t θ y pole (V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    hc' hh hrate hcap hdom hmass hsys

end NLW
