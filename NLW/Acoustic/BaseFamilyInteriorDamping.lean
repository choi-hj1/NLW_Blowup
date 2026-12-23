module

public import NLW.Acoustic.FinitePhysicalStability
public import NLW.Acoustic.SeedChirpEstimate
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FinitePhysicalStability
import all NLW.Acoustic.ShiftedSignedNormalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping in the coefficients of the outer system

Section 6.2, (6.3) and (6.6). At one point of the admissible domain the damping `δ` enters the outer
finite system only through the lower matrix and the comparison forcing, and there it enters
affinely. The mass and the fluxes do not depend on it.

These are algebraic identities at a fixed state, for every real `δ`. No evolution
and no estimate occur in this module. The `L²` estimate for a family of evolutions,
with its additional hypotheses, is `exists_finiteAcoustic_damping_l2_stability` in
`BaseFamilyInteriorStability`; the convergence of the words is treated in
`BaseFamilyInteriorWords`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix NNReal Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

/-- The averaged first differential of the outer residual is affine in the
damping parameter, if the numerator and the slope do not vanish on the segment
from `pv` to `p`. -/
theorem acousticOuterFirstSecant_damping (α L κ δ : ℝ) (p pv : AcousticOuterFirstJet)
    (Hv : AcousticOuterSecondJet)
    (hN : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterNumerator α L κ (AffineMap.lineMap pv p s) ≠ 0)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, acousticOuterSlope α (AffineMap.lineMap pv p s) ≠ 0) :
    acousticOuterFirstSecant α L κ δ p pv Hv = acousticOuterFirstSecant α L κ 0 p pv Hv +
      δ • (acousticOuterFirstSecant α L κ 1 p pv Hv -
        acousticOuterFirstSecant α L κ 0 p pv Hv) := by
  let f (η : ℝ) (q : AcousticOuterFirstJet) := acousticOuterResidual α L κ η q Hv
  let Y (s : ℝ) : AcousticOuterFirstJet := AffineMap.lineMap (k := ℝ) pv p s
  have hs (η s : ℝ) (h : s ∈ uIcc (0 : ℝ) 1) : ContDiffAt ℝ 1 (f η) (Y s) := by
    rw [uIcc_of_le zero_le_one] at h
    exact outer_residual_first_contDiffAt α L κ η _ Hv (hN s h) (hw s h)
  have hint (η : ℝ) : IntervalIntegrable (fun s ↦ fderiv ℝ (f η) (Y s)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s h
    exact (((hs η s h).continuousAt_fderiv one_ne_zero).comp
      (AffineMap.hasDerivAt_lineMap (a := pv) (b := p) (x := s)).continuousAt).continuousWithinAt
  have hf : f δ = fun q ↦ f 0 q + δ * (f 1 q - f 0 q) := by
    funext q
    dsimp only [f]
    rw [acousticOuterResidual_eq_add_chirp α L κ δ, acousticOuterResidual_eq_add_chirp α L κ 1]
    ring
  have hpt (s : ℝ) (h : s ∈ uIcc (0 : ℝ) 1) : fderiv ℝ (f δ) (Y s) =
      fderiv ℝ (f 0) (Y s) + δ • (fderiv ℝ (f 1) (Y s) - fderiv ℝ (f 0) (Y s)) := by
    have h₀ := (hs 0 s h).differentiableAt one_ne_zero
    have h₁ := (hs 1 s h).differentiableAt one_ne_zero
    rw [hf, fderiv_fun_add h₀ ((h₁.fun_sub h₀).const_mul δ), fderiv_const_mul (h₁.fun_sub h₀),
      fderiv_fun_sub h₁ h₀]
  change (∫ s in (0 : ℝ)..1, fderiv ℝ (f δ) (Y s)) = (∫ s in (0 : ℝ)..1, fderiv ℝ (f 0) (Y s)) +
    δ • ((∫ s in (0 : ℝ)..1, fderiv ℝ (f 1) (Y s)) - ∫ s in (0 : ℝ)..1, fderiv ℝ (f 0) (Y s))
  have hdiff : IntervalIntegrable
      (fun s ↦ δ • (fderiv ℝ (f 1) (Y s) - fderiv ℝ (f 0) (Y s))) volume 0 1 :=
    ((hint 1).sub (hint 0)).smul δ
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add (hint 0) hdiff,
    intervalIntegral.integral_smul, intervalIntegral.integral_sub (hint 1) (hint 0)]

private theorem lowerMatrix_affine (ε η A b δ : ℝ) (Yb : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (Q : ℝ → ℝ × (Fin 4 → ℝ) × ℝ)
    (hQ : Q δ = Q 0 + δ • (Q 1 - Q 0)) (i j : Fin 6) :
    finiteGraphLowerMatrix ε η A b (Q δ).1 (Q δ).2.2 (Q δ).2.1 Yb N i j =
      finiteGraphLowerMatrix ε η A b (Q 0).1 (Q 0).2.2 (Q 0).2.1 Yb N i j +
        δ * (finiteGraphLowerMatrix ε η A b (Q 1).1 (Q 1).2.2 (Q 1).2.1 Yb N i j -
          finiteGraphLowerMatrix ε η A b (Q 0).1 (Q 0).2.2 (Q 0).2.1 Yb N i j) := by
  rw [hQ]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i <;>
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j <;>
    simp only [finiteGraphLowerMatrix, finiteGraphModifiedC, finiteGraphSourceVector,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

private theorem graphLower_affine (b bt γ δ : ℝ) (Yb : Fin 4 → ℝ)
    (C : Matrix (Fin 5) (Fin 5) ℝ) (D : ℝ → Fin 5 → ℝ) (hD : D δ = D 0 + δ • (D 1 - D 0)) :
    acousticOuterGraphLower b bt Yb C (D δ) 0 γ = acousticOuterGraphLower b bt Yb C (D 0) 0 γ +
      δ • (acousticOuterGraphLower b bt Yb C (D 1) 0 γ -
        acousticOuterGraphLower b bt Yb C (D 0) 0 γ) := by
  rw [hD]
  refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) ?_) <;>
    simp only [acousticOuterGraphLower, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

private theorem sectionFirst_affine (r δ : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Matrix (Fin 4) (Fin 5) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (D : ℝ → AcousticOuterFirstJet →L[ℝ] ℝ) (hD : D δ = D 0 + δ • (D 1 - D 0)) :
    let e := fun η ↦ ![D η (2, 0, 0, 0), D η (0, 1, 0, 0), D η (0, 0, 1, 0), D η (0, 0, 0, 1)]
    r • acousticOuterSectionFirst C (e δ) S Γ = r • acousticOuterSectionFirst C (e 0) S Γ +
      δ • (r • acousticOuterSectionFirst C (e 1) S Γ -
        r • acousticOuterSectionFirst C (e 0) S Γ) := by
  intro e
  have he (i : Fin 4) : e δ i = e 0 i + δ * (e 1 i - e 0 i) := by
    fin_cases i <;> simp [e, hD]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, acousticOuterSectionFirst,
    Fin.sum_univ_four, he]
  ring

private theorem signedSecantFirst_affine (mode : FiniteGraphNormalization)
    (ε d α L κ δ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB : Fin 4 → ℝ) (M : Matrix (Fin 2) (Fin 3) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (hD : acousticOuterFirstSecant α L κ δ p pv Hv = acousticOuterFirstSecant α L κ 0 p pv Hv +
      δ • (acousticOuterFirstSecant α L κ 1 p pv Hv -
        acousticOuterFirstSecant α L κ 0 p pv Hv)) :
    acousticOuterSignedSecantFirst mode ε d α L κ δ p pv Hv YB M Γ =
      acousticOuterSignedSecantFirst mode ε d α L κ 0 p pv Hv YB M Γ +
        δ • (acousticOuterSignedSecantFirst mode ε d α L κ 1 p pv Hv YB M Γ -
          acousticOuterSignedSecantFirst mode ε d α L κ 0 p pv Hv YB M Γ) := by
  unfold acousticOuterSignedSecantFirst
  exact sectionFirst_affine _ δ _ _ Γ (fun η ↦ acousticOuterFirstSecant α L κ η p pv Hv) hD

private theorem signedSecantLower_affine (mode : FiniteGraphNormalization)
    (ε d α L κ δ γ : ℝ) (p pv : AcousticOuterFirstJet) (Hv : AcousticOuterSecondJet)
    (YB Yb : Fin 4 → ℝ) (bt : ℝ) (M : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (hD : acousticOuterFirstSecant α L κ δ p pv Hv = acousticOuterFirstSecant α L κ 0 p pv Hv +
      δ • (acousticOuterFirstSecant α L κ 1 p pv Hv -
        acousticOuterFirstSecant α L κ 0 p pv Hv)) :
    acousticOuterSignedSecantLower mode ε d α L κ δ γ p pv Hv YB Yb bt M Γ =
      acousticOuterSignedSecantLower mode ε d α L κ 0 γ p pv Hv YB Yb bt M Γ +
        δ • (acousticOuterSignedSecantLower mode ε d α L κ 1 γ p pv Hv YB Yb bt M Γ -
          acousticOuterSignedSecantLower mode ε d α L κ 0 γ p pv Hv YB Yb bt M Γ) := by
  unfold acousticOuterSignedSecantLower
  exact graphLower_affine _ bt _ δ Yb _
    (fun η ↦ acousticOuterSignedSecantFirst mode ε d α L κ η p pv Hv YB M Γ)
    (signedSecantFirst_affine mode ε d α L κ δ p pv Hv YB M Γ hD)

private theorem comparisonForcing_affine (mode : FiniteGraphNormalization)
    (ε d α L κ δ : ℝ) (p : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) :
    let F := fun η ↦ acousticOuterSignedComparisonForcing mode ε d
      (acousticOuterResidual α L κ η p K)
    F δ = F 0 + δ • (F 1 - F 0) := by
  intro F
  funext i
  change acousticOuterSignedComparisonForcing mode ε d (acousticOuterResidual α L κ δ p K) i =
    acousticOuterSignedComparisonForcing mode ε d (acousticOuterResidual α L κ 0 p K) i +
      δ * (acousticOuterSignedComparisonForcing mode ε d (acousticOuterResidual α L κ 1 p K) i -
        acousticOuterSignedComparisonForcing mode ε d (acousticOuterResidual α L κ 0 p K) i)
  rw [acousticOuterResidual_eq_add_chirp α L κ δ, acousticOuterResidual_eq_add_chirp α L κ 1]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i <;>
    simp only [acousticOuterSignedComparisonForcing, acousticOuterSignedComparisonSource,
      Fin.cases_zero, Fin.cases_succ] <;> ring

/-- Section 6.2, (6.6): at a point of `finiteAcousticPointDomain` the mass and the fluxes of the
outer finite system do not depend on the damping, and the lower matrix and the forcing are affine in
it. -/
theorem finiteAcousticPointCoefficients_damping (mode : FiniteGraphNormalization)
    {ε α ℓ γ : ℝ} (δ : ℝ) {p : FiniteAcousticPoint}
    (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    let C := fun η ↦ finiteAcousticPointCoefficients mode ε α ℓ η γ p
    (C δ).1 = (C 0).1 ∧ (C δ).2.1 = (C 0).2.1 ∧
      (C δ).2.2.1 = (C 0).2.2.1 + δ • ((C 1).2.2.1 - (C 0).2.2.1) ∧
      (C δ).2.2.2 = (C 0).2.2.2 + δ • ((C 1).2.2.2 - (C 0).2.2.2) := by
  have hQ := signedSecantLower_affine mode ε p.speed α ℓ p.height δ γ
    (finiteAcousticPointJet mode ε γ p) p.prevFirst p.prevSecond p.shear p.weightGrad
    p.weightTime (ε⁻¹ • Matrix.of p.frame) p.connection
    (acousticOuterFirstSecant_damping α ℓ p.height δ _ p.prevFirst p.prevSecond
      (fun s hs ↦ (hp.2 s hs).2.1) (fun s hs ↦ (hp.2 s hs).2.2))
  have hF := comparisonForcing_affine mode ε p.speed α ℓ p.height δ p.prevFirst p.prevSecond
  unfold finiteAcousticPointCoefficients
  dsimp only at hF ⊢
  generalize acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height
    (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame) = G
  obtain ⟨A, T, M⟩ := G
  dsimp only
  refine ⟨rfl, rfl, ?_, hF⟩
  funext i j
  exact lowerMatrix_affine ε _ _ _ δ p.weightGrad _
    (fun η ↦ acousticOuterSignedSecantLower mode ε p.speed α ℓ p.height η γ
      (finiteAcousticPointJet mode ε γ p) p.prevFirst p.prevSecond p.shear p.weightGrad
      p.weightTime (ε⁻¹ • Matrix.of p.frame) p.connection) hQ i j

end NLW
