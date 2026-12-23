module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.NoncommRing

/-! # Variation of constants for covariance tests

The inverse fundamental matrix transports a primitive of the conjugated forcing
to a test for the adjoint covariance equation. The monodromy identity gives
compatible values and derivatives at the ends of the period.
-/

public section

namespace NLW

open Set MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The test with initial matrix `G`, obtained by inverse transport of the
primitive of the conjugated forcing. -/
@[expose] noncomputable def covarianceTest
    (T U D : ℝ → Matrix n n ℂ) (G : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (U t)ᴴ * (G + ∫ s in 0..t, (T s)ᴴ * D s * T s) * U t

private theorem hasDerivWithinAt_intervalPrimitive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {L t : ℝ}
    (hf : ContinuousOn f (Icc 0 L)) (ht : t ∈ Icc 0 L) :
    HasDerivWithinAt (fun u => ∫ s in 0..u, f s) (f t) (Icc 0 L) t := by
  let F := IccExtend (ht.1.trans ht.2) (fun s : Icc (0 : ℝ) L => f s)
  have hF : Continuous F :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have heq (u : ℝ) (hu : u ∈ Icc 0 L) : F u = f u := IccExtend_of_mem _ _ hu
  have hder := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  rw [heq t ht] at hder
  apply hder.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.1]
  exact fun v hv => (heq v ⟨hv.1, hv.2.trans hu.2⟩).symm

/-- The inverse of a differentiable fundamental matrix has derivative `-U * A`
wherever the two inverse identities hold on the differentiation set. -/
theorem hasDerivWithinAt_covarianceInverse
    {A T U : ℝ → Matrix n n ℂ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hTU : ∀ u ∈ s, T u * U u = 1) (hUT : ∀ u ∈ s, U u * T u = 1)
    (hT : HasDerivWithinAt T (A t * T t) s t) :
    HasDerivWithinAt U (-(U t * A t)) s t := by
  let unit (u : ℝ) (hu : u ∈ s) : (Matrix n n ℂ)ˣ :=
    ⟨T u, U u, hTU u hu, hUT u hu⟩
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (unit t ht))
    |>.comp_hasDerivWithinAt t hT
  change HasDerivWithinAt (fun u => Ring.inverse (T u))
    (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (U t) (U t) (A t * T t)))
    s t at h
  simp only [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc,
    hTU t ht, Matrix.mul_one] at h
  exact h.congr_of_mem (fun u hu => (Ring.inverse_unit (unit u hu)).symm) ht

private theorem conjTranspose_transport
    (T U G : Matrix n n ℂ) (h : T * U = 1) :
    Uᴴ * (Tᴴ * G * T) * U = G := by
  calc
    _ = (T * U)ᴴ * G * (T * U) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A normalized scalar cutoff times the inverse transport of a fixed matrix
has that matrix as its conjugated integral. In particular, taking the fixed
matrix to be the monodromy increment gives the forcing in the cutoff test. -/
theorem integral_covariance_cutoff
    {T U : ℝ → Matrix n n ℂ} {φ : ℝ → ℝ} (H : Matrix n n ℂ) {L : ℝ}
    (hL : 0 ≤ L) (hUT : ∀ t ∈ Icc 0 L, U t * T t = 1)
    (hφ : (∫ t in 0..L, φ t) = 1) :
    (∫ t in 0..L, (T t)ᴴ * (φ t • ((U t)ᴴ * H * U t)) * T t) = H := by
  calc
    _ = ∫ t in 0..L, φ t • H := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hL]
      intro t ht
      change (T t)ᴴ * (φ t • ((U t)ᴴ * H * U t)) * T t = φ t • H
      rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_transport _ _ _ (hUT t ht)]
    _ = H := by rw [intervalIntegral.integral_smul_const, hφ, one_smul]

/-- Variation of constants on the closed interval, including the within-interval
derivatives at both endpoints. -/
theorem hasDerivWithinAt_covarianceTest
    {A T U D : ℝ → Matrix n n ℂ} (G : Matrix n n ℂ) {L t : ℝ}
    (ht : t ∈ Icc 0 L)
    (hTU : ∀ u ∈ Icc 0 L, T u * U u = 1) (hUT : ∀ u ∈ Icc 0 L, U u * T u = 1)
    (hT : ∀ u ∈ Icc 0 L, HasDerivWithinAt T (A u * T u) (Icc 0 L) u)
    (hD : ContinuousOn D (Icc 0 L)) :
    HasDerivWithinAt (covarianceTest T U D G)
      (D t - (A t)ᴴ * covarianceTest T U D G t - covarianceTest T U D G t * A t)
      (Icc 0 L) t := by
  have hTc : ContinuousOn T (Icc 0 L) := fun u hu => (hT u hu).continuousWithinAt
  have hforcing : ContinuousOn (fun u => (T u)ᴴ * D u * T u) (Icc 0 L) :=
    (hTc.star.mul hD).mul hTc
  have hP := (hasDerivWithinAt_intervalPrimitive hforcing ht).const_add G
  have hU := hasDerivWithinAt_covarianceInverse ht hTU hUT (hT t ht)
  have hUstar : HasDerivWithinAt (fun u => (U u)ᴴ) (-(A t)ᴴ * (U t)ᴴ) (Icc 0 L) t := by
    let S : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (starL' ℝ).toContinuousLinearMap
    have h := S.hasFDerivAt.comp_hasDerivWithinAt t hU
    change HasDerivWithinAt (fun u => (U u)ᴴ) (-(U t * A t))ᴴ (Icc 0 L) t at h
    simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, neg_mul] using h
  apply ((hUstar.mul hP).mul hU).congr_deriv
  simp only [covarianceTest, Pi.mul_apply]
  rw [add_mul]
  rw [conjTranspose_transport _ _ _ (hTU t ht)]
  noncomm_ring

/-- The test starts at `G` and returns to `G` exactly when the integrated
forcing equals the monodromy increment. -/
theorem covarianceTest_endpoints_iff
    {T U D : ℝ → Matrix n n ℂ} (G M : Matrix n n ℂ) {L : ℝ}
    (hT0 : T 0 = 1) (hTL : T L = M)
    (hTU0 : T 0 * U 0 = 1) (hTUL : T L * U L = 1) (hUTL : U L * T L = 1) :
    covarianceTest T U D G 0 = G ∧
      (covarianceTest T U D G L = G ↔
        (∫ s in 0..L, (T s)ᴴ * D s * T s) = Mᴴ * G * M - G) := by
  have hU0 : U 0 = 1 := by simpa only [hT0, Matrix.one_mul] using hTU0
  refine ⟨by simp [covarianceTest, hU0], ?_⟩
  constructor
  · intro h
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = G + (∫ s in 0..L, (T s)ᴴ * D s * T s) := add_comm _ _
      _ = Mᴴ * covarianceTest T U D G L * M := by
        rw [← hTL]
        exact (conjTranspose_transport (U L) (T L) _ hUTL).symm
      _ = Mᴴ * G * M := by rw [h]
  · intro h
    unfold covarianceTest
    rw [h, add_sub_left_comm, sub_self, add_zero, ← hTL]
    exact conjTranspose_transport _ _ _ hTUL

/-- Under the monodromy identity and matching coefficients and forcing, the
endpoint values and within-interval derivatives of the test agree. -/
theorem covarianceTest_periodic_endpoints
    {A T U D : ℝ → Matrix n n ℂ} (G M : Matrix n n ℂ) {L : ℝ} (hL : 0 < L)
    (hTU : ∀ u ∈ Icc 0 L, T u * U u = 1) (hUT : ∀ u ∈ Icc 0 L, U u * T u = 1)
    (hT : ∀ u ∈ Icc 0 L, HasDerivWithinAt T (A u * T u) (Icc 0 L) u)
    (hD : ContinuousOn D (Icc 0 L)) (hT0 : T 0 = 1) (hTL : T L = M)
    (hAperiod : A L = A 0) (hDperiod : D L = D 0)
    (hintegral : (∫ s in 0..L, (T s)ᴴ * D s * T s) = Mᴴ * G * M - G) :
    covarianceTest T U D G 0 = G ∧ covarianceTest T U D G L = G ∧
      derivWithin (covarianceTest T U D G) (Icc 0 L) L =
        derivWithin (covarianceTest T U D G) (Icc 0 L) 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hlast : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨hR0, hRL⟩ := covarianceTest_endpoints_iff G M hT0 hTL
    (hTU 0 h0) (hTU L hlast) (hUT L hlast)
  have hRL' := hRL.mpr hintegral
  refine ⟨hR0, hRL', ?_⟩
  rw [(hasDerivWithinAt_covarianceTest G hlast hTU hUT hT hD).derivWithin
      (uniqueDiffOn_Icc hL L hlast),
    (hasDerivWithinAt_covarianceTest G h0 hTU hUT hT hD).derivWithin
      (uniqueDiffOn_Icc hL 0 h0), hR0, hRL', hAperiod, hDperiod]

/-- Hermitian initial data and forcing give a Hermitian covariance test. -/
theorem isHermitian_covarianceTest
    {T U D : ℝ → Matrix n n ℂ} {G : Matrix n n ℂ} {L t : ℝ}
    (ht : t ∈ Icc 0 L) (hT : ContinuousOn T (Icc 0 L))
    (hD : ContinuousOn D (Icc 0 L))
    (hG : G.IsHermitian) (hDH : ∀ u ∈ Icc 0 L, (D u).IsHermitian) :
    (covarianceTest T U D G t).IsHermitian := by
  let F : ℝ → Matrix n n ℂ := fun u => (T u)ᴴ * D u * T u
  have hF : ContinuousOn F (Icc 0 L) := (hT.star.mul hD).mul hT
  have hsmall : ContinuousOn F (Icc 0 t) := hF.mono fun _ hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hi := hsmall.intervalIntegrable_of_Icc (μ := volume) ht.1
  apply Matrix.isHermitian_conjTranspose_mul_mul
  apply hG.add
  change (∫ u in 0..t, F u)ᴴ = ∫ u in 0..t, F u
  change (starL' ℝ : Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ) (∫ u in 0..t, F u) = _
  let S : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (starL' ℝ).toContinuousLinearMap
  change S (∫ u in 0..t, F u) = _
  refine (S.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun u hu => (Matrix.isHermitian_conjTranspose_mul_mul (T u)
    (hDH u ⟨hu.1, hu.2.trans ht.2⟩)).eq

/-- The interval primitive of a jointly continuous family is jointly continuous,
including at zero and at the terminal endpoint. -/
theorem continuousOn_intervalPrimitive_prod {X E : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X × ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContinuousOn F (univ ×ˢ Icc 0 L)) :
    ContinuousOn (fun p : X × ℝ => ∫ s in 0..p.2, F (p.1, s)) (univ ×ˢ Icc 0 L) := by
  let extend : X × ℝ → E := fun p => F (p.1, projIcc 0 L hL p.2)
  have hextend : Continuous extend :=
    hF.comp_continuous (continuous_fst.prodMk
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)))
      (fun p => ⟨mem_univ _, (projIcc 0 L hL p.2).property⟩)
  have hparam : Continuous (fun p : X × ℝ =>
      ∫ s in Icc (0 : ℝ) 1, extend (p.1, p.2 * s)) :=
    continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun (p : X × ℝ) (s : ℝ) => extend (p.1, p.2 * s))
      (by
        exact hextend.comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).mul continuous_snd)))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply (continuous_snd.smul hparam).continuousOn.congr
  intro p hp
  symm
  change p.2 • (∫ s in Icc (0 : ℝ) 1, extend (p.1, p.2 * s)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s => extend (p.1, s)) p.2, mul_zero, mul_one]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp.2.1]
  intro s hs
  simp only [extend, projIcc_of_mem hL ⟨hs.1, hs.2.trans hp.2.2⟩]

omit [DecidableEq n] in
/-- Inverse transport of the integrated forcing preserves joint continuity of
the parameterized covariance test on the closed time interval. -/
theorem continuousOn_covarianceTest {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {T U D : X × ℝ → Matrix n n ℂ} {G : X → Matrix n n ℂ}
    {L : ℝ} (hL : 0 ≤ L)
    (hT : ContinuousOn T (univ ×ˢ Icc 0 L)) (hU : ContinuousOn U (univ ×ˢ Icc 0 L))
    (hD : ContinuousOn D (univ ×ˢ Icc 0 L)) (hG : Continuous G) :
    ContinuousOn (fun p : X × ℝ => covarianceTest (fun t => T (p.1, t))
      (fun t => U (p.1, t)) (fun t => D (p.1, t)) (G p.1) p.2) (univ ×ˢ Icc 0 L) := by
  have hprimitive := continuousOn_intervalPrimitive_prod hL ((hT.star.mul hD).mul hT)
  exact (hU.star.mul ((hG.comp continuous_fst).continuousOn.add hprimitive)).mul hU

/-- With jointly continuous coefficients, the time derivative of the
parameterized covariance test is jointly continuous on the closed interval. -/
theorem continuousOn_derivWithin_covarianceTest {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {A T U D : X × ℝ → Matrix n n ℂ} {G : X → Matrix n n ℂ} {L : ℝ} (hL : 0 < L)
    (hA : ContinuousOn A (univ ×ˢ Icc 0 L)) (hU : ContinuousOn U (univ ×ˢ Icc 0 L))
    (hD : ContinuousOn D (univ ×ˢ Icc 0 L)) (hG : Continuous G)
    (hTU : ∀ p ∈ univ ×ˢ Icc 0 L, T p * U p = 1)
    (hUT : ∀ p ∈ univ ×ˢ Icc 0 L, U p * T p = 1)
    (hT : ContinuousOn T (univ ×ˢ Icc 0 L))
    (hTder : ∀ x : X, ∀ t ∈ Icc 0 L,
      HasDerivWithinAt (fun u => T (x, u)) (A (x, t) * T (x, t)) (Icc 0 L) t) :
    ContinuousOn (fun p : X × ℝ => derivWithin
      (covarianceTest (fun t => T (p.1, t)) (fun t => U (p.1, t))
        (fun t => D (p.1, t)) (G p.1)) (Icc 0 L) p.2) (univ ×ˢ Icc 0 L) := by
  have hR := continuousOn_covarianceTest hL.le hT hU hD hG
  apply ((hD.sub (hA.star.mul hR)).sub (hR.mul hA)).congr
  intro p hp
  have hDslice : ContinuousOn (fun t => D (p.1, t)) (Icc 0 L) :=
    hD.comp' (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _, ht⟩)
  exact (hasDerivWithinAt_covarianceTest (G p.1) hp.2
    (fun _ ht => hTU _ ⟨mem_univ _, ht⟩) (fun _ ht => hUT _ ⟨mem_univ _, ht⟩)
    (hTder p.1) hDslice).derivWithin (uniqueDiffOn_Icc hL p.2 hp.2)

end NLW
