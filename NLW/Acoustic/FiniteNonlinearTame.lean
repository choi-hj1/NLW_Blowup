module

public import NLW.Acoustic.FiniteTrialFluxWords
public import NLW.Acoustic.FiniteTrialRhs
public import NLW.Acoustic.FiniteNonlinearLifespan
public import NLW.Acoustic.FiniteNonlinearCauchy
public import NLW.Acoustic.FiniteTrialUniformCoefficients
import NLW.Acoustic.FiniteTrialCoefficientDeriv
import NLW.Acoustic.FiniteTrialSourceWord
import NLW.Acoustic.FiniteTrialNormalVelocity
import all NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearGalerkin

/-! # Spatial tame bounds for the nonlinear acoustic trial equation -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MatrixField" => C(X, Fin 6 → Fin 6 → ℝ)
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "V" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord
local notation "M" => fun N A => graphGalerkinCompression (V N) (P A)

/-- The additive forcing of the actual trial equation after projection. -/
noncomputable def finiteAcousticTrialProjectedSource (N : ℕ) (C : FiniteAcousticSectionCoefficients) : V N :=
  (V N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 C.2.2.2)

/-- Ordinary spatial words of the actual finite trial coefficients, before
the rotational bracket correction. -/
structure FiniteAcousticTrialMatrixWords (J : ℝ) (m : ℕ) (L B : ℝ)
    (C : FiniteAcousticSectionCoefficients) where
  mass : List Letter → MatrixField
  lower : List Letter → MatrixField
  flux : Fin 4 → List Letter → MatrixField
  mass_nil : mass [] = C.1
  lower_nil : lower [] = C.2.2.1
  flux_nil : ∀ j, flux j [] = C.2.1 j
  deriv : ∀ p : List Letter, p.length < m → ∀ i,
    HasShiftedCoefficientDeriv J i (P (mass p)) (P (mass (i :: p))) ∧
    HasShiftedCoefficientDeriv J i (P (lower p)) (P (lower (i :: p))) ∧
    ∀ j, HasShiftedCoefficientDeriv J i (P (flux j p)) (P (flux j (i :: p)))
  low : ∀ p : List Letter, p.length ≤ m / 2 →
    ‖mass p‖ ≤ L ∧ ‖lower p‖ ≤ L ∧ ∀ j, ‖flux j p‖ ≤ L
  l2 : ∀ p : List Letter, p.length ≤ m → ∀ i j,
    ‖shiftedCoefficientEntryL2 (mass p) i j‖ ≤ B ∧
    ‖shiftedCoefficientEntryL2 (lower p) i j‖ ≤ B ∧
    ∀ k, ‖shiftedCoefficientEntryL2 (flux k p) i j‖ ≤ B

private noncomputable def trialMatrixGeneratorFlux (Ω : ℝ × ℝ)
    (S : Fin 4 → List Letter → MatrixField) (p : List Letter) (i : Letter) : MatrixField :=
  finiteAcousticGeneratorFlux Ω (fun j => S j p) i

private theorem trialGeneratorFlux_compression {N m : ℕ} {J L B : ℝ} (Ω : ℝ × ℝ)
    {C : FiniteAcousticSectionCoefficients} (A : FiniteAcousticTrialMatrixWords J m L B C) :
    (fun j => M N (trialMatrixGeneratorFlux Ω A.flux [] j)) = finiteAcousticTrialGeneratorFlux N Ω C := by
  have h : (fun j => A.flux j []) = C.2.1 := funext A.flux_nil
  simp only [trialMatrixGeneratorFlux, h]
  rfl

private theorem projectedEquation_compressed {N : ℕ} {J : ℝ} {Ω : ℝ × ℝ}
    {C : FiniteAcousticSectionCoefficients} {u v : V N} (h : FiniteAcousticProjectedEquation N J Ω C u v) :
    M N C.1 v + ∑ j, finiteAcousticTrialGeneratorFlux N Ω C j (D N J j u) =
      M N C.2.2.1 u + finiteAcousticTrialProjectedSource N C := by
  simp only [FiniteAcousticProjectedEquation] at h
  rw [sum_finiteAcousticTrialFlux_eq_generatorFlux N J Ω C u] at h
  simpa only [finiteAcousticTrialGeneratorFlux, graphGalerkinCompression, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_add, map_sum, finiteAcousticTrialProjectedSource] using h

private theorem coefficientDeriv_smul {J : ℝ} {i : Letter} {A A' : H →L[ℝ] H}
    (hA : HasShiftedCoefficientDeriv J i A A') (c : ℝ) :
    HasShiftedCoefficientDeriv J i (c • A) (c • A') := by
  obtain ⟨a, ha, hd, hpull⟩ := hA
  refine ⟨fun r => c • a r, congrArg (fun op : H →L[ℝ] H => c • op) ha, hd.const_smul c, ?_⟩
  intro x
  filter_upwards [hpull x] with r hr
  have hsmul (y : H) :
      shiftedAcousticPullback (shiftedAcousticTangentialPhase i r) (shiftedAcousticTangentialRotation J i r)
          (c • y) =
        c • shiftedAcousticPullback (shiftedAcousticTangentialPhase i r) (shiftedAcousticTangentialRotation J i r) y := by
    apply PiLp.ext
    intro j
    exact map_smul (torusSpherePullback _ _) c (y j)
  simp only [FunLike.coe_smul, Pi.smul_apply, hsmul, hr]

private theorem trialGeneratorFlux_deriv {m : ℕ} {J L B : ℝ} (Ω : ℝ × ℝ)
    {C : FiniteAcousticSectionCoefficients} (A : FiniteAcousticTrialMatrixWords J m L B C)
    (p : List Letter) (hp : p.length < m) (i k : Letter) :
    HasShiftedCoefficientDeriv J i (P (trialMatrixGeneratorFlux Ω A.flux p k))
      (P (trialMatrixGeneratorFlux Ω A.flux (i :: p) k)) := by
  rcases k with k | k
  · refine Fin.cases ?_ (fun j => ?_) k
    · simpa only [trialMatrixGeneratorFlux, finiteAcousticGeneratorFlux_inl_zero, map_smul] using
        coefficientDeriv_smul ((A.deriv p hp i).2.2 0) Ω.1
    · rw [show j.succ = (1 : Fin 2) by fin_cases j; rfl]
      simpa only [trialMatrixGeneratorFlux, finiteAcousticGeneratorFlux_inl_one, map_smul] using
        coefficientDeriv_smul ((A.deriv p hp i).2.2 0) Ω.2
  · simpa only [trialMatrixGeneratorFlux, finiteAcousticGeneratorFlux_inr] using (A.deriv p hp i).2.2 k.succ

private theorem norm_generatorFlux_entry_le (Ω : ℝ × ℝ) (A : Fin 4 → MatrixField)
    (a b : Fin 6) (i : Letter) {R : ℝ}
    (h : ∀ j, ‖shiftedCoefficientEntryL2 (A j) a b‖ ≤ R) :
    ‖shiftedCoefficientEntryL2 (finiteAcousticGeneratorFlux Ω A i) a b‖ ≤ finiteAcousticClockNormBound Ω * R := by
  let e : (Fin 6 → Fin 6 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : (Fin 6 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : (Fin 6 → Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
  let T := (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).comp (e.compLeftContinuous ℝ X)
  have he := map_finiteAcousticGeneratorFlux T.toLinearMap Ω A i
  change shiftedCoefficientEntryL2 (finiteAcousticGeneratorFlux Ω A i) a b =
    finiteAcousticGeneratorFlux Ω (fun j => shiftedCoefficientEntryL2 (A j) a b) i at he
  rw [he]
  exact norm_finiteAcousticGeneratorFlux_le Ω _ i h

private theorem massWordConstant_nonneg {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (n : ℕ) : 0 ≤ shiftedProjectedMassWordConstant c L n := by
  induction n with
  | zero => exact inv_nonneg.mpr hc.le
  | succ n ih =>
    change 0 ≤ shiftedProjectedMassWordConstant c L n +
      (1 + L * shiftedProjectedMassWordConstant c L n) / c
    positivity

/-- A uniform normal margin, ordinary matrix words, and projected forcing
words supply the cutoff-independent velocity, divergence and full
commuted forcing bounds. -/
theorem exists_finiteAcousticTrial_tame_estimates
    {J c L B R F : ℝ} {m : ℕ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (hm : 10 ≤ m) (hc : 0 < c)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hR : 0 ≤ R) (hF : 0 ≤ F) :
    ∃ M₀ V₀ : ℝ≥0, ∃ L₀ G₀ : ℝ, 0 ≤ L₀ ∧ 0 ≤ G₀ ∧
      ∀ (N : ℕ) (C : FiniteAcousticSectionCoefficients) (u v : V N),
        FiniteAcousticProjectedEquation N J Ω C u v →
        (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (P C.1 z)) →
        shiftedProjectedWordNorm J m u ≤ R →
        shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤ F →
        FiniteAcousticTrialMatrixWords J m L B C →
        ‖shiftedAcousticTrialArrayLift N v‖ ≤ M₀ ∧ shiftedProjectedWordNorm J (m - 1) v ≤ V₀ ∧
        (∃ F' : Letter → H →L[ℝ] H, ∀ j, ‖F' j‖ ≤ L₀ ∧
          HasShiftedCoefficientDeriv J j (P (finiteAcousticGeneratorFlux Ω C.2.1 j)) (F' j)) ∧
        ∀ z : List Letter, z.length ≤ m → ‖finiteAcousticTrialCommutedSource N J Ω C u v z‖ ≤ G₀ := by
  classical
  let L₁ := finiteAcousticClockNormBound Ω * L
  let B₁ := finiteAcousticClockNormBound Ω * B
  have hΩ : 1 ≤ finiteAcousticClockNormBound Ω := by
    simpa only [finiteAcousticClockDirections_succ, norm_one, mul_one] using
      norm_finiteAcousticClockDirections_le Ω (fun _ => (1 : ℝ)) (0 : Fin 3).succ
        (R := 1) (fun _ => by rw [norm_one])
  have hLL₁ : L ≤ L₁ := le_mul_of_one_le_left hL hΩ
  have hBB₁ : B ≤ B₁ := le_mul_of_one_le_left hB hΩ
  have hL₁ : 0 ≤ L₁ := hL.trans hLL₁
  have hB₁ : 0 ≤ B₁ := hB.trans hBB₁
  let E := 536 * √(4 * Real.pi * J ^ 2)
  let Q := √(graphWordsThrough Letter (m - 1)).card
  let K := (2 : ℝ) ^ (m - 1) * (6 * L₁ + 36 * B₁ * E)
  let I := shiftedProjectedMassWordConstant c (K * Q) (m - 1)
  let W₀ := Q * (I * (6 * (K * R) + F))
  let factor := 1 + shiftedTrialFluxBracketBound J
  let L' := factor ^ (m / 2) * L₁
  let B' := factor ^ m * B₁
  let C₀ := 6 * L' + 36 * B' * E
  let G₀ := F + (2 : ℝ) ^ m *
    (C₀ * R + C₀ * W₀ + (Fintype.card Letter : ℝ) * (C₀ * R))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hI : 0 ≤ I := massWordConstant_nonneg hc (mul_nonneg hK hQ) _
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hfactor : 1 ≤ factor := le_add_of_nonneg_right (shiftedTrialFluxBracketBound_nonneg J)
  have hLL : L ≤ L' := hLL₁.trans (le_mul_of_one_le_left hL₁ (one_le_pow₀ hfactor))
  have hBB : B ≤ B' := hBB₁.trans (le_mul_of_one_le_left hB₁ (one_le_pow₀ hfactor))
  have hL' : 0 ≤ L' := hL.trans hLL
  have hB' : 0 ≤ B' := hB.trans hBB
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp only [G₀]; positivity
  refine ⟨⟨E * W₀, mul_nonneg hE hW₀⟩, ⟨W₀, hW₀⟩, ‖P‖ * L₁, G₀, by positivity, hG₀, ?_⟩
  intro N C u v he hcoer hu hf A
  let f := finiteAcousticTrialProjectedSource N C
  have he' := projectedEquation_compressed he
  let S := trialMatrixGeneratorFlux Ω A.flux
  let S' := shiftedTrialFluxWord J S
  have hSlow (p : List Letter) (hp : p.length ≤ m / 2) (j : Letter) : ‖S p j‖ ≤ L₁ :=
    norm_finiteAcousticGeneratorFlux_le Ω _ j ((A.low p hp).2.2)
  have hSl2 (p : List Letter) (hp : p.length ≤ m) (a b : Fin 6) (j : Letter) :
      ‖shiftedCoefficientEntryL2 (S p j) a b‖ ≤ B₁ :=
    norm_generatorFlux_entry_le Ω (fun k => A.flux k p) a b j ((A.l2 p hp a b).2.2)
  have hS₀ : (fun j => M N (S [] j)) = finiteAcousticTrialGeneratorFlux N Ω C :=
    trialGeneratorFlux_compression (N := N) Ω A
  have heA : M N (A.mass []) v + (∑ j, M N (S [] j) (D N J j u)) =
      M N (A.lower []) u + f := by
    change M N (A.mass []) v + (∑ j, (fun i => M N (S [] i)) j (D N J j u)) =
      M N (A.lower []) u + f
    rw [hS₀, A.mass_nil, A.lower_nil]
    exact he'
  have hder (p : List Letter) (hp : p.length < m) (i : Letter) :=
    And.intro (A.deriv p hp i).1 (And.intro (A.deriv p hp i).2.1 (trialGeneratorFlux_deriv Ω A p hp i))
  have hlo (p : List Letter) (hp : p.length ≤ m / 2) :=
    And.intro ((A.low p hp).1.trans hLL₁) (And.intro ((A.low p hp).2.1.trans hLL₁) (hSlow p hp))
  have hhi (p : List Letter) (_ : m / 2 < p.length) (hp : p.length ≤ m) (a b : Fin 6) :=
    And.intro ((A.l2 p hp a b).1.trans hBB₁)
      (And.intro ((A.l2 p hp a b).2.1.trans hBB₁) (hSl2 p hp a b))
  obtain ⟨_, hvel, hlift⟩ := norm_shifted_projected_normal_velocity_tame_le hJ hm hc hL₁ hB₁
    A.mass A.lower (fun j p => S p j) hder hlo hhi
    u f v (by simpa only [A.mass_nil] using fun z : V N => hcoer z) heA
  have hW : Q * (I * (6 * (K * shiftedProjectedWordNorm J m u) +
      shiftedProjectedWordNorm J (m - 1) f)) ≤ W₀ :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hK) (by norm_num))
        ((shifted_projected_word_norm_mono J (Nat.sub_le m 1) f).trans hf)) hI) hQ
  have hvel' : shiftedProjectedWordNorm J (m - 1) v ≤ W₀ := hvel.trans hW
  have hlift' : ‖shiftedAcousticTrialArrayLift N v‖ ≤ E * W₀ :=
    hlift.trans (mul_le_mul_of_nonneg_left hW hE)
  obtain ⟨hS'lo, hS'l2⟩ := shiftedTrialFluxWord_tame_bounds J S hL₁ hB₁ hSlow hSl2
  have heS : M N (A.mass []) v + (∑ j, M N (S' [] j) (D N J j u)) =
      M N (A.lower []) u + f := by
    simpa only [S', shiftedTrialFluxWord_nil] using heA
  have hSob (k : ℕ) (w : List Letter) (x : V N) (_ : k ≤ m) (hw : w.length + 4 ≤ k) :
      ‖shiftedAcousticTrialArrayLift N (W (D N J) w x)‖ ≤ E * shiftedProjectedWordNorm J k x :=
    (norm_shiftedAcousticTrialArrayLift_word_le hJ w x).trans
      (mul_le_mul_of_nonneg_left (shifted_projected_word_norm_mono J hw x) hE)
  obtain ⟨hcomm, _⟩ := norm_shifted_trial_commuted_forcing_tame_le hm hL' hB' hE
    A.mass A.lower S' u v f
    (fun p hp i => ⟨(A.deriv p hp i).1, (A.deriv p hp i).2.1,
      fun j => has_shifted_coefficient_deriv_shiftedTrialFluxWord S
        (trialGeneratorFlux_deriv Ω A) p hp i j⟩) heS
    (fun p hp => ⟨(A.low p hp).1.trans hLL, (A.low p hp).2.1.trans hLL, hS'lo p hp⟩)
    (fun p _ hp a b =>
      ⟨(A.l2 p hp a b).1.trans hBB, (A.l2 p hp a b).2.1.trans hBB, hS'l2 p hp a b⟩) hSob
  refine ⟨hlift', hvel', ⟨fun j => P (S [j] j), ?_⟩, ?_⟩
  · intro j
    refine ⟨(ContinuousLinearMap.le_opNorm P _).trans (mul_le_mul_of_nonneg_left
      (hSlow [j] (by simp; omega) j) (norm_nonneg _)), ?_⟩
    have hnil : S [] j = finiteAcousticGeneratorFlux Ω C.2.1 j := by
      unfold S trialMatrixGeneratorFlux
      rw [show (fun k => A.flux k []) = C.2.1 from funext A.flux_nil]
    rw [← hnil]
    exact trialGeneratorFlux_deriv Ω A [] (by simp; omega) j j
  · intro z hz
    rw [finiteAcousticTrialCommutedSource_eq_graph N J Ω C u v he z]
    have hz' := hcomm z hz
    simp only [A.mass_nil, A.lower_nil, S', shiftedTrialFluxWord_nil] at hz'
    rw [hS₀] at hz'
    rw [map_add]
    refine hz'.trans (add_le_add ((norm_shifted_projected_word_le_word_norm hz f).trans hf) ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpart (x : V N) (n k r : ℕ) (a : ℝ)
        (hn : n ≤ r) (hk : k ≤ r) (hx : shiftedProjectedWordNorm J r x ≤ a) :
        6 * L' * shiftedProjectedWordNorm J n x + 36 * B' * E * shiftedProjectedWordNorm J k x ≤
          C₀ * a := by
      change _ ≤ (6 * L' + 36 * B' * E) * a
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((shifted_projected_word_norm_mono J hn x).trans hx) (by positivity))
        (mul_le_mul_of_nonneg_left ((shifted_projected_word_norm_mono J hk x).trans hx) (by positivity))
    exact add_le_add (add_le_add (hpart u m _ m R le_rfl (by omega) hu)
      (hpart v (m - 1) _ (m - 1) W₀ le_rfl (by omega) hvel'))
      (mul_le_mul_of_nonneg_left (hpart u m _ m R le_rfl (by omega) hu) (Nat.cast_nonneg _))

/-- Spatial tame estimates on states with a fixed positive normal margin. -/
@[expose] def FiniteAcousticSpatialTameAtMargin
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (B : ℝ → C(X, FiniteAcousticBackground)) (a c : ℝ) : Prop :=
  ∀ (R T : ℝ) (K : Set FiniteAcousticPoint), IsCompact K →
    K ⊆ finiteAcousticPointDomain mode ε α ℓ γ →
    ∃ M₀ V₀ : ℝ≥0, ∃ L G : ℝ, 0 ≤ L ∧ 0 ≤ G ∧
      ∀ N ≥ N₀, ∀ (p : ℝ × V N), p.1 ∈ Icc a (a + T) →
        (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
        p ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B →
        (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (P (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1 z)) →
        shiftedProjectedWordNorm J m p.2 ≤ R →
        let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
        let w := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B p
        ‖shiftedAcousticTrialArrayLift N w‖ ≤ M₀ ∧ shiftedProjectedWordNorm J (m - 1) w ≤ V₀ ∧
        (∃ F' : Letter → H →L[ℝ] H, ∀ j, ‖F' j‖ ≤ L ∧
          HasShiftedCoefficientDeriv J j (P (finiteAcousticGeneratorFlux Ω C.2.1 j)) (F' j)) ∧
        ∀ z : List Letter, z.length ≤ m →
          ‖finiteAcousticTrialCommutedSource N J Ω C p.2 w z‖ ≤ G

/-- Ordinary words of the substituted coefficients and projected additive
source suffice for the spatial tame hypothesis at the fixed mass margin. -/
theorem finiteAcousticSpatialTameAtMargin_of_word_bounds
    (N₀ m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (a : ℝ) {c : ℝ} (hc : 0 < c)
    (hwords : ∀ (R T : ℝ) (K : Set FiniteAcousticPoint), IsCompact K →
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ →
      ∃ L B₂ F : ℝ≥0, ∀ N ≥ N₀, ∀ (p : ℝ × V N), p.1 ∈ Icc a (a + T) →
        (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
        shiftedProjectedWordNorm J m p.2 ≤ R →
        let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
        Nonempty (FiniteAcousticTrialMatrixWords J m L B₂ C) ∧
          shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤ F) :
    FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a c := by
  intro R T K hK hKU
  obtain ⟨L, B₂, F, hdata⟩ := hwords R T K hK hKU
  obtain ⟨M₀, V₀, L₀, G₀, hL₀, hG₀, htame⟩ := exists_finiteAcousticTrial_tame_estimates Ω hJ hm hc
    L.coe_nonneg B₂.coe_nonneg (le_max_right R 0) F.coe_nonneg
  refine ⟨M₀, V₀, L₀, G₀, hL₀, hG₀, fun N hN p ht hp htube hmass hR => ?_⟩
  obtain ⟨⟨A⟩, hF⟩ := hdata N hN p ht hp hR
  exact htame N _ p.2 _ (finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω htube)
    hmass (hR.trans (le_max_left R 0)) hF A

private theorem norm_shiftedCoefficientEntryL2_le (A : MatrixField) (i j : Fin 6)
    (b : ℝ≥0) (hb : eLpNorm A 2 outerTransverseMeasure ≤ (b : ℝ≥0∞)) :
    ‖shiftedCoefficientEntryL2 A i j‖ ≤ (b : ℝ) := by
  have hmeas : AEStronglyMeasurable (fun x : X => A x i j) outerTransverseMeasure :=
    ((continuous_apply j).comp ((continuous_apply i).comp A.continuous)).aestronglyMeasurable
  have hi : eLpNorm (fun x : X => A x i j) 2 outerTransverseMeasure ≤ (b : ℝ≥0∞) :=
    (eLpNorm_mono hmeas fun x => (norm_le_pi_norm (A x i) j).trans (norm_le_pi_norm (A x) i)).trans hb
  rw [Lp.norm_def, eLpNorm_congr_ae (shiftedCoefficientEntryL2_ae A i j)]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hi

private theorem exists_matrix_word_family
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ)
    {m : ℕ} (hm : 10 ≤ m) (B : ℝ → C(X, FiniteAcousticBackground)) (p : ℝ × V N)
    (hp : ∀ x, finiteAcousticTrialPoint N B p x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hb : ∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w (B p.1)))
    (hd : ∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B p.1) (finiteTrialFlow J j s x)) 0)
    {G : FiniteAcousticCoefficientTuple → (Fin 6 → Fin 6 → ℝ)} (hG : ContDiff ℝ ∞ G)
    (b : ℝ≥0)
    (h₂ : ∀ w : List Letter, w.length ≤ m →
      eLpNorm (finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N B p)) 2 outerTransverseMeasure ≤ (b : ℝ≥0∞))
    (hSup : ∀ w : List Letter, w.length ≤ m - 4 → ∀ x,
      ‖finiteTrialWord J w (G ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
        finiteAcousticTrialPoint N B p) x‖ ≤ (b : ℝ)) :
    ∃ A : List Letter → MatrixField,
      (∀ x, A [] x = G (finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N B p x))) ∧
      (∀ w : List Letter, w.length < m → ∀ j,
        HasShiftedCoefficientDeriv J j (P (A w)) (P (A (j :: w)))) ∧
      (∀ w : List Letter, w.length ≤ m / 2 → ‖A w‖ ≤ (b : ℝ)) ∧
      ∀ w : List Letter, w.length ≤ m → ∀ i j, ‖shiftedCoefficientEntryL2 (A w) i j‖ ≤ (b : ℝ) := by
  classical
  obtain ⟨A, hA, hder⟩ :=
    exists_hasShiftedCoefficientDeriv_finiteAcousticTrial N mode hε α ℓ δ γ hG J m B p hp hb hd
  let F (w : List Letter) : MatrixField := if hw : w.length ≤ m then A w hw else 0
  have hF (w : List Letter) (hw : w.length ≤ m) : F w = A w hw := dite_eq_left hw
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hF [] (Nat.zero_le _)]
    exact congrFun (hA [] (Nat.zero_le m)) x
  · intro w hw j
    rw [hF w hw.le, hF (j :: w) hw]
    exact hder w hw j
  · intro w hw
    rw [hF w (by omega)]
    apply (ContinuousMap.norm_le _ b.coe_nonneg).2
    intro x
    rw [congrFun (hA w (by omega)) x]
    exact hSup w (by omega) x
  · intro w hw i j
    apply norm_shiftedCoefficientEntryL2_le _ _ _ b
    rw [hF w hw, hA w hw]
    exact h₂ w hw

private theorem norm_projected_source_of_source_words
    (J : ℝ) (m N : ℕ) (C : FiniteAcousticSectionCoefficients) (b : ℝ≥0)
    (hc : ∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w C.2.2.2))
    (hd : ∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w C.2.2.2 (finiteTrialFlow J j s x)) 0)
    (h₂ : ∀ w : List Letter, w.length ≤ m →
      eLpNorm (finiteTrialWord J w C.2.2.2) 2 outerTransverseMeasure ≤ (b : ℝ≥0∞)) :
    shiftedProjectedWordNorm J m (finiteAcousticTrialProjectedSource N C) ≤
      √(graphWordsThrough Letter m).card * (√6 * (b : ℝ)) := by
  unfold shiftedProjectedWordNorm
  rw [← Real.sqrt_sq (show 0 ≤ √6 * (b : ℝ) by positivity) , ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun w hw => pow_le_pow_left₀ (norm_nonneg _)
    (norm_shifted_projected_finiteTrialSourceWord_le J m C.2.2.2 b hc hd h₂ N w
      (mem_graphWordsThrough.mp hw)) 2

private abbrev MatrixComponent := Option (Option (Fin 4))

private def trialMatrixComponent : MatrixComponent → FiniteAcousticCoefficientTuple → Fin 6 → Fin 6 → ℝ
  | none => Prod.fst
  | some none => fun y => y.2.2.1
  | some (some j) => fun y => y.2.1 j

private theorem contDiff_trialMatrixComponent (i : MatrixComponent) :
    ContDiff ℝ ∞ (trialMatrixComponent i) := by
  cases i with
  | none => exact contDiff_fst
  | some i =>
    cases i with
    | none => exact contDiff_snd.snd.fst
    | some j => exact (contDiff_apply ℝ (fun _ : Fin 4 => Fin 6 → Fin 6 → ℝ) j).comp contDiff_snd.fst

private theorem trialSource_words
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ)
    (m : ℕ) (B : ℝ → C(X, FiniteAcousticBackground)) (p : ℝ × V N)
    (hp : ∀ x, finiteAcousticTrialPoint N B p x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hb : ∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w (B p.1)))
    (hd : ∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B p.1) (finiteTrialFlow J j s x)) 0) :
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
    (∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w C.2.2.2)) ∧
    ∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w C.2.2.2 (finiteTrialFlow J j s x)) 0 := by
  intro C
  let q := finiteAcousticTrialPoint N B p
  let z (w : List Letter) := W (D N J) w p.2
  let g (w : List Letter) := shiftedAcousticTrialArrayLift N (z w)
  have hsplit (w : List Letter) (hw : w.length ≤ m) :
      finiteTrialWord J w q = fun x => (finiteTrialWord J w (B p.1) x, g w x) :=
    funext (finiteTrialWord_trialPoint N J w B p (fun r j x hr => hd r j x (hr.trans_le hw)))
  have hqc (w : List Letter) (hw : w.length ≤ m) : Continuous (finiteTrialWord J w q) := by
    rw [hsplit w hw]
    exact (hb w hw).prodMk (g w).continuous
  have hqd (w : List Letter) (j : Letter) (x : X) (hw : w.length < m) :
      DifferentiableAt ℝ (fun s => finiteTrialWord J w q (finiteTrialFlow J j s x)) 0 := by
    rw [hsplit w hw.le]
    apply (hd w j x hw).prodMk
    have ha : HasDerivAt (fun s => g w (finiteTrialFlow J j s x)) (g (j :: w) x) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      exact (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_shiftedAcousticTrialLift N J j (z w) i)
    exact ha.differentiableAt
  have hsource : ⇑C.2.2.2 =
      (fun y : FiniteAcousticCoefficientTuple => y.2.2.2) ∘
        finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘ q := by
    funext x
    exact congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.2.2)
      (finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hp x)
  simp only [hsource]
  obtain ⟨hc, hflow⟩ := finiteTrialWord_comp_continuous_and_hasDerivAt
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ)
    (contDiff_snd.snd.snd.comp_contDiffOn (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ))
    hp hqc hqd
  exact ⟨hc, fun w j x hw => (hflow w j x hw).differentiableAt⟩

/-- Uniform background word bounds on compact time intervals give the spatial
tame input to the nonlinear Cauchy theorem. The coefficient and source words
are obtained by differentiating the actual pointwise substitutions. -/
theorem finiteAcousticSpatialTame_of_background_words
    (N₀ m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (a : ℝ) {c : ℝ} (hc : 0 < c)
    (hBg : ∀ T : ℝ, ∃ Bsup : ℝ, ∃ B₂ : ℝ≥0, ∀ t ∈ Icc a (a + T),
      (∀ w : List Letter, w.length ≤ m → Continuous (finiteTrialWord J w (B t))) ∧
      (∀ (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
        (fun s => finiteTrialWord J w (B t) (finiteTrialFlow J j s x)) 0) ∧
      (∀ w : List Letter, w.length ≤ m → eLpNorm (finiteTrialWord J w (B t)) 2
        outerTransverseMeasure ≤ (B₂ : ℝ≥0∞)) ∧
      ∀ w : List Letter, w.length ≤ m - 4 → ∀ x, ‖finiteTrialWord J w (B t) x‖ ≤ Bsup) :
    FiniteAcousticSpatialTame N₀ m mode hε α ℓ δ γ J Ω B a c := by
  classical
  have htame : FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a c := by
    apply finiteAcousticSpatialTameAtMargin_of_word_bounds N₀ m hm mode hε α ℓ δ γ Ω hJ B a hc
    intro R T K hK hKU
    obtain ⟨Bsup, B₂, hbg⟩ := hBg T
    have hmatrix (i : MatrixComponent) := exists_finiteAcousticTrialCoefficientWord_bounds_uniform
      mode hε α ℓ δ γ hK hKU (contDiff_trialMatrixComponent i) hJ hm B R Bsup B₂
    choose C hC using hmatrix
    let b := Finset.univ.sup C
    have hb (i : MatrixComponent) : C i ≤ b := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨s, hs⟩ := exists_finiteAcousticTrialCoefficientWord_bounds_uniform mode hε α ℓ δ γ hK hKU
      (contDiff_snd.snd.snd : ContDiff ℝ ∞ (fun y : FiniteAcousticCoefficientTuple => y.2.2.2))
      hJ hm B R Bsup B₂
    refine ⟨b, b, ⟨√(graphWordsThrough Letter m).card * (√6 * (s : ℝ)), by positivity⟩,
      fun N _ p ht hp hR => ?_⟩
    obtain ⟨hbc, hbd, hb₂, hbSup⟩ := hbg p.1 ht
    have hpU (x : X) := hKU (hp x)
    have hA (i : MatrixComponent) := hC i N p hp hR hbc hbd hb₂ hbSup
    have hW (i : MatrixComponent) := exists_matrix_word_family N mode hε α ℓ δ γ J hm B p hpU hbc hbd
      (contDiff_trialMatrixComponent i) b
      (fun w hw => ((hA i).1 w hw).trans (ENNReal.coe_le_coe.mpr (hb i)))
      (fun w hw x => ((hA i).2 w hw x).trans (NNReal.coe_le_coe.mpr (hb i)))
    choose A hzero hder hlo hhi using hW
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
    have he (x : X) :
        (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N B p x) :=
      finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hpU x
    refine ⟨⟨{ mass := A none, lower := A (some none), flux := fun j => A (some (some j))
               mass_nil := ?_, lower_nil := ?_, flux_nil := ?_, deriv := ?_, low := ?_, l2 := ?_ }⟩, ?_⟩
    · exact ContinuousMap.ext fun x => (hzero none x).trans (congrArg Prod.fst (he x)).symm
    · exact ContinuousMap.ext fun x => (hzero (some none) x).trans
        (congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.2.1) (he x)).symm
    · intro j
      exact ContinuousMap.ext fun x => (hzero (some (some j)) x).trans
        (congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.1 j) (he x)).symm
    · exact fun w hw j => ⟨hder none w hw j, hder (some none) w hw j, fun i => hder (some (some i)) w hw j⟩
    · exact fun w hw => ⟨hlo none w hw, hlo (some none) w hw, fun i => hlo (some (some i)) w hw⟩
    · exact fun w hw i j => ⟨hhi none w hw i j, hhi (some none) w hw i j, fun k => hhi (some (some k)) w hw i j⟩
    · have hs₀ : ⇑C.2.2.2 =
          (fun y : FiniteAcousticCoefficientTuple => y.2.2.2) ∘ finiteAcousticPointCoefficients mode ε α ℓ δ γ ∘
            finiteAcousticTrialPoint N B p := by
        funext x
        exact congrArg (fun y : FiniteAcousticCoefficientTuple => y.2.2.2) (he x)
      obtain ⟨hSc, hSd⟩ := trialSource_words N mode hε α ℓ δ γ J m B p hpU hbc hbd
      exact norm_projected_source_of_source_words J m N C s hSc hSd
        (fun w hw => by rw [hs₀]; exact (hs N p hp hR hbc hbd hb₂ hbSup).1 w hw)
  exact htame

/-- Joint continuity of the actual background words supplies their uniform
pointwise and section L² bounds on each compact time interval. -/
theorem finiteAcousticSpatialTame_of_continuous_background_words
    (N₀ m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (a : ℝ) {c : ℝ} (hc : 0 < c)
    (hcont : ∀ w : List Letter, w.length ≤ m → Continuous
      (fun p : ℝ × X => finiteTrialWord J w (B p.1) p.2))
    (hder : ∀ (t : ℝ) (w : List Letter) (j : Letter) (x : X), w.length < m → DifferentiableAt ℝ
      (fun s => finiteTrialWord J w (B t) (finiteTrialFlow J j s x)) 0) :
    FiniteAcousticSpatialTame N₀ m mode hε α ℓ δ γ J Ω B a c := by
  classical
  apply finiteAcousticSpatialTame_of_background_words N₀ m hm mode hε α ℓ δ γ Ω hJ B a hc
  intro T
  let S := graphWordsThrough Letter m
  have hX : IsCompact (univ : Set X) := isCompact_univ
  have hK : IsCompact (Icc a (a + T) ×ˢ (univ : Set X)) := isCompact_Icc.prod hX
  have hbounded (w : ↥S) := hK.bddAbove_image
    ((hcont w (mem_graphWordsThrough.mp w.property)).norm.continuousOn)
  choose A hA using hbounded
  let b : ℝ≥0 := S.attach.sup fun w => (A w).toNNReal
  have hsup (t : ℝ) (ht : t ∈ Icc a (a + T)) (w : List Letter) (hw : w.length ≤ m) (x : X) :
      ‖finiteTrialWord J w (B t) x‖ ≤ (b : ℝ) := by
    let v : ↥S := ⟨w, mem_graphWordsThrough.mpr hw⟩
    have hle : (A v).toNNReal ≤ b := Finset.le_sup (f := fun q => (A q).toNNReal) (Finset.mem_attach S v)
    have htx : (t, x) ∈ Icc a (a + T) ×ˢ (univ : Set X) := ⟨ht, mem_univ x⟩
    exact (hA v (mem_image_of_mem _ htx)).trans
      ((A v).le_coe_toNNReal.trans (NNReal.coe_le_coe.mpr hle))
  have hspace (t : ℝ) (w : List Letter) (hw : w.length ≤ m) :
      Continuous (finiteTrialWord J w (B t)) :=
    (hcont w hw).comp (continuous_const.prodMk continuous_id)
  refine ⟨(b : ℝ), b, fun t ht => ⟨hspace t, hder t, ?_, fun w hw => hsup t ht w (by omega)⟩⟩
  intro w hw
  simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_coe_nnreal] using
    (eLpNorm_le_of_ae_bound (μ := outerTransverseMeasure) (p := 2) (hspace t w hw).aestronglyMeasurable
      (Eventually.of_forall (hsup t ht w hw)))

end NLW
