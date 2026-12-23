module

public import NLW.Scalar.GapSmoothTest
public import NLW.Scalar.ContinuousGap
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Passage from frozen tests to the centered Hill multiplier

The weak covariance equation extends to the actual frequency-dependent Hill
form through uniform approximation of its value and first angle derivative.
On compact phase spaces the sup norm controls the pairing with the limit test.
-/

public section

open Function Set
open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

private def covarianceJetLinear (A : CMat) : CMat × CMat →ₗ[ℝ] CMat where
  toFun q := covarianceOperator A q.1 q.2
  map_add' p q := by
    simp only [covarianceOperator, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r q := covarianceOperator_smul A q.1 q.2 r

private theorem entrywise_norm_mul_le (B D : CMat) : ‖B * D‖ ≤ 2 * (‖B‖ * ‖D‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul _ _).le.trans (mul_le_mul (Matrix.norm_apply_le_norm B)
      (Matrix.norm_apply_le_norm D) (norm_nonneg _) (norm_nonneg _)))
    ((norm_mul _ _).le.trans (mul_le_mul (Matrix.norm_apply_le_norm B)
      (Matrix.norm_apply_le_norm D) (norm_nonneg _) (norm_nonneg _))))

private theorem norm_covarianceJetLinear_le (A B D : CMat) {ε : ℝ}
    (hB : ‖B‖ ≤ ε) (hD : ‖D‖ ≤ ε) :
    ‖covarianceJetLinear A (B, D)‖ ≤ (1 + 4 * ‖A‖) * ε := by
  have hleft := (entrywise_norm_mul_le Aᴴ B).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (norm_nonneg Aᴴ)) zero_le_two)
  have hright := (entrywise_norm_mul_le B A).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg A)) zero_le_two)
  rw [Matrix.norm_conjTranspose] at hleft
  change ‖D + Aᴴ * B + B * A‖ ≤ _
  calc
    _ ≤ (‖D‖ + ‖Aᴴ * B‖) + ‖B * A‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε + 2 * (‖A‖ * ε)) + 2 * (ε * ‖A‖) :=
      add_le_add (add_le_add hD hleft) hright
    _ = _ := by ring

private theorem continuous_generator {X : Type*} [TopologicalSpace X]
    (k v : C(X, ℝ)) (hk : ∀ x, k x ≠ 0) :
    Continuous (fun x => complexScaledHillGenerator (k x) (v x)) := by
  apply continuous_matrix
  simp only [Fin.forall_fin_two, complexScaledHillGenerator, scaledHillGenerator,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨continuous_const, Complex.continuous_ofReal.comp k.continuous⟩,
    ⟨Complex.continuous_ofReal.comp (k.continuous.neg.sub (v.continuous.div k.continuous hk)),
      continuous_const⟩⟩

private theorem covarianceJetLinear_complex_centered {V : C(ℝ, ℝ)}
    (hper : Periodic V Real.pi) {k : ℝ} (hk : k ≠ 0) (σ h t : ℝ) :
    covarianceJetLinear (complexScaledHillGenerator k (V t))
      (complexCenteredPeriodicHillForm k σ h V.continuous t,
        deriv (complexCenteredPeriodicHillForm k σ h V.continuous) t) =
      Complex.ofRealHom.mapMatrix (centeredHillCovarianceMultiplier V.continuous k σ h t) := by
  have hstar (A : Matrix (Fin 2) (Fin 2) ℝ) :
      (Complex.ofRealHom.mapMatrix A)ᴴ = Complex.ofRealHom.mapMatrix Aᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.transpose_apply, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]
  change covarianceOperator _ _ _ = _
  simp only [covarianceOperator, centeredHillCovarianceMultiplier, complexScaledHillGenerator,
    complexCenteredPeriodicHillForm, deriv_complexCenteredPeriodicHillForm V.continuous hper hk,
    hstar, map_add, map_mul]

/-- The actual centered Hill multiplier localized by a scalar field on a
phase space whose frequency is everywhere positive. -/
@[expose] noncomputable def continuousLocalizedCenteredHillMultiplier
    {X : Type*} [TopologicalSpace X] (φ k θ : C(X, ℝ)) (hk : ∀ x, 0 < k x)
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Periodic V Real.pi) (σ h : ℝ) :
    C(X, CMat) :=
  continuousRealCovarianceTest φ
    ⟨fun x => centeredHillCovarianceMultiplier hV (k x) σ h (θ x),
      continuous_centeredHillCovarianceMultiplier_comp k.continuous θ.continuous hk hV hper σ h⟩

/-- Pointwise evaluation of the localized multiplier at the actual frequency
and angle. -/
@[simp] theorem continuousLocalizedCenteredHillMultiplier_apply
    {X : Type*} [TopologicalSpace X] (φ k θ : C(X, ℝ)) (hk : ∀ x, 0 < k x)
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Periodic V Real.pi) (σ h : ℝ) (x : X) :
    continuousLocalizedCenteredHillMultiplier φ k θ hk hV hper σ h x =
      φ x • Complex.ofRealHom.mapMatrix (centeredHillCovarianceMultiplier hV (k x) σ h (θ x)) :=
  rfl

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
  {Λ : C(X, CMat) →L[ℝ] ℝ} {slow : C(X, Y)}
  {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(Y, ℝ)}
  {V : C(ℝ, ℝ)} {hk : ∀ y, 0 < k y}

/-- The frozen weak equation annihilates the localized covariant derivative of
the actual centered Hill form. Only frequencies where the localizer is nonzero
need lie in the compact positive frequency set. -/
theorem IsContinuousFrozenCovariance.centered_hill_multiplier_eq_zero
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk)
    (w : C(Y, ℝ)) (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi)
    {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    (hKloc : ∀ x, w (slow x) ≠ 0 → k (slow x) ∈ K) :
    Λ (continuousLocalizedCenteredHillMultiplier (w.comp slow) (k.comp slow)
      (covarianceAngle θ) (fun x => hk (slow x)) V.continuous hper σ h) = 0 := by
  classical
  let φ := w.comp slow
  let t := covarianceAngle θ
  let f := k.comp slow
  let A : C(X, CMat) := ⟨fun x => complexScaledHillGenerator (f x) (V (t x)),
    continuous_generator f (V.comp t) fun x => (hk (slow x)).ne'⟩
  let F := continuousLocalizedCenteredHillMultiplier φ f t
    (fun x => hk (slow x)) V.continuous hper σ h
  let S (q : ℝ) := complexCenteredPeriodicHillForm q σ h V.continuous
  let a := @norm _ (ContinuousMap.instNorm (E := CMat)) A
  have ha : 0 ≤ a := dist_nonneg
  let M := ‖φ‖ * (1 + 4 * a)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let Z : Set C(X, CMat) := {B | Λ B = 0}
  have hZ : IsClosed Z := isClosed_eq Λ.continuous continuous_const
  change F ∈ Z
  suffices hF : F ∈ closure Z by
    rwa [hZ.closure_eq] at hF
  let fieldMetric : PseudoMetricSpace C(X, CMat) := ContinuousMap.instPseudoMetricSpace _ _
  apply (@Metric.mem_closure_iff _ fieldMetric Z F).mpr
  intro δ hδ
  let ε := δ / (M + 1)
  have hden : 0 < M + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨s, _, v, _, _, hprofiles, herr⟩ :=
    exists_frozen_complexCenteredPeriodicHillForm_approximation hV hper hσ hh hsmall hK hKpos hε
  let weight (i : s) : C(Y, ℝ) := w * (v i).comp k
  let G : C(X, CMat) := ∑ i : s, (weight i).comp slow • continuousCovarianceOperatorTest
    f (V.comp t) t (fun x => (hk (slow x)).ne') (S i) (hprofiles i).1
  have hG : Λ G = 0 := hweak.sum_frozen_tests weight (fun i => S i)
    (fun i => (hprofiles i).1) (fun i => (hprofiles i).2)
  have herror : @dist _ fieldMetric.toDist F G ≤ M * ε := by
    apply (ContinuousMap.dist_le (mul_nonneg hM hε.le)).mpr
    intro x
    rw [dist_eq_norm]
    let jet (q : ℝ) : CMat × CMat := (S q (t x), deriv (S q) (t x))
    have hFx : F x = φ x • covarianceJetLinear (A x) (jet (f x)) := by
      rw [continuousLocalizedCenteredHillMultiplier_apply]
      exact congrArg (fun B : CMat => φ x • B)
        (covarianceJetLinear_complex_centered hper (hk (slow x)).ne' σ h (t x)).symm
    have hGx : G x = φ x • covarianceJetLinear (A x) (∑ i : s, v i (f x) • jet i) := by
      have heval := map_sum (FunLike.evalAddMonoidHom C(X, CMat) x)
        (fun i : s => (weight i).comp slow • continuousCovarianceOperatorTest
          f (V.comp t) t (fun y => (hk (slow y)).ne') (S i) (hprofiles i).1) Finset.univ
      rw [show G x = ∑ i : s, ((weight i).comp slow • continuousCovarianceOperatorTest
          f (V.comp t) t (fun y => (hk (slow y)).ne') (S i) (hprofiles i).1) x from heval]
      rw [map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      simp only [ContinuousMap.smul_apply', ContinuousMap.comp_apply, weight,
        mul_apply, continuousCovarianceOperatorTest_apply, ← mul_smul]
      rfl
    change ‖F x - G x‖ ≤ _
    rw [hFx, hGx, ← smul_sub, ← map_sub, norm_smul]
    by_cases hx : φ x = 0
    · rw [hx, norm_zero, zero_mul]
      exact mul_nonneg hM hε.le
    have he := herr ⟨f x, hKloc x hx⟩ (t x)
    have hjet := norm_covarianceJetLinear_le (ε := ε) (A x)
      (jet (f x) - ∑ i : s, v i (f x) • jet i).1
      (jet (f x) - ∑ i : s, v i (f x) • jet i).2
      (by
        rw [Prod.fst_sub, Prod.fst_sum]
        exact he.1.le)
      (by
        rw [Prod.snd_sub, Prod.snd_sum]
        exact he.2.le)
    calc
      _ ≤ ‖φ x‖ * ((1 + 4 * ‖A x‖) * ε) :=
        mul_le_mul_of_nonneg_left hjet (norm_nonneg _)
      _ ≤ ‖φ‖ * ((1 + 4 * a) * ε) := by
        gcongr
        · exact φ.norm_coe_le_norm x
        · exact ContinuousMap.norm_coe_le_norm A x
      _ = M * ε := (mul_assoc ..).symm
  refine ⟨G, hG, herror.trans_lt ?_⟩
  calc
    M * ε < (M + 1) * ε := mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hε
    _ = δ := mul_div_cancel₀ δ hden.ne'

/-- For a nonnegative slow localizer in a compact positive frequency range,
the frozen weak equation and the centered transfer gap bounds force the
localized position, current, and trace pairings to vanish. -/
theorem IsContinuousFrozenCovariance.pairings_eq_zero_of_centered_hill_gap
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    (w : C(Y, ℝ)) (hw : ∀ x, 0 ≤ w (slow x))
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi)
    {σ h C : ℝ} (hC : ∀ t, |V t| ≤ C) (hσ : σ ^ 2 = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    {K : Set ℝ} (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    (hKloc : ∀ x, w (slow x) ≠ 0 → k (slow x) ∈ K)
    (hfreq : ∀ x, w (slow x) ≠ 0 → 1 / 2 ≤ k (slow x))
    (hgap : ∀ x, w (slow x) ≠ 0 →
      let M := normalizedHillTransfer (k (slow x)) V.continuous (-(Real.pi / 2)) (Real.pi / 2)
      ∀ y : Fin 2 → ℝ,
        h / 2 * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (gapForm σ M *ᵥ y) ∧
        (y 0 ^ 2 + y 1 ^ 2) / 4 ≤ (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ∧
        (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2)) :
    Λ (continuousCovarianceTest (w.comp slow) (Matrix.diagonal ![1, 0])) = 0 ∧
    Λ (continuousCovarianceTest (w.comp slow) hillCurrentMatrix) = 0 ∧
    Λ (continuousCovarianceTest (w.comp slow) 1) = 0 := by
  have hσabs : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp
    (by simpa only [sq_abs, one_pow] using hσ)
  have htest :
      continuousCenteredHillCovarianceTest (w.comp slow) (k.comp slow)
        (covarianceAngle θ) V.continuous hper σ h =
      continuousLocalizedCenteredHillMultiplier (w.comp slow) (k.comp slow)
        (covarianceAngle θ) (fun x => hk (slow x)) V.continuous hper σ h := by
    ext x : 1
    rw [continuousCenteredHillCovarianceTest_apply _ _ _ _ _ _ _ hfreq,
      continuousLocalizedCenteredHillMultiplier_apply]
  refine continuous_covariance_pairings_eq_zero_of_centered_hill_gap Λ.toLinearMap hpos hw
    (k.comp slow) (covarianceAngle θ) V.continuous hper hC hσ hh hsmall hfreq hgap ?_
  rw [htest]
  exact hweak.centered_hill_multiplier_eq_zero w hV hper hσabs hh.le hsmall hK hKpos hKloc

end NLW
