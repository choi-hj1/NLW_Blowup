module

public import NLW.Oscillator.InstabilityIntervals
public import NLW.Scalar.GapMeasureZero

import NLW.Oscillator.AngleExistence
import NLW.Oscillator.Existence
import NLW.Oscillator.TransferLemma
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Simultaneous zero covariance mass on oscillator gaps

The canonical forms from the instability interval theorem give zero mass for
one common position measure, trace measure, and splitting of the current.
The localization takes place on frequency preimages in the compact slow space.
-/

public section

open Filter Function MeasureTheory Set WithLp
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "RMat" => Matrix (Fin 2) (Fin 2) ℝ

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {Λ : C(X, CMat) →L[ℝ] ℝ} {slow : C(X, Y)}
  {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(Y, ℝ)} {hk : ∀ y, 0 < k y}

/-- The frozen weak covariance equation removes the slow position, trace, and
both current parts on any open frequency preimage where the canonical Hill
multiplier is uniformly coercive. The compact frequency range for the weak
test is the range of the positive frequency map on the compact slow space. -/
theorem IsContinuousFrozenCovariance.measures_eq_zero_of_coercive_centered_form
    {V : C(ℝ, ℝ)}
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk)
    (hpos : ∀ F : C(X, CMat), (∀ x, (F x).PosSemidef) → 0 ≤ Λ F)
    {μ τ νpos νneg : Measure Y} [IsFiniteMeasure μ] [μ.Regular]
    [IsFiniteMeasure τ] [τ.Regular]
    (hμ : ∀ f : C(Y, ℝ), (∫ y, f y ∂μ) =
      Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f))
    (hτ : ∀ f : C(Y, ℝ), (∫ y, f y ∂τ) = Λ (slowCovarianceTest slow 1 f))
    (hsum : νpos + νneg = (1 / 2 : ℝ≥0∞) • τ)
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi)
    {σ h c : ℝ} (hσ : σ ^ 2 = 1) (hh : 0 ≤ h) (hsmall : h ≤ 1 / 10)
    (hc : 0 < c) {J : Set ℝ} (hJ : IsOpen J)
    (hcoercive : ∀ q ∈ J, ∀ (t : ℝ) (z : Fin 2 → ℝ),
      c * ‖toLp 2 z‖ ^ 2 ≤
        z ⬝ᵥ (centeredHillCovarianceMultiplier V.continuous q σ h t *ᵥ z)) :
    μ (k ⁻¹' J) = 0 ∧ τ (k ⁻¹' J) = 0 ∧
      νpos (k ⁻¹' J) = 0 ∧ νneg (k ⁻¹' J) = 0 := by
  let U := k ⁻¹' J
  have hU : IsOpen U := hJ.preimage k.continuous
  have hσabs : |σ| = 1 := (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).mp
    (by simpa only [sq_abs, one_pow] using hσ)
  have hpositive (F : C(X, CMat))
      (hF : ∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) :
      0 ≤ Λ.toLinearMap F :=
    hpos F fun x => Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(hF x).1, fun z => Complex.nonneg_iff.mpr
        ⟨(hF x).2 z, (Matrix.IsHermitian.im_star_dotProduct_mulVec_self (hF x).1 z).symm⟩⟩
  have hpair (f : C(Y, ℝ)) (hf : ∀ y, 0 ≤ f y) (hz : EqOn f 0 Uᶜ) :
      (∫ y, f y ∂μ) = 0 ∧ (∫ y, f y ∂τ) = 0 := by
    let B : C(X, RMat) :=
      ⟨fun x => centeredHillCovarianceMultiplier V.continuous
        (k (slow x)) σ h (covarianceAngle θ x),
        continuous_centeredHillCovarianceMultiplier_comp (k.comp slow).continuous
          (covarianceAngle θ).continuous (fun x => hk (slow x)) V.continuous hper σ h⟩
    have hzero : Λ.toLinearMap (continuousRealCovarianceTest (f.comp slow) B) = 0 :=
      hweak.centered_hill_multiplier_eq_zero f hV hper hσabs hh hsmall
        (isCompact_range k.continuous) (by rintro _ ⟨y, rfl⟩; exact hk y)
        (fun x _ => mem_range_self (slow x))
    obtain ⟨hp, _, ht⟩ := continuous_covariance_pairings_eq_zero_of_coercive
      Λ.toLinearMap hpositive (fun x => hf (slow x))
      (fun x _ => isSymm_centeredHillCovarianceMultiplier V.continuous hper
        (hk (slow x)).ne') hc (B := B) (by
          intro x hx z
          have hxJ : k (slow x) ∈ J := by
            by_contra hnot
            exact hx (hz hnot)
          simpa only [B, ContinuousMap.coe_mk, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_two] using
            hcoercive (k (slow x)) hxJ (covarianceAngle θ x) z) hzero
    exact ⟨(hμ f).trans hp, (hτ f).trans ht⟩
  have hp := measure_open_eq_zero_of_integral_eq_zero μ hU (fun f hf hz => (hpair f hf hz).1)
  have ht := measure_open_eq_zero_of_integral_eq_zero τ hU (fun f hf hz => (hpair f hf hz).2)
  have hs : νpos U + νneg U = 0 := by
    rw [← add_apply, hsum, smul_apply, smul_eq_mul, ht, mul_zero]
  exact ⟨hp, ht, (add_eq_zero.mp hs).1, (add_eq_zero.mp hs).2⟩

/-- For every sufficiently large odd power, one sequence of actual oscillator
gap intervals has the numerical spacing and ratio bounds and the width bounds
with the oscillator strip exponent. On each full open interval, all four
frequency pushforwards of the represented slow measures vanish. The same
measures also vanish on the preimage of every subset of each open interval,
including every closed strict subinterval. The canonical form from the same
sequence is coercive on the corresponding closed interval. -/
theorem exists_oscillator_certified_gap_mass_zero :
    ∃ M₀ ≥ (4 : ℝ), ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ t, HasDerivAt P (v t) t),
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        let V : C(ℝ, ℝ) := ⟨fun t => (p : ℝ) * P t ^ (p - 1),
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun t => (hP t).continuousAt).pow _)⟩
        let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        let a := stripWidth (pulseExponent p) / η
        ∀ {Λ : C(X, CMat) →L[ℝ] ℝ} {slow : C(X, Y)}
          {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(Y, ℝ)} {hk : ∀ y, 0 < k y},
          (∀ F : C(X, CMat), (∀ x, (F x).PosSemidef) → 0 ≤ Λ F) →
          IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk →
          ∃ (n w : ℕ → ℝ) (S : ℕ → ℝ → ℝ → RMat)
            (cₚ Cₚ : ℝ) (μ τ νpos νneg : Measure Y),
            let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
            let J := fun j => Ioo (n j - 4 * w j) (n j + 4 * w j)
            0 < a ∧ 0 < cₚ ∧ 0 < Cₚ ∧ StrictMono n ∧ n 0 ∈ Icc (2 / 3) 2 ∧
            Tendsto n atTop atTop ∧ Tendsto (fun j => n (j + 1) / n j) atTop (𝓝 1) ∧
            (∀ j, 2 / 3 ≤ n (j + 1) - n j ∧ n (j + 1) / n j ≤ M₀) ∧
            Pairwise (fun i j => Disjoint (I i) (I j)) ∧
            (IsFiniteMeasure μ ∧ μ.Regular) ∧ (IsFiniteMeasure τ ∧ τ.Regular) ∧
            (IsFiniteMeasure νpos ∧ νpos.Regular) ∧ (IsFiniteMeasure νneg ∧ νneg.Regular) ∧
            (∀ f : C(Y, ℝ), (∫ y, f y ∂μ) =
              Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f)) ∧
            (∀ f : C(Y, ℝ), (∫ y, f y ∂τ) = Λ (slowCovarianceTest slow 1 f)) ∧
            (∀ f : C(Y, ℝ), (∫ y, f y ∂νpos) - (∫ y, f y ∂νneg) =
              Λ (slowCovarianceTest slow hillCurrentMatrix f)) ∧
            νpos + νneg = (1 / 2 : ℝ≥0∞) • τ ∧
            τ.real univ = Λ (ContinuousMap.const X 1) ∧
            ∀ j, n j ∈ J j ∧ 0 < w j ∧
              cₚ * Real.exp (-2 * a * n j) ≤ w j ∧ w j ≤ Cₚ / n j ∧
              I j ⊆ connectedComponentIn (hillInstabilitySet V.continuous) (n j) ∧
              (∀ q ∈ I j,
                Function.Periodic (S j q) Real.pi ∧ (∀ t, (S j q t).IsSymm) ∧
                ∀ (t : ℝ) (z : Fin 2 → ℝ),
                  let A := scaledHillGenerator q (V t)
                  cₚ * w j * ‖toLp 2 z‖ ^ 2 ≤
                    z ⬝ᵥ ((deriv (S j q) t + Aᵀ * S j q t + S j q t * A) *ᵥ z)) ∧
              ((μ.map k) (J j) = 0 ∧ (τ.map k) (J j) = 0 ∧
                (νpos.map k) (J j) = 0 ∧ (νneg.map k) (J j) = 0) ∧
              ∀ E ⊆ J j, μ (k ⁻¹' E) = 0 ∧ τ (k ⁻¹' E) = 0 ∧
                νpos (k ⁻¹' E) = 0 ∧ νneg (k ⁻¹' E) = 0 := by
  obtain ⟨M₀, hM₀, c₀, hc₀, N, hN₃, hgaps⟩ := exists_oscillator_instability_intervals
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨Nheight, hNheight⟩ := exists_nat_ge (10 * C)
  refine ⟨M₀, hM₀, max N Nheight, hN₃.trans (le_max_left _ _), ?_⟩
  intro p P v hp hp₀ hP hv hP₀ hv₀ hleast V η a Λ slow θ k hk hpos hweak
  have hpN : N ≤ p := (le_max_left _ _).trans hp₀
  have hp₃ : 3 ≤ p := hN₃.trans hpN
  have hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) :=
    Real.sq_sqrt (by positivity)
  have hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
    hP hv hP₀ hv₀ hleast
  let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hVs : ContDiff ℝ ∞ V := contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  have hper : Periodic V Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  obtain ⟨ha, _, _, n, w, σ, S, cₚ, Cₚ, _, hcₚ, hCₚ, _, _, hn, _, hn₀, htop,
    hratio, hspacing, hdisjoint, hgap⟩ := hgaps hp hpN hη hscale hP hv hP₀ hv₀ hleast
  obtain ⟨μ, τ, νpos, νneg, ⟨hμfin, hμreg⟩, ⟨hτfin, hτreg⟩, hplus, hminus,
    hμ, hτ, hcurrent, hsum, hmass⟩ := exists_slow_covariance_measures Λ hpos slow
  have hheight_const : C * pulseExponent p ≤ 1 / 10 := by
    have hden : 0 < (p : ℝ) + 1 := by positivity
    have hNheightp : (Nheight : ℝ) ≤ p :=
      Nat.cast_le.mpr ((le_max_right N Nheight).trans hp₀)
    rw [pulseExponent, mul_one_div, div_le_iff₀ hden]
    linarith only [hNheight.trans hNheightp]
  obtain ⟨_, _, _, _, _, hreflection, _, _⟩ :=
    htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  refine ⟨n, w, S, cₚ, Cₚ, μ, τ, νpos, νneg, ha, hcₚ, hCₚ, hn, hn₀, htop,
    hratio, hspacing, hdisjoint, ⟨hμfin, hμreg⟩, ⟨hτfin, hτreg⟩, hplus, hminus,
    hμ, hτ, hcurrent, hsum, hmass, ?_⟩
  intro j
  let J := Ioo (n j - 4 * w j) (n j + 4 * w j)
  let h := ‖transferB (n j / η) (pulseHillTransfer (n j / η) hp₁ hη
    hPc hends.1 hends.2)‖
  obtain ⟨_, hwidth, hw, hwlo, hwhi, hsub, hσ, _, hS, _, _, hinside⟩ := hgap j
  have hh : 0 < h := by
    change w j = c₀ * h at hwidth
    rw [hwidth] at hw
    exact pos_of_mul_pos_right hw hc₀.le
  have hnpos : 0 < n j := (by norm_num : (0 : ℝ) < 2 / 3).trans_le
    (hn₀.1.trans (hn.monotone (Nat.zero_le j)))
  have hu : 0 < n j / η := div_pos hnpos hη
  have hmin : min (n j / η) (1 / (n j / η)) ≤ 1 := by
    by_cases hle : n j / η ≤ 1
    · exact (min_le_left _ _).trans hle
    · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hle))
  have hsmall : h ≤ 1 / 10 := calc
    h ≤ C * pulseExponent p * min (n j / η) (1 / (n j / η)) := hreflection _ hu
    _ ≤ C * pulseExponent p * 1 := mul_le_mul_of_nonneg_left hmin (by
      have hpulse : 0 ≤ pulseExponent p := by unfold pulseExponent; positivity
      exact mul_nonneg hC.le hpulse)
    _ ≤ 1 / 10 := (mul_one _).le.trans hheight_const
  have hcoercive (q : ℝ) (hq : q ∈ J) (t : ℝ) (z : Fin 2 → ℝ) :
      cₚ * w j * ‖toLp 2 z‖ ^ 2 ≤
        z ⬝ᵥ (centeredHillCovarianceMultiplier V.continuous q (σ j) h t *ᵥ z) := by
    obtain ⟨_, _, _, _, _, _, hbound⟩ := hinside q (Ioo_subset_Icc_self hq)
    have hz := hbound t z
    rw [hS] at hz
    exact hz
  have hnull := hweak.measures_eq_zero_of_coercive_centered_form hpos hμ hτ hsum
    hVs hper hσ hh.le hsmall (mul_pos hcₚ hw) (J := J) isOpen_Ioo hcoercive
  have hj : n j ∈ J := by
    change n j - 4 * w j < n j ∧ n j < n j + 4 * w j
    constructor <;> linarith only [hw]
  refine ⟨hj, hw, hwlo, hwhi, hsub, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨_, _, _, _, hperiod, hsymm, hbound⟩ := hinside q hq
    exact ⟨hperiod, hsymm, hbound⟩
  · change (μ.map k) J = 0 ∧ (τ.map k) J = 0 ∧ (νpos.map k) J = 0 ∧ (νneg.map k) J = 0
    simpa only [Measure.map_apply k.continuous.measurable
      (show MeasurableSet J from measurableSet_Ioo)] using hnull
  · intro E hE
    have hpre := preimage_mono (f := k) hE
    exact ⟨measure_mono_null hpre hnull.1, measure_mono_null hpre hnull.2.1,
      measure_mono_null hpre hnull.2.2.1, measure_mono_null hpre hnull.2.2.2⟩

end NLW
