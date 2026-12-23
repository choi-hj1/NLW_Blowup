module

public import NLW.Scalar.GapTestLimit
public import NLW.Scalar.CovarianceMeasure
public import NLW.Oscillator.GapCertificate

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Topology.UrysohnsLemma
import NLW.Oscillator.Existence
import Mathlib.Tactic.Linarith

/-! # Null sets of slow covariance measures in centered Hill gaps

Nonnegative continuous slow tests supported in a gap annihilate the position
and trace pairings. Urysohn localization and inner regularity give zero mass
on the open gap, and the half-trace identity controls both current measures.
-/

public section

open Function MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise

namespace NLW

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A finite regular measure gives zero mass to an open set if it integrates
every nonnegative continuous weight vanishing off that set to zero. -/
theorem measure_open_eq_zero_of_integral_eq_zero
    (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular] {U : Set Y} (hU : IsOpen U)
    (htest : ∀ w : C(Y, ℝ), (∀ y, 0 ≤ w y) → EqOn w 0 Uᶜ →
      (∫ y, w y ∂μ) = 0) :
    μ U = 0 := by
  by_contra hne
  obtain ⟨K, hKU, hK, hmass⟩ := hU.exists_lt_isCompact (pos_of_ne_zero hne)
  obtain ⟨w, hwzero, hwone, hw⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed
      (disjoint_left.mpr fun _ hy hz => hy (hKU hz))
  have hmeas := hK.isClosed.measurableSet
  have hle : μ.real K ≤ ∫ y, w y ∂μ := by
    rw [← integral_indicator_one hmeas]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas)
      (w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)) ?_
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact le_of_eq (hwone hy).symm
    · rw [indicator_of_notMem hy]
      exact (hw y).1
  rw [htest w (fun y => (hw y).1) hwzero] at hle
  exact (ne_of_gt hmass) ((measureReal_eq_zero_iff (measure_ne_top μ K)).mp
    (le_antisymm hle measureReal_nonneg))

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

variable {Λ : C(X, CMat) →L[ℝ] ℝ} {slow : C(X, Y)}
  {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(Y, ℝ)}
  {V : C(ℝ, ℝ)} {hk : ∀ y, 0 < k y}

/-- For a centered Hill gap, the represented position and trace measures and
both positive measures splitting the current vanish on the open frequency
preimage and every nonempty closed strict subinterval. The quantitative
bounds refer to the actual normalized transfer over the centered period. -/
theorem IsContinuousFrozenCovariance.measures_eq_zero_of_centered_hill_gap
    (hweak : IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk)
    (hpos : ∀ F : C(X, CMat), (∀ x, (F x).PosSemidef) → 0 ≤ Λ F)
    {μ τ νpos νneg : Measure Y} [IsFiniteMeasure μ] [μ.Regular]
    [IsFiniteMeasure τ] [τ.Regular]
    (hμ : ∀ f : C(Y, ℝ), (∫ y, f y ∂μ) =
      Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f))
    (hτ : ∀ f : C(Y, ℝ), (∫ y, f y ∂τ) = Λ (slowCovarianceTest slow 1 f))
    (hsum : νpos + νneg = (1 / 2 : ℝ≥0∞) • τ)
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi)
    {σ h C a b : ℝ} (hC : ∀ t, |V t| ≤ C) (hσ : σ ^ 2 = 1)
    (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hfreq : ∀ q ∈ Ioo a b, 1 / 2 ≤ q)
    (hgap : ∀ q ∈ Ioo a b,
      let M := normalizedHillTransfer q V.continuous (-(Real.pi / 2)) (Real.pi / 2)
      ∀ z : Fin 2 → ℝ,
        h / 2 * (z 0 ^ 2 + z 1 ^ 2) ≤ z ⬝ᵥ (gapForm σ M *ᵥ z) ∧
        (z 0 ^ 2 + z 1 ^ 2) / 4 ≤ (M *ᵥ z) 0 ^ 2 + (M *ᵥ z) 1 ^ 2 ∧
        (M *ᵥ z) 0 ^ 2 + (M *ᵥ z) 1 ^ 2 ≤ 4 * (z 0 ^ 2 + z 1 ^ 2)) :
    (μ (k ⁻¹' Ioo a b) = 0 ∧ τ (k ⁻¹' Ioo a b) = 0 ∧
      νpos (k ⁻¹' Ioo a b) = 0 ∧ νneg (k ⁻¹' Ioo a b) = 0) ∧
    ∀ c d, a < c → c ≤ d → d < b →
      μ (k ⁻¹' Icc c d) = 0 ∧ τ (k ⁻¹' Icc c d) = 0 ∧
        νpos (k ⁻¹' Icc c d) = 0 ∧ νneg (k ⁻¹' Icc c d) = 0 := by
  let U : Set Y := k ⁻¹' Ioo a b
  have hU : IsOpen U := isOpen_Ioo.preimage k.continuous
  have hpair (w : C(Y, ℝ)) (hw : ∀ y, 0 ≤ w y) (hwzero : EqOn w 0 Uᶜ) :
      (∫ y, w y ∂μ) = 0 ∧ (∫ y, w y ∂τ) = 0 := by
    have hloc (x : X) (hx : w (slow x) ≠ 0) : k (slow x) ∈ Ioo a b :=
      by_contra fun hn => hx (hwzero hn)
    obtain ⟨hp, _, ht⟩ := hweak.pairings_eq_zero_of_centered_hill_gap
      (fun F hF => hpos F fun x => Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(hF x).1, fun z => Complex.nonneg_iff.mpr
          ⟨(hF x).2 z, (Matrix.IsHermitian.im_star_dotProduct_mulVec_self (hF x).1 z).symm⟩⟩)
      w (fun x => hw (slow x)) hV hper hC hσ hh hsmall
      (isCompact_range k.continuous) (by rintro _ ⟨y, rfl⟩; exact hk y)
      (fun x _ => mem_range_self (slow x)) (fun x hx => hfreq _ (hloc x hx))
      (fun x hx => hgap _ (hloc x hx))
    exact ⟨(hμ w).trans hp, (hτ w).trans ht⟩
  have hp := measure_open_eq_zero_of_integral_eq_zero μ hU (fun w hw hz => (hpair w hw hz).1)
  have ht := measure_open_eq_zero_of_integral_eq_zero τ hU (fun w hw hz => (hpair w hw hz).2)
  have hs : νpos U + νneg U = 0 := by
    rw [← add_apply, hsum, smul_apply, smul_eq_mul, ht, mul_zero]
  obtain ⟨hplus, hminus⟩ := add_eq_zero.mp hs
  refine ⟨⟨hp, ht, hplus, hminus⟩, fun c d hac _ hdb => ?_⟩
  have hsub : k ⁻¹' Icc c d ⊆ U := preimage_mono (Icc_subset_Ioo hac hdb)
  exact ⟨le_antisymm ((measure_mono hsub).trans_eq hp) bot_le,
    le_antisymm ((measure_mono hsub).trans_eq ht) bot_le,
    le_antisymm ((measure_mono hsub).trans_eq hplus) bot_le,
    le_antisymm ((measure_mono hsub).trans_eq hminus) bot_le⟩

/-- The slow covariance measures of the normalized odd-power oscillator can
be chosen once for all its certified gaps. At an integer phase center the
half-width is four times the numerical multiplier times the actual reflected
modulus. Every such open gap and every nonempty closed strict subinterval has
zero position, trace, and positive and negative current mass. -/
theorem exists_slow_covariance_measures_oscillator_gap_zero
    (hpos : ∀ F : C(X, CMat), (∀ x, (F x).PosSemidef) → 0 ≤ Λ F) :
    ∃ c > (0 : ℝ), ∃ (η₀ : ℝ) (hη₀ : 0 < η₀),
      ∀ {p : ℕ} {P v : ℝ → ℝ} {η : ℝ}
        (hp : Odd p) (hp₃ : 3 ≤ p) (hlarge : η₀ ≤ η)
        (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
        (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
        (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
        (hleast : IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi)),
        let hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
        let hη : 0 < η := hη₀.trans_le hlarge
        let hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale
          hP hv hP₀ hv₀ hleast
        let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
        let V : C(ℝ, ℝ) := ⟨fun t => (p : ℝ) * P t ^ (p - 1),
          continuous_const.mul (hPc.pow _)⟩
        let B := fun u => transferB u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        let A := fun u => transferA u (pulseHillTransfer u hp₁ hη hPc hends.1 hends.2)
        IsContinuousFrozenCovariance Λ.toLinearMap slow θ k V hk →
        ∃ μ τ νpos νneg : Measure Y,
          (IsFiniteMeasure μ ∧ μ.Regular) ∧ (IsFiniteMeasure τ ∧ τ.Regular) ∧
          (IsFiniteMeasure νpos ∧ νpos.Regular) ∧ (IsFiniteMeasure νneg ∧ νneg.Regular) ∧
          (∀ f : C(Y, ℝ), (∫ y, f y ∂μ) =
            Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f)) ∧
          (∀ f : C(Y, ℝ), (∫ y, f y ∂τ) = Λ (slowCovarianceTest slow 1 f)) ∧
          (∀ f : C(Y, ℝ), (∫ y, f y ∂νpos) - (∫ y, f y ∂νneg) =
            Λ (slowCovarianceTest slow hillCurrentMatrix f)) ∧
          νpos + νneg = (1 / 2 : ℝ≥0∞) • τ ∧
          τ.real univ = Λ (ContinuousMap.const X 1) ∧
          ∀ (n : ℕ) (k₀ : ℝ), 0 < k₀ → k₀ + phaseArgument A (k₀ / η) / Real.pi = n →
            let h := ‖B (k₀ / η)‖
            0 < h → h ≤ 1 / 10 →
            let a := k₀ - 4 * c * h
            let b := k₀ + 4 * c * h
            (μ (k ⁻¹' Ioo a b) = 0 ∧ τ (k ⁻¹' Ioo a b) = 0 ∧
              νpos (k ⁻¹' Ioo a b) = 0 ∧ νneg (k ⁻¹' Ioo a b) = 0) ∧
            ∀ l r, a < l → l ≤ r → r < b →
              μ (k ⁻¹' Icc l r) = 0 ∧ τ (k ⁻¹' Icc l r) = 0 ∧
                νpos (k ⁻¹' Icc l r) = 0 ∧ νneg (k ⁻¹' Icc l r) = 0 := by
  obtain ⟨c, hc, η₀, hη₀, hcert⟩ := exists_oscillator_gap_certificate
  refine ⟨c, hc, η₀, hη₀, ?_⟩
  intro p P v η hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast hp₁ hη hends hPc V B A hweak
  obtain ⟨μ, τ, νpos, νneg, ⟨hμfin, hμreg⟩, ⟨hτfin, hτreg⟩, hpfin, hnfin,
    hμ, hτ, hcurrent, hsum, hmass⟩ := exists_slow_covariance_measures Λ hpos slow
  refine ⟨μ, τ, νpos, νneg, ⟨hμfin, hμreg⟩, ⟨hτfin, hτreg⟩, hpfin, hnfin,
    hμ, hτ, hcurrent, hsum, hmass, ?_⟩
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  have hper : Periodic V Real.pi := oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  obtain ⟨C, hC⟩ := ((hper.comp abs).compact_of_continuous Real.pi_ne_zero
    V.continuous.abs).bddAbove
  intro n k₀ hk₀ hcenter h hh hsmall a b
  obtain ⟨σ, hσ, _, hbounds⟩ :=
    hcert hp hp₃ hlarge hscale hP hv hP₀ hv₀ hleast n k₀ hk₀ hcenter hh hsmall
  have hinside (q : ℝ) (hq : q ∈ Ioo a b) : |q - k₀| ≤ 4 * c * h := by
    change k₀ - 4 * c * h < q ∧ q < k₀ + 4 * c * h at hq
    exact abs_le.mpr ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  exact hweak.measures_eq_zero_of_centered_hill_gap hpos hμ hτ hsum hV hper
    (fun t => hC (mem_range_self t)) hσ hh hsmall
    (fun q hq => (hbounds q (hinside q hq)).1)
    (fun q hq => (hbounds q (hinside q hq)).2.2.2.2)

end NLW
