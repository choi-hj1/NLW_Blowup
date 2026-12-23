module

public import NLW.Scalar.PositiveFrequencyEvolution
public import NLW.Scalar.WeylCompactLimit

import NLW.Scalar.FourierField
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! # Localization of the positive displacement

The Fourier representative of a physical spatial plateau is convolution.
Frequency plateaus can be inserted at the two endpoints of the Weyl kernel
by estimating the shifts that cross the margin around its midpoint.
-/

public section

namespace NLW

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff InnerProductSpace ComplexConjugate

local notation "J" => japaneseBracket
local notation "S" => 𝓢(Space, ℂ)
local notation "Weyl" => timeWeylShiftIntegral
local notation "H¹" => spatialFourierWeight 1

private theorem measurable_bracket : Measurable (J : Space → ℝ) :=
  lipschitzWith_japaneseBracket.continuous.measurable

private theorem memLp_contract {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {g u : P → ℂ} (hg : Measurable g) (hu : MemLp u 2 μ) (hb : ∀ p, ‖g p‖ ≤ 1) :
    MemLp (fun p ↦ g p * u p) 2 μ ∧
      lpNorm (fun p ↦ g p * u p) 2 μ ≤ lpNorm u 2 μ := by
  have hm := hg.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hb' : ∀ᵐ p ∂μ, ‖g p * u p‖ ≤ ‖u p‖ :=
    .of_forall fun p ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb p)
  refine ⟨hu.mono hm hb', ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_ae hm hb')

private theorem measurable_carrierP_complex {T : Type*} [MeasurableSpace T]
    {H : T → ℝ} {χ : ℝ → ℝ} (hH : Measurable H) (hχ : Measurable χ) :
    Measurable (fun p : T × Space ↦ (carrierP χ (H p.1) p.2 : ℂ)) :=
  (hχ.comp ((hH.comp measurable_fst).mul (measurable_bracket.comp measurable_snd))).complex_ofReal

private theorem norm_carrierP_le {χ : ℝ → ℝ} (hχ : ∀ x, χ x ∈ Icc 0 1)
    (H : ℝ) (x : Space) : ‖(carrierP χ H x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, carrierP, Real.norm_of_nonneg (hχ _).1]
  exact (hχ _).2

private theorem tendsto_zero_of_lpNorm_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hfg : ∀ n, f n ≤ g n) (hzero : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero hf hfg hzero

/-- Applying the high multiplier before the compact-perturbation dispersion
preserves bounded-frequency escape of the displacement. -/
theorem free_of_bounded_frequencies_positive_displacement
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {c : ℕ → T × Space → ℂ} {q : ℕ → T × Space × Space → ℂ}
    {u : ℕ → T × Space → ℂ} {H : ℕ → T → ℝ} {χ : ℝ → ℝ}
    {K : Set Space} (hK : IsCompact K) {D B : ℝ}
    (hD : 0 ≤ D) (hc : ∀ n, Measurable (c n)) (hq : ∀ n, Measurable (q n))
    (hcD : ∀ n t ξ, ‖c n (t, ξ)‖ ≤ D * J ξ)
    (hs : ∀ n t ξ, ContDiff ℝ 8 (fun y ↦ q n (t, y, ξ)))
    (hKq : ∀ n t ξ, tsupport (fun y ↦ q n (t, y, ξ)) ⊆ K)
    (hj : ∀ n t ξ k, k ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ k (fun x ↦ q n (t, x, ξ)) y‖ ≤ D * J ξ)
    (hH : ∀ n, Measurable (H n)) (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (hu : ∀ n, Measurable (u n)) (hu₀ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hu₁ : ∀ n, MemLp (H¹ (u n)) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (H¹ (u n)) 2 (τ.prod volume) ≤ B)
    (hzero : Tendsto (fun n ↦ lpNorm (u n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    free_of_bounded_frequencies (τ.prod volume)
      (fun n ↦ Weyl (volume + Measure.dirac 0) (compactWeylShiftAmplitude (c n) (q n))
        (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) * u n p)) := by
  have hp := fun n ↦ measurable_carrierP_complex (hH n) hχm
  have h₀ := fun n ↦ memLp_contract (hp n) (hu₀ n) (fun p ↦ norm_carrierP_le hχ _ _)
  have h₁ (n : ℕ) :
      MemLp (H¹ (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) * u n p)) 2 (τ.prod volume) ∧
      lpNorm (H¹ (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) * u n p)) 2
        (τ.prod volume) ≤ lpNorm (H¹ (u n)) 2 (τ.prod volume) := by
    have he : H¹ (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) * u n p) =
        (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) * H¹ (u n) p) := by
      funext p
      simp only [spatialFourierWeight, mul_smul_comm]
    rw [he]
    exact memLp_contract (hp n) (hu₁ n) (fun p ↦ norm_carrierP_le hχ _ _)
  exact free_of_bounded_frequencies_compact_weyl_order_one hK hD hc hq hcD hs hKq hj
    (fun n ↦ (hp n).mul (hu n)) (fun n ↦ (h₀ n).1) (fun n ↦ (h₁ n).1)
    (fun n ↦ (h₁ n).2.trans (hB n))
    (tendsto_zero_of_lpNorm_le (fun _ ↦ lpNorm_nonneg) (fun n ↦ (h₀ n).2) hzero)

/-- The scalar displacement and the first component of the positive state both
escape bounded frequencies under the physical spatial energy bound. -/
theorem free_of_bounded_frequencies_scalar_and_positive_displacement_of_spatialH1
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {c : ℕ → T × Space → ℂ} {q : ℕ → T × Space × Space → ℂ}
    {w : ℕ → T × Space → ℂ} {H : ℕ → T → ℝ} {χ : ℝ → ℝ}
    {K : Set Space} (hK : IsCompact K) {D B : ℝ}
    (hD : 0 ≤ D) (hc : ∀ n, Measurable (c n)) (hq : ∀ n, Measurable (q n))
    (hcD : ∀ n t ξ, ‖c n (t, ξ)‖ ≤ D * J ξ)
    (hs : ∀ n t ξ, ContDiff ℝ 8 (fun y ↦ q n (t, y, ξ)))
    (hKq : ∀ n t ξ, tsupport (fun y ↦ q n (t, y, ξ)) ⊆ K)
    (hj : ∀ n t ξ k, k ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ k (fun x ↦ q n (t, x, ξ)) y‖ ≤ D * J ξ)
    (hH : ∀ n, Measurable (H n)) (hχm : Measurable χ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (hw : ∀ n, Measurable (w n)) (hws : ∀ n t, ContDiff ℝ ∞ (fun y ↦ w n (t, y)))
    (hwc : ∀ n t, HasCompactSupport (fun y ↦ w n (t, y)))
    (hw₀ : ∀ n, MemLp (w n) 2 (τ.prod volume))
    (hw₁ : ∀ n (i : Fin 3), MemLp (fun p ↦ fderiv ℝ (fun y ↦ w n (p.1, y)) p.2
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm (w n) 2 (τ.prod volume) ^ 2 + (2 * Real.pi)⁻¹ ^ 2 *
      ∑ i : Fin 3, lpNorm (fun p ↦ fderiv ℝ (fun y ↦ w n (p.1, y)) p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) 2 (τ.prod volume) ^ 2 ≤ B ^ 2)
    (hzero : Tendsto (fun n ↦ lpNorm (w n) 2 (τ.prod volume)) atTop (𝓝 0))
    (v : ℕ → T × Space → ℂ) :
    let u := fun n ↦ spatialFourierSlices (w n)
    let ν : Measure Space := volume + Measure.dirac 0
    let a := fun n ↦ compactWeylShiftAmplitude (c n) (q n)
    free_of_bounded_frequencies (τ.prod volume) (fun n ↦ Weyl ν (a n) (u n)) ∧
      free_of_bounded_frequencies (τ.prod volume) (fun n p ↦
        (positiveFrequencyState ν (fun z ξ ↦ a n (p.1, z, ξ)) χ (H n p.1)
          (fun ξ ↦ u n (p.1, ξ)) (fun ξ ↦ v n (p.1, ξ))).1 p.2) := by
  intro u ν a
  refine ⟨free_of_bounded_frequencies_compact_weyl_of_spatialH1 hK hD hc hq hcD hs hKq hj
    hw hws hwc hw₀ hw₁ hB hzero, ?_⟩
  have hPl (n : ℕ) := spatialFourierSlices_plancherel (hw n) (hws n) (hwc n) (hw₀ n) (hw₁ n)
  exact free_of_bounded_frequencies_positive_displacement hK hD hc hq hcD hs hKq hj hH hχm hχ
    (fun n ↦ measurable_spatialFourierSlices (hw n)) (fun n ↦ (hPl n).1)
    (fun n ↦ (hPl n).2.2.1)
    (fun n ↦ by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (abs_nonneg B)
      change lpNorm (H¹ (spatialFourierSlices (w n))) 2 (τ.prod volume) ^ 2 ≤ |B| ^ 2
      rw [(hPl n).2.2.2, sq_abs]
      exact hB n)
    (hzero.congr (fun n ↦ (hPl n).2.1.symm))

private theorem memLp_timeWeyl_zero
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} {u : T × Space → ℂ}
    (ha : Measurable a) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W ν) (hW₀ : ∀ z, 0 ≤ W z) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) :
    MemLp (Weyl ν a u) 2 (τ.prod volume) ∧
      lpNorm (Weyl ν a u) 2 (τ.prod volume) ≤ (∫ z, W z ∂ν) * lpNorm u 2 (τ.prod volume) := by
  simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one, spatialFourierWeight_zero] using
    memLp_timeWeylShiftIntegral (τ := τ) 0 0 ha hu
      (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hbound t z ξ)
      (by simpa using hW) (integral_nonneg hW₀) (by simp)
      (by simpa only [spatialFourierWeight_zero] using hu₂)

private theorem ae_integrable_timeWeyl_zero
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} {u : T × Space → ℂ}
    (ha : Measurable a) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W ν) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) :
    ∀ᵐ p ∂(τ.prod volume),
      Integrable (fun z ↦ a (p.1, z, p.2 - (1 / 2 : ℝ) • z) * u (p.1, p.2 - z)) ν := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_integrable
    ((ha.comp (by fun_prop : Measurable (fun p : (T × Space) × Space ↦
      (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2)))).mul
     (hu.comp (by fun_prop : Measurable (fun p : (T × Space) × Space ↦
      (p.1.1, p.1.2 - p.2))))).stronglyMeasurable)).mpr
  have hi := hu₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide)
  filter_upwards [hi.prod_right_ae] with t ht
  have hut : MemLp (fun x ↦ u (t, x)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hu.comp measurable_prodMk_left).aestronglyMeasurable).mpr
    exact ht
  have h := (memLp_weylShiftIntegral (μ := ν) (q := fun z ξ ↦ a (t, z, ξ)) (A := W)
    0 0 (ha.comp (measurable_const.prodMk measurable_id))
    (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hbound t z ξ)
    (by simpa using hW) (by simpa only [Real.rpow_zero, one_smul] using hut)).1
  exact h

private theorem carrierP_endpoint_eq_one {χ : ℝ → ℝ} {b d H ε : ℝ} (hH : 0 ≤ H)
    (hHε : H ≤ ε) (hχ : ∀ t, b ≤ t → χ t = 1) (x z : Space)
    (hm : b + d ≤ H * J x) (ht : ε * ‖z‖ < d) {s : ℝ} (hs : |s| ≤ 1) :
    carrierP χ H (x + s • z) = 1 := by
  apply hχ
  have he := (le_abs_self _).trans (abs_japaneseBracket_add_sub_le (x + s • z) (-(s • z)))
  rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs] at he
  have hh := mul_le_mul_of_nonneg_left he hH
  have hε := mul_le_mul_of_nonneg_right hHε (norm_nonneg z)
  have hs' := mul_le_of_le_one_left (norm_nonneg z) hs
  have hs'' := mul_le_mul_of_nonneg_left hs' hH
  rw [mul_sub, ← mul_assoc] at hh
  rw [← mul_assoc] at hs''
  linarith only [hm, ht, hh, hε, hs'']

/-- Inserting a Fourier plateau at both endpoints of a Weyl action costs at
most one power of the scale times its absolute first shift moment. The
midpoint support condition is one-sided in scaled frequency. -/
theorem lpNorm_timeWeyl_sub_fourier_plateau_le
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} {u : T × Space → ℂ}
    {χ ψ : ℝ → ℝ} {H : T → ℝ} {ε b d : ℝ}
    (hε : 0 ≤ ε) (hd : 0 < d) (hH : Measurable H) (hHr : ∀ t, 0 ≤ H t ∧ H t ≤ ε)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc 0 1) (hχ₁ : ∀ t, b ≤ t → χ t = 1)
    (hψm : Measurable ψ) (hψ : ∀ t, ψ t ∈ Icc 0 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (ha : Measurable a) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W ν) (hW₁ : Integrable (fun z ↦ ‖z‖ * W z) ν)
    (hW₀ : ∀ z, 0 ≤ W z) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z)
    (hsep : ∀ t z ξ, H t * J ξ < b + d → a (t, z, ξ) = 0) :
    let P := fun p : T × Space ↦ (carrierP χ (H p.1) p.2 : ℂ)
    let R := fun p : T × Space ↦ (carrierP ψ (H p.1) p.2 : ℂ)
    let E := fun p ↦ Weyl ν a u p - R p * Weyl ν a (fun q ↦ P q * u q) p
    MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤
        ((ε / d) * ∫ z, ‖z‖ * W z ∂ν) * lpNorm u 2 (τ.prod volume) := by
  intro P R E
  let pout (p : T × Space × Space) : T × Space := (p.1, p.2.2 + (1 / 2 : ℝ) • p.2.1)
  let pin (p : T × Space × Space) : T × Space := (p.1, p.2.2 - (1 / 2 : ℝ) • p.2.1)
  let a' (p : T × Space × Space) := (1 - R (pout p) * P (pin p)) * a p
  have hPm : Measurable P := measurable_carrierP_complex hH hχm
  have hRm : Measurable R := measurable_carrierP_complex hH hψm
  have ha' : Measurable a' := (measurable_const.sub ((hRm.comp (by fun_prop : Measurable pout)).mul
    (hPm.comp (by fun_prop : Measurable pin)))).mul ha
  have hdom (t : T) (z ξ : Space) :
      ‖a' (t, z, ξ)‖ ≤ (ε / d) * (‖z‖ * W z) := by
    have hnonneg : 0 ≤ (ε / d) * (‖z‖ * W z) :=
      mul_nonneg (div_nonneg hε hd.le) (mul_nonneg (norm_nonneg _) (hW₀ z))
    by_cases hξ : H t * J ξ < b + d
    · simp only [a', hsep _ _ _ hξ, mul_zero, norm_zero]
      exact hnonneg
    by_cases hz : ε * ‖z‖ < d
    · have hp₁ := carrierP_endpoint_eq_one (hHr t).1 (hHr t).2 hψ₁ ξ z
        (le_of_not_gt hξ) hz (s := 1 / 2) (by norm_num)
      have hp₂ := carrierP_endpoint_eq_one (hHr t).1 (hHr t).2 hχ₁ ξ z
        (le_of_not_gt hξ) hz (s := -(1 / 2)) (by norm_num)
      simp only [neg_smul, ← sub_eq_add_neg] at hp₂
      simpa only [a', P, R, pout, pin, hp₁, hp₂, Complex.ofReal_one, mul_one, sub_self, zero_mul,
        norm_zero] using hnonneg
    have hp : carrierP ψ (H t) (ξ + (1 / 2 : ℝ) • z) *
        carrierP χ (H t) (ξ - (1 / 2 : ℝ) • z) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hψ _).1 (hχ _).1,
        (mul_le_of_le_one_left (hχ _).1 (hψ _).2).trans (hχ _).2⟩
    have hf : ‖1 - R (pout (t, z, ξ)) * P (pin (t, z, ξ))‖ ≤ 1 := by
      dsimp only [P, R, pout, pin]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
      exact sub_le_self _ hp.1
    have hcoef : 1 ≤ (ε / d) * ‖z‖ := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hd).mpr (by simpa only [one_mul] using le_of_not_gt hz)
    calc
      _ ≤ W z := by
        simp only [a', norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans (hbound _ _ _)
      _ ≤ _ := (le_mul_of_one_le_left (hW₀ z) hcoef).trans_eq (mul_assoc _ _ _)
  obtain ⟨hm, hn⟩ := memLp_timeWeyl_zero ha' hu hu₂ (hW₁.const_mul (ε / d))
    (fun z ↦ mul_nonneg (div_nonneg hε hd.le) (mul_nonneg (norm_nonneg _) (hW₀ z))) hdom
  have hPu := (memLp_contract hPm hu₂ (fun p ↦ norm_carrierP_le hχ _ _)).1
  have heq : Weyl ν a' u =ᵐ[τ.prod volume] E := by
    filter_upwards [ae_integrable_timeWeyl_zero ha hu hu₂ hW hbound,
      ae_integrable_timeWeyl_zero ha (hPm.mul hu) hPu hW hbound] with x hx hy
    change Integrable (fun z ↦ a (x.1, z, x.2 - (1 / 2 : ℝ) • z) *
      (P (x.1, x.2 - z) * u (x.1, x.2 - z))) ν at hy
    simp only [timeWeylShiftIntegral, weylShiftIntegral, E]
    rw [← integral_const_mul, ← integral_sub hx (hy.const_mul _)]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    have hmid : x.2 - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x.2 - z := by
      rw [sub_sub, ← add_smul]
      norm_num
    simp only [a', pout, pin, sub_add_cancel, hmid]
    ring
  refine ⟨hm.ae_eq heq, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae heq, toReal_eLpNorm, ← integral_const_mul]
  exact hn

private theorem abs_carrierP_sub_le {χ : ℝ → ℝ} {L : ℝ≥0} {H : ℝ}
    (hχ : LipschitzWith L χ) (hH : 0 ≤ H) (x y : Space) :
    |carrierP χ H x - carrierP χ H y| ≤ ((L : ℝ) * H) * ‖x - y‖ := by
  have h := hχ.dist_le_mul (H * J x) (H * J y)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hH] at h
  have hj := lipschitzWith_japaneseBracket.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hj
  exact h.trans (by rw [mul_assoc]; gcongr)

private theorem midpoint_input_sub (x y z : Space) :
    (x - (1 / 2 : ℝ) • z) - (y - (1 / 2 : ℝ) • z) = x - y := by abel

/-- A spatial convolution commutes with the high-frequency multiplier up to
one scale factor in the weighted displacement norm. In particular this
applies to the Fourier transform of a Schwartz spatial plateau. -/
theorem lpNorm_spatial_cutoff_high_commutator_le
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {b : Space → ℂ} {u : T × Space → ℂ} {χ : ℝ → ℝ} {H : T → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 ≤ ε) (hH : Measurable H) (hHr : ∀ t, 0 ≤ H t ∧ H t ≤ ε)
    (hχ : LipschitzWith L χ) (hχb : ∀ r, χ r ∈ Icc 0 1)
    (hb : Measurable b) (hb₀ : Integrable b)
    (hb₂ : Integrable (fun z ↦ ‖z‖ * ‖b z‖ * (2 * J z)))
    (hu : Measurable u) (hu₀ : MemLp u 2 (τ.prod volume)) (hu₁ : MemLp (H¹ u) 2 (τ.prod volume)) :
    let P := fun p : T × Space ↦ (carrierP χ (H p.1) p.2 : ℂ)
    let C := Weyl volume (fun p : T × Space × Space ↦ b p.2.1)
    let E := fun p ↦ P p * C u p - C (fun q ↦ P q * u q) p
    MemLp (H¹ E) 2 (τ.prod volume) ∧
      lpNorm (H¹ E) 2 (τ.prod volume) ≤
        (((L : ℝ) * ε) * ∫ z, ‖z‖ * ‖b z‖ * (2 * J z)) * lpNorm (H¹ u) 2 (τ.prod volume) := by
  intro P C E
  let a (p : T × Space × Space) := b p.2.1 *
    (P (p.1, p.2.2 + (1 / 2 : ℝ) • p.2.1) - P (p.1, p.2.2 - (1 / 2 : ℝ) • p.2.1))
  let A (z : Space) := ((L : ℝ) * ε) * (‖z‖ * ‖b z‖)
  have hPm : Measurable P := measurable_carrierP_complex hH hχ.continuous.measurable
  have ha : Measurable a := by
    apply (hb.comp measurable_snd.fst).mul
    exact (hPm.comp (by fun_prop)).sub (hPm.comp (by fun_prop))
  have hbound (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ A z := by
    have hin : (ξ + (1 / 2 : ℝ) • z) - (ξ - (1 / 2 : ℝ) • z) = z := by
      rw [sub_sub_eq_add_sub, add_assoc, ← add_smul]
      norm_num
    have h := abs_carrierP_sub_le hχ (hHr t).1 (ξ + (1 / 2 : ℝ) • z) (ξ - (1 / 2 : ℝ) • z)
    rw [hin] at h
    simp only [a, P, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ‖b z‖ * (((L : ℝ) * H t) * ‖z‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ ‖b z‖ * (((L : ℝ) * ε) * ‖z‖) := by gcongr; exact (hHr t).2
      _ = A z := by dsimp [A]; ring
  have hAi : Integrable (fun z ↦ A z * (2 * J z)) := by
    simpa only [A, mul_assoc] using hb₂.const_mul ((L : ℝ) * ε)
  have hA₀ (z : Space) : 0 ≤ A z * (2 * J z) :=
    mul_nonneg (by dsimp [A]; positivity) (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)
  have hh := memLp_timeWeylShiftIntegral (τ := τ) (ν := volume) (A := A)
    (C := ∫ z, A z * (2 * J z) ∂(volume : Measure Space)) 1 0 ha hu
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hbound t z ξ)
    (by simpa using hAi) (integral_nonneg hA₀) (by simp) hu₁
  have hPu := (memLp_contract hPm hu₀ (fun p ↦ norm_carrierP_le hχb _ _)).1
  have hb' : Measurable (fun p : T × Space × Space ↦ b p.2.1) := hb.comp measurable_snd.fst
  have he : Weyl volume a u =ᵐ[τ.prod volume] E := by
    filter_upwards [ae_integrable_timeWeyl_zero hb' hu hu₀ hb₀.norm (fun _ _ _ ↦ le_rfl),
      ae_integrable_timeWeyl_zero hb' (hPm.mul hu) hPu hb₀.norm (fun _ _ _ ↦ le_rfl)] with x hx hy
    change Integrable (fun z ↦ b z * (P (x.1, x.2 - z) * u (x.1, x.2 - z))) volume at hy
    simp only [E, C, timeWeylShiftIntegral, weylShiftIntegral]
    rw [← integral_const_mul, ← integral_sub (hx.const_mul _) hy]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hm : x.2 - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x.2 - z := by
      rw [sub_sub, ← add_smul]
      norm_num
    simp only [a, sub_add_cancel, hm]
    ring
  have he₁ : H¹ (Weyl volume a u) =ᵐ[τ.prod volume] H¹ E :=
    he.mono fun p hp ↦ by simp only [spatialFourierWeight, hp]
  rw [sub_zero] at hh
  refine ⟨hh.1.ae_eq he₁, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he₁, toReal_eLpNorm]
  simpa only [A, mul_assoc, integral_const_mul, smul_eq_mul] using hh.2

private theorem bracket_sub_le (x y : Space) : J x - J y ≤ ‖x - y‖ := by
  have h := lipschitzWith_japaneseBracket.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

private theorem bracket_le_one_add_norm (x : Space) : J x ≤ 1 + ‖x‖ := by
  have h := bracket_sub_le x 0
  rw [sub_zero, show J (0 : Space) = 1 by norm_num [japaneseBracket]] at h
  linarith only [h]

private theorem norm_positive_displacement_amplitude_sub_le
    {a : Space → ℂ} {χ : ℝ → ℝ} {L : ℝ≥0} {H A D b : ℝ} (hH : 0 ≤ H)
    (hH₁ : H ≤ 1) (hχ : LipschitzWith L χ) (hχb : ∀ x, χ x ∈ Icc 0 1)
    (hχ₁ : ∀ r, b ≤ r → χ r = 1) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (ha : ∀ x, ‖a x‖ ≤ A * J x) (haD : ∀ x y, ‖a x - a y‖ ≤ D * ‖x - y‖)
    (z x y : Space) :
    ‖a x * (carrierP χ H (x - (1 / 2 : ℝ) • z) : ℂ) -
        a y * (carrierP χ H (y - (1 / 2 : ℝ) • z) : ℂ)‖ ≤
      (D + A * (L : ℝ) * (b + ‖z‖)) * ‖x - y‖ := by
  let P (x : Space) := (carrierP χ H (x - (1 / 2 : ℝ) • z) : ℂ)
  have hlocal (x y : Space) (hy : H * J (y - (1 / 2 : ℝ) • z) < b) :
      ‖a x * P x - a y * P y‖ ≤ (D + A * (L : ℝ) * (b + ‖z‖)) * ‖x - y‖ := by
    have hj := bracket_sub_le y (y - (1 / 2 : ℝ) • z)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hj
    have hy' := mul_le_mul_of_nonneg_left hj hH
    rw [mul_sub] at hy'
    have h₁ := mul_le_of_le_one_left (norm_nonneg z) hH₁
    have h₂ := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * ‖z‖ ≤ ‖z‖ by
      exact mul_le_of_le_one_left (norm_nonneg z) (by norm_num)) hH
    have hjy : H * J y ≤ b + ‖z‖ := by linarith only [hy, hy', h₁, h₂]
    have hn (x y : Space) : ‖P x - P y‖ ≤ ((L : ℝ) * H) * ‖x - y‖ := by
      dsimp only [P]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa only [midpoint_input_sub] using
        abs_carrierP_sub_le hχ hH (x - (1 / 2 : ℝ) • z) (y - (1 / 2 : ℝ) • z)
    rw [show a x * P x - a y * P y = (a x - a y) * P x + a y * (P x - P y) by ring]
    calc
      _ ≤ ‖(a x - a y) * P x‖ + ‖a y * (P x - P y)‖ := norm_add_le _ _
      _ ≤ D * ‖x - y‖ + (A * J y) * (((L : ℝ) * H) * ‖x - y‖) := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_carrierP_le hχb _ _)).trans (haD x y))
          (mul_le_mul (ha y) (hn x y) (norm_nonneg _) (mul_nonneg hA (japaneseBracket_pos _).le))
      _ = D * ‖x - y‖ + (A * (L : ℝ) * (H * J y)) * ‖x - y‖ := by ring
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjy (mul_nonneg hA L.coe_nonneg)) (norm_nonneg (x - y))) _
  change ‖a x * P x - a y * P y‖ ≤ _
  by_cases hy : H * J (y - (1 / 2 : ℝ) • z) < b
  · exact hlocal x y hy
  by_cases hx : H * J (x - (1 / 2 : ℝ) • z) < b
  · rw [norm_sub_rev (a x * P x), norm_sub_rev x y]
    exact hlocal y x hx
  have hx' : P x = 1 := by simp only [P, carrierP, hχ₁ _ (le_of_not_gt hx), Complex.ofReal_one]
  have hy' : P y = 1 := by simp only [P, carrierP, hχ₁ _ (le_of_not_gt hy), Complex.ofReal_one]
  rw [hx', hy', mul_one, mul_one]
  exact (haD x y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))

/-- The Fourier convolution of any physical plateau equal to one on the
displacement support captures the first component and the unprojected
displacement up to errors of order zero in the input. -/
theorem lpNorm_scalar_and_positive_displacement_sub_spatial_plateau
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {a : ℝ × Space × Space → ℂ} {W : Space → ℝ} {A D b : ℝ}
    {χ : ℝ → ℝ} {L : ℝ≥0} {H : ℝ → ℝ}
    (ha : Measurable a) (hA : 0 ≤ A) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hH : Measurable H) (hHr : ∀ t, H t ∈ Icc 0 1)
    (hχ : LipschitzWith L χ) (hχb : ∀ x, χ x ∈ Icc 0 1) (hχ₁ : ∀ r, b ≤ r → χ r = 1)
    (hWm : Measurable W) (hW₀ : ∀ z, 0 ≤ W z)
    (hW : Integrable (fun z ↦ W z * (1 + ‖z‖)) ν)
    (hW₂ : Integrable (fun z ↦ (W z * (1 + b + ‖z‖)) * (1 + ‖z‖)) ν)
    (haA : ∀ t z x, ‖a (t, z, x)‖ ≤ W z * A * J x)
    (haD : ∀ t z x y, ‖a (t, z, x) - a (t, z, y)‖ ≤ W z * D * ‖x - y‖)
    (κ : S) (w : ℝ → S) (hκ : ∀ t y, κ y * w t y = w t y)
    (hw : Measurable (fun p : ℝ × Space ↦ w p.1 p.2))
    (hu : MemLp (spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)) 2 (τ.prod volume))
    (v : ℝ × Space → ℂ) :
    let u := spatialFourierSlices (fun p : ℝ × Space ↦ w p.1 p.2)
    let C := Weyl volume (fun p : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) p.2.1)
    let X := Weyl ν a u
    let Z := fun p : ℝ × Space ↦ (positiveFrequencyState ν (fun z ξ ↦ a (p.1, z, ξ)) χ
      (H p.1) (fun ξ ↦ u (p.1, ξ)) (fun ξ ↦ v (p.1, ξ))).1 p.2
    let M := ∫ z, ‖z‖ * ‖𝓕 (κ : Space → ℂ) z‖
    (MemLp (X - C X) 2 (τ.prod volume) ∧
      lpNorm (X - C X) 2 (τ.prod volume) ≤ (D * ((∫ z, W z ∂ν) * M)) *
        lpNorm u 2 (τ.prod volume)) ∧
    (MemLp (Z - C Z) 2 (τ.prod volume) ∧
      lpNorm (Z - C Z) 2 (τ.prod volume) ≤ ((D + A * (L : ℝ)) *
        ((∫ z, W z * (1 + b + ‖z‖) ∂ν) * M)) * lpNorm u 2 (τ.prod volume)) := by
  intro u C X Z M
  let a' (p : ℝ × Space × Space) := a p *
    (carrierP χ (H p.1) (p.2.2 - (1 / 2 : ℝ) • p.2.1) : ℂ)
  let W' (z : Space) := W z * (1 + b + ‖z‖)
  have hW' (z : Space) : W z ≤ W' z :=
    le_mul_of_one_le_right (hW₀ z) (by linarith [norm_nonneg z])
  have hAm (t : ℝ) (z x : Space) : ‖a (t, z, x)‖ ≤ W z * (A * (1 + ‖z‖ + ‖x‖)) := by
    rw [← mul_assoc]
    exact (haA t z x).trans (mul_le_mul_of_nonneg_left
      ((bracket_le_one_add_norm x).trans (by linarith [norm_nonneg z])) (mul_nonneg (hW₀ z) hA))
  refine ⟨memLp_timeWeyl_output_sub_spatial_cutoff_of_shift_envelope ha hA hD
    hWm hW₀ hW hAm (fun t z x y ↦ by rw [← mul_assoc]; exact haD t z x y) κ w hκ hw hu, ?_⟩
  have ha'm : Measurable a' := ha.mul
    ((measurable_carrierP_complex hH hχ.continuous.measurable).comp (by
      fun_prop : Measurable (fun p : ℝ × Space × Space ↦
        (p.1, p.2.2 - (1 / 2 : ℝ) • p.2.1))))
  have hA' (t : ℝ) (z x : Space) : ‖a' (t, z, x)‖ ≤ W' z * (A * (1 + ‖z‖ + ‖x‖)) := by
    simp only [a', norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_carrierP_le hχb _ _)).trans
      ((hAm t z x).trans (mul_le_mul_of_nonneg_right (hW' z) (by positivity)))
  have hD' (t : ℝ) (z x y : Space) :
      ‖a' (t, z, x) - a' (t, z, y)‖ ≤ W' z * ((D + A * (L : ℝ)) * ‖x - y‖) := by
    have h := norm_positive_displacement_amplitude_sub_le (hHr t).1 (hHr t).2 hχ hχb hχ₁
      (mul_nonneg (hW₀ z) hA) hb (haA t z) (haD t z) z x y
    refine h.trans ?_
    have hf : 1 ≤ 1 + b + ‖z‖ := by linarith [norm_nonneg z]
    have hd' : W z * D ≤ W z * D * (1 + b + ‖z‖) :=
      le_mul_of_one_le_right (mul_nonneg (hW₀ z) hD) hf
    have hh : W z * A * (L : ℝ) * (b + ‖z‖) ≤
        W z * A * (L : ℝ) * (1 + b + ‖z‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (hW₀ z) hA) L.coe_nonneg)
    calc
      _ ≤ (W z * D * (1 + b + ‖z‖) + W z * A * (L : ℝ) * (1 + b + ‖z‖)) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hd' hh) (norm_nonneg _)
      _ = _ := by dsimp [W']; ring
  have hz : Weyl ν a' u = Z := by
    funext p
    unfold timeWeylShiftIntegral weylShiftIntegral
    change (∫ z, a' (p.1, z, p.2 - (1 / 2 : ℝ) • z) * u (p.1, p.2 - z) ∂ν) =
      weylFourierOp ν (fun z ξ ↦ a (p.1, z, ξ)) (fun ξ ↦ carrierP χ (H p.1) ξ • u (p.1, ξ)) p.2
    unfold weylFourierOp
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    simp only [a', sub_sub, ← add_smul, show ((1 / 2 : ℝ) + 1 / 2) = 1 by norm_num, one_smul,
      Complex.real_smul, mul_assoc]
  have hW'm : Measurable W' := hWm.mul ((measurable_const.add measurable_const).add measurable_norm)
  rw [← hz]
  exact memLp_timeWeyl_output_sub_spatial_cutoff_of_shift_envelope ha'm hA (by positivity)
    hW'm (fun z ↦ (hW₀ z).trans (hW' z)) hW₂ hA' hD' κ w hκ hw hu

/-- A midpoint-supported Weyl test is controlled by the input retained by
a wider Fourier plateau, plus the absolute first moment of discarded shifts. -/
theorem lpNorm_timeWeyl_le_fourier_plateau
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} {u : T × Space → ℂ}
    {χ : ℝ → ℝ} {H : T → ℝ} {ε b d : ℝ}
    (hε : 0 ≤ ε) (hd : 0 < d) (hH : Measurable H) (hHr : ∀ t, 0 ≤ H t ∧ H t ≤ ε)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc 0 1) (hχ₁ : ∀ t, b ≤ t → χ t = 1)
    (ha : Measurable a) (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (hW : Integrable W ν) (hW₁ : Integrable (fun z ↦ ‖z‖ * W z) ν)
    (hW₀ : ∀ z, 0 ≤ W z) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z)
    (hsep : ∀ t z ξ, H t * J ξ < b + d → a (t, z, ξ) = 0) :
    lpNorm (Weyl ν a u) 2 (τ.prod volume) ≤
      (∫ z, W z ∂ν) * lpNorm (fun p ↦ (carrierP χ (H p.1) p.2 : ℂ) * u p) 2
          (τ.prod volume) +
        ((ε / d) * ∫ z, ‖z‖ * W z ∂ν) * lpNorm u 2 (τ.prod volume) := by
  let P (p : T × Space) := (carrierP χ (H p.1) p.2 : ℂ)
  have hPm : Measurable P := measurable_carrierP_complex hH hχm
  have hPu := (memLp_contract hPm hu₂ (fun p ↦ norm_carrierP_le hχ _ _)).1
  obtain ⟨hy, hyn⟩ := memLp_timeWeyl_zero ha (hPm.mul hu) hPu hW hW₀ hbound
  have he := lpNorm_timeWeyl_sub_fourier_plateau_le hε hd hH hHr hχm hχ hχ₁
    (ψ := fun _ ↦ 1) measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ _ ↦ rfl)
    ha hu hu₂ hW hW₁ hW₀ hbound hsep
  have he' : MemLp (Weyl ν a u - Weyl ν a (fun p ↦ P p * u p)) 2 (τ.prod volume) ∧
      lpNorm (Weyl ν a u - Weyl ν a (fun p ↦ P p * u p)) 2 (τ.prod volume) ≤
        ((ε / d) * ∫ z, ‖z‖ * W z ∂ν) * lpNorm u 2 (τ.prod volume) := by
    simpa only [carrierP, Complex.ofReal_one, one_mul, Pi.sub_def, P] using he
  rw [← sub_add_cancel (Weyl ν a u) (Weyl ν a (fun p ↦ P p * u p))]
  exact (lpNorm_add_le he'.1 (by norm_num)).trans ((add_le_add he'.2 hyn).trans_eq (add_comm _ _))

/-- Genuine Weyl localization of the difference between positive states,
including the case where the comparison first component is unprojected.
The test can have unbounded frequency support above the transition. -/
theorem positiveFrequencyState_weyl_localized_sub_spacetime
    {τ : Measure ℝ} [SFinite τ] {ν σ : Measure Space} [SFinite ν] [SFinite σ]
    {q : ℝ → Space → Space → ℂ} {χ ψ ℓ : ℝ → ℝ} {H : ℝ → ℝ}
    {ε b d A : ℝ} {w v : ℝ × Space → ℂ}
    {a : ℝ × Space × Space → ℂ} {W : Space → ℝ}
    (hε : 0 ≤ ε) (hd : 0 < d) (hA : 0 ≤ A)
    (hHm : Measurable H) (hH : ∀ t, 0 < H t ∧ H t ≤ ε)
    (hχm : Measurable χ) (hψm : Measurable ψ) (hℓm : Measurable ℓ)
    (hχ : ∀ t, χ t ∈ Icc 0 1) (hψ : ∀ t, ψ t ∈ Icc 0 1) (hℓ : ∀ t, ℓ t ∈ Icc 0 1)
    (hχ₁ : ∀ t, b ≤ t → χ t = 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (hℓ₀ : ∀ t, t < b + d → ℓ t = 0) (hℓ₁ : ∀ t, b + 2 * d ≤ t → ℓ t = 1)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hq : ∀ t z x, ‖q t z x‖ ≤ A * J x)
    (hwm : Measurable w) (hvm : Measurable v)
    (hw : MemLp (fun x : ℝ × Space ↦ J x.2 • w x) 2 (τ.prod volume))
    (hM : Integrable (fun z : Space ↦ J z ^ 2) ν)
    (ha : Measurable a) (hW : Integrable W σ) (hW₁ : Integrable (fun z ↦ ‖z‖ * W z) σ)
    (hW₀ : ∀ z, 0 ≤ W z) (hbound : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z)
    (hs : ∀ t z ξ, H t * J ξ < b + 2 * d + d → a (t, z, ξ) = 0) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t) (fun x ↦ w (t, x)) (fun x ↦ v (t, x))
    let Y := fun t ↦ positiveFrequencyState ν (q t) ψ (H t) (fun x ↦ w (t, x)) (fun x ↦ v (t, x))
    let f := fun p : ℝ × Space ↦ (Z p.1).1 p.2 - (Y p.1).1 p.2
    let g := fun p : ℝ × Space ↦ (Z p.1).2 p.2 - (Y p.1).2 p.2
    let C := (ε / d) * ∫ z, ‖z‖ * W z ∂σ
    MemLp f 2 (τ.prod volume) → MemLp g 2 (τ.prod volume) →
    lpNorm (Weyl σ a f) 2 (τ.prod volume) ≤
      (∫ z, W z ∂σ) * (2 * (A * 2 * (ε / d) * ∫ z, J z ^ 2 ∂ν)) *
        lpNorm (fun x : ℝ × Space ↦ J x.2 • w x) 2 (τ.prod volume) +
      C * lpNorm f 2 (τ.prod volume) ∧
    lpNorm (Weyl σ a g) 2 (τ.prod volume) ≤ C * lpNorm g 2 (τ.prod volume) := by
  intro Z Y f g C hf hg
  have hpχ := measurable_carrierP_complex hHm hχm
  have hpψ := measurable_carrierP_complex hHm hψm
  have hpℓ := measurable_carrierP_complex hHm hℓm
  have hfm : Measurable f := (measurable_timeWeylShiftIntegral (ν := ν) hqm (hpχ.mul hwm)).sub
    (measurable_timeWeylShiftIntegral (ν := ν) hqm (hpψ.mul hwm))
  have hgm : Measurable g := by
    simpa only [g, Z, Y, positiveFrequencyState, Complex.real_smul, Pi.sub_def, Pi.mul_def, Prod.mk.eta] using
      (hpχ.mul hvm).sub (hpψ.mul hvm)
  obtain ⟨_, hn, he⟩ := positiveFrequencyState_localized_sub_spacetime (ν := ν)
    (w := w) (v := v) 1 hε hd hA (.of_forall hH) hχm hψm hℓm hχ hψ
    (fun t ↦ (abs_of_nonneg (hℓ t).1).trans_le (hℓ t).2) hχ₁ hψ₁ hℓ₀
    (.of_forall fun t ↦ ⟨hqm.comp (measurable_const.prodMk measurable_id), hq t⟩)
    hwm hw (by simpa using hM) (hpℓ.mul hfm)
  have htest {u : ℝ × Space → ℂ} (hum : Measurable u) (hu : MemLp u 2 (τ.prod volume)) :=
    lpNorm_timeWeyl_le_fourier_plateau hε hd hHm (fun t ↦ ⟨(hH t).1.le, (hH t).2⟩)
      hℓm hℓ hℓ₁ ha hum hu hW hW₁ hW₀ hbound hs
  refine ⟨(htest hfm hf).trans ?_, (htest hgm hg).trans ?_⟩
  · rw [mul_assoc (∫ z, W z ∂σ)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hn)
      (integral_nonneg hW₀)) _
  · have hz (p : ℝ × Space) : (carrierP ℓ (H p.1) p.2 : ℂ) * g p = 0 := by
      simpa only [g, Complex.real_smul] using he p
    rw [show (fun p ↦ (carrierP ℓ (H p.1) p.2 : ℂ) * g p) = 0 from funext hz,
      lpNorm_zero, mul_zero, zero_add]

private theorem integrable_bracket_neg_eight_moments {C : ℝ} (hC : 0 ≤ C) :
    let W := fun z : Space ↦ C * J z ^ (-8 : ℤ)
    Integrable W ∧ Integrable (fun z ↦ ‖z‖ * W z) := by
  intro W
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg hC (zpow_nonneg (japaneseBracket_pos _).le _)
  have hjm : Measurable (fun z : Space ↦ J z ^ (-8 : ℤ)) := by
    simpa only [show (-8 : ℝ) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast] using
      (continuous_japaneseBracket_rpow (-8)).measurable
  have hWm : Measurable W := hjm.const_mul C
  constructor
  · refine (integrable_japaneseBracket_neg_four.const_mul C).mono' hWm.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hW₀ z)]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hC
  · refine (integrable_japaneseBracket_neg_four.const_mul C).mono'
      (measurable_norm.mul hWm).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hW₀ z))]
    calc
      ‖z‖ * W z ≤ J z * W z := mul_le_mul_of_nonneg_right (norm_le_japaneseBracket _) (hW₀ z)
      _ = C * J z ^ (-7 : ℤ) := by
        dsimp [W]
        rw [mul_left_comm]
        congr 1
        calc
          J z * J z ^ (-8 : ℤ) = J z ^ (1 : ℤ) * J z ^ (-8 : ℤ) := by rw [zpow_one]
          _ = J z ^ (-7 : ℤ) := by rw [← zpow_add₀ (japaneseBracket_pos z).ne']; norm_num
      _ ≤ C * J z ^ (-4 : ℤ) := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hC

/-- Smooth spatially compact Weyl tests have an integrable shift envelope
with a first moment. A lower support threshold for the actual symbol is
inherited by the amplitude at each midpoint. -/
theorem exists_shift_envelope_of_smooth_high_weyl_test
    {T : Type*} [MeasurableSpace T] {K : Set Space} (hK : IsCompact K)
    {f : T → Space → Space → ℂ} {D r : ℝ} {H : T → ℝ} (hD : 0 ≤ D)
    (hf : Measurable (fun p : (T × Space) × Space ↦ f p.1.1 p.1.2 p.2))
    (hs : ∀ t ξ, ContDiff ℝ 8 (f t ξ)) (hKf : ∀ t ξ, tsupport (f t ξ) ⊆ K)
    (hj : ∀ t ξ j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D)
    (hsep : ∀ t ξ, H t * J ξ < r → ∀ y, f t ξ y = 0) :
    let a := fun p : T × Space × Space ↦ 𝓕 (f p.1 p.2.2) p.2.1
    ∃ W : Space → ℝ, Measurable a ∧ Integrable W ∧ Integrable (fun z ↦ ‖z‖ * W z) ∧
      (∀ z, 0 ≤ W z) ∧ (∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) ∧
      ∀ t z ξ, H t * J ξ < r → a (t, z, ξ) = 0 := by
  intro a
  let C := compactFourierDecayConstant 4 K * D
  let W (z : Space) := C * J z ^ (-8 : ℤ)
  have hC : 0 ≤ C := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg hC (zpow_nonneg (japaneseBracket_pos _).le _)
  let e (p : T × Space × Space) : (T × Space) × Space := ((p.1, p.2.2), p.2.1)
  have he : Measurable e := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  have ha : Measurable a := by
    change Measurable ((spatialFourierSlices (fun p ↦ f p.1.1 p.1.2 p.2)) ∘ e)
    exact (measurable_spatialFourierSlices hf).comp he
  obtain ⟨hWi, hW₁⟩ := integrable_bracket_neg_eight_moments hC
  refine ⟨W, ha, hWi, hW₁, hW₀, ?_, ?_⟩
  · intro t z ξ
    have h := norm_fourier_le_compact_derivative_bound (n := 4) (f := f t ξ) (L := D) hK
      (hs t ξ) (hKf t ξ) (hj t ξ) z
    change ‖𝓕 (f t ξ) z‖ ≤ W z
    exact h
  · intro t z ξ hz
    have he : f t ξ = 0 := funext (hsep t ξ hz)
    change 𝓕 (f t ξ) z = 0
    rw [Real.fourier_eq, he]
    simp only [Pi.zero_apply, smul_zero, integral_zero]

/-- The upper ellipticity bound converts support away from small metric
frequency into a uniform margin in the radial Fourier variable used for
the wider plateau. The test can be nonzero at the compactified upper face. -/
theorem compactWeylTest_eq_zero_below_radial_margin
    {P : Type*} (B : P × Space → Space →L[ℝ] Space) (κ : Space → ℂ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℂ) (p : P) (N : ℝ) (d y ξ : Space)
    {H E r : ℝ} (hH : 0 ≤ H) (hE : 1 ≤ E)
    (hupper : ⟪ξ, B (p, y) ξ⟫_ℝ ≤ E ^ 2 * ‖ξ‖ ^ 2)
    (hsupp : ∀ k < E * r, Q (p, y, d, twoScaleCoordinates k N) = 0)
    (hξ : H * J ξ < r) :
    compactWeylTest B κ Q p H N d y ξ = 0 := by
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hJ : 0 ≤ J ξ := (japaneseBracket_pos _).le
  have hJ₂ : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  have hs : Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) ≤ E * J ξ := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hE₀ hJ, ?_⟩
    rw [mul_pow, hJ₂, mul_add, mul_one]
    exact add_le_add (by nlinarith only [hE]) hupper
  have hh : H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ) < E * r :=
    (mul_le_mul_of_nonneg_left hs hH).trans_lt (by
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hξ (zero_lt_one.trans_le hE))
  rw [compactWeylTest, hsupp _ hh, mul_zero]

private noncomputable def fourierPairing {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (f g : P → ℂ) : ℂ :=
  ∫ p, f p * conj (g p) ∂μ

private theorem integrable_fourierPairing {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f g : P → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p ↦ f p * conj (g p)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply]

private theorem norm_fourierPairing_le {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f g : P → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖fourierPairing μ f g‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have he : inner ℂ (hg.toLp g) (hf.toLp f) = fourierPairing μ f g := by
    rw [L2.inner_def, fourierPairing]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply]
  rw [← he, ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg, mul_comm]
  exact norm_inner_le_norm _ _

private theorem norm_fourierPairing_sub_le {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {f f' g g' : P → ℂ} (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ)
    (hg : MemLp g 2 μ) (hg' : MemLp g' 2 μ) :
    ‖fourierPairing μ f g - fourierPairing μ f' g'‖ ≤
      lpNorm (f - f') 2 μ * lpNorm g 2 μ + lpNorm f' 2 μ * lpNorm (g - g') 2 μ := by
  have he : fourierPairing μ f g - fourierPairing μ f' g' =
      fourierPairing μ (f - f') g + fourierPairing μ f' (g - g') := by
    simp only [fourierPairing]
    rw [← integral_sub (integrable_fourierPairing hf hg) (integrable_fourierPairing hf' hg'),
      ← integral_add (integrable_fourierPairing (hf.sub hf') hg)
        (integrable_fourierPairing hf' (hg.sub hg'))]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply, map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_fourierPairing_le (hf.sub hf') hg)
    (norm_fourierPairing_le hf' (hg.sub hg')))

private theorem lpNorm_timeWeyl_sub_le
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : T × Space × Space → ℂ} {W : Space → ℝ} {f g : T × Space → ℂ}
    (ha : Measurable a) (hfm : Measurable f) (hgm : Measurable g)
    (hf : MemLp f 2 (τ.prod volume)) (hg : MemLp g 2 (τ.prod volume))
    (hW : Integrable W ν) (hW₀ : ∀ z, 0 ≤ W z) (hb : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) :
    lpNorm (Weyl ν a f - Weyl ν a g) 2 (τ.prod volume) ≤
      (∫ z, W z ∂ν) * lpNorm (f - g) 2 (τ.prod volume) := by
  have he : Weyl ν a f - Weyl ν a g =ᵐ[τ.prod volume] Weyl ν a (f - g) := by
    filter_upwards [ae_integrable_timeWeyl_zero ha hfm hf hW hb,
      ae_integrable_timeWeyl_zero ha hgm hg hW hb] with x hx hy
    simp only [Pi.sub_apply, timeWeylShiftIntegral, weylShiftIntegral]
    rw [← integral_sub hx hy]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    exact (mul_sub _ _ _).symm
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm]
  exact (memLp_timeWeyl_zero ha (hfm.sub hgm) (hf.sub hg) hW hW₀ hb).2

/-- Two-sided Weyl localization makes the polarized pairings stable under
changes that vanish after a wider Fourier plateau. This includes diagonal
pairings by using the same input in both slots. -/
theorem tendsto_timeWeyl_pairing_sub_of_fourier_plateau
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {a : ℕ → T × Space × Space → ℂ} {W : Space → ℝ}
    {u u' v v' : ℕ → T × Space → ℂ} {χ : ℝ → ℝ} {H : ℕ → T → ℝ}
    {ε : ℕ → ℝ} {b d B : ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hd : 0 < d) (hB : 0 ≤ B)
    (hH : ∀ n, Measurable (H n)) (hHr : ∀ n t, 0 ≤ H n t ∧ H n t ≤ ε n)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc 0 1) (hχ₁ : ∀ t, b ≤ t → χ t = 1)
    (ha : ∀ n, Measurable (a n)) (hW : Integrable W ν)
    (hW₁ : Integrable (fun z ↦ ‖z‖ * W z) ν) (hW₀ : ∀ z, 0 ≤ W z)
    (hb : ∀ n t z ξ, ‖a n (t, z, ξ)‖ ≤ W z)
    (hs : ∀ n t z ξ, H n t * J ξ < b + d → a n (t, z, ξ) = 0)
    (hum : ∀ n, Measurable (u n)) (hu'm : ∀ n, Measurable (u' n))
    (hu : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hu' : ∀ n, MemLp (u' n) 2 (τ.prod volume))
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume)) (hv' : ∀ n, MemLp (v' n) 2 (τ.prod volume))
    (huB : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ B)
    (hu'B : ∀ n, lpNorm (u' n) 2 (τ.prod volume) ≤ B)
    (hvB : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ B)
    (hv'B : ∀ n, lpNorm (v' n) 2 (τ.prod volume) ≤ B)
    (hu₀ : Tendsto (fun n ↦ lpNorm (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) *
      (u n p - u' n p)) 2 (τ.prod volume)) atTop (𝓝 0))
    (hv₀ : Tendsto (fun n ↦ lpNorm (fun p ↦ (carrierP χ (H n p.1) p.2 : ℂ) *
      (v n p - v' n p)) 2 (τ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (∫ p, Weyl ν (a n) (u n) p * conj (v n p) ∂(τ.prod volume)) -
      (∫ p, Weyl ν (a n) (u' n) p * conj (v' n p) ∂(τ.prod volume))) atTop (𝓝 0) := by
  let μ := τ.prod (volume : Measure Space)
  let P (n : ℕ) (p : T × Space) := (carrierP χ (H n p.1) p.2 : ℂ)
  let cut (n : ℕ) (f : T × Space → ℂ) := fun p ↦ P n p * f p
  let C₀ := ∫ z, W z ∂ν
  let C₁ := ∫ z, ‖z‖ * W z ∂ν
  have hC₀ : 0 ≤ C₀ := integral_nonneg hW₀
  have hC₁ : 0 ≤ C₁ := integral_nonneg (fun z ↦ mul_nonneg (norm_nonneg _) (hW₀ z))
  have hPm (n : ℕ) : Measurable (P n) := measurable_carrierP_complex (hH n) hχm
  have hcut (n : ℕ) {f : T × Space → ℂ} (hf : MemLp f 2 μ) :=
    memLp_contract (hPm n) hf (fun p ↦ norm_carrierP_le hχ _ _)
  have hpair (n : ℕ) {f g : T × Space → ℂ} (hfm : Measurable f)
      (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
      (hfB : lpNorm f 2 μ ≤ B) (hgB : lpNorm g 2 μ ≤ B) :
      ‖fourierPairing μ (Weyl ν (a n) f) g -
          fourierPairing μ (Weyl ν (a n) (cut n f)) (cut n g)‖ ≤ (ε n / d * C₁) * B ^ 2 := by
    obtain ⟨hE, hEn⟩ := lpNorm_timeWeyl_sub_fourier_plateau_le (hε n) hd (hH n) (hHr n)
      hχm hχ hχ₁ hχm hχ hχ₁ (ha n) hfm hf hW hW₁ hW₀ (hb n) (hs n)
    have hc := (memLp_timeWeyl_zero (ha n) ((hPm n).mul hfm) (hcut n hf).1 hW hW₀ (hb n)).1
    have hi : Integrable (fun p ↦ Weyl ν (a n) f p * conj (g p)) μ :=
      integrable_fourierPairing (memLp_timeWeyl_zero (ha n) hfm hf hW hW₀ (hb n)).1 hg
    have hj : Integrable (fun p ↦ Weyl ν (a n) (cut n f) p * conj (cut n g p)) μ :=
      integrable_fourierPairing hc (hcut n hg).1
    have he : fourierPairing μ (Weyl ν (a n) f) g -
        fourierPairing μ (Weyl ν (a n) (cut n f)) (cut n g) =
        fourierPairing μ (fun p ↦ Weyl ν (a n) f p - P n p * Weyl ν (a n) (cut n f) p) g := by
      simp only [fourierPairing]
      rw [← integral_sub hi hj]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [cut, P, map_mul, Complex.conj_ofReal]
      ring
    rw [he]
    calc
      _ ≤ lpNorm _ 2 μ * lpNorm g 2 μ := norm_fourierPairing_le hE hg
      _ ≤ (ε n / d * C₁ * lpNorm f 2 μ) * lpNorm g 2 μ :=
        mul_le_mul_of_nonneg_right hEn lpNorm_nonneg
      _ ≤ _ := by
        rw [pow_two, ← mul_assoc]
        have hcoef : 0 ≤ ε n / d * C₁ := mul_nonneg (div_nonneg (hε n) hd.le) hC₁
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfB hcoef) hgB lpNorm_nonneg
          (mul_nonneg hcoef hB)
  have hmid (n : ℕ) :
      ‖fourierPairing μ (Weyl ν (a n) (cut n (u n))) (cut n (v n)) -
          fourierPairing μ (Weyl ν (a n) (cut n (u' n))) (cut n (v' n))‖ ≤
        (C₀ * B) * (lpNorm (cut n (u n - u' n)) 2 μ + lpNorm (cut n (v n - v' n)) 2 μ) := by
    have hcu := hcut n (hu n)
    have hcu' := hcut n (hu' n)
    have hcv := hcut n (hv n)
    have hcv' := hcut n (hv' n)
    have hcm := (hPm n).mul (hum n)
    have hcm' := (hPm n).mul (hu'm n)
    have hAu := memLp_timeWeyl_zero (ha n) hcm hcu.1 hW hW₀ (hb n)
    have hAu' := memLp_timeWeyl_zero (ha n) hcm' hcu'.1 hW hW₀ (hb n)
    have hdA := lpNorm_timeWeyl_sub_le (ha n) hcm hcm' hcu.1 hcu'.1 hW hW₀ (hb n)
    have he (f g : T × Space → ℂ) : cut n f - cut n g = cut n (f - g) := by
      funext p
      exact (mul_sub _ _ _).symm
    apply (norm_fourierPairing_sub_le hAu.1 hAu'.1 hcv.1 hcv'.1).trans
    rw [he, mul_add]
    apply add_le_add
    · calc
        _ ≤ (C₀ * lpNorm (cut n (u n - u' n)) 2 μ) * B :=
          mul_le_mul (he (u n) (u' n) ▸ hdA) (hcv.2.trans (hvB n)) lpNorm_nonneg
            (mul_nonneg hC₀ lpNorm_nonneg)
        _ = _ := by ring
    · exact mul_le_mul_of_nonneg_right
        (hAu'.2.trans (mul_le_mul_of_nonneg_left (hcu'.2.trans (hu'B n)) hC₀)) lpNorm_nonneg
  let F (n : ℕ) := fourierPairing μ (Weyl ν (a n) (u n)) (v n)
  let G (n : ℕ) := fourierPairing μ (Weyl ν (a n) (u' n)) (v' n)
  let R (n : ℕ) := (ε n / d * C₁) * B ^ 2
  let M (n : ℕ) := (C₀ * B) * (lpNorm (cut n (u n - u' n)) 2 μ + lpNorm (cut n (v n - v' n)) 2 μ)
  change Tendsto (fun n ↦ F n - G n) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_zero_of_lpNorm_le (fun _ ↦ norm_nonneg _) (g := fun n ↦ R n + M n + R n)
  · intro n
    let f := fourierPairing μ (Weyl ν (a n) (cut n (u n))) (cut n (v n))
    let g := fourierPairing μ (Weyl ν (a n) (cut n (u' n))) (cut n (v' n))
    rw [show F n - G n = (F n - f) + (f - g) + (g - G n) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hpair n (hum n) (hu n) (hv n) (huB n) (hvB n)) (hmid n)))
      (by rw [norm_sub_rev]; exact hpair n (hu'm n) (hu' n) (hv' n) (hu'B n) (hv'B n)))
  · have hR : Tendsto R atTop (𝓝 0) := by
      simpa only [R, zero_div, zero_mul] using
        (((hε₀.div_const d).mul tendsto_const_nhds).mul
          (tendsto_const_nhds (x := B ^ 2)))
    have hM : Tendsto M atTop (𝓝 0) := by
      simpa only [M, cut, P, Pi.sub_apply, zero_add, mul_zero] using
        (tendsto_const_nhds (x := C₀ * B)).mul (hu₀.add hv₀)
    simpa only [zero_add] using (hR.add hM).add hR

/-- A smooth wider high plateau fits between the two transition regions
and the midpoint support of the test. -/
theorem exists_smooth_wider_high_plateau (b : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ (∀ t, ℓ t ∈ Icc 0 1) ∧
      (∀ t < b + d, ℓ t = 0) ∧ (∀ t, b + 2 * d ≤ t → ℓ t = 1) := by
  refine ⟨fun t ↦ Real.smoothTransition ((t - (b + d)) / d),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · exact fun t ht ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht.le) hd.le)
  · exact fun t ht ↦ Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hd).mpr (by linarith only [ht]))

private theorem tendsto_positiveFrequencyState_plateau_sub
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {q : ℕ → ℝ → Space → Space → ℂ} {χ ψ ℓ : ℝ → ℝ} {H : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {b d A B : ℝ} {w v : ℕ → ℝ × Space → ℂ}
    (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hd : 0 < d) (hA : 0 ≤ A)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 < H n t ∧ H n t ≤ ε n)
    (hχm : Measurable χ) (hψm : Measurable ψ) (hℓm : Measurable ℓ)
    (hχ : ∀ t, χ t ∈ Icc 0 1) (hψ : ∀ t, ψ t ∈ Icc 0 1) (hℓ : ∀ t, ℓ t ∈ Icc 0 1)
    (hχ₁ : ∀ t, b ≤ t → χ t = 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (hℓ₀ : ∀ t, t < b + d → ℓ t = 0)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hq : ∀ n t z x, ‖q n t z x‖ ≤ A * J x) (hwm : ∀ n, Measurable (w n))
    (hw : ∀ n, MemLp (fun p : ℝ × Space ↦ J p.2 • w n p) 2 (τ.prod volume))
    (hwB : ∀ n, lpNorm (fun p : ℝ × Space ↦ J p.2 • w n p) 2 (τ.prod volume) ≤ B)
    (hM : Integrable (fun z : Space ↦ J z ^ 2) ν) :
    let Z := fun n t ↦ positiveFrequencyState ν (q n t) χ (H n t)
      (fun x ↦ w n (t, x)) (fun x ↦ v n (t, x))
    let Y := fun n t ↦ positiveFrequencyState ν (q n t) ψ (H n t)
      (fun x ↦ w n (t, x)) (fun x ↦ v n (t, x))
    (∀ j : Fin 2, Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦
      (carrierP ℓ (H n p.1) p.2 : ℂ) *
        ((if j = 0 then (Z n p.1).1 else (Z n p.1).2) p.2 -
          (if j = 0 then (Y n p.1).1 else (Y n p.1).2) p.2)) 2 (τ.prod volume)) atTop (𝓝 0)) := by
  intro Z Y j
  have hl (n : ℕ) := positiveFrequencyState_localized_sub_spacetime (ν := ν)
    (w := w n) (v := v n) 1 (hε n) hd hA (.of_forall (hH n)) hχm hψm hℓm hχ hψ
    (fun t ↦ (abs_of_nonneg (hℓ t).1).trans_le (hℓ t).2) hχ₁ hψ₁ hℓ₀
    (.of_forall fun t ↦ ⟨(hqm n).comp (measurable_const.prodMk measurable_id), hq n t⟩)
    (hwm n) (hw n) (by simpa using hM)
    ((measurable_carrierP_complex (hHm n) hℓm).mul
      ((measurable_timeWeylShiftIntegral (ν := ν) (hqm n)
        ((measurable_carrierP_complex (hHm n) hχm).mul (hwm n))).sub
        (measurable_timeWeylShiftIntegral (ν := ν) (hqm n)
        ((measurable_carrierP_complex (hHm n) hψm).mul (hwm n)))))
  by_cases hj : j = 0
  · simp only [hj, ite_true]
    let M := (∫ z : Space, J z ^ 2 ∂ν)
    have hM₀ : 0 ≤ M := integral_nonneg (fun _ ↦ sq_nonneg _)
    have he (n : ℕ) : lpNorm (fun p : ℝ × Space ↦ (carrierP ℓ (H n p.1) p.2 : ℂ) *
        ((Z n p.1).1 p.2 - (Y n p.1).1 p.2)) 2 (τ.prod volume) ≤
        (2 * (A * 2 * (ε n / d) * M)) * B := by
      have hn : 0 ≤ 2 * (A * 2 * (ε n / d) * M) := by
        have hεδ := div_nonneg (hε n) hd.le
        positivity
      exact (by simpa only [pow_one] using (hl n).2.1 :
        lpNorm (fun p : ℝ × Space ↦ (carrierP ℓ (H n p.1) p.2 : ℂ) *
          ((Z n p.1).1 p.2 - (Y n p.1).1 p.2)) 2 (τ.prod volume) ≤
          (2 * (A * 2 * (ε n / d) * M)) *
            lpNorm (fun p : ℝ × Space ↦ J p.2 • w n p) 2 (τ.prod volume)).trans
        (mul_le_mul_of_nonneg_left (hwB n) hn)
    apply tendsto_zero_of_lpNorm_le (fun _ ↦ lpNorm_nonneg) he
    have hh := ((tendsto_const_nhds (x := A * 2)).mul (hε₀.div_const d)).mul
      (tendsto_const_nhds (x := M))
    simpa only [mul_zero, zero_div, zero_mul] using
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hh).mul (tendsto_const_nhds (x := B)))
  · simp only [hj, ite_false]
    have he (n : ℕ) : (fun p : ℝ × Space ↦ (carrierP ℓ (H n p.1) p.2 : ℂ) *
        ((Z n p.1).2 p.2 - (Y n p.1).2 p.2)) = 0 :=
      funext (fun p ↦ by simpa only [Complex.real_smul, Pi.zero_apply] using (hl n).2.2 p)
    simpa only [he, lpNorm_zero] using (tendsto_const_nhds (x := (0 : ℝ)) :
      Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- Every polarized positive-state entry has cutoff-independent limiting
pairings above both transitions. The first diagonal can equivalently be
computed from the unprojected scalar displacement. -/
theorem tendsto_positiveFrequencyState_pairing_sub_and_first_diagonal
    {τ : Measure ℝ} [SFinite τ] {ν σ : Measure Space} [SFinite ν] [SFinite σ]
    {q : ℕ → ℝ → Space → Space → ℂ} {χ ψ : ℝ → ℝ} {H : ℕ → ℝ → ℝ}
    {ε : ℕ → ℝ} {b d A B : ℝ} {w v : ℕ → ℝ × Space → ℂ}
    {a : ℕ → ℝ × Space × Space → ℂ} {W : Space → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n t, 0 < H n t ∧ H n t ≤ ε n)
    (hχm : Measurable χ) (hψm : Measurable ψ)
    (hχ : ∀ t, χ t ∈ Icc 0 1) (hψ : ∀ t, ψ t ∈ Icc 0 1)
    (hχ₁ : ∀ t, b ≤ t → χ t = 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hq : ∀ n t z x, ‖q n t z x‖ ≤ A * J x) (hwm : ∀ n, Measurable (w n))
    (hvm : ∀ n, Measurable (v n))
    (hw : ∀ n, MemLp (fun p : ℝ × Space ↦ J p.2 • w n p) 2 (τ.prod volume))
    (hwB : ∀ n, lpNorm (fun p : ℝ × Space ↦ J p.2 • w n p) 2 (τ.prod volume) ≤ B)
    (hM : Integrable (fun z : Space ↦ J z ^ 2) ν)
    (ha : ∀ n, Measurable (a n)) (hW : Integrable W σ)
    (hW₁ : Integrable (fun z ↦ ‖z‖ * W z) σ) (hW₀ : ∀ z, 0 ≤ W z)
    (hbound : ∀ n t z ξ, ‖a n (t, z, ξ)‖ ≤ W z)
    (hs : ∀ n t z ξ, H n t * J ξ < b + 2 * d + d → a n (t, z, ξ) = 0) :
    let State := fun (χ : ℝ → ℝ) n (i : Fin 2) (p : ℝ × Space) ↦
      let Z := positiveFrequencyState ν (q n p.1) χ (H n p.1)
        (fun x ↦ w n (p.1, x)) (fun x ↦ v n (p.1, x))
      (if i = 0 then Z.1 else Z.2) p.2
    let X := fun n ↦ Weyl ν (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2) (w n)
    let μ := τ.prod (volume : Measure Space)
    (∀ n i, MemLp (State χ n i) 2 μ ∧ lpNorm (State χ n i) 2 μ ≤ B) →
    (∀ n i, MemLp (State ψ n i) 2 μ ∧ lpNorm (State ψ n i) 2 μ ≤ B) →
    (∀ n, MemLp (X n) 2 μ ∧ lpNorm (X n) 2 μ ≤ B) →
    (∀ i j, Tendsto (fun n ↦ (∫ p, Weyl σ (a n) (State χ n i) p * conj (State χ n j p) ∂μ) -
      (∫ p, Weyl σ (a n) (State ψ n i) p * conj (State ψ n j p) ∂μ)) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (∫ p, Weyl σ (a n) (State χ n 0) p * conj (State χ n 0 p) ∂μ) -
      (∫ p, Weyl σ (a n) (X n) p * conj (X n p) ∂μ)) atTop (𝓝 0) := by
  intro State X μ hZ hY hX
  obtain ⟨ℓ, hℓs, hℓ, hℓ₀, hℓ₁⟩ := exists_smooth_wider_high_plateau b hd
  have hℓm := hℓs.continuous.measurable
  have hmem (φ : ℝ → ℝ) (hφm : Measurable φ) (n : ℕ) (i : Fin 2) :
      Measurable (State φ n i) := by
    have hm := measurable_carrierP_complex (hHm n) hφm
    by_cases hi : i = 0
    · have hwφ := measurable_timeWeylShiftIntegral (ν := ν) (hqm n) (hm.mul (hwm n))
      change Measurable (fun p : ℝ × Space ↦ ∫ z,
        q n p.1 z (p.2 - (1 / 2 : ℝ) • z) *
          ((carrierP φ (H n p.1) (p.2 - z) : ℂ) * w n (p.1, p.2 - z)) ∂ν) at hwφ
      simpa only [State, hi, ite_true, positiveFrequencyState, weylFourierOp,
        Complex.real_smul] using hwφ
    · simpa only [State, hi, ite_false, positiveFrequencyState, Complex.real_smul,
        Pi.mul_def, Prod.mk.eta] using hm.mul (hvm n)
  have hlocal := tendsto_positiveFrequencyState_plateau_sub hε hε₀ hd hA hHm hH hχm hψm hℓm
    hχ hψ hℓ hχ₁ hψ₁ hℓ₀ hqm hq hwm hw hwB hM (v := v)
  have hscalar := tendsto_positiveFrequencyState_plateau_sub hε hε₀ hd hA hHm hH hχm
    (ψ := fun _ ↦ 1) measurable_const hℓm hχ (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    hℓ hχ₁ (fun _ _ ↦ rfl) hℓ₀ hqm hq hwm hw hwB hM (v := v) 0
  refine ⟨fun i j ↦ ?_, ?_⟩
  · exact tendsto_timeWeyl_pairing_sub_of_fourier_plateau (ν := σ) (u := fun n ↦ State χ n i) (u' := fun n ↦ State ψ n i)
      (v := fun n ↦ State χ n j) (v' := fun n ↦ State ψ n j)
      hε hε₀ hd hB hHm (fun n t ↦ ⟨(hH n t).1.le, (hH n t).2⟩) hℓm hℓ hℓ₁ ha hW hW₁
      hW₀ hbound hs (fun n ↦ hmem χ hχm n i) (fun n ↦ hmem ψ hψm n i)
      (fun n ↦ (hZ n i).1) (fun n ↦ (hY n i).1) (fun n ↦ (hZ n j).1) (fun n ↦ (hY n j).1)
      (fun n ↦ (hZ n i).2) (fun n ↦ (hY n i).2) (fun n ↦ (hZ n j).2) (fun n ↦ (hY n j).2)
      (hlocal i) (hlocal j)
  · have h₀ : Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦ (carrierP ℓ (H n p.1) p.2 : ℂ) *
        (State χ n 0 p - X n p)) 2 μ) atTop (𝓝 0) := by
      simpa only [State, X, positiveFrequencyState, carrierP, ite_true, one_smul,
        timeWeylShiftIntegral, weylShiftIntegral, weylFourierOp] using hscalar
    exact tendsto_timeWeyl_pairing_sub_of_fourier_plateau (ν := σ) (u := fun n ↦ State χ n 0) (u' := X) (v := fun n ↦ State χ n 0) (v' := X)
      hε hε₀ hd hB hHm (fun n t ↦ ⟨(hH n t).1.le, (hH n t).2⟩) hℓm hℓ hℓ₁ ha hW hW₁
      hW₀ hbound hs (fun n ↦ hmem χ hχm n 0)
      (fun n ↦ measurable_timeWeylShiftIntegral (hqm n) (hwm n))
      (fun n ↦ (hZ n 0).1) (fun n ↦ (hX n).1) (fun n ↦ (hZ n 0).1) (fun n ↦ (hX n).1)
      (fun n ↦ (hZ n 0).2) (fun n ↦ (hX n).2) (fun n ↦ (hZ n 0).2) (fun n ↦ (hX n).2) h₀ h₀

/-- The Fourier amplitude of the evaluated compactified test has a uniform
first shift moment and the required radial midpoint margin. Both compactified
frequency coordinates are allowed to reach their upper faces. -/
theorem exists_shift_envelope_compactWeylTest_above_radial_margin
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T]
    {K : Set Space} {U : Set P} {B : P × Space → Space →L[ℝ] Space}
    {κ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    {c E r : ℝ} (hK : IsCompact K) (hU : IsCompact U) (hc : 0 < c) (hE : 1 ≤ E)
    (hEll : ∀ p ∈ U, ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ)
    (hupper : ∀ p ∈ U, ∀ y ξ, ⟪ξ, B (p, y) ξ⟫_ℝ ≤ E ^ 2 * ‖ξ‖ ^ 2)
    (hB : ContDiff ℝ ∞ B) (hκ : ContDiff ℝ ∞ κ) (hκK : tsupport κ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) {p : T → P} {H N : T → ℝ} {dir : T × Space → Space}
    (hp : Measurable p) (hpU : ∀ t, p t ∈ U) (hHm : Measurable H) (hH : ∀ t, 0 ≤ H t)
    (hNm : Measurable N) (hN : ∀ t, 0 < N t) (hd : Measurable dir) (hd₁ : ∀ x, ‖dir x‖ ≤ 1)
    (hsupp : ∀ t y d k, k < E * r → Q (p t, y, d, twoScaleCoordinates k (N t)) = 0) :
    let a := fun s : T × Space × Space ↦
      𝓕 (fun y ↦ compactWeylTest B κ Q (p s.1) (H s.1) (N s.1) (dir (s.1, s.2.2)) y s.2.2) s.2.1
    ∃ W : Space → ℝ, Measurable a ∧ Integrable W ∧ Integrable (fun z ↦ ‖z‖ * W z) ∧
      (∀ z, 0 ≤ W z) ∧ (∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) ∧
      ∀ t z ξ, H t * J ξ < r → a (t, z, ξ) = 0 := by
  intro a
  let f (t : T) (ξ y : Space) := compactWeylTest B κ Q (p t) (H t) (N t) (dir (t, ξ)) y ξ
  obtain ⟨D, hD, hj⟩ := exists_uniform_spatial_jet_compactWeylTest hU hK hc hEll hB hκ hκK hQ 8
  have hf : Measurable (fun s : (T × Space) × Space ↦ f s.1.1 s.1.2 s.2) := by
    have hκm := hκ.continuous.measurable
    have hQm := hQ.continuous.measurable
    have hb : Continuous (fun s : (P × Space) × Space ↦ B s.1 s.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hbm := hb.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun s : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪s.1.2, B (p s.1.1, s.2) s.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hbm)))
    unfold f compactWeylTest twoScaleCoordinates
    fun_prop
  have hs (t : T) (ξ : Space) : ContDiff ℝ 8 (f t ξ) := by
    have hb : ContDiff ℝ ∞ (fun y ↦ B (p t, y) ξ) := by fun_prop
    have hpos (y : Space) : 0 < 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ :=
      add_pos_of_pos_of_nonneg zero_lt_one
        ((mul_nonneg hc.le (sq_nonneg _)).trans (hEll (p t) (hpU t) y ξ))
    let k (y : Space) := H t * Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hk : ContDiff ℝ ∞ k := contDiff_const.mul
      ((contDiff_const.add (contDiff_const.inner ℝ hb)).sqrt (fun y ↦ (hpos y).ne'))
    have hk₀ (y : Space) : 0 ≤ k y := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    have hkn : ContDiff ℝ ∞ (fun y ↦ k y / N t) := hk.div_const _
    have hk₁ : ContDiff ℝ ∞ (fun y ↦ k y / (1 + k y)) :=
      hk.div (contDiff_const.add hk) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hk₀ y)).ne')
    have hk₂ : ContDiff ℝ ∞ (fun y ↦ (k y / N t) / (1 + k y / N t)) :=
      hkn.div (contDiff_const.add hkn) (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (hk₀ y) (hN t).le)).ne')
    exact (hκ.mul (hQ.comp (contDiff_const.prodMk
      (contDiff_id.prodMk (contDiff_const.prodMk (hk₁.prodMk hk₂)))))).of_le (by simp)
  have hKf (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K := by
    unfold f compactWeylTest
    exact tsupport_mul_subset_left.trans hκK
  exact exists_shift_envelope_of_smooth_high_weyl_test hK hD hf hs hKf
    (fun t ξ ↦ hj (p t) (hpU t) (H t) (hH t) (N t) (hN t) (dir (t, ξ)) (hd₁ _) ξ)
    (fun t ξ hx y ↦ compactWeylTest_eq_zero_below_radial_margin B κ Q (p t) (N t)
      (dir (t, ξ)) y ξ (hH t) hE (hupper (p t) (hpU t) y ξ) (fun k hk ↦ hsupp t y _ k hk) hx)

end NLW
