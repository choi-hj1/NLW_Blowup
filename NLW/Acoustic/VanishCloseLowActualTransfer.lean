module

public import NLW.Acoustic.VanishCloseLowActualError

import all NLW.Acoustic.VanishCloseLowActualError
import all NLW.Scalar.HighSeparatedPhysicalTransport
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WindowFourierDecay
import NLW.Acoustic.VanishCloseLowPreMidpoint
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of the symbol of a pairing

Lemma 8.11, with the Weyl calculus of Appendix B.4. The extracted measures test the fields with the
symbols of the frozen metric, which has finitely many jets, and the low system has the symbols of
the member of the sequence. Two symbols with six bounded spatial jets, whose difference has small
jets at large frequencies, give the same pairings in the limit, for forward fields which escape
bounded frequencies.

* `tendsto_integral_midpoint_zero`: amplitudes which are small at large frequencies.
* `tendsto_integral_midpoint_sub`: two symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

/-- The common shift measure has the seventh moment. -/
theorem integrable_lowActual_bracket_pow {n : ℕ} (hn : n ≤ 7) :
    Integrable (fun z : Space ↦ (2 * J z) ^ n) ν₀ := by
  have hbr : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have he : weylPairMoment (-1) (-1) = fun z ↦ (2 * J z) ^ (7 : ℕ) := by
    funext z
    have hh : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
    rw [weylPairMoment, hh, Real.rpow_natCast]
  have h7 : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν₀ := by
    rw [← he]
    exact integrable_highSignedShiftMeasure_moment
  refine h7.mono' ((hbr.const_mul 2).pow_const n).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h₁ := one_le_japaneseBracket z
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by linarith only [h₁]) hn

/-- Pairings of forward fields which escape bounded frequencies tend to zero when the amplitude has a
common bound with the sixth power of the shift, and is small with this weight at large frequencies
and nonnegative times. -/
theorem tendsto_integral_midpoint_zero {q : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → FT → ℂ} {D M : ℝ}
    (hqm : ∀ k, Measurable fun x : ℝ × Space × Space ↦ q k x.1 x.2.1 x.2.2)
    (hqb : ∀ k t z x, ‖q k t z x‖ ≤ D * (2 * J z) ^ (6 : ℕ))
    (hsmall : ∀ ε > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ z x, Λ ≤ J x →
      ‖q k t z x‖ ≤ ε * (2 * J z) ^ (6 : ℕ))
    (hum : ∀ k, Measurable (u k)) (hvm : ∀ k, Measurable (v k))
    (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0) (hu : free_of_bounded_frequencies MFT u)
    (hv : ∀ k, MemLp (v k) 2 MFT) (huM : ∀ k, lpNorm (u k) 2 MFT ≤ M)
    (hvM : ∀ k, lpNorm (v k) 2 MFT ≤ M) :
    Tendsto (fun k ↦ ∫ x, highPhysicalMidpointKernel id (q k) (u k) (v k) x ∂(Measure.prod ν₀ MFT))
      atTop (𝓝 0) := by
  have hJ : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  let Z (z : Space) : ℝ := (2 * J z) ^ (6 : ℕ)
  have hZ₀ (z : Space) : 0 < Z z := by
    have := japaneseBracket_pos z
    positivity
  have hZ : Integrable Z ν₀ := integrable_lowActual_bracket_pow (by norm_num)
  have hM : 0 ≤ M := lpNorm_nonneg.trans (huM 0)
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hqb 0 0 0 0)) (hZ₀ 0)
  have hI : 0 ≤ ∫ z, Z z ∂ν₀ := integral_nonneg fun z ↦ (hZ₀ z).le
  refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2 ⟨fun a ha ↦
    .of_forall fun k ↦ ha.trans_le (norm_nonneg _), fun κ hκ ↦ ?_⟩)
  let ε : ℝ := κ / 2 / ((∫ z, Z z ∂ν₀) * M * M + 1)
  have hden : 0 < (∫ z, Z z ∂ν₀) * M * M + 1 := by positivity
  have hε : 0 < ε := div_pos (half_pos hκ) hden
  have hεκ : ε * (∫ z, Z z ∂ν₀) * M * M ≤ κ / 2 := by
    have h : ε * ((∫ z, Z z ∂ν₀) * M * M + 1) = κ / 2 := div_mul_cancel₀ _ hden.ne'
    have h₁ : ε * (∫ z, Z z ∂ν₀) * M * M = ε * ((∫ z, Z z ∂ν₀) * M * M + 1) - ε := by ring
    rw [h₁, h]
    exact sub_le_self _ hε.le
  obtain ⟨Λ, hΛ⟩ := hsmall ε hε
  let S : Set (ℝ × Space × Space) := {w | 0 ≤ w.1 ∧ Λ ≤ J w.2.2}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const (hJ.comp measurable_snd.snd))
  let S' : Set (ℝ × Space × Space) := {w | 0 ≤ w.1 ∧ J w.2.2 < Λ}
  have hS' : MeasurableSet S' := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt (hJ.comp measurable_snd.snd) measurable_const)
  let Q (k : ℕ) (w : ℝ × Space × Space) := q k w.1 w.2.1 w.2.2
  let q₁ (k : ℕ) (t : ℝ) (z x : Space) := S.indicator (Q k) (t, z, x)
  let q₂ (k : ℕ) (t : ℝ) (z x : Space) := S'.indicator (Q k) (t, z, x)
  have hq₁ (k : ℕ) (t : ℝ) (z x : Space) : ‖q₁ k t z x‖ ≤ D * Z z :=
    (norm_indicator_le_norm_self _ _).trans (hqb k t z x)
  have hq₂ (k : ℕ) (t : ℝ) (z x : Space) : ‖q₂ k t z x‖ ≤ D * Z z :=
    (norm_indicator_le_norm_self _ _).trans (hqb k t z x)
  have hq₂' (k : ℕ) (t : ℝ) (z x : Space) :
      ‖q₂ k t z x‖ ≤ D * Z z * max Λ 0 * J x ^ (-1 : ℝ) := by
    have hx := japaneseBracket_pos x
    by_cases h : (t, z, x) ∈ S'
    · refine (hq₂ k t z x).trans ?_
      have h₁ : 1 ≤ max Λ 0 * J x ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact (one_le_div hx).2 (h.2.le.trans (le_max_left _ _))
      rw [mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hD (hZ₀ z).le) h₁
    · rw [show q₂ k t z x = 0 from indicator_of_notMem h _, norm_zero]
      have := hZ₀ z
      positivity
  have hm₁ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ q₁ k x.1 x.2.1 x.2.2 :=
    (hqm k).indicator hS
  have hm₂ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ q₂ k x.1 x.2.1 x.2.2 :=
    (hqm k).indicator hS'
  have hW : Integrable (fun z : Space ↦ D * Z z * max Λ 0 * (2 * J (id z))) ν₀ := by
    have h := (integrable_lowActual_bracket_pow (n := 7) le_rfl).const_mul (D * max Λ 0)
    refine h.congr (.of_forall fun z ↦ ?_)
    simp only [Z, id]
    ring
  have hlim := tendsto_integral_high_physical_midpoint_neg_one (τ := (volume : Measure ℝ))
    (σ := ν₀) (W := fun z ↦ D * Z z * max Λ 0) (q := q₂) (u := u) (v := v) measurable_id hm₂
    hW hq₂' hum hvm true hu hv hvM
  filter_upwards [hΛ, (tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually_lt_const (half_pos hκ)]
    with k hk hk₂
  have hi₁ : Integrable (highPhysicalMidpointKernel id (q₁ k) (u k) (v k)) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hm₁ k) (hZ.const_mul D) (hq₁ k)
      (hum k) (hvm k) (hu.1 k) (hv k)
  have hi₂ : Integrable (highPhysicalMidpointKernel id (q₂ k) (u k) (v k)) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hm₂ k) (hZ.const_mul D) (hq₂ k)
      (hum k) (hvm k) (hu.1 k) (hv k)
  have he : (∫ x, highPhysicalMidpointKernel id (q k) (u k) (v k) x ∂(Measure.prod ν₀ MFT)) =
      (∫ x, highPhysicalMidpointKernel id (q₁ k) (u k) (v k) x ∂(Measure.prod ν₀ MFT)) +
        ∫ x, highPhysicalMidpointKernel id (q₂ k) (u k) (v k) x ∂(Measure.prod ν₀ MFT) := by
    rw [← integral_add hi₁ hi₂]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [highPhysicalMidpointKernel]
    rcases lt_or_ge x.2.1 0 with ht | ht
    · simp only [hu₀ k _ ht, mul_zero, zero_mul, add_zero]
    · rw [← add_mul, ← add_mul]
      congr 2
      rcases le_or_gt Λ (J (x.2.2 - (1 / 2 : ℝ) • id x.1)) with h | h
      · have h₁ : (x.2.1, x.1, x.2.2 - (1 / 2 : ℝ) • id x.1) ∈ S := ⟨ht, h⟩
        have h₂ : (x.2.1, x.1, x.2.2 - (1 / 2 : ℝ) • id x.1) ∉ S' := fun h' ↦ h'.2.not_ge h
        rw [show q₁ k _ _ _ = _ from indicator_of_mem h₁ _,
          show q₂ k _ _ _ = _ from indicator_of_notMem h₂ _, add_zero]
      · have h₁ : (x.2.1, x.1, x.2.2 - (1 / 2 : ℝ) • id x.1) ∉ S := fun h' ↦ h.not_ge h'.2
        have h₂ : (x.2.1, x.1, x.2.2 - (1 / 2 : ℝ) • id x.1) ∈ S' := ⟨ht, h⟩
        rw [show q₁ k _ _ _ = _ from indicator_of_notMem h₁ _,
          show q₂ k _ _ _ = _ from indicator_of_mem h₂ _, zero_add]
  have hs₁ (t : ℝ) (z x : Space) : ‖q₁ k t z x‖ ≤ ε * Z z := by
    by_cases h : (t, z, x) ∈ S
    · rw [show q₁ k t z x = q k t z x from indicator_of_mem h _]
      exact hk t h.1 z x h.2
    · rw [show q₁ k t z x = 0 from indicator_of_notMem h _, norm_zero]
      exact mul_nonneg hε.le (hZ₀ z).le
  have h₁ := norm_integral_high_physical_midpoint_le (τ := (volume : Measure ℝ)) measurable_id
    (hm₁ k) (hZ.const_mul ε) hs₁ (hum k) (hvm k) (hu.1 k) (hv k)
  rw [integral_const_mul] at h₁
  have h₂ : ε * (∫ z, Z z ∂ν₀) * lpNorm (u k) 2 MFT * lpNorm (v k) 2 MFT ≤
      ε * (∫ z, Z z ∂ν₀) * M * M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (huM k) (mul_nonneg hε.le hI)) (hvM k) lpNorm_nonneg
      (mul_nonneg (mul_nonneg hε.le hI) hM)
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  linarith only [h₁.trans h₂, hk₂, hεκ]

/-- With six jets the amplitude grows at most like the sixth power of the shift. -/
theorem exists_norm_shiftAmplitude_six_le {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → ℂ} {ε : ℝ} (ξ : Space), ContDiff ℝ 6 a → tsupport a ⊆ K →
      (∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ ε) → ∀ z,
        ‖highSignedShiftAmplitude 0 (fun y _ ↦ a y) z ξ‖ ≤ ε * C * (2 * J z) ^ (6 : ℕ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_shiftAmplitude_le_of_jets hK 3
  refine ⟨C, hC, fun {a ε} ξ ha hs hj z ↦ ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hj 0 (Nat.zero_le _) 0)
  have hJ := japaneseBracket_pos z
  have h₁ := h (a := fun _ ↦ a) (ξ := ξ) ha hs hj z
  have he : J z ^ (12 : ℕ) = J z ^ (2 * 3) * J z ^ (6 : ℕ) := by rw [← pow_add]
  refine le_of_mul_le_mul_left (h₁.trans ?_) (pow_pos hJ (2 * 3))
  rw [he]
  calc ε * (C * (J z ^ (2 * 3) * J z ^ (6 : ℕ))) = J z ^ (2 * 3) * (ε * C * J z ^ 6) := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_left hJ.le (by norm_num)

/-- Lemma 8.11. Two families of symbols `S t η y` with six spatial jets bounded by `D` and support
in a compact set, whose difference has small jets at large frequencies, late members and nonnegative
times, have the same limits of pairings on forward fields which escape bounded frequencies. The
kernels are integrable. -/
theorem tendsto_integral_midpoint_sub {K : Set Space} (hK : IsCompact K)
    {S₁ S₂ : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → FT → ℂ} {D M : ℝ}
    (hm₁ : ∀ k, Measurable fun x : ℝ × Space × Space ↦ S₁ k x.1 x.2.1 x.2.2)
    (hm₂ : ∀ k, Measurable fun x : ℝ × Space × Space ↦ S₂ k x.1 x.2.1 x.2.2)
    (hs₁ : ∀ k t η, ContDiff ℝ 6 (S₁ k t η) ∧ tsupport (S₁ k t η) ⊆ K)
    (hs₂ : ∀ k t η, ContDiff ℝ 6 (S₂ k t η) ∧ tsupport (S₂ k t η) ⊆ K)
    (hD₁ : ∀ k t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S₁ k t η) y‖ ≤ D)
    (hD₂ : ∀ k t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S₂ k t η) y‖ ≤ D)
    (hsmall : ∀ ε > 0, ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ η, Λ ≤ J η → ∀ j ≤ 6, ∀ y,
      ‖iteratedFDeriv ℝ j (S₁ k t η) y - iteratedFDeriv ℝ j (S₂ k t η) y‖ ≤ ε)
    (hum : ∀ k, Measurable (u k)) (hvm : ∀ k, Measurable (v k))
    (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0) (hu : free_of_bounded_frequencies MFT u)
    (hv : ∀ k, MemLp (v k) 2 MFT) (huM : ∀ k, lpNorm (u k) 2 MFT ≤ M)
    (hvM : ∀ k, lpNorm (v k) 2 MFT ≤ M) :
    (∀ k, Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S₁ k t η y) (u k) (v k)) (Measure.prod ν₀ MFT)) ∧
    (∀ k, Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S₂ k t η y) (u k) (v k)) (Measure.prod ν₀ MFT)) ∧
    Tendsto (fun k ↦ (∫ x, highPhysicalMidpointKernel id
        (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S₁ k t η y) (u k) (v k) x
          ∂(Measure.prod ν₀ MFT)) -
      ∫ x, highPhysicalMidpointKernel id
        (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S₂ k t η y) (u k) (v k) x
          ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hamp⟩ := exists_norm_shiftAmplitude_six_le hK
  let a (S : ℕ → ℝ → Space → Space → ℂ) (k : ℕ) (t : ℝ) :=
    highSignedShiftAmplitude 0 fun y η ↦ S k t η y
  have hav (S : ℕ → ℝ → Space → Space → ℂ) (k : ℕ) (t : ℝ) (z ξ : Space) :
      a S k t z ξ = highSignedShiftAmplitude 0 (fun y _ ↦ S k t ξ y) z ξ := by
    simp only [a, highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier]
  have hb₁ (k : ℕ) (t : ℝ) (z x : Space) : ‖a S₁ k t z x‖ ≤ D * C * (2 * J z) ^ 6 := by
    rw [hav]
    exact hamp x (hs₁ k t x).1 (hs₁ k t x).2 (hD₁ k t x) z
  have hb₂ (k : ℕ) (t : ℝ) (z x : Space) : ‖a S₂ k t z x‖ ≤ D * C * (2 * J z) ^ 6 := by
    rw [hav]
    exact hamp x (hs₂ k t x).1 (hs₂ k t x).2 (hD₂ k t x) z
  have ham₁ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ a S₁ k x.1 x.2.1 x.2.2 :=
    measurable_lowPre_amplitude (hm₁ k)
  have ham₂ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ a S₂ k x.1 x.2.1 x.2.2 :=
    measurable_lowPre_amplitude (hm₂ k)
  have hZ : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν₀ :=
    integrable_lowActual_bracket_pow (by norm_num)
  have hi₁ (k : ℕ) : Integrable (highPhysicalMidpointKernel id (a S₁ k) (u k) (v k))
      (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (ham₁ k) (hZ.const_mul (D * C)) (hb₁ k)
      (hum k) (hvm k) (hu.1 k) (hv k)
  have hi₂ (k : ℕ) : Integrable (highPhysicalMidpointKernel id (a S₂ k) (u k) (v k))
      (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (ham₂ k) (hZ.const_mul (D * C)) (hb₂ k)
      (hum k) (hvm k) (hu.1 k) (hv k)
  refine ⟨hi₁, hi₂, ?_⟩
  -- the amplitude of the difference
  have hsub (k : ℕ) (t : ℝ) (z ξ : Space) : a S₁ k t z ξ - a S₂ k t z ξ =
      highSignedShiftAmplitude 0 (fun y _ ↦ S₁ k t ξ y - S₂ k t ξ y) z ξ := by
    rw [hav, hav]
    simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, ← smul_sub]
    congr 1
    by_cases hz : z = 0
    · simp only [hz, ite_true, Pi.zero_apply, sub_zero]
    · simp only [hz, ite_false, windowSpatialFourier, Real.fourier_eq, smul_sub]
      have hint {f : Space → ℂ} (hf : ContDiff ℝ 6 f) (hs : tsupport f ⊆ K) (w : Space) :
          Integrable fun y : Space ↦ Real.fourierChar (-⟪y, w⟫_ℝ) • f y := by
        have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport
          (hK.of_isClosed_subset (isClosed_tsupport f) hs)
        exact (Real.fourierIntegral_convergent_iff w).2 hfi
      rw [← integral_sub (hint (hs₁ k t ξ).1 (hs₁ k t ξ).2 _) (hint (hs₂ k t ξ).1 (hs₂ k t ξ).2 _)]
  have hlim := tendsto_integral_midpoint_zero (q := fun k t z x ↦ a S₁ k t z x - a S₂ k t z x)
    (D := D * C + D * C) (fun k ↦ (ham₁ k).sub (ham₂ k)) (fun k t z x ↦ ?_) (fun ε hε ↦ ?_) hum hvm
    hu₀ hu hv huM hvM
  · refine hlim.congr fun k ↦ ?_
    rw [← integral_sub (hi₁ k) (hi₂ k)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [highPhysicalMidpointKernel]
    ring
  · rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb₁ k t z x) (hb₂ k t z x))
  · obtain ⟨Λ, hΛ⟩ := hsmall (ε / (C + 1)) (by positivity)
    refine ⟨Λ, hΛ.mono fun k hk t ht z x hx ↦ ?_⟩
    rw [hsub]
    have hd : ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (fun y ↦ S₁ k t x y - S₂ k t x y) y‖ ≤
        ε / (C + 1) := fun j hj y ↦ by
      have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (x := y)
        (((hs₁ k t x).1.of_le (by exact_mod_cast hj)).contDiffAt)
        (((hs₂ k t x).1.of_le (by exact_mod_cast hj)).contDiffAt)
      have h' : iteratedFDeriv ℝ j (fun y ↦ S₁ k t x y - S₂ k t x y) y = _ := h
      rw [h']
      exact hk t ht x hx j hj y
    refine (hamp x ((hs₁ k t x).1.sub (hs₂ k t x).1) ?_ hd z).trans ?_
    · refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
      by_contra h
      refine hy ?_
      have e₁ : S₁ k t x y = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h ((hs₁ k t x).2 h')
      have e₂ : S₂ k t x y = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ h ((hs₂ k t x).2 h')
      simp only [e₁, e₂, sub_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (by have := japaneseBracket_pos z; positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith only) hε.le

end NLW
