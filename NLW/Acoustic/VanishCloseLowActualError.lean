module

public import NLW.Acoustic.VanishCloseLowActualGapJets
public import NLW.Acoustic.VanishCloseLowPreOrthogonal

import all NLW.Acoustic.VanishCloseLowPreMetricPairing
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Scalar.HighSeparatedPhysicalTransport
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.WindowFourierDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings with a symbol which is small at large frequencies

Step 1 of the proof of Lemma 8.11, with the Weyl calculus of Appendix B.4. The metric error in the
orthogonality of the low fields is small in eight spatial jets at large frequencies and only bounded
otherwise. The fields escape bounded frequencies, so that the pairing is small in the limit.

* `exists_norm_shiftAmplitude_le`: the amplitude of a symbol with small jets.
* `eventually_norm_integral_midpoint_le`: the pairings.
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

private theorem lowActual_bracket_smul (z : Space) :
    J z ≤ 2 * Real.pi * J ((2 * Real.pi)⁻¹ • z) := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  rw [japaneseBracket, japaneseBracket, ← Real.sqrt_sq Real.two_pi_pos.le,
    ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.two_pi_pos.le]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 Real.two_pi_pos).le]
  have he : (2 * Real.pi) ^ 2 * (1 + ((2 * Real.pi)⁻¹ * ‖z‖) ^ 2) = (2 * Real.pi) ^ 2 + ‖z‖ ^ 2 := by
    field_simp
  rw [he]
  exact add_le_add_left (one_le_pow₀ hπ) _

/-- The amplitude over the common shift measure of a symbol with `2 n` spatial jets. -/
theorem exists_norm_shiftAmplitude_le_of_jets {K : Set Space} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → Space → ℂ} {ξ : Space} {ε : ℝ},
      ContDiff ℝ (2 * n : ℕ) (a ξ) → tsupport (a ξ) ⊆ K →
      (∀ j ≤ 2 * n, ∀ y, ‖iteratedFDeriv ℝ j (a ξ) y‖ ≤ ε) → ∀ z,
        J z ^ (2 * n) * ‖highSignedShiftAmplitude 0 (fun y ξ ↦ a ξ y) z ξ‖ ≤
          ε * (C * J z ^ (12 : ℕ)) := by
  let C := compactFourierDecayConstant n K
  have hC : 0 ≤ C := by unfold C compactFourierDecayConstant; positivity
  refine ⟨C * (2 * Real.pi) ^ (2 * n), by positivity, fun {a ξ ε} ha hs hj z ↦ ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hj 0 (Nat.zero_le _) 0)
  have hJ := japaneseBracket_pos z
  have hJ' := japaneseBracket_pos ((2 * Real.pi)⁻¹ • z)
  rw [highSignedShiftAmplitude, norm_smul, Real.norm_of_nonneg (pow_nonneg hJ.le _)]
  have hF : ‖signedAtomShiftAmplitude 0 (fun y ξ ↦ a ξ y) z ξ‖ ≤
      C * ε * J ((2 * Real.pi)⁻¹ • z) ^ (-(2 * (n : ℤ))) := by
    unfold signedAtomShiftAmplitude
    split_ifs
    · rw [Pi.zero_apply, norm_zero]
      positivity
    · exact norm_fourier_le_compact_derivative_bound (n := n) hK ha hs hj _
  have hz : J z ^ (2 * n) * J ((2 * Real.pi)⁻¹ • z) ^ (-(2 * (n : ℤ))) ≤
      (2 * Real.pi) ^ (2 * n) := by
    have h := pow_le_pow_left₀ hJ.le (lowActual_bracket_smul z) (2 * n)
    rw [mul_pow] at h
    have he : J ((2 * Real.pi)⁻¹ • z) ^ (-(2 * (n : ℤ))) =
        (J ((2 * Real.pi)⁻¹ • z) ^ (2 * n))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [he, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hJ' _)]
    exact h
  calc J z ^ (2 * n) * (J z ^ (12 : ℕ) * ‖signedAtomShiftAmplitude 0 (fun y ξ ↦ a ξ y) z ξ‖) ≤
      J z ^ (2 * n) * (J z ^ (12 : ℕ) *
        (C * ε * J ((2 * Real.pi)⁻¹ • z) ^ (-(2 * (n : ℤ))))) := by gcongr
    _ = C * ε * J z ^ (12 : ℕ) *
        (J z ^ (2 * n) * J ((2 * Real.pi)⁻¹ • z) ^ (-(2 * (n : ℤ)))) := by ring
    _ ≤ C * ε * J z ^ (12 : ℕ) * (2 * Real.pi) ^ (2 * n) := by gcongr
    _ = _ := by ring

/-- With eight jets the amplitude grows at most like the fourth power of the shift, and with twelve
jets it is bounded. -/
theorem exists_norm_shiftAmplitude_le {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Space → Space → ℂ} {ξ : Space} {ε : ℝ},
      ContDiff ℝ ∞ (a ξ) → tsupport (a ξ) ⊆ K →
      ((∀ j ≤ 8, ∀ y, ‖iteratedFDeriv ℝ j (a ξ) y‖ ≤ ε) → ∀ z,
        ‖highSignedShiftAmplitude 0 (fun y ξ ↦ a ξ y) z ξ‖ ≤ ε * (C * J z ^ (4 : ℕ))) ∧
      ((∀ j ≤ 12, ∀ y, ‖iteratedFDeriv ℝ j (a ξ) y‖ ≤ ε) → ∀ z,
        ‖highSignedShiftAmplitude 0 (fun y ξ ↦ a ξ y) z ξ‖ ≤ ε * C) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_shiftAmplitude_le_of_jets hK 4
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_shiftAmplitude_le_of_jets hK 6
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {a ξ ε} ha hs ↦ ⟨fun hj z ↦ ?_, fun hj z ↦ ?_⟩⟩
  · have hε : 0 ≤ ε := (norm_nonneg _).trans (hj 0 (Nat.zero_le _) 0)
    have hJ := japaneseBracket_pos z
    have h := h₁ (ha.of_le (by simp)) hs hj z
    have he : J z ^ (12 : ℕ) = J z ^ (2 * 4) * J z ^ (4 : ℕ) := by rw [← pow_add]
    refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hJ (2 * 4))
    rw [he]
    calc ε * (C₁ * (J z ^ (2 * 4) * J z ^ (4 : ℕ))) = J z ^ (2 * 4) * (ε * (C₁ * J z ^ 4)) := by
          ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hC₂
  · have hε : 0 ≤ ε := (norm_nonneg _).trans (hj 0 (Nat.zero_le _) 0)
    have hJ := japaneseBracket_pos z
    have h := h₂ (ha.of_le (by simp)) hs hj z
    refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hJ (2 * 6))
    calc ε * (C₂ * J z ^ (12 : ℕ)) = J z ^ (2 * 6) * (ε * C₂) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₁

/-- The common shift measure has the fourth moment. -/
theorem integrable_lowActual_bracket_pow_four :
    Integrable (fun z : Space ↦ J z ^ (4 : ℕ)) ν₀ := by
  have hbr : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have he : weylPairMoment (-1) (-1) = fun z ↦ (2 * J z) ^ (7 : ℕ) := by
    funext z
    have hh : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
    rw [weylPairMoment, hh, Real.rpow_natCast]
  have h7 : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν₀ := by
    rw [← he]
    exact integrable_highSignedShiftMeasure_moment
  refine h7.mono' (hbr.pow_const 4).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h₁ := one_le_japaneseBracket z
  rw [Real.norm_of_nonneg (by positivity)]
  calc J z ^ 4 ≤ (2 * J z) ^ 4 := pow_le_pow_left₀ (by linarith only [h₁])
        (by linarith only [h₁]) _
    _ ≤ (2 * J z) ^ 7 := pow_le_pow_right₀ (by linarith only [h₁]) (by norm_num)

/-- Pairings of forward fields which escape bounded frequencies, with a bounded amplitude which is
small at large frequencies and nonnegative times. -/
theorem eventually_norm_integral_midpoint_le {q : ℕ → ℝ → Space → Space → ℂ} {Z : Space → ℝ}
    {u v : ℕ → FT → ℂ} {D ε Λ M κ : ℝ}
    (hqm : ∀ k, Measurable fun x : ℝ × Space × Space ↦ q k x.1 x.2.1 x.2.2)
    (hqb : ∀ k t z x, ‖q k t z x‖ ≤ D)
    (hsmall : ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ z x, Λ ≤ J x → ‖q k t z x‖ ≤ ε * Z z)
    (hε : 0 ≤ ε) (hZ₀ : ∀ z, 0 ≤ Z z) (hZ : Integrable Z ν₀) (hum : ∀ k, Measurable (u k))
    (hvm : ∀ k, Measurable (v k)) (hu₀ : ∀ k t, t < 0 → ∀ x, u k (t, x) = 0)
    (hu : free_of_bounded_frequencies MFT u) (hv : free_of_bounded_frequencies MFT v)
    (huM : ∀ k, lpNorm (u k) 2 MFT ≤ M) (hvM : ∀ k, lpNorm (v k) 2 MFT ≤ M)
    (hκ : ε * (∫ z, Z z ∂ν₀) * M * M < κ) :
    ∀ᶠ k in atTop, ‖∫ x, highPhysicalMidpointKernel id (q k) (u k) (v k) x
      ∂(Measure.prod ν₀ MFT)‖ ≤ κ := by
  have hJ : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hM : 0 ≤ M := lpNorm_nonneg.trans (huM 0)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hqb 0 0 0 0)
  let S : Set (ℝ × Space × Space) := {w | 0 ≤ w.1 ∧ Λ ≤ J w.2.2}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const (hJ.comp measurable_snd.snd))
  let S' : Set (ℝ × Space × Space) := {w | 0 ≤ w.1 ∧ J w.2.2 < Λ}
  have hS' : MeasurableSet S' := (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_lt (hJ.comp measurable_snd.snd) measurable_const)
  let Q (k : ℕ) (w : ℝ × Space × Space) := q k w.1 w.2.1 w.2.2
  let q₁ (k : ℕ) (t : ℝ) (z x : Space) := S.indicator (Q k) (t, z, x)
  let q₂ (k : ℕ) (t : ℝ) (z x : Space) := S'.indicator (Q k) (t, z, x)
  have hq₁ (k : ℕ) (t : ℝ) (z x : Space) : ‖q₁ k t z x‖ ≤ D :=
    (norm_indicator_le_norm_self _ _).trans (hqb k t z x)
  have hq₂ (k : ℕ) (t : ℝ) (z x : Space) : ‖q₂ k t z x‖ ≤ D :=
    (norm_indicator_le_norm_self _ _).trans (hqb k t z x)
  have hq₂' (k : ℕ) (t : ℝ) (z x : Space) :
      ‖q₂ k t z x‖ ≤ D * max Λ 0 * J x ^ (-1 : ℝ) := by
    have hx := japaneseBracket_pos x
    by_cases h : (t, z, x) ∈ S'
    · refine (hq₂ k t z x).trans ?_
      have h₁ : 1 ≤ max Λ 0 * J x ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact (one_le_div hx).2 (h.2.le.trans (le_max_left _ _))
      rw [mul_assoc]
      exact le_mul_of_one_le_right hD h₁
    · rw [show q₂ k t z x = 0 from indicator_of_notMem h _, norm_zero]
      positivity
  have hm₁ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ q₁ k x.1 x.2.1 x.2.2 :=
    (hqm k).indicator hS
  have hm₂ (k : ℕ) : Measurable fun x : ℝ × Space × Space ↦ q₂ k x.1 x.2.1 x.2.2 :=
    (hqm k).indicator hS'
  have hlim := tendsto_integral_high_physical_midpoint_neg_one (τ := (volume : Measure ℝ))
    (σ := ν₀) (W := fun _ ↦ D * max Λ 0) (q := q₂) (u := u) (v := v) measurable_id hm₂
    (by
      have h := graph_join_integrable_const_shift_bracket (D * max Λ 0) (by positivity)
      exact h) hq₂' hum hvm true hu hv.1 hvM
  have hgap : 0 < κ - ε * (∫ z, Z z ∂ν₀) * M * M := sub_pos.2 hκ
  filter_upwards [hsmall, (tendsto_zero_iff_norm_tendsto_zero.1 hlim).eventually_le_const hgap]
    with k hk hk₂
  have hi₁ : Integrable (highPhysicalMidpointKernel id (q₁ k) (u k) (v k)) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hm₁ k) (integrable_const D) (hq₁ k)
      (hum k) (hvm k) (hu.1 k) (hv.1 k)
  have hi₂ : Integrable (highPhysicalMidpointKernel id (q₂ k) (u k) (v k)) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hm₂ k) (integrable_const D) (hq₂ k)
      (hum k) (hvm k) (hu.1 k) (hv.1 k)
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
      exact mul_nonneg hε (hZ₀ z)
  have h₁ := norm_integral_high_physical_midpoint_le (τ := (volume : Measure ℝ)) measurable_id
    (hm₁ k) (hZ.const_mul ε) hs₁ (hum k) (hvm k) (hu.1 k) (hv.1 k)
  rw [integral_const_mul] at h₁
  have hI : 0 ≤ ε * ∫ z, Z z ∂ν₀ := mul_nonneg hε (integral_nonneg hZ₀)
  have h₂ : ε * (∫ z, Z z ∂ν₀) * lpNorm (u k) 2 MFT * lpNorm (v k) 2 MFT ≤
      ε * (∫ z, Z z ∂ν₀) * M * M :=
    mul_le_mul (mul_le_mul_of_nonneg_left (huM k) hI) (hvM k) lpNorm_nonneg (mul_nonneg hI hM)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  linarith only [h₁.trans h₂, hk₂]

end NLW
