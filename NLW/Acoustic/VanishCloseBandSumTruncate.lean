module

public import NLW.Acoustic.VanishCloseBandSumState
public import NLW.Acoustic.GraphJoinPlateauVanishing
public import NLW.Acoustic.GraphSourceCutoffs

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncation of the probes in time and in frequency

Section 8.9: the tests are integrated over the whole time line, and the probes of the limit measures
do not have compact support in the covector. At a fixed member the states are square integrable and
vanish outside a compact set of times, so a cutoff in time which is one near these times changes
nothing, and a cutoff at a sufficiently large frequency, depending on the member, changes the
pairings by an arbitrarily small amount.

* `GraphJoinFailureSequence.bandSumPairing_congr_time`: only the times of the member matter.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_truncation`: common cutoffs for
  finitely many probes.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Amp" => vanishCloseBandSumAmp
local notation "Pair" => vanishCloseBandSumPairing

/-- A factor depending on the time and the covector comes out of the amplitude. -/
theorem vanishCloseBandSumAmp_factor (c : ℝ → Space → ℝ) (f : PT → ℝ) (t : ℝ) (z ξ : Space) :
    Amp (fun p ↦ c p.1 p.2.2 * f p) t z ξ = (c t ξ : ℂ) * Amp f t z ξ := by
  unfold vanishCloseBandSumAmp
  rw [← rapid_amplitude_const_mul (c t ξ) (fun y ξ ↦ (f (t, y, ξ) : ℂ)) z ξ]
  simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier,
    Complex.ofReal_mul]

/-- The amplitude of a symbol is measurable and bounded. -/
@[expose] def VanishCloseBandSumBounded (f : PT → ℝ) : Prop :=
  Measurable (fun p : PT ↦ Amp f p.1 p.2.1 p.2.2) ∧ ∃ C : ℝ, ∀ t z ξ, ‖Amp f t z ξ‖ ≤ C

theorem VanishCloseBandSumBounded.integrable {f : PT → ℝ} (hf : VanishCloseBandSumBounded f)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT)
    (hv : MemLp v 2 MFT) :
    Integrable (highPhysicalMidpointKernel id (Amp f) u v) (Measure.prod νs MFT) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact integrable_high_separated_shift_kernel measurable_id hm (integrable_const C) hC hum hvm hu hv

/-- At a fixed member the cutoff at a large frequency changes a pairing by a small amount. -/
private theorem tendsto_frequency_cutoff {f : PT → ℝ} (hf : VanishCloseBandSumBounded f)
    {u v : FT → ℂ} (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT)
    (hv : MemLp v 2 MFT) {ζ : Space → ℝ} (hζ : Continuous ζ) (hζ₁ : ∀ ξ, |ζ ξ| ≤ 1)
    (hζ₀ : ζ 0 = 1) :
    Tendsto (fun n : ℕ ↦ Pair (fun p ↦ ζ ((1 / ((n : ℝ) + 1)) • p.2.2) * f p) u v) atTop
      (𝓝 (Pair f u v)) := by
  have hi := hf.integrable hum hvm hu hv
  have hk (n : ℕ) (p : Space × FT) : highPhysicalMidpointKernel id
      (Amp (fun p ↦ ζ ((1 / ((n : ℝ) + 1)) • p.2.2) * f p)) u v p =
        (ζ ((1 / ((n : ℝ) + 1)) • (p.2.2 - (1 / 2 : ℝ) • p.1)) : ℂ) *
          highPhysicalMidpointKernel id (Amp f) u v p := by
    simp only [highPhysicalMidpointKernel, id_eq,
      vanishCloseBandSumAmp_factor (fun _ ξ ↦ ζ ((1 / ((n : ℝ) + 1)) • ξ)) f]
    ring
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  simp only [hk]
  refine tendsto_integral_of_dominated_convergence
    (fun p ↦ ‖highPhysicalMidpointKernel id (Amp f) u v p‖) (fun n ↦ ?_) hi.norm (fun n ↦ ?_) ?_
  · have hc : Continuous fun p : Space × FT ↦
        (ζ ((1 / ((n : ℝ) + 1)) • (p.2.2 - (1 / 2 : ℝ) • p.1)) : ℂ) :=
      Complex.continuous_ofReal.comp (hζ.comp (by fun_prop))
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · refine .of_forall fun p ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ₁ _)
  · refine .of_forall fun p ↦ ?_
    have h₁ : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (p.2.2 - (1 / 2 : ℝ) • p.1)) atTop
        (𝓝 0) := by
      simpa only [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (p.2.2 - (1 / 2 : ℝ) • p.1)
    have h₂ := (Complex.continuous_ofReal.tendsto _).comp ((hζ.tendsto 0).comp h₁)
    rw [hζ₀] at h₂
    simpa only [Complex.ofReal_one, one_mul, Function.comp_def] using
      h₂.mul_const (highPhysicalMidpointKernel id (Amp f) u v p)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The state vanishes outside the times of the member. -/
theorem bandSumState_eq_zero {m : ℕ} {t : ℝ} (ht : t ∉ S.bandTimeSupport m) (ξ : Space)
    (i : Fin 2) : S.bandSumState m i (t, ξ) = 0 := by
  have h (plus : Bool) := S.bandMode_eq_zero_off_time m t ht ξ plus
  fin_cases i
  · change S.bandMode m true (t, ξ) + S.bandMode m false (t, ξ) = 0
    rw [h, h, add_zero]
  · change Complex.I * (S.bandMode m true (t, ξ) - S.bandMode m false (t, ξ)) = 0
    rw [h, h, sub_zero, mul_zero]

/-- The pairings with the state depend on the symbol at the times of the member only. -/
theorem bandSumPairing_congr_time {m : ℕ} {f f' : PT → ℝ}
    (h : ∀ t ∈ S.bandTimeSupport m, ∀ w, f (t, w) = f' (t, w)) (i j : Fin 2) :
    Pair f (S.bandSumState m i) (S.bandSumState m j) =
      Pair f' (S.bandSumState m i) (S.bandSumState m j) := by
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel]
  by_cases ht : p.2.1 ∈ S.bandTimeSupport m
  · have he : Amp f p.2.1 = Amp f' p.2.1 := by
      unfold vanishCloseBandSumAmp
      simp only [h _ ht]
    rw [he]
  · have hz : S.bandSumState m j p.2 = 0 := S.bandSumState_eq_zero ht p.2.2 j
    rw [hz, map_zero, mul_zero, mul_zero]

variable {S}

/-- Section 8.9: for finitely many sequences of symbols with bounded amplitudes there are cutoffs in
time, one near the times of each member, and cutoffs at frequencies `1 / ρ`, such that the truncated
symbols have the same pairings with the state up to an error tending to zero. The cutoff in
frequency is one on a ball whose radius is prescribed for each member after the cutoffs in time. -/
theorem VanishCloseBandSumCoefficients.exists_truncation_radius {K : Set Space} {D κ K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K D κ K₀) {ι : Type*} [Finite ι]
    (Q : ι → ℕ → PT → ℝ) (hQ : ∀ k m, VanishCloseBandSumBounded (Q k m))
    (r : (ℕ → ℝ → ℝ) → ℕ → ℝ) :
    ∃ (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ),
      (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧ tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧
        range (χ m) ⊆ Icc (0 : ℝ) 1 ∧ ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1) ∧
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ ξ, ζ ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ m, ρ m ∈ Ioc (0 : ℝ) 1) ∧ (∀ m ξ, ‖ξ‖ ≤ r χ m → ζ (ρ m • ξ) = 1) ∧
      ∀ k i j, Tendsto (fun m ↦
        Pair (fun p ↦ χ m p.1 * ζ (ρ m • p.2.2) * Q k m p) (S.bandSumState m i)
            (S.bandSumState m j) -
          Pair (Q k m) (S.bandSumState m i) (S.bandSumState m j)) atTop (𝓝 0) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨χ, hχ, -⟩ := S.exists_common_band_slab_cutoffs (n := fun j ↦ (j : ℝ))
    tendsto_natCast_atTop_atTop zero_lt_one (fun _ ↦ 0)
  obtain ⟨hζ, hζc, -, hζ₁, hζ₂⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let ζ := graphSourceCutoff (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hζ₀ : ζ 0 = 1 := hζ₂ 0 (Metric.mem_closedBall_self zero_le_one)
  have hζa (ξ : Space) : |ζ ξ| ≤ 1 := by
    rw [abs_of_nonneg (hζ₁ ξ).1]
    exact (hζ₁ ξ).2
  have hU (i : Fin 2) := hS.state_free i
  have hex (m : ℕ) : ∃ n : ℕ, (∀ ξ, ‖ξ‖ ≤ r χ m → ζ ((1 / ((n : ℝ) + 1)) • ξ) = 1) ∧ ∀ k i j,
      ‖Pair (fun p ↦ ζ ((1 / ((n : ℝ) + 1)) • p.2.2) * Q k m p) (S.bandSumState m i)
          (S.bandSumState m j) - Pair (Q k m) (S.bandSumState m i) (S.bandSumState m j)‖ ≤
        1 / ((m : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h (k : ι) (i j : Fin 2) := (Metric.tendsto_nhds.mp (tendsto_frequency_cutoff (hQ k m)
      ((hU i).1 m) ((hU j).1 m) ((hU i).2.1 m) ((hU j).2.1 m) hζ.continuous hζa hζ₀)) _ hpos
    have h' := eventually_all.mpr fun k ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      h k i j
    have hr : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) * |r χ m| ≤ 1 := by
      have h₀ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const |r χ m|
      rw [zero_mul] at h₀
      exact h₀.eventually_le_const zero_lt_one
    obtain ⟨n, hn, hnr⟩ := (h'.and hr).exists
    refine ⟨n, fun ξ hξ ↦ hζ₂ _ ?_, fun k i j ↦ by
      have h₁ := (hn k i j).le
      rwa [dist_eq_norm] at h₁⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hξ.trans (le_abs_self _)) (by positivity)).trans hnr
  choose n hn using hex
  refine ⟨χ, ζ, fun m ↦ 1 / ((n m : ℝ) + 1), hχ, hζ, hζc, hζ₁, fun m ↦ ⟨by positivity, ?_⟩,
    fun m ↦ (hn m).1, fun k i j ↦ ?_⟩
  · rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · refine squeeze_zero_norm (fun m ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he := S.bandSumPairing_congr_time (m := m)
      (f := fun p ↦ χ m p.1 * ζ ((1 / ((n m : ℝ) + 1)) • p.2.2) * Q k m p)
      (f' := fun p ↦ ζ ((1 / ((n m : ℝ) + 1)) • p.2.2) * Q k m p) (fun t ht w ↦ by
        have h₁ : χ m t = 1 := ((hχ m).2.2.2.2 t ht).eq_of_nhds
        simp only [h₁, one_mul]) i j
    rw [he]
    exact (hn m).2 k i j

/-- The truncation with no prescribed radius. -/
theorem VanishCloseBandSumCoefficients.exists_truncation {K : Set Space} {D κ K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K D κ K₀) {ι : Type*} [Finite ι]
    (Q : ι → ℕ → PT → ℝ) (hQ : ∀ k m, VanishCloseBandSumBounded (Q k m)) :
    ∃ (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ),
      (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧ tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧
        range (χ m) ⊆ Icc (0 : ℝ) 1 ∧ ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1) ∧
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ ξ, ζ ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ m, ρ m ∈ Ioc (0 : ℝ) 1) ∧
      ∀ k i j, Tendsto (fun m ↦
        Pair (fun p ↦ χ m p.1 * ζ (ρ m • p.2.2) * Q k m p) (S.bandSumState m i)
            (S.bandSumState m j) -
          Pair (Q k m) (S.bandSumState m i) (S.bandSumState m j)) atTop (𝓝 0) := by
  obtain ⟨χ, ζ, ρ, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hS.exists_truncation_radius Q hQ fun _ _ ↦ 0
  exact ⟨χ, ζ, ρ, h₁, h₂, h₃, h₄, h₅, h₆⟩

end GraphJoinFailureSequence
end NLW
