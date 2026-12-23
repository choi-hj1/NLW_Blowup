module

public import NLW.Acoustic.VanishCloseReadoutBand
import all NLW.Scalar.WeylPolynomialTests

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits on the face `k = ∞` from finite-scale pairings

Section 8.9, (8.33), (8.34), and Section 8.7, (8.13). A matrix function on the face `k = ∞` is read
from the pairings of the failure sequence with smooth symbols which vanish at magnitudes `k ≤ K` on
the finite face, are bounded there independently of `K`, and are close to the function on the face
`k = ∞`. This is the order of limits of the paper: first `h₀ → 0`, then `m → ∞` for the band sums
`φ_m` (`K` is about `k_m`). For the tests of (8.13) supported in `k̂ ≥ η`, the symbols vanish on the
whole finite face, where `k̂ = 0`.

* `GraphJoinFailureSequence.VanishCloseInfiniteApprox`: such symbols exist with small pairings.
* `GraphJoinFailureSequence.vanishCloseInfinite_readout_eq_zero`: then the real part of the
  polarized readout of the limit measures on the face `k = ∞` is zero, for `G` with the stated
  measurability.
* `measure_eq_of_smooth_carrier_tests`: finite measures on the carrier with equal integrals of all
  smooth functions are equal.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Topology NNReal ENNReal

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Finite measures on the carrier with equal integrals of all smooth functions are equal. -/
theorem measure_eq_of_smooth_carrier_tests {outer : ℝ} {a b : Measure (Carrier outer)}
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    (h : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
      ∫ x : Carrier outer, q x.val ∂a = ∫ x : Carrier outer, q x.val ∂b) : a = b := by
  classical
  have hK : IsCompact (Carrier outer) :=
    isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall _ _)
  have := isCompact_iff_compactSpace.mp hK
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let G (x : WeylTestAmbient) : ℝ := if hx : x ∈ (Carrier outer) then f ⟨x, hx⟩ else 0
  have hGe (x : Carrier outer) : G x.val = f x := by simp only [G, x.property, dite_true]
  have hG : ContinuousOn G (Carrier outer) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x ↦ (hGe x).symm
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  let T := a.real univ + b.real univ
  have hT : 0 ≤ T := add_nonneg measureReal_nonneg measureReal_nonneg
  have hη : 0 < ε / (1 + T) := by positivity
  obtain ⟨q, hq, -, hqG⟩ := exists_contDiff_norm_sub_le_of_continuousOn hK hG hη
  have hd {μ : Measure (Carrier outer)} [IsFiniteMeasure μ] :
      |(∫ x : Carrier outer, q x.val ∂μ) - ∫ x, f x ∂μ| ≤ ε / (1 + T) * μ.real univ := by
    have hi : Integrable (fun x : Carrier outer ↦ q x.val) μ :=
      (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi f.integrable, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (.of_forall fun x ↦ ?_)
    rw [← hGe x]
    exact hqG _ x.property
  have h₁ := hd (μ := a)
  have h₂ := hd (μ := b)
  rw [h q hq] at h₁
  have hsum : ε / (1 + T) * a.real univ + ε / (1 + T) * b.real univ ≤ ε := by
    rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hT]) hε.le
  rw [abs_le] at h₁ h₂ ⊢
  constructor
  · linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hsum]
  · linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hsum]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- (8.34) and (8.13): there is a constant such that, for every `η > 0` and every `K`, some smooth
matrix symbol is within `η` of `G` on the face `k = ∞`, is bounded by the constant on the finite
face and zero there for `k ≤ K` (in the slot of the carrier), and has pairings with the failure
sequence eventually at most `η`. The last item is the finite-scale estimate which a transport
calculation has to supply; the first three are conditions on the symbol.
-/
@[expose] def VanishCloseInfiniteApprox (G : (Carrier outer) → Mat₂) : Prop :=
  ∃ C : ℝ, ∀ η > (0 : ℝ), ∀ K : ℝ, ∃ Q : WeylTestAmbient → Mat₂,
    (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) ∧
    (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinInfiniteFrequencyFace outer →
      ∀ i j, ‖Q x.val i j - G x i j‖ ≤ η) ∧
    (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → x ∈ graphJoinFiniteLogFace outer →
      ∀ i j, ‖Q x.val i j‖ ≤ C ∧ (graphJoinCompactMagnitude x.val ≤ K → Q x.val i j = 0)) ∧
    ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ η

private theorem exists_tail_small {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ j : Fin 4,
    (S.μ j).real {x | x ∈ graphJoinFiniteLogFace outer ∧ K < graphJoinCompactMagnitude x.val} ≤
      ε := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  let A (n : ℕ) : Set (Carrier outer) :=
    {x | x ∈ graphJoinFiniteLogFace outer ∧ (n : ℝ) < graphJoinCompactMagnitude x.val}
  have hmag : Measurable fun x : Carrier outer ↦ graphJoinCompactMagnitude x.val :=
    measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_graphJoinFiniteLogFace.inter (measurableSet_lt measurable_const hmag)
  have hanti : Antitone A := fun n m hnm x hx ↦
    ⟨hx.1, (Nat.cast_le.mpr hnm).trans_lt hx.2⟩
  have hempty : ⋂ n, A n = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge (graphJoinCompactMagnitude x.val)
    exact ((mem_iInter.mp hx n).2).not_ge hn
  have ht (j : Fin 4) : Tendsto (fun n ↦ (S.μ j).real (A n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := S.μ j)
      (fun n ↦ (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h'
    exact h'
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun j ↦ (ht j).eventually_le_const hε).exists
  exact ⟨n, hn⟩

/-- (8.34): if `G` has symbols as in `VanishCloseInfiniteApprox` and the traces against the
polarization matrices are a.e. strongly measurable on the face `k = ∞` for the four limit measures,
then the real part of the polarized readout of these measures against `G` on that face vanishes. -/
theorem vanishCloseInfinite_readout_eq_zero {G : (Carrier outer) → Mat₂}
    (hG : ∀ j, AEStronglyMeasurable
      (fun x ↦ Matrix.trace (G x * weylPolarizationMatrix (Pi.single j 1)))
      ((S.μ j).restrict (graphJoinInfiniteFrequencyFace outer)))
    (happ : S.VanishCloseInfiniteApprox G) :
    (∑ j, ∫ x in graphJoinInfiniteFrequencyFace outer,
      Matrix.trace (G x * weylPolarizationMatrix (Pi.single j 1)) ∂S.μ j).re = 0 := by
  have hfin : ∀ j, IsFiniteMeasure (S.μ j) := S.isFiniteMeasure
  obtain ⟨C, happ⟩ := happ
  obtain ⟨Ct, hCt, htr⟩ := exists_norm_trace_sub_trace_le
  let D := graphJoinInfiniteFrequencyFace outer
  have hD : MeasurableSet D := measurableSet_graphJoinInfiniteFrequencyFace
  let W (j : Fin 4) := weylPolarizationMatrix (Pi.single j (1 : ℝ))
  let t (j : Fin 4) (x : Carrier outer) := D.indicator (fun x ↦ Matrix.trace (G x * W j)) x
  let T := ∑ j, (S.μ j).real univ
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hsum : ∑ j, ∫ x in D, Matrix.trace (G x * W j) ∂S.μ j = ∑ j, ∫ x, t j x ∂S.μ j :=
    Finset.sum_congr rfl fun j _ ↦ (integral_indicator hD).symm
  change (∑ j, ∫ x in D, Matrix.trace (G x * W j) ∂S.μ j).re = 0
  rw [hsum]
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  let η := ε / 2 / (1 + Ct * T)
  have hη : 0 < η := by positivity
  let ε' := ε / 2 / (4 * (Ct * max C 0) + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK⟩ := S.exists_tail_small hε'
  obtain ⟨Q, hQ, hQi, hQf, hQm⟩ := happ η hη K
  let A : Set (Carrier outer) :=
    {x | x ∈ graphJoinFiniteLogFace outer ∧ K < graphJoinCompactMagnitude x.val}
  have hA : MeasurableSet A := measurableSet_graphJoinFiniteLogFace.inter
    (measurableSet_lt measurable_const
      (measurable_graphJoinCompactMagnitude.comp measurable_subtypeVal))
  let r (j : Fin 4) (x : Carrier outer) := Matrix.trace (Q x.val * W j)
  have hr (j : Fin 4) : Integrable (r j) (S.μ j) := by
    have hK := isCompact_iff_compactSpace.mp
      (isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1))
    exact ((contDiff_trace_mul_const hQ (W j)).continuous.comp
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B (x : Carrier outer) : ℝ := Ct * η + A.indicator (fun _ ↦ Ct * max C 0) x
  have hB (j : Fin 4) : Integrable B (S.μ j) :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hclose (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖t j x - r j x‖ ≤ B x := by
    filter_upwards [S.vanishClose_ae_unit_direction_limit j, S.ae_faces j] with x hx hface
    have hBx : Ct * η ≤ B x := le_add_of_nonneg_right
      (indicator_nonneg (fun _ _ ↦ mul_nonneg hCt.le hC') x)
    by_cases hxD : x ∈ D
    · simp only [t, r, indicator_of_mem hxD]
      rw [norm_sub_rev]
      exact (htr _ _ j (hQi x hx hxD)).trans hBx
    · have hu : x.val.2.2.2.1 ≠ 1 := hxD
      have hxf : x ∈ graphJoinFiniteLogFace outer :=
        ⟨hface.resolve_right hu, lt_of_le_of_ne x.property.2.2.2.1.2 hu⟩
      have hz : Matrix.trace ((0 : Mat₂) * W j) = 0 := by rw [zero_mul, Matrix.trace_zero]
      simp only [t, r, indicator_of_notMem hxD, zero_sub, norm_neg]
      by_cases hxK : graphJoinCompactMagnitude x.val ≤ K
      · have hq : Q x.val = 0 := by
          ext i j
          exact (hQf x hx hxf i j).2 hxK
        rw [hq, hz, norm_zero]
        exact (mul_nonneg hCt.le hη.le).trans hBx
      · have h := htr (Q x.val) 0 j (η := max C 0) fun i k ↦ by
          rw [Matrix.zero_apply, sub_zero]
          exact (hQf x hx hxf i k).1.trans (le_max_left _ _)
        rw [hz, sub_zero] at h
        refine h.trans ?_
        have hxA : x ∈ A := ⟨hxf, lt_of_not_ge hxK⟩
        simp only [B, indicator_of_mem hxA]
        exact le_add_of_nonneg_left (mul_nonneg hCt.le hη.le)
  have ht (j : Fin 4) : Integrable (t j) (S.μ j) := by
    refine ((hr j).norm.add (hB j)).mono'
      ((aestronglyMeasurable_indicator_iff hD).mpr (hG j)) ((hclose j).mono fun x hx ↦ ?_)
    have h := norm_sub_norm_le (t j x) (r j x)
    simp only [Pi.add_apply]
    linarith only [h, hx]
  have hBi (j : Fin 4) : ∫ x, B x ∂S.μ j =
      Ct * η * (S.μ j).real univ + Ct * max C 0 * (S.μ j).real A := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA), integral_const,
      integral_indicator_const _ hA]
    simp only [smul_eq_mul]
    ring
  have hd : ‖(∑ j, ∫ x, t j x ∂S.μ j) - ∑ j, ∫ x, r j x ∂S.μ j‖ ≤
      Ct * η * T + 4 * (Ct * max C 0 * ε') := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (f := fun j ↦ _) fun j _ ↦ ?_).trans
      (b := ∑ j : Fin 4, (Ct * η * (S.μ j).real univ + Ct * max C 0 * ε')) ?_
    · rw [← integral_sub (ht j) (hr j)]
      refine (norm_integral_le_of_norm_le (hB j) (hclose j)).trans ?_
      rw [hBi]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hK j) (mul_nonneg hCt.le hC')) _
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hl : |(∑ j, ∫ x, r j x ∂S.μ j).re| ≤ η :=
    le_of_tendsto ((Complex.continuous_re.tendsto _).comp (S.tendsto_vanishClosePairing hQ)).abs hQm
  have hre := (Complex.abs_re_le_norm _).trans hd
  rw [Complex.sub_re] at hre
  have h₁ : η + Ct * η * T = ε / 2 := by
    have : (1 + Ct * T) ≠ 0 := by positivity
    simp only [η]
    field_simp
  have h₂ : 4 * (Ct * max C 0 * ε') ≤ ε / 2 := by
    have hn : 0 ≤ 4 * (Ct * max C 0) := by positivity
    simp only [ε']
    rw [show 4 * (Ct * max C 0 * (ε / 2 / (4 * (Ct * max C 0) + 1))) =
      ε / 2 * (4 * (Ct * max C 0)) / (4 * (Ct * max C 0) + 1) by ring,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only []) (by positivity)
  have h₃ := abs_sub_abs_le_abs_sub (∑ j, ∫ x, t j x ∂S.μ j).re (∑ j, ∫ x, r j x ∂S.μ j).re
  linarith only [hre, hl, h₁, h₂, h₃]

end GraphJoinFailureSequence

end NLW
