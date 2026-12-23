module

public import NLW.Angular.OutgoingIncident

import all NLW.Angular.OutgoingIncident
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quantitative right extension of the outgoing incident family

The neighborhood is chosen using scalar characteristic coefficients and a
uniform bound on the initial amplitude.
-/

public section

open scoped Topology

namespace NLW

open private extendedVelocity extendedLinear extendedRoot contDiff_extendedLinear
  contDiff_deriv_extendedRoot from NLW.Angular.OutgoingIncident

/-- Near radius one, the characteristic Jacobian is at least one half at every
footpoint. The wave and its angular derivative are bounded by twice and four
times the initial amplitude bound, respectively. The neighborhood is uniform
over all initial amplitudes with the given bound. -/
theorem eventually_outgoingIncidentWave_bounds {n M : ℝ} {k : ℝ × ℝ} (hn : n ≠ 0) :
    ∀ᶠ t in 𝓝 (1 : ℝ), ∀ (A : ℝ × ℝ → ℝ), (∀ y, |A y| ≤ M) →
      ∀ y θ, (t, y, θ) ∈ outgoingIncidentRegion n k A ∧
        1 / 2 ≤ 1 - outgoingIncidentShift n (planarNormSq k) t * A y * Real.sin θ ∧
        |outgoingIncidentWave n k A (t, y, θ)| ≤ 2 * M ∧
        |deriv (fun z => outgoingIncidentWave n k A (t, y, z)) θ| ≤ 4 * M := by
  let K := planarNormSq k
  let v := extendedVelocity n k
  let a := extendedLinear n K
  let c := deriv (extendedRoot n K)
  have ha : Continuous (outgoingDamping a) :=
    (contDiff_outgoingDamping (contDiff_extendedLinear n K)).continuous
  have hs : Continuous (outgoingDisplacement a c) :=
    (contDiff_outgoingDisplacement (contDiff_extendedLinear n K)
      (contDiff_deriv_extendedRoot hn)).continuous
  have hD : Continuous (outgoingDiscriminant n K) := by
    unfold outgoingDiscriminant
    exact continuous_const.sub (((continuous_id.sub continuous_const).mul
      continuous_const).div_const _)
  have hDa : ∀ᶠ t in 𝓝 (1 : ℝ), (1 / 2 : ℝ) < outgoingDiscriminant n K t :=
    continuous_const.continuousAt.eventually_lt hD.continuousAt (by norm_num [outgoingDiscriminant])
  have haa : ∀ᶠ t in 𝓝 (1 : ℝ), outgoingDamping a t < 2 :=
    ha.continuousAt.eventually_lt continuous_const.continuousAt (by norm_num [outgoingDamping])
  have hsa : ∀ᶠ t in 𝓝 (1 : ℝ), |outgoingDisplacement a c t| * M < 1 / 2 :=
    (hs.abs.mul continuous_const).continuousAt.eventually_lt continuous_const.continuousAt
      (by norm_num [outgoingDisplacement])
  filter_upwards [hDa, haa, hsa] with t ht hd hs
  intro A hA y θ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA 0)
  have hshift (x : ℝ × ℝ) : |outgoingDisplacement a c t * A x| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _)).trans hs.le
  have hsub : (t, y, θ) ∈ outgoingFlowSubcritical v a c A :=
    (hshift (y - outgoingTranslation v t)).trans_lt (by norm_num)
  have hjac : outgoingDisplacement a c t * A y * Real.sin θ ≤ 1 / 2 := by
    calc
      _ ≤ |outgoingDisplacement a c t * A y * Real.sin θ| := le_abs_self _
      _ ≤ |outgoingDisplacement a c t * A y| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      _ ≤ _ := hshift y
  have hamp : outgoingDamping a t * |A (y - outgoingTranslation v t)| ≤ 2 * M :=
    mul_le_mul hd.le (hA _) (abs_nonneg _) (by norm_num)
  have hden : 1 / 2 ≤ 1 - |outgoingDisplacement a c t * A (y - outgoingTranslation v t)| := by
    linarith only [hshift (y - outgoingTranslation v t)]
  refine ⟨⟨ht, hsub⟩, ?_, (abs_outgoingFlow_le (v := v) (a := a) (c := c)).trans hamp,
    (abs_deriv_outgoingFlow_angle_le hsub).trans ?_⟩
  · change 1 / 2 ≤ 1 - outgoingDisplacement a c t * A y * Real.sin θ
    linarith only [hjac]
  · apply (div_le_iff₀ (by linarith only [hden])).2
    have hmul := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4 * M by linarith only [hM])
    linarith only [hamp, hmul]

/-- All modes share a common right interval with the original discriminant
branch, angular Jacobian at least one half, and explicit wave and frequency
bounds. The radius depends only on the fixed angular parameters. -/
theorem exists_outgoingAngular_right_bounds {N : ℕ} {Λ : ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (i : AngularIndex N) (t : ℝ), t ∈ Set.Icc 1 (1 + δ) → ∀ y θ,
        let n := angularTemporal N i
        let k := angularWaveVector N Λ i
        let q := outgoingAngularWave N Λ lam i
        let μ := outgoingRoot n (planarNormSq k) t
        (t, y, θ) ∈ outgoingIncidentRegion n k (incidentAmplitude N Λ lam) ∧
        1 / 2 ≤ 1 - outgoingIncidentShift n (planarNormSq k) t *
          incidentAmplitude N Λ lam y * Real.sin θ ∧
        |q (t, y, θ)| + |deriv (fun z => q (t, y, z)) θ| ≤ 1474560 / (Λ ^ 2 * (N : ℝ)) ∧
        0 < μ ∧ μ ≤ 10 * Λ ^ 2 := by
  let M : ℝ := 245760 / (Λ ^ 2 * (N : ℝ))
  have hn (i : AngularIndex N) : 0 < angularTemporal N i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have hroot (i : AngularIndex N) :
      ∀ᶠ t in 𝓝 (1 : ℝ),
        0 < outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t ∧
        outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t <
          10 * Λ ^ 2 := by
    let n := angularTemporal N i
    let K := planarNormSq (angularWaveVector N Λ i)
    have hD : 0 < outgoingDiscriminant n K 1 := by norm_num [outgoingDiscriminant]
    have hc : ContinuousAt (outgoingRoot n K) 1 :=
      (contDiffAt_outgoing_root (j := 0) (hn i).ne' hD).continuousAt
    have heq : outgoingRoot n K 1 = angularRadial N Λ i := outgoing_root_one _ _
    obtain ⟨hlo, hhi⟩ := angular_radial_bounds hN Λ i
    have hsq := pow_pos hΛ 2
    exact (continuous_const.continuousAt.eventually_lt hc (by rw [heq]; linarith only [hlo, hsq])).and
      (hc.eventually_lt continuous_const.continuousAt (by rw [heq]; linarith only [hhi, hsq]))
  have heach (i : AngularIndex N) :=
    (eventually_outgoingIncidentWave_bounds (k := angularWaveVector N Λ i) (M := M)
      (hn i).ne').and (hroot i)
  have hcommon := Filter.eventually_all.mpr heach
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hcommon
  refine ⟨r / 2, half_pos hr, fun lam hlam i t ht y θ => ?_⟩
  have hnear : t ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith only [ht.2, hr]
  have hA (x : ℝ × ℝ) : |incidentAmplitude N Λ lam x| ≤ M := by
    have hden := mul_pos (pow_pos hΛ 2) (Nat.cast_pos.mpr hN)
    rw [incidentAmplitude, abs_div, abs_of_pos hden, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760), abs_of_nonneg (hlam x).1]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) (hlam x).2) hden.le
  have h := hball hnear i
  obtain ⟨hp, hj, hq, hd⟩ := h.1 _ hA y θ
  refine ⟨hp, hj, (add_le_add hq hd).trans ?_, h.2.1, h.2.2.le⟩
  dsimp only [M]
  ring_nf
  rfl

end NLW
