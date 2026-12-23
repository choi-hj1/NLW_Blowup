module

public import NLW.Angular.OutgoingIncident
public import NLW.Angular.OutgoingTrace
import all NLW.Angular.OutgoingIncident
import NLW.Angular.OutgoingRootBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The decay of the outgoing amplitudes

Proof of Theorem 2 (Section 6.4). With `zᵢ = √(1 + 4 bᵢ (1 - κ))` (`ςᵢ` in (4.3), with `bᵢ = |vᵢ|²`)
the linear amplitude coefficient in (4.5) is `bᵢ / zᵢ²`, and its integrated factor from one is
`zᵢ^(-1/2)`. The outgoing waves and their derivatives in the phase have this factor for `κ ≤ 1`.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology

namespace NLW

/-- The number `zᵢ`, the square root of the discriminant of the outgoing root of the wave `i`. -/
@[expose] def outerPhaseExpandRoot (N Λ : ℕ) (i : AngularIndex N) (κ : ℝ) : ℝ :=
  Real.sqrt (outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ)

/-- The integrated amplitude factor is `z^(-1/2)`. -/
private theorem damping_mul {n K t : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (ht : t ≤ 1) :
    outgoingDamping (extendedLinear n K) t *
      Real.sqrt (outgoingDiscriminant n K t) ^ (1 / 2 : ℝ) = 1 := by
  have hone (s : ℝ) (hs : s ∈ uIcc 1 t) : 1 ≤ outgoingDiscriminant n K s := by
    rw [uIcc_of_ge ht] at hs
    exact one_le_outgoing_discriminant hK hs.2
  have hder (s : ℝ) (hs : s ∈ uIcc 1 t) :
      HasDerivAt (fun s ↦ -(1 / 4) * Real.log (outgoingDiscriminant n K s)) (extendedLinear n K s) s := by
    have hD := hone s hs
    have hD₀ : 0 < outgoingDiscriminant n K s := zero_lt_one.trans_le hD
    have h₁ : HasDerivAt (outgoingDiscriminant n K) (-(K / n ^ 2)) s := by
      have h₂ := ((((hasDerivAt_id' s).sub_const 1).mul_const K).div_const (n ^ 2)).const_sub 1
      refine h₂.congr_deriv ?_
      rw [one_mul]
    refine ((h₁.log hD₀.ne').const_mul (-(1 / 4))).congr_deriv ?_
    rw [extendedLinear, extendedSqrt, extendedDiscriminant_eq ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hD),
      Real.sq_sqrt hD₀.le]
    field_simp
  have hint : (∫ s in (1 : ℝ)..t, extendedLinear n K s) =
      -(1 / 4) * Real.log (outgoingDiscriminant n K t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((contDiff_extendedLinear n K).continuous.intervalIntegrable _ _)]
    have h₁ : outgoingDiscriminant n K 1 = 1 := by
      simp only [outgoingDiscriminant, sub_self, zero_mul, zero_div, sub_zero]
    rw [h₁, Real.log_one, mul_zero, sub_zero]
  have hD : 0 < outgoingDiscriminant n K t :=
    zero_lt_one.trans_le (one_le_outgoing_discriminant hK ht)
  rw [outgoingDamping, hint, Real.rpow_def_of_pos (Real.sqrt_pos.mpr hD), Real.log_sqrt hD.le,
    ← Real.exp_add]
  have h₂ : -(1 / 4) * Real.log (outgoingDiscriminant n K t) +
      Real.log (outgoingDiscriminant n K t) / 2 * (1 / 2) = 0 := by ring
  rw [h₂, Real.exp_zero]

/-- (4.6) with the amplitude factor: for `κ ≤ 1` the outgoing wave `i` and its derivative in the
phase, times `zᵢ^(1/2)`, are at most `491520 / (Λ² N)`. The envelope has values in `[0, 1]`. -/
theorem outerPhaseExpandOutgoing_wave_le {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (i : AngularIndex N) {κ : ℝ} (hκ : κ ≤ 1) (y : ℝ × ℝ) (θ : ℝ) :
    let q := fun z ↦ outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (κ, y, z)
    max |q θ| |deriv q θ| * outerPhaseExpandRoot N Λ i κ ^ (1 / 2 : ℝ) ≤
      491520 / ((Λ : ℝ) ^ 2 * N) := by
  intro q
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN₁
  obtain ⟨hn, hk⟩ := angular_outgoing_params hN₁ hΛR i
  have hhalf : 1228800 / (N : ℝ) ≤ 1 / 2 := by
    have : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
    exact (div_le_iff₀ hNR).2 (by linarith only [this])
  have hsmall := (angular_outgoing_smallness hN₁ hΛR i).trans hhalf
  have hA := abs_incidentAmplitude_le (lam := lam) hN₁ hΛR hlam
  set n := angularTemporal N i
  set k := angularWaveVector N Λ i
  set v := extendedVelocity n k
  set a := extendedLinear n (planarNormSq k)
  set c := deriv (extendedRoot n (planarNormSq k))
  set α := |incidentAmplitude N Λ lam (y - outgoingTranslation v κ)| with hα
  have hα₀ : 0 ≤ α := abs_nonneg _
  have hD := outgoingDamping_pos a κ
  have hsub : |outgoingDisplacement a c κ * incidentAmplitude N Λ lam (y - outgoingTranslation v κ)| ≤
      1 / 2 := abs_outgoingIncidentShift_mul_le_half hn hk hκ hA hsmall _
  have hp : (κ, y, θ) ∈ outgoingFlowSubcritical v a c (incidentAmplitude N Λ lam) :=
    hsub.trans_lt (by norm_num)
  have h₁ : |q θ| ≤ outgoingDamping a κ * α := abs_outgoingFlow_le (v := v) (a := a) (c := c)
  have h₂ : |deriv q θ| ≤ 2 * (outgoingDamping a κ * α) := by
    refine (abs_deriv_outgoingFlow_angle_le hp).trans ?_
    apply (div_le_iff₀ (by linarith only [hsub])).2
    have h := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - |outgoingDisplacement a c κ *
      incidentAmplitude N Λ lam (y - outgoingTranslation v κ)| by linarith only [hsub])
        (by positivity : 0 ≤ 2 * (outgoingDamping a κ * α))
    refine le_trans (le_of_eq ?_) h
    ring
  have h₃ : max |q θ| |deriv q θ| ≤ 2 * (outgoingDamping a κ * α) :=
    max_le (h₁.trans (by linarith only [mul_nonneg hD.le hα₀])) h₂
  have hdamp : outgoingDamping a κ * outerPhaseExpandRoot N Λ i κ ^ (1 / 2 : ℝ) = 1 :=
    damping_mul hn hk.le hκ
  have hr : 0 ≤ outerPhaseExpandRoot N Λ i κ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  calc _ ≤ 2 * (outgoingDamping a κ * α) * outerPhaseExpandRoot N Λ i κ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h₃ hr
    _ = 2 * α * (outgoingDamping a κ * outerPhaseExpandRoot N Λ i κ ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * α := by rw [hdamp, mul_one]
    _ ≤ 2 * (245760 / ((Λ : ℝ) ^ 2 * N)) := mul_le_mul_of_nonneg_left (hA _) zero_le_two
    _ = _ := by ring

/-- For `-1/2 ≤ κ ≤ 1` and `Λ ≥ 1` the number `zᵢ` is between one and `6 Λ`. -/
theorem outerPhaseExpandRoot_mem {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (i : AngularIndex N) {κ : ℝ}
    (hκ : -(1 / 2) ≤ κ) (hκ' : κ ≤ 1) :
    1 ≤ outerPhaseExpandRoot N Λ i κ ∧ outerPhaseExpandRoot N Λ i κ ≤ 6 * Λ := by
  obtain ⟨⟨h₁, -⟩, -, h₂⟩ := angular_vector_bounds hN i
  have hn : 1 ≤ angularTemporal N i := (angular_temporal_bounds hN i).1
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hk : planarNormSq (angularWaveVector N Λ i) = (Λ : ℝ) ^ 2 * planarNormSq (angularVector N i) := by
    change (Λ * (angularVector N i).1) ^ 2 + (Λ * (angularVector N i).2) ^ 2 = _
    unfold planarNormSq
    ring
  have hk₀ : 0 ≤ planarNormSq (angularWaveVector N Λ i) := by
    unfold planarNormSq
    positivity
  have hk₁ : planarNormSq (angularWaveVector N Λ i) ≤ 20 * (Λ : ℝ) ^ 2 := by
    rw [hk]
    have := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Λ : ℝ))
    linarith only [this]
  have hn2 : 1 ≤ angularTemporal N i ^ 2 := one_le_pow₀ hn
  have hD : outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ ≤
      (6 * (Λ : ℝ)) ^ 2 := by
    have h₃ : (1 - κ) * planarNormSq (angularWaveVector N Λ i) / angularTemporal N i ^ 2 ≤
        3 / 2 * (20 * (Λ : ℝ) ^ 2) := by
      refine (div_le_self (mul_nonneg (by linarith only [hκ']) hk₀) hn2).trans ?_
      exact mul_le_mul (by linarith only [hκ]) hk₁ hk₀ (by norm_num)
    have h₄ : (1 : ℝ) ≤ (Λ : ℝ) ^ 2 := one_le_pow₀ hΛR
    have h₅ : outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ =
        1 + (1 - κ) * planarNormSq (angularWaveVector N Λ i) / angularTemporal N i ^ 2 := by
      unfold outgoingDiscriminant
      ring
    rw [h₅]
    linarith only [h₃, h₄]
  refine ⟨Real.one_le_sqrt.mpr (one_le_outgoing_discriminant hk₀ hκ'), ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hD⟩

/-- The radial frequency of an outgoing wave is `2 sᵢ / (1 + zᵢ)`. -/
theorem outgoingAngularRoot_eq_outerPhaseExpandRoot {N Λ : ℕ} (i : AngularIndex N) (κ : ℝ) :
    outgoingRoot (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ =
      2 * angularRadial N Λ i / (1 + outerPhaseExpandRoot N Λ i κ) := by
  rw [← outgoing_root_angular_one N (Λ : ℝ) i, outgoing_root_one, outgoingRoot, outerPhaseExpandRoot]
  have h (K n x : ℝ) : K / (2 * n * x) = 2 * (K / (4 * n)) / x := by
    rw [← div_div]
    congr 1
    ring
  exact h _ _ _

end NLW
