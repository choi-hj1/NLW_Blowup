module

public import NLW.Acoustic.OuterPhaseExpandInward
public import NLW.Angular.OutgoingPrimitive
public import NLW.Angular.OutgoingTrace
import all NLW.Angular.OutgoingIncident
import NLW.Acoustic.OuterPhasePrimitiveCosine
import NLW.Angular.BurgersIntegral
import NLW.Angular.OutgoingRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward and the outgoing potentials near `κ = 1`

Theorem 2: on the transition the two primitives agree up to small terms, since they agree at one.
The first two derivatives in the phase of the inward potential of a wave and of its outgoing
primitive differ from those at `κ = 1` by `O(1 - κ)`, uniformly in the envelopes with a given bound
of the first derivative, in the position and in the phase. -/

public section

open Set
open scoped ContDiff

namespace NLW

variable {N Λ : ℕ}

private theorem amplitude_bounds (hN : 1 ≤ N) (hΛ : 0 < Λ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) {lam : ℝ × ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (hB : ∀ x, ‖iteratedFDeriv ℝ 1 lam x‖ ≤ B₁) :
    (∀ y, |incidentAmplitude N Λ lam y| ≤ 245760) ∧
      ∀ y y', |incidentAmplitude N Λ lam y - incidentAmplitude N Λ lam y'| ≤ 245760 * B₁ * ‖y - y'‖ := by
  have hD : (1 : ℝ) ≤ (Λ : ℝ) ^ 2 * N := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast hΛ)) (by exact_mod_cast hN)
  have hD₀ : 0 < (Λ : ℝ) ^ 2 * N := one_pos.trans_le hD
  constructor
  · intro y
    rw [incidentAmplitude, abs_div, abs_of_pos hD₀, abs_mul, abs_of_nonneg (hr y).1,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760)]
    refine (div_le_self (mul_nonneg (by norm_num) (hr y).1) hD).trans ?_
    exact mul_le_of_le_one_right (by norm_num) (hr y).2
  · intro y y'
    have h₁ : |lam y - lam y'| ≤ B₁ * ‖y - y'‖ := by
      have h₂ := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := lam) (C := B₁)
        (fun x _ ↦ hlam.differentiable (by simp) x) (fun x _ ↦ by
          have h₃ := hB x
          rwa [norm_iteratedFDeriv_one] at h₃) (mem_univ y') (mem_univ y)
      rwa [Real.norm_eq_abs] at h₂
    have h₂ : incidentAmplitude N Λ lam y - incidentAmplitude N Λ lam y' =
        245760 * (lam y - lam y') / ((Λ : ℝ) ^ 2 * N) := by
      unfold incidentAmplitude
      ring
    rw [h₂, abs_div, abs_of_pos hD₀, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760)]
    refine (div_le_self (by positivity) hD).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)

/-- The first two derivatives of a function whose derivative is `-1 / (2 s)` times a cosine wave. -/
private theorem of_wave {G W W' : ℝ → ℝ} {s a C h : ℝ} (hs : 1 / 32 ≤ s) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hG : ∀ z, deriv G z = -(W z / (2 * s))) (hW : ∀ z, HasDerivAt W (W' z) z)
    (h₁ : ∀ z, |W z - a * Real.cos z| ≤ C * h) (h₂ : ∀ z, |W' z + a * Real.sin z| ≤ C * h) (z : ℝ) :
    |deriv G z + a * Real.cos z / (2 * s)| ≤ 16 * C * h ∧
      |deriv (deriv G) z - a * Real.sin z / (2 * s)| ≤ 16 * C * h := by
  have hs₀ : 0 < 2 * s := by linarith only [hs]
  have hdiv {x : ℝ} (hx : |x| ≤ C * h) : |-(x / (2 * s))| ≤ 16 * C * h := by
    rw [abs_neg, abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
    have h₃ := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 32 * s by linarith only [hs])
      (mul_nonneg hC hh)
    linarith only [hx, h₃]
  constructor
  · have h₃ : deriv G z + a * Real.cos z / (2 * s) = -((W z - a * Real.cos z) / (2 * s)) := by
      rw [hG]
      ring
    rw [h₃]
    exact hdiv (h₁ z)
  · have h₃ : deriv (deriv G) z = -(W' z / (2 * s)) := by
      rw [funext hG]
      exact ((hW z).div_const (2 * s)).neg.deriv
    have h₄ : deriv (deriv G) z - a * Real.sin z / (2 * s) = -((W' z + a * Real.sin z) / (2 * s)) := by
      rw [h₃]
      ring
    rw [h₄]
    exact hdiv (h₂ z)

/-- The inward potential of one wave near `κ = 1`. -/
private theorem exists_inward_near_one (hN : 1 ≤ N) (hΛ : 0 < Λ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) (i : AngularIndex N) :
    ∃ C ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ x, ‖iteratedFDeriv ℝ 1 lam x‖ ≤ B₁) → ∀ κ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ × ℝ,
        |outerPhaseExpandShift N Λ lam i κ y| ≤ 1 / 4 → ∀ z,
          |deriv (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z)) z +
            incidentAmplitude N Λ lam y * Real.cos z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) ∧
          |deriv (deriv (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z))) z -
            incidentAmplitude N Λ lam y * Real.sin z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) := by
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hs : 1 / 32 ≤ angularRadial N Λ i := by
    refine le_trans ?_ (angular_radial_bounds hN (Λ : ℝ) i).1
    have := one_le_pow₀ hΛ₁ (n := 2)
    linarith only [this]
  let α : ℝ → ℝ := fun κ ↦ Real.exp (-angularDamping N Λ i * (κ - 1))
  let β : ℝ → ℝ := fun κ ↦ angularTemporal N i * burgIntegral (angularDamping N Λ i) κ
  let T : ℝ → ℝ × ℝ := fun κ ↦ (κ - 1) • incidentVelocity N Λ i
  have hα : ContDiff ℝ 1 α := (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp
  have hβ : ContDiff ℝ 1 β := contDiff_const.mul ((contDiff_burgIntegral _).of_le (by simp))
  have hT : ContDiff ℝ 1 T := (contDiff_id.sub contDiff_const).smul contDiff_const
  obtain ⟨C, hC, h⟩ := exists_outerPhaseCosine_near_one hα hβ hT (by simp [α]) (by simp [β])
    (by simp [T]) (a₀ := 245760) (L₀ := 245760 * B₁) (by norm_num) (by positivity)
  refine ⟨16 * C, by positivity, fun lam hlam hr hB κ hκ y ht ↦ ?_⟩
  obtain ⟨hA, hAL⟩ := amplitude_bounds hN hΛ hB₁ hlam hr hB
  set A := incidentAmplitude N Λ lam
  have hshift : outerPhaseExpandShift N Λ lam i κ y = β κ * A (y - T κ) := by
    change angularTemporal N i * A (y - (κ - 1) • incidentVelocity N Λ i) *
      burgIntegral (angularDamping N Λ i) κ = _
    simp only [β, T]
    ring
  have hsmall : |β κ * A (y - T κ)| ≤ 1 / 2 := by
    rw [← hshift]
    linarith only [ht]
  choose W' hW₁ hW₂ hW₃ using h A hA hAL κ hκ y hsmall
  refine of_wave hs hC (sub_nonneg.mpr hκ.2) (fun z ↦ ?_) hW₁ hW₂ hW₃
  rw [(hasDerivAt_outerPhaseExpandPotential (ht.trans_lt (by norm_num)) z).deriv, incidentWave_eq, hshift]
  refine congrArg (fun x ↦ -(x / (2 * angularRadial N Λ i))) ?_
  change A (y - T κ) * burgCosProfile (β κ * A (y - T κ), z) * α κ = _
  ring

/-- The outgoing primitive of one wave near `κ = 1`. -/
private theorem exists_outgoing_near_one (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (i : AngularIndex N) :
    ∃ C ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ x, ‖iteratedFDeriv ℝ 1 lam x‖ ≤ B₁) → ∀ κ ∈ Icc (0 : ℝ) 1, ∀ (y : ℝ × ℝ) (z : ℝ),
          |deriv (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z)) z +
            incidentAmplitude N Λ lam y * Real.cos z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) ∧
          |deriv (deriv (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z))) z -
            incidentAmplitude N Λ lam y * Real.sin z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) := by
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ₀ : (0 : ℝ) < Λ := one_pos.trans_le hΛ₁
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN₁
  have hs : 1 / 32 ≤ angularRadial N Λ i := by
    refine le_trans ?_ (angular_radial_bounds hN₁ (Λ : ℝ) i).1
    have := one_le_pow₀ hΛ₁ (n := 2)
    linarith only [this]
  have hs₀ : 0 < angularRadial N Λ i := by linarith only [hs]
  obtain ⟨hn, hk⟩ := angular_outgoing_params hN₁ hΛ₀ i
  set n := angularTemporal N i with hndef
  set k := angularWaveVector N Λ i with hkdef
  set s := angularRadial N Λ i with hsdef
  let v := extendedVelocity n k
  let a := extendedLinear n (planarNormSq k)
  let c := deriv (extendedRoot n (planarNormSq k))
  have hroot (t : ℝ) : 0 < extendedRoot n (planarNormSq k) t :=
    div_pos hk (mul_pos (mul_pos two_pos hn) (add_pos zero_lt_one (extendedSqrt_pos n _ t)))
  have hdisc (t : ℝ) (ht : t ≤ 1) : 1 / 2 < outgoingDiscriminant n (planarNormSq k) t :=
    (by norm_num : (1 / 2 : ℝ) < 1).trans_le (one_le_outgoing_discriminant hk.le ht)
  have hroot₁ : extendedRoot n (planarNormSq k) 1 = s :=
    (extendedRoot_eq (hdisc 1 le_rfl)).trans (outgoing_root_angular_one N Λ i)
  let α : ℝ → ℝ := fun κ ↦ outgoingDamping a κ * (s / extendedRoot n (planarNormSq k) κ)
  let β : ℝ → ℝ := outgoingDisplacement a c
  let T : ℝ → ℝ × ℝ := outgoingTranslation v
  have hacd : ContDiff ℝ ∞ a := contDiff_extendedLinear n _
  have hccd : ContDiff ℝ ∞ c := contDiff_deriv_extendedRoot hn.ne'
  have hα : ContDiff ℝ 1 α := ((contDiff_outgoingDamping hacd).mul (contDiff_const.div
    (contDiff_extendedRoot hn.ne') fun t ↦ (hroot t).ne')).of_le (by simp)
  have hβ : ContDiff ℝ 1 β := (contDiff_outgoingDisplacement hacd hccd).of_le (by simp)
  have hT : ContDiff ℝ 1 T := (contDiff_outgoingTranslation (contDiff_extendedVelocity hn.ne' k)).of_le
    (by simp)
  have hα₁ : α 1 = 1 := by
    simp only [α, outgoingDamping, intervalIntegral.integral_same, Real.exp_zero, one_mul, hroot₁]
    exact div_self hs₀.ne'
  obtain ⟨C, hC, h⟩ := exists_outerPhaseCosine_near_one hα hβ hT hα₁ intervalIntegral.integral_same
    intervalIntegral.integral_same (a₀ := 245760) (L₀ := 245760 * B₁) (by norm_num) (by positivity)
  refine ⟨16 * C, by positivity, fun lam hlam hr hB κ hκ y ↦ ?_⟩
  obtain ⟨hA, hAL⟩ := amplitude_bounds hN₁ hΛ hB₁ hlam hr hB
  have hsmall : |β κ * incidentAmplitude N Λ lam (y - T κ)| ≤ 1 / 2 := by
    have hhalf : 1228800 / (N : ℝ) ≤ 1 / 2 := by
      have : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
      exact (div_le_iff₀ hNR).2 (by linarith only [this])
    exact abs_outgoingIncidentShift_mul_le_half hn hk hκ.2 (abs_incidentAmplitude_le hN₁ hΛ₀ hr)
      ((angular_outgoing_smallness hN₁ hΛ₀ i).trans hhalf) _
  choose W' hW₁ hW₂ hW₃ using h (incidentAmplitude N Λ lam) hA hAL κ hκ y hsmall
  refine of_wave hs hC (sub_nonneg.mpr hκ.2) (fun z ↦ ?_) hW₁ hW₂ hW₃
  have h₁ := mul_deriv_outgoingAngularPrimitive (y := y) (θ := z) hN hΛ₀ hlam hr i hκ.2
  dsimp only at h₁
  rw [← extendedRoot_eq (hdisc κ hκ.2)] at h₁
  have h₂ : outgoingIncidentWave n k (incidentAmplitude N Λ lam) (κ, y, z) =
      outgoingDamping a κ * incidentAmplitude N Λ lam (y - T κ) *
        burgCosProfile (β κ * incidentAmplitude N Λ lam (y - T κ), z) := rfl
  rw [h₂] at h₁
  have h₃ := (hroot κ).ne'
  have h₄ : deriv (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z)) z =
      -(outgoingDamping a κ * incidentAmplitude N Λ lam (y - T κ) *
        burgCosProfile (β κ * incidentAmplitude N Λ lam (y - T κ), z)) /
          (2 * extendedRoot n (planarNormSq k) κ) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero h₃)]
    linarith only [h₁]
  rw [h₄]
  simp only [α]
  field_simp

/-- The derivatives in the phase of the two potentials of a wave near `κ = 1`. For `N ≥ 2457600` and
`Λ ≥ 1` and a bound `B₁` of the first derivative of the envelopes there is a constant `C` such that
for `0 ≤ κ ≤ 1` the first derivatives of both potentials differ from `-A(y) cos z / (2 sᵢ)`, and
their second derivatives from `A(y) sin z / (2 sᵢ)`, by at most `C (1 - κ)`, where `A` is the
amplitude of the incident waves. For the inward potential the displacement is at most `1 / 4` at the
point. -/
theorem exists_outerPhase_potentials_near_one (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ x, ‖iteratedFDeriv ℝ 1 lam x‖ ≤ B₁) → ∀ (i : AngularIndex N), ∀ κ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ × ℝ,
        ((∀ z, |outerPhaseExpandShift N Λ lam i κ y| ≤ 1 / 4 →
          |deriv (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z)) z +
            incidentAmplitude N Λ lam y * Real.cos z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) ∧
          |deriv (deriv (fun z ↦ outerPhaseExpandPotential N Λ lam i (κ, y, z))) z -
            incidentAmplitude N Λ lam y * Real.sin z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ)) ∧
        ∀ z, |deriv (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z)) z +
            incidentAmplitude N Λ lam y * Real.cos z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ) ∧
          |deriv (deriv (fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z))) z -
            incidentAmplitude N Λ lam y * Real.sin z / (2 * angularRadial N Λ i)| ≤ C * (1 - κ)) := by
  classical
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  choose C hC h using fun i : AngularIndex N ↦ exists_inward_near_one hN₁ hΛ hB₁ i
  choose C' hC' h' using fun i : AngularIndex N ↦ exists_outgoing_near_one hN hΛ hB₁ i
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ ↦ hC i
  have hS' : 0 ≤ ∑ i, C' i := Finset.sum_nonneg fun i _ ↦ hC' i
  refine ⟨∑ i, C i + ∑ i, C' i, by positivity, fun lam hlam hr hB i κ hκ y ↦ ⟨fun z ht ↦ ?_, fun z ↦ ?_⟩⟩
  · have h₁ : C i * (1 - κ) ≤ (∑ i, C i + ∑ i, C' i) * (1 - κ) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hκ.2)
      have := Finset.single_le_sum (f := C) (fun i _ ↦ hC i) (Finset.mem_univ i)
      linarith only [this, hS']
    obtain ⟨h₂, h₃⟩ := h i lam hlam hr hB κ hκ y ht z
    exact ⟨h₂.trans h₁, h₃.trans h₁⟩
  · have h₁ : C' i * (1 - κ) ≤ (∑ i, C i + ∑ i, C' i) * (1 - κ) := by
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hκ.2)
      have := Finset.single_le_sum (f := C') (fun i _ ↦ hC' i) (Finset.mem_univ i)
      linarith only [this, hS]
    obtain ⟨h₂, h₃⟩ := h' i lam hlam hr hB κ hκ y z
    exact ⟨h₂.trans h₁, h₃.trans h₁⟩

end NLW
