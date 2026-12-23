module

public import NLW.Acoustic.NullPlane
public import NLW.Acoustic.PhaseGraphInverse
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The incoming radial comparison curve

The angular label is fixed along each curve. The radial boost kills the radial
phase derivative and can leave nonzero angular derivatives. The parameter
relation is `k = 1 + 2 * α` throughout.
-/

public section

open Filter
open scoped Topology

namespace NLW

/-- The radial frame velocity for a phase with time and radial derivatives `aT` and `aR`. -/
@[expose] noncomputable def radialFrameVelocity (aT aR : ℝ) : ℝ := -aR / aT

/-- The incoming comparison speed in the physical time coordinate. -/
@[expose] noncomputable def incomingRadialVelocity (α v : ℝ) : ℝ :=
  (v - (Real.sqrt (1 + 2 * α))⁻¹) / (1 - (Real.sqrt (1 + 2 * α))⁻¹ * v)

/-- The coefficient obtained by rationalizing the sound speed ratio. -/
@[expose] noncomputable def incomingSoundFactor (α : ℝ) : ℝ :=
  4 / (1 + Real.sqrt (1 + 2 * α)) ^ 2

/-- The exact drift of `κ` in the coordinate `s = -log (T + r)`. -/
@[expose] noncomputable def incomingNullDrift (α R κ : ℝ) : ℝ :=
  κ - incomingSoundFactor α * (1 / R - α * κ / 2)

/-- The exact drift of `κ` in the phase coordinate `a`. -/
@[expose] noncomputable def incomingPhaseDrift (α R κ w : ℝ) : ℝ :=
  w * incomingNullDrift α R κ / (1 - α * R * incomingNullDrift α R κ / 2)

private theorem sound_root_gt_one {α : ℝ} (hα : 0 < α) :
    1 < Real.sqrt (1 + 2 * α) := by
  calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + 2 * α) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private theorem sound_speed_pos_lt_one {α : ℝ} (hα : 0 < α) :
    0 < (Real.sqrt (1 + 2 * α))⁻¹ ∧ (Real.sqrt (1 + 2 * α))⁻¹ < 1 := by
  have hs := sound_root_gt_one hα
  have hp : 0 < Real.sqrt (1 + 2 * α) := by linarith
  refine ⟨inv_pos.mpr hp, ?_⟩
  rw [← one_div]
  exact (div_lt_iff₀ hp).2 (by simpa only [one_mul] using hs)

/-- A time-oriented timelike first jet selects a subluminal radial frame
in which the radial derivative of the phase vanishes. -/
theorem radial_frame_velocity_spec {aT aR : ℝ} (ht : |aR| < aT) :
    |radialFrameVelocity aT aR| < 1 ∧ aR + radialFrameVelocity aT aR * aT = 0 := by
  have ha := (abs_nonneg aR).trans_lt ht
  unfold radialFrameVelocity
  constructor
  · rw [abs_div, abs_neg, abs_of_pos ha, div_lt_iff₀ ha, one_mul]
    exact ht
  · rw [div_mul_cancel₀ _ ha.ne']
    exact add_neg_cancel aR

/-- For a subluminal radial boost, the comparison speed is subluminal and
satisfies the exact incoming sound speed law in the moving frame. The law
also uniquely determines the physical speed wherever the frame ratio is defined. -/
theorem incoming_radial_velocity_spec {α v : ℝ} (hα : 0 < α) (hv : |v| < 1) :
    let c := (Real.sqrt (1 + 2 * α))⁻¹
    let V := incomingRadialVelocity α v
    |V| < 1 ∧ 0 < 1 - v * V ∧ (V - v) / (1 - v * V) = -c ∧
      ∀ U : ℝ, 1 - v * U ≠ 0 → (U - v) / (1 - v * U) = -c → U = V := by
  dsimp only
  set c := (Real.sqrt (1 + 2 * α))⁻¹
  obtain ⟨hc, hc₁⟩ := sound_speed_pos_lt_one hα
  obtain ⟨hv₀, hv₁⟩ := abs_lt.mp hv
  have hd : 0 < 1 - c * v := by nlinarith only [mul_lt_mul_of_pos_left hv₁ hc, hc₁]
  have hplus : 0 < (1 - c) * (1 + v) := mul_pos (by linarith) (by linarith)
  have hminus : 0 < (1 + c) * (1 - v) := mul_pos (by linarith) (by linarith)
  change |(v - c) / (1 - c * v)| < 1 ∧ 0 < 1 - v * ((v - c) / (1 - c * v)) ∧
    ((v - c) / (1 - c * v) - v) / (1 - v * ((v - c) / (1 - c * v))) = -c ∧
    ∀ U : ℝ, 1 - v * U ≠ 0 → (U - v) / (1 - v * U) = -c →
      U = (v - c) / (1 - c * v)
  have hV : |(v - c) / (1 - c * v)| < 1 := by
    apply abs_lt.mpr
    constructor
    · apply (lt_div_iff₀ hd).2
      nlinarith only [hplus]
    · apply (div_lt_iff₀ hd).2
      nlinarith only [hminus]
  have hframe : 0 < 1 - v * ((v - c) / (1 - c * v)) := by
    have hprod : |v * ((v - c) / (1 - c * v))| < 1 := by
      rw [abs_mul]
      calc
        _ ≤ |v| * 1 := mul_le_mul_of_nonneg_left hV.le (abs_nonneg _)
        _ < 1 := by rwa [mul_one]
    linarith [(abs_lt.mp hprod).2]
  refine ⟨hV, hframe, ?_, ?_⟩
  · apply (div_eq_iff hframe.ne').2
    apply (mul_left_inj' hd.ne').mp
    rw [sub_mul, div_mul_cancel₀ _ hd.ne', mul_assoc, sub_mul, one_mul,
      mul_assoc v, div_mul_cancel₀ _ hd.ne']
    ring
  · intro U hU h
    apply (eq_div_iff hd.ne').2
    have hh := (div_eq_iff hU).1 h
    linear_combination hh

/-- The physical speed ratio separates into the sound and radial boost factors. -/
theorem incoming_radial_velocity_ratio {α v : ℝ} (hα : 0 < α) (hv : |v| < 1) :
    let c := (Real.sqrt (1 + 2 * α))⁻¹
    let V := incomingRadialVelocity α v
    (1 + V) / (1 - V) = (1 - c) / (1 + c) * ((1 + v) / (1 - v)) := by
  dsimp only
  set c := (Real.sqrt (1 + 2 * α))⁻¹
  obtain ⟨hc, hc₁⟩ := sound_speed_pos_lt_one hα
  have hv₁ := (abs_lt.mp hv).2
  have hd : 0 < 1 - c * v := by nlinarith only [mul_lt_mul_of_pos_left hv₁ hc, hc₁]
  change (1 + (v - c) / (1 - c * v)) / (1 - (v - c) / (1 - c * v)) = _
  have hp : 1 + (v - c) / (1 - c * v) = ((1 - c) * (1 + v)) / (1 - c * v) := by
    apply (eq_div_iff hd.ne').2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hm : 1 - (v - c) / (1 - c * v) = ((1 + c) * (1 - v)) / (1 - c * v) := by
    apply (eq_div_iff hd.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [hp, hm, div_div_div_cancel_right₀ hd.ne', mul_div_mul_comm]

/-- Rationalization with the actual parameter relation `k = 1 + 2 * α`. -/
theorem incoming_sound_factor_eq {α : ℝ} (hα : 0 < α) :
    let c := (Real.sqrt (1 + 2 * α))⁻¹
    2 * (1 - c) / (α * (1 + c)) = incomingSoundFactor α := by
  dsimp only [incomingSoundFactor]
  set b := Real.sqrt (1 + 2 * α)
  have hb : 1 < b := sound_root_gt_one hα
  have hb₀ : b ≠ 0 := by linarith
  have hb₁ : 1 + b ≠ 0 := by linarith
  have hc : 1 + b⁻¹ ≠ 0 := by
    have hp : 0 < b := by linarith
    linarith [inv_pos.mpr hp]
  have hs : b ^ 2 = 1 + 2 * α := Real.sq_sqrt (by linarith)
  field_simp [hα.ne', hb₀, hb₁, hc]
  linear_combination (2 * (1 + b)) * hs

/-- For positive `α` the sound factor lies strictly between zero and one,
with a loss from one of at most `α`. -/
theorem incoming_sound_factor_bounds {α : ℝ} (hα : 0 < α) :
    0 < incomingSoundFactor α ∧ incomingSoundFactor α < 1 ∧
      1 - incomingSoundFactor α ≤ α := by
  unfold incomingSoundFactor
  set b := Real.sqrt (1 + 2 * α)
  have hb : 1 < b := sound_root_gt_one hα
  have hp : 0 < 1 + b := by linarith
  have hp₂ := sq_pos_of_ne_zero hp.ne'
  have hs : b ^ 2 = 1 + 2 * α := Real.sq_sqrt (by linarith)
  refine ⟨div_pos (by norm_num) hp₂, (div_lt_iff₀ hp₂).2 ?_, ?_⟩
  · nlinarith only [hb, sq_nonneg (b - 1)]
  have he : 1 - 4 / (1 + b) ^ 2 =
      (b - 1) / (1 + b) * (1 + 2 / (1 + b)) := by
    field_simp [hp.ne']
    ring
  rw [he]
  have hf : (b - 1) / (1 + b) ≤ α / 2 := by
    have h := mul_nonneg hα.le (sub_nonneg.mpr hb.le)
    apply (div_le_iff₀ hp).2
    have hprod := sq_nonneg (b - 1)
    nlinarith only [h, hprod, hs]
  have hg : 1 + 2 / (1 + b) ≤ 2 := by
    have h : 2 / (1 + b) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  calc
    _ ≤ (α / 2) * 2 := mul_le_mul hf hg (by positivity) (by positivity)
    _ = α := by ring

/-- Implicit differentiation at fixed angle gives both null first jets of the
physical phase. Here `a` is the local inverse in the regular null coordinates. -/
theorem transverse_boost_graph_first_jets {α L T r : ℝ} {a G : ℝ × ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hq : 0 < T + r)
    (ha : DifferentiableAt ℝ a (nullPlaneCoords (α * L) T r))
    (hG : DifferentiableAt ℝ G (a (nullPlaneCoords (α * L) T r),
      (nullPlaneCoords (α * L) T r).2))
    (hw : phaseGraphSlope α G (a (nullPlaneCoords (α * L) T r),
      (nullPlaneCoords (α * L) T r).2) ≠ 0)
    (hgraph : ∀ᶠ z in 𝓝 (nullPlaneCoords (α * L) T r),
      a z + α * G (a z, z.2) = z.1) :
    let z := nullPlaneCoords (α * L) T r
    let w := phaseGraphSlope α G (a z, z.2)
    let R := 2 * fderiv ℝ G (a z, z.2) (0, 1)
    let aT := deriv (fun t => nullPlanePullback (α * L) a (-t) r) (-T)
    let aR := deriv (nullPlanePullback (α * L) a T) r
    w * (T + r) * (aT + aR) = R / L ∧
      w * (T + r) * (aT - aR) = 2 - α * z.2 * R := by
  dsimp only
  have hlam := (mul_pos hα hL).ne'
  have h₁ := fderiv_phase_graph_inverse_apply ha hG hw hgraph (1, 0)
  have h₂ := fderiv_phase_graph_inverse_apply ha hG hw hgraph (0, 1)
  have hzero : ((0, 0) : ℝ × ℝ) = 0 := rfl
  simp only [hzero, map_zero, mul_zero, sub_zero] at h₁
  simp only [zero_sub] at h₂
  have ht : deriv (fun t => nullPlanePullback (α * L) a (-t) r) (-T) =
      -deriv (fun t => nullPlanePullback (α * L) a t r) T := by
    simpa only [neg_neg] using
      (deriv_comp_neg (f := fun t => nullPlanePullback (α * L) a t r) (x := -T))
  rw [ht, deriv_nullPlanePullback_time hlam hq.ne' ha,
    deriv_nullPlanePullback_radius hlam hq.ne' ha, h₁, h₂]
  constructor
  · field_simp [hα.ne', hL.ne', hq.ne', hw]
    ring
  · change _ = 2 - α * ((T - r) / (α * L * (T + r))) *
      (2 * fderiv ℝ G (a (nullPlaneCoords (α * L) T r), (nullPlaneCoords (α * L) T r).2) (0, 1))
    field_simp [hα.ne', hL.ne', hq.ne', hw]
    ring

/-- Inserting the implicit first jets gives the exact physical speed ratio
used along a fixed-angle comparison curve. -/
theorem incoming_radial_velocity_ratio_of_graph_jets {α L q w R κ aT aR : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hR : 0 < R) (ht : |aR| < aT)
    (hplus : w * q * (aT + aR) = R / L)
    (hminus : w * q * (aT - aR) = 2 - α * κ * R) :
    let c := (Real.sqrt (1 + 2 * α))⁻¹
    let V := incomingRadialVelocity α (radialFrameVelocity aT aR)
    (1 + V) / (1 - V) = (1 - c) / (1 + c) * L * (2 / R - α * κ) := by
  dsimp only
  rw [incoming_radial_velocity_ratio hα (radial_frame_velocity_spec ht).1]
  have hT := (abs_nonneg aR).trans_lt ht
  have hq : w * q ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hplus
    exact (div_pos hR hL).ne' hplus.symm
  have hframe : (1 + radialFrameVelocity aT aR) / (1 - radialFrameVelocity aT aR) =
      (aT - aR) / (aT + aR) := by
    unfold radialFrameVelocity
    have hp : 1 + -aR / aT = (aT - aR) / aT := by
      apply (eq_div_iff hT.ne').2
      rw [add_mul, one_mul, div_mul_cancel₀ _ hT.ne']
      exact sub_eq_add_neg _ _ |>.symm
    have hm : 1 - -aR / aT = (aT + aR) / aT := by
      apply (eq_div_iff hT.ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hT.ne', sub_neg_eq_add]
    rw [hp, hm, div_div_div_cancel_right₀ hT.ne']
  rw [hframe, ← mul_div_mul_left (aT - aR) (aT + aR) hq, hminus, hplus]
  field_simp [hR.ne', hL.ne']

/-- Dividing the speed ratio by `α L` and subtracting from `κ` gives the
rationalized drift with the exact acoustic parameters. -/
theorem incoming_null_drift_eq_of_speed_ratio {α L R κ V : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hR : R ≠ 0)
    (hV : (1 + V) / (1 - V) =
      (1 - (Real.sqrt (1 + 2 * α))⁻¹) / (1 + (Real.sqrt (1 + 2 * α))⁻¹) *
        L * (2 / R - α * κ)) :
    κ - (1 + V) / (α * L * (1 - V)) = incomingNullDrift α R κ := by
  rw [mul_comm (α * L) (1 - V), div_mul_eq_div_div, hV, incomingNullDrift,
    ← incoming_sound_factor_eq hα]
  have hc := (sound_speed_pos_lt_one hα).1
  set c := (Real.sqrt (1 + 2 * α))⁻¹
  have hc' : 1 + c ≠ 0 := by linarith
  field_simp [hα.ne', hL.ne', hR, hc']

/-- The phase change denominator factors into the positive incoming sound
factor correction and the first-jet factor `1 - α R κ / 2`. -/
theorem incoming_phase_drift_denominator {α R κ : ℝ} (hR : R ≠ 0) :
    1 - α * R * incomingNullDrift α R κ / 2 =
      (1 - α * R * κ / 2) * (1 + α * incomingSoundFactor α / 2) := by
  unfold incomingNullDrift
  field_simp [hR]
  ring

/-- The nondegenerate radial first jet ensures a positive phase change denominator. -/
theorem incoming_phase_drift_denominator_pos {α R κ : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hjet : α * R * κ < 2) :
    0 < 1 - α * R * incomingNullDrift α R κ / 2 := by
  rw [incoming_phase_drift_denominator hR.ne']
  have hc := (incoming_sound_factor_bounds hα).1
  exact mul_pos (by linarith) (by nlinarith [mul_pos hα hc])

/-- At the lower endpoint the drift in phase time is strictly negative. -/
theorem incoming_phase_drift_at_zero_neg {α R w : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hw : 0 < w) :
    incomingPhaseDrift α R 0 w < 0 := by
  have hden := incoming_phase_drift_denominator_pos hα hR (κ := 0)
    (by simp only [mul_zero, Nat.ofNat_pos])
  have hc := (incoming_sound_factor_bounds hα).1
  unfold incomingPhaseDrift
  apply div_neg_of_neg_of_pos _ hden
  apply mul_neg_of_pos_of_neg hw
  simpa only [incomingNullDrift, mul_zero, zero_div, sub_zero, zero_sub, neg_lt_zero] using
    mul_pos hc (one_div_pos.mpr hR)

/-- The exact upper endpoint threshold. In particular `1 ≤ K * R` suffices
for strictly positive outgoing drift at `K`. -/
theorem incoming_phase_drift_at_upper_pos_iff {α R K w : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hw : 0 < w) (hjet : α * R * K < 2) :
    0 < incomingPhaseDrift α R K w ↔
      incomingSoundFactor α / (1 + α * incomingSoundFactor α / 2) < K * R := by
  have hden := incoming_phase_drift_denominator_pos hα hR hjet
  have hc := (incoming_sound_factor_bounds hα).1
  have hcden : 0 < 1 + α * incomingSoundFactor α / 2 := by
    linarith [mul_pos hα hc]
  unfold incomingPhaseDrift
  rw [lt_div_iff₀ hden, zero_mul, mul_pos_iff_of_pos_left hw, div_lt_iff₀ hcden, ←
    mul_lt_mul_iff_left₀ hR, zero_mul, mul_comm (incomingNullDrift α R K) R, incomingNullDrift]
  have hcancel : R * (1 / R - α * K / 2) = 1 - R * (α * K / 2) := by
    rw [mul_sub, mul_one_div_cancel hR.ne']
  rw [mul_sub, ← mul_assoc, mul_comm R (incomingSoundFactor α), mul_assoc, hcancel]
  constructor <;> intro h <;> nlinarith only [h]

/-- At an upper endpoint with `K * R ≥ 1`, the exact drift is strictly positive. -/
theorem incoming_phase_drift_at_upper_pos {α R K w : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hw : 0 < w) (hjet : α * R * K < 2)
    (hK : 1 ≤ K * R) : 0 < incomingPhaseDrift α R K w := by
  obtain ⟨hc, hc₁, _⟩ := incoming_sound_factor_bounds hα
  have hprod := mul_pos hα hc
  have hp : 0 < 1 + α * incomingSoundFactor α / 2 := by linarith
  apply (incoming_phase_drift_at_upper_pos_iff hα hR hw hjet).2
  apply lt_of_lt_of_le _ hK
  apply (div_lt_iff₀ hp).2
  linarith

/-- The exact logarithmic drift exceeds `κ - 1 / R` by at most
`α * (1 / R + κ / 2)` on the nonnegative radial interval. -/
theorem incoming_null_drift_error {α R κ : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hκ : 0 ≤ κ) :
    0 ≤ incomingNullDrift α R κ - (κ - 1 / R) ∧
      incomingNullDrift α R κ - (κ - 1 / R) ≤ α * (1 / R + κ / 2) := by
  obtain ⟨hc, hc₁, hcα⟩ := incoming_sound_factor_bounds hα
  have he : incomingNullDrift α R κ - (κ - 1 / R) =
      (1 - incomingSoundFactor α) * (1 / R) + incomingSoundFactor α * (α * κ / 2) := by
    unfold incomingNullDrift
    ring
  rw [he]
  have hk : 0 ≤ α * κ / 2 := by positivity
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) (one_div_pos.mpr hR).le)
      (mul_nonneg hc.le hk)
  · have h₁ := mul_le_mul_of_nonneg_right hcα (one_div_pos.mpr hR).le
    have h₂ := mul_le_mul_of_nonneg_right hc₁.le hk
    linarith only [h₁, h₂]

/-- Differentiating the regular null coordinates along a physical curve
with `dr/dt = V`, allowing an arbitrary differentiable curve parameter. -/
theorem hasDerivAt_transverse_null_coords {α L V x τ : ℝ} {t r : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hV : V < 1) (hq : 0 < -t x + r x)
    (ht : HasDerivAt t τ x) (hr : HasDerivAt r (τ * V) x) :
    let z := fun y => nullPlaneCoords (α * L) (-t y) (r y)
    let s' := τ * (1 - V) / (-t x + r x)
    HasDerivAt (fun y => (z y).1) s' x ∧
      HasDerivAt (fun y => (z y).2)
        (s' * ((z x).2 - (1 + V) / (α * L * (1 - V)))) x := by
  dsimp only
  have hsum : HasDerivAt (fun y => -t y + r y) (-τ + τ * V) x := ht.fun_neg.add hr
  have hs := (hsum.log hq.ne').fun_neg
  have hsum' : -(-τ + τ * V) / (-t x + r x) = τ * (1 - V) / (-t x + r x) := by ring
  rw [← neg_div, hsum'] at hs
  refine ⟨hs, ?_⟩
  have hden := hsum.const_mul (α * L)
  have hnum : HasDerivAt (fun y => -t y - r y) (-τ - τ * V) x := ht.fun_neg.sub hr
  have hk := hnum.div hden (mul_ne_zero (mul_pos hα hL).ne' hq.ne')
  convert hk using 1
  · rfl
  change τ * (1 - V) / (-t x + r x) *
      ((-t x - r x) / (α * L * (-t x + r x)) - (1 + V) / (α * L * (1 - V))) = _
  field_simp [hα.ne', hL.ne', hq.ne', (sub_pos.mpr hV).ne']
  ring

/-- The logarithmic and radial derivatives along the incoming curve have
the exact ratio given by the rationalized null drift. -/
theorem hasDerivAt_incoming_null_coords {α L R V x τ : ℝ} {t r : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hR : 0 < R) (hV : V < 1) (hq : 0 < -t x + r x)
    (ht : HasDerivAt t τ x) (hr : HasDerivAt r (τ * V) x)
    (hratio : (1 + V) / (1 - V) =
      (1 - (Real.sqrt (1 + 2 * α))⁻¹) / (1 + (Real.sqrt (1 + 2 * α))⁻¹) *
        L * (2 / R - α * (nullPlaneCoords (α * L) (-t x) (r x)).2)) :
    let z := fun y => nullPlaneCoords (α * L) (-t y) (r y)
    let s' := τ * (1 - V) / (-t x + r x)
    HasDerivAt (fun y => (z y).1) s' x ∧
      HasDerivAt (fun y => (z y).2) (s' * incomingNullDrift α R (z x).2) x := by
  simpa only [incoming_null_drift_eq_of_speed_ratio hα hL hR.ne' hratio] using
    hasDerivAt_transverse_null_coords hα hL hV hq ht hr

/-- Changing from logarithmic time to phase time along an actual differentiable
graph curve. The hypotheses are the graph equation and the two logarithmic
first derivatives. The chain rule yields both phase-time identities. -/
theorem incoming_phase_drift_of_curve {α x A s' : ℝ} {a s κ : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hα : 0 < α) (hA : A ≠ 0) (ha : HasDerivAt a A x)
    (hG : DifferentiableAt ℝ G (a x, κ x))
    (hR : 0 < 2 * fderiv ℝ G (a x, κ x) (0, 1))
    (hjet : α * (2 * fderiv ℝ G (a x, κ x) (0, 1)) * κ x < 2)
    (hs : HasDerivAt s s' x)
    (hκ : HasDerivAt κ
      (s' * incomingNullDrift α (2 * fderiv ℝ G (a x, κ x) (0, 1)) (κ x)) x)
    (hgraph : ∀ᶠ y in 𝓝 x, s y = a y + α * G (a y, κ y)) :
    let R := 2 * fderiv ℝ G (a x, κ x) (0, 1)
    let w := phaseGraphSlope α G (a x, κ x)
    deriv κ x / A = incomingPhaseDrift α R (κ x) w ∧
      s' / A = w + α * R / 2 * incomingPhaseDrift α R (κ x) w := by
  dsimp only
  set dG := fderiv ℝ G (a x, κ x)
  set R := 2 * dG (0, 1)
  set w := phaseGraphSlope α G (a x, κ x)
  set D := incomingNullDrift α R (κ x)
  have hd := incoming_phase_drift_denominator_pos hα hR hjet
  have hG' := hG.hasFDerivAt.comp_hasDerivAt x (ha.prodMk hκ)
  have hcomp := (ha.add (hG'.const_mul α)).congr_of_eventuallyEq hgraph
  have hchain : s' = A + α * dG (A, s' * D) := hs.unique hcomp
  have hsplit : (A, s' * D) = A • ((1, 0) : ℝ × ℝ) + (s' * D) • ((0, 1) : ℝ × ℝ) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hchain
  have hw : w = 1 + α * dG (1, 0) := rfl
  have he : s' * (1 - α * R * D / 2) = w * A := by
    rw [hw]
    dsimp only [R]
    linear_combination hchain
  have hsa : s' / A = w / (1 - α * R * D / 2) := by
    exact (div_eq_div_iff hA hd.ne').2 he
  rw [hκ.deriv, incomingPhaseDrift]
  change s' * D / A = w * D / (1 - α * R * D / 2) ∧
    s' / A = w + α * R / 2 * (w * D / (1 - α * R * D / 2))
  rw [mul_div_right_comm, hsa, div_mul_eq_mul_div]
  refine ⟨rfl, ?_⟩
  apply (div_eq_iff hd.ne').2
  rw [add_mul, mul_assoc (α * R / 2), div_mul_cancel₀ _ hd.ne']
  ring


/-- An explicit phase-time perturbation bound with the exact denominator.
Here `Ga` is the first graph derivative at fixed radius, so `w = 1 + α * Ga`. -/
theorem incoming_phase_drift_error {α R κ Ga : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hκ : 0 ≤ κ) (hjet : α * R * κ < 2) :
    let D := incomingNullDrift α R κ
    |incomingPhaseDrift α R κ (1 + α * Ga) - (κ - 1 / R)| ≤
      α * (1 / R + κ / 2 + |D| * (|Ga| + R * |D| / 2) / (1 - α * R * D / 2)) := by
  dsimp only
  set D := incomingNullDrift α R κ
  have hd : 0 < 1 - α * R * D / 2 := incoming_phase_drift_denominator_pos hα hR hjet
  have ⟨he₀, he₁⟩ := incoming_null_drift_error hα hR hκ
  have hdiff : incomingPhaseDrift α R κ (1 + α * Ga) - D =
      α * D * (Ga + R * D / 2) / (1 - α * R * D / 2) := by
    unfold incomingPhaseDrift
    change (1 + α * Ga) * D / (1 - α * R * D / 2) - D = _
    apply (eq_div_iff hd.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have htemp : |Ga + R * D / 2| ≤ |Ga| + R * |D| / 2 := by
    calc
      _ ≤ |Ga| + |R * D / 2| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_mul, abs_of_pos hR, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = |(incomingPhaseDrift α R κ (1 + α * Ga) - D) + (D - (κ - 1 / R))| := by
      rw [sub_add_sub_cancel]
    _ ≤ |incomingPhaseDrift α R κ (1 + α * Ga) - D| + |D - (κ - 1 / R)| :=
      abs_add_le _ _
    _ ≤ α * |D| * (|Ga| + R * |D| / 2) / (1 - α * R * D / 2) +
        α * (1 / R + κ / 2) := by
      rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hd, abs_of_nonneg he₀]
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htemp (by positivity)) hd.le) he₁
    _ = _ := by ring

/-- The comparison curve in physical time has the exact logarithmic drift.
The two null first jets and the speed ratio follow from the inverse phase
and its graph. -/
theorem transverse_boost_curve_first_derivatives {α L x : ℝ} {a G : ℝ × ℝ → ℝ}
    {r : ℝ → ℝ} (hα : 0 < α) (hL : 0 < L) (hq : 0 < -x + r x)
    (ha : DifferentiableAt ℝ a (nullPlaneCoords (α * L) (-x) (r x)))
    (hG : DifferentiableAt ℝ G (a (nullPlaneCoords (α * L) (-x) (r x)),
      (nullPlaneCoords (α * L) (-x) (r x)).2))
    (hw : 0 < phaseGraphSlope α G (a (nullPlaneCoords (α * L) (-x) (r x)),
      (nullPlaneCoords (α * L) (-x) (r x)).2))
    (hgraph : ∀ᶠ z in 𝓝 (nullPlaneCoords (α * L) (-x) (r x)),
      a z + α * G (a z, z.2) = z.1)
    (ht : |deriv (nullPlanePullback (α * L) a (-x)) (r x)| <
      deriv (fun t => nullPlanePullback (α * L) a (-t) (r x)) x)
    (hr : HasDerivAt r (incomingRadialVelocity α (radialFrameVelocity
      (deriv (fun t => nullPlanePullback (α * L) a (-t) (r x)) x)
      (deriv (nullPlanePullback (α * L) a (-x)) (r x)))) x) :
    let z := fun y => nullPlaneCoords (α * L) (-y) (r y)
    let V := deriv r x
    let R := 2 * fderiv ℝ G (a (z x), (z x).2) (0, 1)
    let w := phaseGraphSlope α G (a (z x), (z x).2)
    let D := incomingNullDrift α R (z x).2
    let s' := (1 - V) / (-x + r x)
    HasDerivAt (fun y => (z y).1) s' x ∧
      HasDerivAt (fun y => (z y).2) (s' * D) x ∧
      HasDerivAt (fun y => a (z y)) (s' * (1 - α * R * D / 2) / w) x ∧
      0 < s' * (1 - α * R * D / 2) / w := by
  dsimp only
  rw [hr.deriv]
  set z := fun y => nullPlaneCoords (α * L) (-y) (r y)
  let aT := deriv (fun t => nullPlanePullback (α * L) a (-t) (r x)) x
  let aR := deriv (nullPlanePullback (α * L) a (-x)) (r x)
  let V := incomingRadialVelocity α (radialFrameVelocity aT aR)
  change |aR| < aT at ht
  change HasDerivAt r V x at hr
  set R := 2 * fderiv ℝ G (a (z x), (z x).2) (0, 1)
  set w := phaseGraphSlope α G (a (z x), (z x).2)
  set D := incomingNullDrift α R (z x).2
  set s' := (1 - V) / (-x + r x)
  have hjet := transverse_boost_graph_first_jets hα hL hq ha hG hw.ne' hgraph
  dsimp only at hjet
  rw [neg_neg] at hjet
  change w * (-x + r x) * (aT + aR) = R / L ∧
    w * (-x + r x) * (aT - aR) = 2 - α * (z x).2 * R at hjet
  have hsum : 0 < aT + aR := by linarith [(abs_lt.mp ht).1]
  have hsub : 0 < aT - aR := by linarith [(abs_lt.mp ht).2]
  have hwq := mul_pos hw hq
  have hRp : 0 < R / L := by
    rw [← hjet.1]
    exact mul_pos hwq hsum
  have hR : 0 < R := (div_pos_iff_of_pos_right hL).1 hRp
  have hRp' : 0 < 2 - α * (z x).2 * R := by
    rw [← hjet.2]
    exact mul_pos hwq hsub
  have hjet' : α * R * (z x).2 < 2 := by nlinarith only [hRp']
  have hV := (abs_lt.mp (incoming_radial_velocity_spec hα (radial_frame_velocity_spec ht).1).1).2
  have hratio := incoming_radial_velocity_ratio_of_graph_jets hα hL hR ht hjet.1 hjet.2
  have hr' : HasDerivAt r (1 * V) x := by rw [one_mul]; exact hr
  have ⟨hs, hk⟩ := hasDerivAt_incoming_null_coords hα hL hR hV hq
    (hasDerivAt_id' x) hr' hratio
  simp only [one_mul] at hs hk
  have haz := ha.hasFDerivAt.comp_hasDerivAt x (hs.prodMk hk)
  have hd := fderiv_phase_graph_inverse_apply ha hG hw.ne' hgraph (s', s' * D)
  change HasDerivAt (fun y => a (z y)) (fderiv ℝ a (z x) (s', s' * D)) x at haz
  rw [hd] at haz
  have hsplit : ((0, s' * D) : ℝ × ℝ) = (s' * D) • ((0, 1) : ℝ × ℝ) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
  rw [hsplit, map_smul, smul_eq_mul] at haz
  have he : s' - α * (s' * D * fderiv ℝ G (a (z x), (z x).2) (0, 1)) =
      s' * (1 - α * R * D / 2) := by
    dsimp only [R]
    ring
  rw [he] at haz
  exact ⟨hs, hk, haz, div_pos (mul_pos (div_pos (sub_pos.mpr hV) hq)
    (incoming_phase_drift_denominator_pos hα hR hjet')) hw⟩


private theorem hasDerivAt_transverse_reparam {f p u : ℝ → ℝ} {x f' p' : ℝ}
    (hf : HasDerivAt f f' x) (hp : HasDerivAt p p' x) (hn : p' ≠ 0)
    (hu : ContinuousAt u (p x)) (hux : u (p x) = x)
    (hinv : ∀ᶠ y in 𝓝 (p x), p (u y) = y) :
    HasDerivAt (fun y => f (u y)) (f' / p') (p x) := by
  have hu' := (hux.symm ▸ hp).of_local_left_inverse hu hn hinv
  simpa only [div_eq_mul_inv] using (hux.symm ▸ hf).comp (p x) hu'

/-- Along the comparison curve reparametrized by a local inverse of
`s = -log (T + r)`, the radial derivative is the exact logarithmic drift. -/
theorem hasDerivAt_incoming_null_reparam {α R x s' : ℝ} {s κ u : ℝ → ℝ}
    (hs : HasDerivAt s s' x) (hn : s' ≠ 0)
    (hκ : HasDerivAt κ (s' * incomingNullDrift α R (κ x)) x)
    (hu : ContinuousAt u (s x)) (hux : u (s x) = x)
    (hinv : ∀ᶠ y in 𝓝 (s x), s (u y) = y) :
    HasDerivAt (fun y => κ (u y)) (incomingNullDrift α R (κ x)) (s x) := by
  rw [← mul_div_cancel_left₀ (incomingNullDrift α R (κ x)) hn]
  exact hasDerivAt_transverse_reparam hκ hs hn hu hux hinv

/-- Along the comparison curve reparametrized by a local inverse of the phase,
the radial and logarithmic derivatives have the two exact phase-time values. -/
theorem hasDerivAt_incoming_phase_reparam {α x A s' : ℝ} {a s κ u : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hα : 0 < α) (hA : A ≠ 0) (ha : HasDerivAt a A x)
    (hG : DifferentiableAt ℝ G (a x, κ x))
    (hR : 0 < 2 * fderiv ℝ G (a x, κ x) (0, 1))
    (hjet : α * (2 * fderiv ℝ G (a x, κ x) (0, 1)) * κ x < 2)
    (hs : HasDerivAt s s' x)
    (hκ : HasDerivAt κ
      (s' * incomingNullDrift α (2 * fderiv ℝ G (a x, κ x) (0, 1)) (κ x)) x)
    (hgraph : ∀ᶠ y in 𝓝 x, s y = a y + α * G (a y, κ y))
    (hu : ContinuousAt u (a x)) (hux : u (a x) = x)
    (hinv : ∀ᶠ y in 𝓝 (a x), a (u y) = y) :
    let R := 2 * fderiv ℝ G (a x, κ x) (0, 1)
    let w := phaseGraphSlope α G (a x, κ x)
    HasDerivAt (fun y => κ (u y)) (incomingPhaseDrift α R (κ x) w) (a x) ∧
      HasDerivAt (fun y => s (u y))
        (w + α * R / 2 * incomingPhaseDrift α R (κ x) w) (a x) := by
  obtain ⟨hK, hS⟩ := incoming_phase_drift_of_curve hα hA ha hG hR hjet hs hκ hgraph
  dsimp only
  constructor
  · rw [← hK, hκ.deriv]
    exact hasDerivAt_transverse_reparam hκ ha hA hu hux hinv
  · rw [← hS]
    exact hasDerivAt_transverse_reparam hs ha hA hu hux hinv

end NLW
