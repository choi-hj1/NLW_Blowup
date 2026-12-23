module

public import NLW.Scalar.PositiveFrequencySystem
public import NLW.Scalar.FreeFrequency
public import NLW.Scalar.AdjointPair
public import NLW.Scalar.AdjointEnergy
public import NLW.Angular.MultiplierCommutator
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.AdjointCarrierBounds
import NLW.Scalar.AdjointSecondPair
import NLW.Scalar.WeightedFourierPhysical
import NLW.Scalar.WeylCompactLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tightness of the high velocity

The spatial complement of the actual high velocity is small in the saturated
carrier energy. Its Fourier restriction to any fixed bounded ball eventually
vanishes as the semiclassical scale shrinks.
-/

public section

namespace NLW

open MeasureTheory Filter Set
open scoped ENNReal NNReal SchwartzMap Topology FourierTransform ContDiff

local notation "S" => 𝓢(Space, ℂ)
local notation "J" => japaneseBracket
local notation:max "N₂ " f:arg => lpNorm f 2 (volume : Measure Space)

private theorem highVelocity_multiplier_growth {χ : ℝ → ℝ}
    (hχ : χ.HasTemperateGrowth) (H : ℝ) :
    (fun x : Space ↦ (carrierP χ H x : ℂ)).HasTemperateGrowth := by
  have hJ : (fun x : Space ↦ J x).HasTemperateGrowth := by
    simp only [japaneseBracket, Real.sqrt_eq_rpow]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  exact Complex.hasTemperateGrowth_ofReal.comp
    (hχ.comp ((Function.HasTemperateGrowth.const H).mul hJ))

/-- Apply the actual high multiplier to a physical drift-velocity slice. -/
@[expose] noncomputable def highVelocitySlice (χ : ℝ → ℝ) (H : ℝ) (v : S) : S :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun x : Space ↦ (carrierP χ H x : ℂ)) (𝓕 v))

/-- A vanishing physical slice has zero high velocity at every scale. -/
@[simp] theorem highVelocitySlice_zero (χ : ℝ → ℝ) (H : ℝ) :
    highVelocitySlice χ H 0 = 0 := by
  rw [highVelocitySlice, FourierTransform.fourier_zero, map_zero, FourierTransform.fourierInv_zero]

/-- The physical high velocity has the expected Fourier representative. -/
theorem fourier_highVelocitySlice {χ : ℝ → ℝ} (hχ : χ.HasTemperateGrowth) (H : ℝ) (v : S)
    (x : Space) :
    (𝓕 (highVelocitySlice χ H v) : S) x = carrierP χ H x • (𝓕 v : S) x := by
  rw [highVelocitySlice, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (highVelocity_multiplier_growth hχ H), Complex.real_smul, smul_eq_mul]

private theorem highVelocity_cutoff_increment {χ : ℝ → ℝ} {L : ℝ≥0} {H : ℝ}
    (hχ : LipschitzWith L χ) (hH : 0 ≤ H) (x z : Space) :
    |carrierP χ H x - carrierP χ H (x - z)| ≤ ((L : ℝ) * H) * ‖z‖ := by
  have h := hχ.dist_le_mul (H * J x) (H * J (x - z))
  have hz := abs_japaneseBracket_add_sub_le (x - z) z
  rw [sub_add_cancel] at hz
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hH] at h
  exact h.trans (by rw [mul_assoc]; gcongr)

private theorem highVelocity_low_shift_bound {χ : ℝ → ℝ} {a H : ℝ}
    (ha : 0 < a) (hH : 0 < H) (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t, t ≤ a → χ t = 0) (x z : Space)
    (hy : H * J (x - z) ≤ a / 2) :
    |carrierP χ H x - carrierP χ H (x - z)| ≤ H ^ 2 / (a / 2) ^ 2 * ‖z‖ ^ 2 := by
  have hyz : carrierP χ H (x - z) = 0 := hzero _ (hy.trans (by linarith))
  by_cases hx : carrierP χ H x = 0
  · rw [hx, hyz, sub_self, abs_zero]
    positivity
  have hout : a / 2 + a / 2 ≤ H * J x := by
    rw [add_halves]
    exact (lt_of_not_ge fun h ↦ hx (hzero _ h)).le
  have hz := high_cutoff_shift_separation hH x z hout hy
  have hgap : a / 2 ≤ H * ‖z‖ := by
    simpa only [mul_comm H ‖z‖] using (div_le_iff₀ hH).mp hz
  rw [hyz, sub_zero, carrierP, abs_of_nonneg (hχb _).1]
  calc
    _ ≤ 1 := (hχb _).2
    _ ≤ (H * ‖z‖) ^ 2 / (a / 2) ^ 2 := by
      apply (le_div_iff₀ (by positivity)).2
      rw [one_mul]
      exact pow_le_pow_left₀ (by positivity) hgap 2
    _ = _ := by ring

private theorem lpNorm_fourier_velocity (v : S) : N₂ (⇑(𝓕 v : S)) = N₂ (⇑v) := by
  simpa only [SchwartzMap.norm_toLp, toReal_eLpNorm] using SchwartzMap.norm_fourier_toL2_eq v

private theorem integrable_highVelocity_shift (u v : S) (x : Space) :
    Integrable (fun z ↦ u z * v (x - z)) := by
  refine (u.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 v)).mono'
    ((u.continuous.mul (v.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ v (x - z)) (norm_nonneg _)

/-- On a slice where the bump equals one on the velocity support, the Fourier
transform of the physical leakage is the exact cutoff commutator. -/
theorem fourier_highVelocitySlice_spatial_complement {χ : ℝ → ℝ}
    (hχ : χ.HasTemperateGrowth) (H : ℝ) (κ v : S) (hκ : ∀ y, κ y * v y = v y)
    (x : Space) :
    𝓕 (fun y ↦ (1 - κ y) * highVelocitySlice χ H v y) x =
      ∫ z, (𝓕 κ : S) z * ((carrierP χ H x : ℂ) - carrierP χ H (x - z)) *
        (𝓕 v : S) (x - z) := by
  let u := highVelocitySlice χ H v
  let p := SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) u
  have hp (y : Space) : p y = κ y * u y := by
    exact SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth u y
  have hprod (f : S) : (∫ z, (𝓕 κ : S) z * (𝓕 f : S) (x - z)) =
      𝓕 (fun y ↦ κ y * f y) x := by
    simp_rw [SchwartzMap.fourier_coe]
    exact weylFourierOp_fourier_spatial_cutoff κ f x
  have hv : (∫ z, (𝓕 κ : S) z * (𝓕 v : S) (x - z)) = (𝓕 v : S) x := by
    rw [hprod, funext hκ, SchwartzMap.fourier_coe]
  have hsplit : (fun y ↦ (1 - κ y) * u y) = ((u - p : S) : Space → ℂ) := by
    funext y
    simp only [sub_apply, hp, sub_mul, one_mul]
  change 𝓕 (fun y ↦ (1 - κ y) * u y) x = _
  rw [hsplit, ← SchwartzMap.fourier_coe, FourierTransform.fourier_sub, sub_apply,
    fourier_highVelocitySlice hχ, Complex.real_smul]
  have hpF : (𝓕 p : S) x = ∫ z, (𝓕 κ : S) z * (𝓕 u : S) (x - z) := by
    rw [hprod, SchwartzMap.fourier_coe, funext hp]
  rw [hpF, ← hv, ← integral_const_mul,
    ← integral_sub ((integrable_highVelocity_shift (𝓕 κ) (𝓕 v) x).const_mul _)
      (integrable_highVelocity_shift (𝓕 κ) (𝓕 u) x)]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [show (𝓕 u : S) (x - z) = _ from fourier_highVelocitySlice hχ H v (x - z),
    Complex.real_smul]
  ring

/-- The absolute first and second shift moments of a spatial bump give a
uniform bound for leakage of the high velocity. -/
@[expose] noncomputable def highVelocityLeakageConstant (L a : ℝ) (κ : S) : ℝ :=
  (L * (Real.sqrt 2 / min 1 (a / 4))) * (∫ z, ‖z‖ * ‖(𝓕 κ : S) z‖) +
    (Real.sqrt 2 / (a / 2) ^ 2) * (∫ z, ‖z‖ ^ 2 * ‖(𝓕 κ : S) z‖)

private theorem highVelocityLeakageConstant_nonneg {L a : ℝ} (hL : 0 ≤ L) (ha : 0 < a)
    (κ : S) : 0 ≤ highVelocityLeakageConstant L a κ := by
  have h₁ : 0 ≤ ∫ z, ‖z‖ * ‖(𝓕 κ : S) z‖ := integral_nonneg fun _ ↦ by positivity
  have h₂ : 0 ≤ ∫ z, ‖z‖ ^ 2 * ‖(𝓕 κ : S) z‖ := integral_nonneg fun _ ↦ by positivity
  unfold highVelocityLeakageConstant
  positivity

/-- The complement of the plateau on a single slice costs one power of the
scale times the saturated velocity energy. -/
theorem lpNorm_highVelocitySlice_spatial_complement_le {χ : ℝ → ℝ} {L : ℝ≥0} {H a : ℝ}
    (hχg : χ.HasTemperateGrowth) (hχ : LipschitzWith L χ)
    (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hzero : ∀ t, t ≤ a → χ t = 0)
    (ha : 0 < a) (hH : 0 < H) (hH₁ : H ≤ 1) (κ v : S)
    (hκ : ∀ y, κ y * v y = v y)
    (hv : MemLp (fun x ↦ carrierR H x • (𝓕 v : S) x) 2 volume) :
    MemLp (fun y ↦ (1 - κ y) * highVelocitySlice χ H v y) 2 volume ∧
      N₂ (fun y ↦ (1 - κ y) * highVelocitySlice χ H v y) ≤
        (H * highVelocityLeakageConstant L a κ) * N₂ (fun x ↦ carrierR H x • (𝓕 v : S) x) := by
  let u := highVelocitySlice χ H v
  let f := u - SchwartzMap.smulLeftCLM ℂ (κ : Space → ℂ) u
  have hf (y : Space) : f y = (1 - κ y) * u y := by
    simp only [f, sub_apply, SchwartzMap.smulLeftCLM_apply_apply κ.hasTemperateGrowth,
      smul_eq_mul, sub_mul, one_mul]
  let V : S := 𝓕 v
  let q (x z : Space) := (𝓕 κ : S) z *
    ((carrierP χ H x : ℂ) - carrierP χ H (x - z))
  let wider (t : ℝ) : ℝ := if a / 2 ≤ t then 1 else 0
  let high (x : Space) := carrierP wider H x • V x
  let low (x : Space) := H • V x
  let K (x z : Space) := q x z * V (x - z)
  let Kh (x z : Space) := q x z * high (x - z)
  let Kl (x z : Space) := if a / 2 ≤ H * J (x - z) then 0 else K x z
  let W₁ (z : Space) := ‖z‖ * ‖(𝓕 κ : S) z‖
  let W₂ (z : Space) := ‖z‖ ^ 2 * ‖(𝓕 κ : S) z‖
  have hwm : Measurable wider :=
    measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const
  have hw₁ (t : ℝ) : |wider t| ≤ 1 := by
    by_cases ht : a / 2 ≤ t <;> simp [wider, ht]
  have hw₀ (t : ℝ) (ht : t ≤ a / 4) : wider t = 0 :=
    ite_eq_right (by linarith)
  obtain ⟨hh, hhn⟩ := memLp_high_carrierP_velocity hH.le (show 0 < a / 4 by positivity)
    hwm V.continuous.measurable hw₁ hw₀ hv
  have hl : MemLp low 2 volume := (V.memLp 2 (by norm_num) volume).const_smul H
  have hlb (y : Space) :
      ‖low y‖ ≤ ‖Real.sqrt 2 • (carrierR H y • V y)‖ := by
    have hHR : H ≤ Real.sqrt 2 * carrierR H y := by
      refine (le_min hH₁ ?_).trans (carrierR_compare hH.le y).1
      exact le_mul_of_one_le_right hH.le (one_le_japaneseBracket y)
    have hr : 0 ≤ carrierR H y := mul_nonneg hH.le (carrierQ_pos_le_bracket H y).1.le
    simp only [low, norm_smul, Real.norm_of_nonneg hH.le, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hHR (norm_nonneg _)
  have hln : N₂ low ≤ Real.sqrt 2 * N₂ (fun x ↦ carrierR H x • V x) := by
    have hm := hv.const_smul (Real.sqrt 2)
    have hn := lpNorm_mono_real hm.norm hlb
    rw [lpNorm_norm hm.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn
  have hP : Continuous (fun x : Space ↦ (carrierP χ H x : ℂ)) :=
    (highVelocity_multiplier_growth hχg H).1.continuous
  have hsub : Continuous (fun p : Space × Space ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hq : Continuous (Function.uncurry q) :=
    ((𝓕 κ : S).continuous.comp continuous_snd).mul
      ((hP.comp continuous_fst).sub (hP.comp hsub))
  have hKm : Measurable (Function.uncurry K) :=
    hq.measurable.mul ((V.continuous.comp hsub).measurable)
  have hhm : Measurable high :=
    (hwm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul H)).smul
      V.continuous.measurable
  have hKhm : Measurable (Function.uncurry Kh) := hq.measurable.mul (hhm.comp hsub.measurable)
  have hKlm : Measurable (Function.uncurry Kl) := measurable_const.ite
    (measurableSet_le measurable_const
      ((lipschitzWith_japaneseBracket.continuous.comp hsub).measurable.const_mul H)) hKm
  have hKh (x z : Space) : ‖Kh x z‖ ≤ ((L : ℝ) * H * W₁ z) * ‖high (x - z)‖ := by
    simp only [Kh, q, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    rw [show (L : ℝ) * H * W₁ z = ‖(𝓕 κ : S) z‖ * ((L : ℝ) * H * ‖z‖) from
      by dsimp only [W₁]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (highVelocity_cutoff_increment hχ hH.le x z) (norm_nonneg _)) (norm_nonneg _)
  have hKl (x z : Space) : ‖Kl x z‖ ≤ (H / (a / 2) ^ 2 * W₂ z) * ‖low (x - z)‖ := by
    by_cases hz : a / 2 ≤ H * J (x - z)
    · simp only [Kl, ite_eq_left hz, norm_zero]
      dsimp only [W₂]
      positivity
    · simp only [Kl, ite_eq_right hz, K, q, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
        low, norm_smul, Real.norm_of_nonneg hH.le]
      calc
        _ ≤ ‖(𝓕 κ : S) z‖ * (H ^ 2 / (a / 2) ^ 2 * ‖z‖ ^ 2) * ‖V (x - z)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (highVelocity_low_shift_bound ha hH hχb hzero x z (le_of_not_ge hz)) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by dsimp only [W₂]; ring
  have hW₁ : Integrable W₁ := by
    simpa only [W₁, pow_one] using (𝓕 κ : S).integrable_pow_mul volume 1
  have hW₂ : Integrable W₂ := (𝓕 κ : S).integrable_pow_mul volume 2
  obtain ⟨hi₁, hm₁, hn₁⟩ := memLp_integral_of_norm_le_shift hKhm.aestronglyMeasurable
    (hW₁.const_mul ((L : ℝ) * H)) (.of_forall fun z ↦ by dsimp only [W₁]; positivity) hh
    (.of_forall fun x ↦ .of_forall (hKh x))
  obtain ⟨hi₂, hm₂, hn₂⟩ := memLp_integral_of_norm_le_shift hKlm.aestronglyMeasurable
    (hW₂.const_mul (H / (a / 2) ^ 2)) (.of_forall fun z ↦ by dsimp only [W₂]; positivity) hl
    (.of_forall fun x ↦ .of_forall (hKl x))
  have he : (⇑(𝓕 f : S)) =ᵐ[volume]
      (fun x ↦ ∫ z, Kh x z) + (fun x ↦ ∫ z, Kl x z) := by
    filter_upwards [hi₁, hi₂] with x hx₁ hx₂
    rw [SchwartzMap.fourier_coe, funext hf,
      fourier_highVelocitySlice_spatial_complement hχg H κ v hκ, Pi.add_apply,
      ← integral_add hx₁ hx₂]
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    by_cases hz : a / 2 ≤ H * J (x - z)
    · simp only [Kh, Kl, high, carrierP, wider, ite_eq_left hz, one_smul, add_zero, q, V]
    · simp only [Kh, Kl, high, carrierP, wider, ite_eq_right hz, zero_smul, mul_zero, zero_add, K, q, V]
  refine ⟨(funext hf) ▸ f.memLp 2 (by norm_num) volume, ?_⟩
  rw [← funext hf, ← lpNorm_fourier_velocity f, ← toReal_eLpNorm, eLpNorm_congr_ae he,
    toReal_eLpNorm]
  rw [integral_const_mul] at hn₁ hn₂
  refine (lpNorm_add_le hm₁ (by norm_num)).trans ((add_le_add hn₁ hn₂).trans ?_)
  have hC₁ : 0 ≤ ((L : ℝ) * H) * ∫ z, W₁ z :=
    mul_nonneg (mul_nonneg L.coe_nonneg hH.le) (integral_nonneg fun z ↦ by dsimp only [W₁]; positivity)
  have hC₂ : 0 ≤ (H / (a / 2) ^ 2) * ∫ z, W₂ z :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ by dsimp only [W₂]; positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left hhn hC₁)
    (mul_le_mul_of_nonneg_left hln hC₂)).trans_eq ?_
  dsimp only [highVelocityLeakageConstant, W₁, W₂, V]
  ring

/-- A measurable family of scales and physical velocities gives a jointly
measurable family of actual high velocities. -/
theorem measurable_highVelocitySlice {T : Type*} [MeasurableSpace T]
    {χ : ℝ → ℝ} (hχ : χ.HasTemperateGrowth) {H : T → ℝ} (hH : Measurable H)
    {v : T → S} (hv : Measurable (fun p : T × Space ↦ v p.1 p.2)) :
    Measurable (fun p : T × Space ↦ highVelocitySlice χ (H p.1) (v p.1) p.2) := by
  have hV : Measurable (fun p : T × Space ↦ (𝓕 (v p.1) : S) p.2) := by
    simp_rw [SchwartzMap.fourier_coe]
    exact measurable_fourier_spatial_slices (u := fun t x ↦ v t x) hv
  have hP : Measurable (fun p : T × Space ↦ carrierP χ (H p.1) p.2) :=
    hχ.1.continuous.measurable.comp ((hH.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hm := measurable_fourierInv_spatial_slices
    (u := fun t x ↦ carrierP χ (H t) x • (𝓕 (v t) : S) x) (hP.smul hV)
  convert hm using 1
  funext p
  rw [highVelocitySlice, SchwartzMap.fourierInv_coe]
  apply congrArg (fun F : Space → ℂ ↦ 𝓕⁻ F p.2)
  funext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (highVelocity_multiplier_growth hχ (H p.1)),
    Complex.real_smul, smul_eq_mul]

/-- The actual high velocity and its Fourier transform are bounded in joint
square norm by the saturated carrier energy. Its spatial leakage gains the
uniform upper scale, independently of the time support. -/
theorem memLp_highVelocitySlice_spacetime {τ : Measure ℝ} [SFinite τ]
    {χ : ℝ → ℝ} {L : ℝ≥0} {a ε : ℝ} {H : ℝ → ℝ} {v : ℝ → S}
    (hχg : χ.HasTemperateGrowth) (hχ : LipschitzWith L χ)
    (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hzero : ∀ t, t ≤ a → χ t = 0)
    (ha : 0 < a) (hε : 0 ≤ ε) (hHm : Measurable H)
    (hH : ∀ᵐ t ∂τ, v t ≠ 0 → 0 < H t ∧ H t ≤ 1 ∧ H t ≤ ε)
    (hvm : Measurable (fun p : ℝ × Space ↦ v p.1 p.2))
    (κ : S) (hκ : ∀ᵐ t ∂τ, ∀ y, κ y * v t y = v t y) :
    let W := fun p : ℝ × Space ↦ carrierR (H p.1) p.2 • (𝓕 (v p.1) : S) p.2
    let u := fun t ↦ highVelocitySlice χ (H t) (v t)
    let U := fun p : ℝ × Space ↦ u p.1 p.2
    let F := fun p : ℝ × Space ↦ (𝓕 (u p.1) : S) p.2
    let E := fun p : ℝ × Space ↦ (1 - κ p.2) * U p
    MemLp W 2 (τ.prod volume) →
    (MemLp U 2 (τ.prod volume) ∧
      lpNorm U 2 (τ.prod volume) ≤ (Real.sqrt 2 / min 1 a) * lpNorm W 2 (τ.prod volume)) ∧
    (MemLp F 2 (τ.prod volume) ∧
      lpNorm F 2 (τ.prod volume) ≤ (Real.sqrt 2 / min 1 a) * lpNorm W 2 (τ.prod volume)) ∧
    (MemLp E 2 (τ.prod volume) ∧
      lpNorm E 2 (τ.prod volume) ≤ (ε * highVelocityLeakageConstant L a κ) *
        lpNorm W 2 (τ.prod volume)) := by
  intro W u U F E hW
  have hUm : Measurable U := measurable_highVelocitySlice hχg hHm hvm
  have hFm : Measurable F := by
    dsimp only [F]
    simp_rw [SchwartzMap.fourier_coe]
    exact measurable_fourier_spatial_slices (u := fun t x ↦ u t x) hUm
  have hEm : Measurable E := (measurable_const.sub (κ.continuous.measurable.comp measurable_snd)).mul hUm
  have hV : Measurable (fun p : ℝ × Space ↦ (𝓕 (v p.1) : S) p.2) := by
    simp_rw [SchwartzMap.fourier_coe]
    exact measurable_fourier_spatial_slices (u := fun t x ↦ v t x) hvm
  have hR : Measurable (fun p : ℝ × Space ↦ carrierR (H p.1) p.2) := by
    have hJ := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Space → Space))
    have hH' := hHm.comp (measurable_fst : Measurable (Prod.fst : ℝ × Space → ℝ))
    exact hH'.mul (hJ.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((hH'.mul hJ).pow_const 2))))
  have hWm : Measurable W := hR.smul hV
  have hχ₁ (x : ℝ) : |χ x| ≤ 1 := (abs_of_nonneg (hχb x).1).trans_le (hχb x).2
  have hC : 0 ≤ Real.sqrt 2 / min 1 a := by positivity
  have hFn : ∀ᵐ t ∂τ, MemLp (fun x ↦ W (t, x)) 2 volume →
      MemLp (fun x ↦ F (t, x)) 2 volume ∧
        N₂ (fun x ↦ F (t, x)) ≤ (Real.sqrt 2 / min 1 a) * N₂ (fun x ↦ W (t, x)) := by
    filter_upwards [hH] with t ht hWt
    have he (x : Space) : F (t, x) = carrierP χ (H t) x • (𝓕 (v t) : S) x :=
      fourier_highVelocitySlice hχg (H t) (v t) x
    simp_rw [he]
    by_cases hvt : v t = 0
    · simp only [hvt, FourierTransform.fourier_zero, zero_apply, smul_zero]
      change MemLp (0 : Space → ℂ) 2 volume ∧ N₂ (0 : Space → ℂ) ≤ _
      rw [lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg hC lpNorm_nonneg⟩
    exact memLp_high_carrierP_velocity (ht hvt).1.le ha hχg.1.continuous.measurable
      (𝓕 (v t) : S).continuous.measurable hχ₁ hzero hWt
  refine ⟨memLp_adjoint_commutator_of_slices hC hWm hUm hW ?_,
    memLp_adjoint_commutator_of_slices hC hWm hFm hW hFn,
    memLp_adjoint_commutator_of_slices
      (mul_nonneg hε (highVelocityLeakageConstant_nonneg L.coe_nonneg ha κ)) hWm hEm hW ?_⟩
  · filter_upwards [hFn] with t ht hWt
    exact ⟨(u t).memLp 2 (by norm_num) volume,
      (lpNorm_fourier_velocity (u t)).symm.trans_le (ht hWt).2⟩
  · filter_upwards [hH, hκ] with t ht hκt hWt
    by_cases hvt : v t = 0
    · simp only [E, U, u, hvt, highVelocitySlice_zero, zero_apply, mul_zero]
      change MemLp (0 : Space → ℂ) 2 volume ∧ N₂ (0 : Space → ℂ) ≤ _
      rw [lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg
        (mul_nonneg hε (highVelocityLeakageConstant_nonneg L.coe_nonneg ha κ)) lpNorm_nonneg⟩
    have ht := ht hvt
    obtain ⟨hm, hn⟩ := lpNorm_highVelocitySlice_spatial_complement_le hχg hχ hχb hzero
      ha ht.1 ht.2.1 κ (v t) hκt hWt
    refine ⟨hm, hn.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.2.2 (highVelocityLeakageConstant_nonneg L.coe_nonneg ha κ))
      lpNorm_nonneg

/-- A fixed Fourier bracket ball has zero restriction once the scale is
smaller than the cutoff threshold divided by the radius. -/
theorem indicator_fourier_highVelocitySlice_eq_zero {T : Type*} {χ : ℝ → ℝ} {a R : ℝ}
    (hχg : χ.HasTemperateGrowth) (hzero : ∀ t, t ≤ a → χ t = 0)
    {H : T → ℝ} {v : T → S} (hH : ∀ t, v t ≠ 0 → 0 ≤ H t)
    (hsmall : ∀ t, v t ≠ 0 → H t * R ≤ a) :
    {p : T × Space | J p.2 ≤ R}.indicator
      (fun p ↦ (𝓕 (highVelocitySlice χ (H p.1) (v p.1)) : S) p.2) = 0 := by
  funext p
  by_cases hp : J p.2 ≤ R
  · by_cases hvt : v p.1 = 0
    · rw [indicator_of_mem hp, hvt, highVelocitySlice_zero, FourierTransform.fourier_zero]
      rfl
    rw [indicator_of_mem (show p ∈ {q : T × Space | J q.2 ≤ R} from hp),
      fourier_highVelocitySlice hχg, carrierP,
      hzero _ ((mul_le_mul_of_nonneg_left hp (hH p.1 hvt)).trans (hsmall p.1 hvt)), zero_smul]
    rfl
  · exact indicator_of_notMem hp _

/-- The actual second component supplies the spatial plateau and bounded
frequency premises for joint Weyl matrix extraction. -/
theorem highVelocitySlice_tightness {τ : Measure ℝ} [SFinite τ]
    {χ : ℝ → ℝ} {L : ℝ≥0} {a : ℝ} {H : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {v : ℕ → ℝ → S}
    (hχg : χ.HasTemperateGrowth) (hχ : LipschitzWith L χ)
    (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hzero : ∀ t, t ≤ a → χ t = 0) (ha : 0 < a)
    (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hHm : ∀ n, Measurable (H n))
    (hH : ∀ n t, v n t ≠ 0 → 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ ε n)
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (κ : S) (hκ : ∀ n, ∀ᵐ t ∂τ, ∀ y, κ y * v n t y = v n t y) :
    let W := fun n (p : ℝ × Space) ↦ carrierR (H n p.1) p.2 • (𝓕 (v n p.1) : S) p.2
    let u := fun n t ↦ highVelocitySlice χ (H n t) (v n t)
    (∀ n, MemLp (W n) 2 (τ.prod volume)) →
    (∃ M : ℝ, ∀ n, lpNorm (W n) 2 (τ.prod volume) ≤ M) →
    (∀ n, Measurable (fun p : ℝ × Space ↦ u n p.1 p.2)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ u n p.1 p.2) 2 (τ.prod volume)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ (1 - κ p.2) * u n p.1 p.2) 2 (τ.prod volume)) ∧
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦ (1 - κ p.2) * u n p.1 p.2)
      2 (τ.prod volume)) atTop (𝓝 0) ∧
    free_of_bounded_frequencies (τ.prod volume)
      (fun n (p : ℝ × Space) ↦ (𝓕 (u n p.1) : S) p.2) := by
  intro W u hW hM
  obtain ⟨M, hM⟩ := hM
  have h := fun n ↦ memLp_highVelocitySlice_spacetime hχg hχ hχb hzero ha (hε n) (hHm n)
    (.of_forall (hH n)) (hvm n) κ (hκ n) (hW n)
  refine ⟨fun n ↦ measurable_highVelocitySlice hχg (hHm n) (hvm n),
    fun n ↦ (h n).1.1, fun n ↦ (h n).2.2.1, ?_,
    fun n ↦ (h n).2.1.1, ⟨(Real.sqrt 2 / min 1 a) * M, fun n ↦
      (h n).2.1.2.trans (mul_le_mul_of_nonneg_left (hM n) (by positivity))⟩, ?_⟩
  · apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (g := fun n ↦ ε n * (highVelocityLeakageConstant L a κ * M))
    · intro n
      rw [← mul_assoc]
      exact (h n).2.2.2.trans (mul_le_mul_of_nonneg_left (hM n)
        (mul_nonneg (hε n) (highVelocityLeakageConstant_nonneg L.coe_nonneg ha κ)))
    · simpa only [zero_mul] using hε₀.mul tendsto_const_nhds
  · intro R
    have hR : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    apply tendsto_const_nhds.congr'
    filter_upwards [hε₀.eventually_lt_const (div_pos ha hR)] with n hn
    have he := indicator_fourier_highVelocitySlice_eq_zero hχg hzero (v := v n)
      (fun t ht ↦ (hH n t ht).1.le) fun t ht ↦ calc
        H n t * R ≤ H n t * max 1 R := mul_le_mul_of_nonneg_left (le_max_right _ _) (hH n t ht).1.le
        _ ≤ ε n * max 1 R := mul_le_mul_of_nonneg_right (hH n t ht).2.2 hR.le
        _ ≤ a := (lt_div_iff₀ hR).mp hn |>.le
    rw [show (fun p : ℝ × Space ↦ (𝓕 (u n p.1) : S) p.2) =
        (fun p ↦ (𝓕 (highVelocitySlice χ (H n p.1) (v n p.1)) : S) p.2) from rfl, he]
    exact (lpNorm_zero 2 (τ.prod volume)).symm

/-- The physical transport (D) preserves the support of its displacement. -/
theorem tsupport_scalarTransport_subset {n : ℕ} (B : Fin n → ScalarCoordinates n → ℝ)
    (w : ScalarCoordinates n → ℂ) : tsupport (scalarTransport B w) ⊆ tsupport w := by
  intro x hx
  by_contra h
  have hz : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hd := hz.fderiv (𝕜 := ℝ)
  have hm (i : Fin n) : fderiv ℝ (B i • w) =ᶠ[𝓝 x] fderiv ℝ (0 : ScalarCoordinates n → ℂ) :=
    (show (B i • w) =ᶠ[𝓝 x] 0 from hz.mono fun y hy ↦ by
      change B i y • w y = 0
      change w y = 0 at hy
      rw [hy, smul_zero]).fderiv
  have hD : scalarTransport B w =ᶠ[𝓝 x] 0 := by
    filter_upwards [hd, eventually_all.mpr hm] with y hy hmul
    simp only [fderiv_zero] at hy hmul
    simp [scalarTransport, scalarSkewDirection, hy, hmul]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hD) hx

private theorem contDiff_scalarTransport_of_smooth {n : ℕ}
    {B : Fin n → ScalarCoordinates n → ℝ} {w : ScalarCoordinates n → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (scalarTransport B w) := by
  have hd {f : ScalarCoordinates n → ℂ} (hf : ContDiff ℝ ∞ f) (e : ScalarCoordinates n) :
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x e) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold scalarTransport scalarSkewDirection
  apply (hd hw _).add
  rw [show ∀ (F : Fin n → ScalarCoordinates n → ℂ), (∑ i, F i) =
    (fun x ↦ ∑ i, F i x) from fun F ↦ funext fun x ↦ Finset.sum_apply x _ F]
  exact ContDiff.sum fun i _ ↦ (((hB i).smul (hd hw (scalarSpatialDirection i))).add
    (hd ((hB i).smul hw) (scalarSpatialDirection i))).const_smul (1 / 2 : ℝ)

/-- The physical (Dw) of a compact smooth test, on a spatial Schwartz slice. -/
noncomputable def compactDriftVelocitySlice {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {w : ScalarCoordinates 3 → ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (t : ℝ) : S :=
  (carrier_slice_compact (hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_scalarTransport_subset B w)) t).toSchwartzMap
    ((contDiff_scalarTransport_of_smooth hB hw).comp (carrier_slice_smooth t))

/-- The compact drift slice evaluates to the paper transport of the test. -/
theorem compactDriftVelocitySlice_apply {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {w : ScalarCoordinates 3 → ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (t : ℝ) (y : Space) :
    compactDriftVelocitySlice hB hw hc t y = scalarTransport B w (scalarSliceMap t y) := by
  unfold compactDriftVelocitySlice
  rfl

/-- A plateau equal to one on the displacement's spatial support fixes
the physical drift slice as required by the commutator estimate. -/
theorem mul_compactDriftVelocitySlice_of_eq_one {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {w : ScalarCoordinates 3 → ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (κ : S)
    (hκ : ∀ t y, scalarSliceMap t y ∈ tsupport w → κ y = 1) (t : ℝ) (y : Space) :
    κ y * compactDriftVelocitySlice hB hw hc t y = compactDriftVelocitySlice hB hw hc t y := by
  by_cases hs : scalarSliceMap t y ∈ tsupport w
  · rw [hκ t y hs, one_mul]
  · rw [compactDriftVelocitySlice_apply, image_eq_zero_of_notMem_tsupport
      (fun h ↦ hs (tsupport_scalarTransport_subset B w h)), mul_zero]

/-- The actual drift slices of a smooth compact test are jointly measurable. -/
theorem measurable_compactDriftVelocitySlice {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {w : ScalarCoordinates 3 → ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Measurable (fun p : ℝ × Space ↦ compactDriftVelocitySlice hB hw hc p.1 p.2) := by
  simp only [compactDriftVelocitySlice_apply, scalarSliceMap]
  exact (contDiff_scalarTransport_of_smooth hB hw).continuous.measurable.comp
    (measurable_fst.prodMk ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).continuous.measurable.comp measurable_snd))

/-- A smooth high cutoff with two constant plateaus has temperate growth
and a finite Lipschitz constant. -/
theorem hasTemperateGrowth_and_exists_lipschitzWith_highCutoff {χ : ℝ → ℝ} {a b : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t, t ≤ a → χ t = 0) (hone : ∀ t, b ≤ t → χ t = 1) :
    χ.HasTemperateGrowth ∧ ∃ L : ℝ≥0, LipschitzWith L χ := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hs : HasCompactSupport (fderiv ℝ χ) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc
    intro t ht
    by_contra hn
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have he : χ =ᶠ[𝓝 t] fun _ ↦ 0 :=
        (show ∀ᶠ u in 𝓝 t, u < a from Iio_mem_nhds h).mono fun u hu ↦ hzero u hu.le
      exact ht (he.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := t) (0 : ℝ)))
    · have he : χ =ᶠ[𝓝 t] fun _ ↦ 1 :=
        (show ∀ᶠ u in 𝓝 t, b < u from Ioi_mem_nhds h).mono fun u hu ↦ hone u hu.le
      exact ht (he.fderiv_eq.trans (fderiv_const_apply (𝕜 := ℝ) (x := t) (1 : ℝ)))
  have hdiff := hχ.differentiable (by simp)
  refine ⟨(hs.hasTemperateGrowth hD).of_fderiv hdiff (k := 0) (C := 1) ?_, ?_⟩
  · intro x
    rw [pow_zero, mul_one, Real.norm_of_nonneg (hχb x).1]
    exact (hχb x).2
  obtain ⟨x, hx⟩ := hD.continuous.norm.exists_forall_ge_of_hasCompactSupport hs.norm
  exact ⟨‖fderiv ℝ χ x‖₊, lipschitzWith_of_nnNorm_fderiv_le hdiff hx⟩

private theorem fourier_angularSchwartzDilation_velocity (v : S) (ξ : Space) :
    (𝓕 (angularSchwartzDilation v) : S) ξ = unitaryAngularFourier v ξ := by
  rw [SchwartzMap.fourier_coe, funext (angularSchwartzDilation_apply v),
    fourier_angularFourierDilation, unitaryAngularFourier_eq_integral, Real.sqrt_inv,
    Complex.real_smul]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    dsimp only
    rw [fourierPlaneWave, inner_neg_left, real_inner_comm ξ y, smul_eq_mul, mul_comm Complex.I]

/-- The actual angular-frequency high velocity, in spatial coordinates
dilated so that Mathlib's Fourier transform uses the angular covariable. -/
noncomputable def dilatedHighVelocitySlice (χ : ℝ → ℝ) (H : ℝ) (v : S) : S :=
  highVelocitySlice χ H (angularSchwartzDilation v)

/-- The dilated physical representative has precisely the Fourier profile
of the angular high cutoff applied to the drift velocity. -/
theorem fourier_dilatedHighVelocitySlice {χ : ℝ → ℝ} (hχ : χ.HasTemperateGrowth)
    (H : ℝ) (v : S) (ξ : Space) :
    (𝓕 (dilatedHighVelocitySlice χ H v) : S) ξ =
      carrierP χ H ξ • unitaryAngularFourier v ξ := by
  rw [dilatedHighVelocitySlice, fourier_highVelocitySlice hχ, fourier_angularSchwartzDilation_velocity]

/-- Pull the spatial plateau back by the same change of coordinates as the
angular high velocity. -/
noncomputable def dilatedHighVelocityBump (κ : S) : S :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ Space (2 * Real.pi) Real.two_pi_pos.ne').toContinuousLinearEquiv κ

/-- The plateau in dilated coordinates evaluates at the original spatial point. -/
theorem dilatedHighVelocityBump_apply (κ : S) (y : Space) :
    dilatedHighVelocityBump κ y = κ ((2 * Real.pi) • y) := by
  rw [dilatedHighVelocityBump, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  rfl

/-- The angular high velocity satisfies the Weyl extraction premises in
dilated coordinates, with the actual angular saturated carrier norm. -/
theorem dilatedHighVelocitySlice_tightness {τ : Measure ℝ} [SFinite τ]
    {χ : ℝ → ℝ} {L : ℝ≥0} {a : ℝ} {H : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {v : ℕ → ℝ → S}
    (hχg : χ.HasTemperateGrowth) (hχ : LipschitzWith L χ)
    (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hzero : ∀ t, t ≤ a → χ t = 0) (ha : 0 < a)
    (hε : ∀ n, 0 ≤ ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hHm : ∀ n, Measurable (H n))
    (hH : ∀ n t, v n t ≠ 0 → 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ ε n)
    (hvm : ∀ n, Measurable (fun p : ℝ × Space ↦ v n p.1 p.2))
    (κ : S) (hκ : ∀ n, ∀ᵐ t ∂τ, ∀ y, κ y * v n t y = v n t y) :
    let W := fun n (p : ℝ × Space) ↦ carrierR (H n p.1) p.2 • unitaryAngularFourier (v n p.1) p.2
    let u := fun n t ↦ dilatedHighVelocitySlice χ (H n t) (v n t)
    let b := dilatedHighVelocityBump κ
    (∀ n, MemLp (W n) 2 (τ.prod volume)) →
    (∃ M : ℝ, ∀ n, lpNorm (W n) 2 (τ.prod volume) ≤ M) →
    (∀ n, Measurable (fun p : ℝ × Space ↦ u n p.1 p.2)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ u n p.1 p.2) 2 (τ.prod volume)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ (1 - b p.2) * u n p.1 p.2) 2 (τ.prod volume)) ∧
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦ (1 - b p.2) * u n p.1 p.2)
      2 (τ.prod volume)) atTop (𝓝 0) ∧
    free_of_bounded_frequencies (τ.prod volume)
      (fun n (p : ℝ × Space) ↦ (𝓕 (u n p.1) : S) p.2) := by
  intro W u b hW hM
  let V := fun n t ↦ angularSchwartzDilation (v n t)
  have hVm (n : ℕ) : Measurable (fun p : ℝ × Space ↦ V n p.1 p.2) := by
    simp only [V, angularSchwartzDilation_apply, angularFourierDilation]
    exact ((hvm n).comp (measurable_fst.prodMk
      (measurable_snd.const_smul (2 * Real.pi)))).const_smul (Real.sqrt ((2 * Real.pi) ^ 3))
  have hHV (n : ℕ) (t : ℝ) (ht : V n t ≠ 0) : 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ ε n :=
    hH n t fun he ↦ ht (by dsimp only [V]; rw [he, map_zero])
  have hκV (n : ℕ) : ∀ᵐ t ∂τ, ∀ y, b y * V n t y = V n t y := by
    filter_upwards [hκ n] with t ht y
    simp only [b, V, dilatedHighVelocityBump_apply, angularSchwartzDilation_apply,
      angularFourierDilation, Complex.real_smul]
    rw [mul_left_comm, ht]
  have hWV (n : ℕ) : (fun p : ℝ × Space ↦ carrierR (H n p.1) p.2 • (𝓕 (V n p.1) : S) p.2) = W n := by
    funext p
    change carrierR (H n p.1) p.2 • (𝓕 (angularSchwartzDilation (v n p.1)) : S) p.2 = _
    rw [fourier_angularSchwartzDilation_velocity]
  have he := highVelocitySlice_tightness hχg hχ hχb hzero ha hε hε₀ hHm hHV hVm b hκV
  dsimp only at he
  simp_rw [hWV] at he
  exact he hW hM

/-- For compact adjoint trials on the forward half-line, the actual
(P_1Dw) supplies the joint Weyl extraction premises with the exponential
carrier scale and the plateau pulled back to angular Fourier coordinates. -/
theorem dilatedCompactDriftVelocity_tightness {τ : Measure ℝ} [SFinite τ]
    {χ : ℝ → ℝ} {a b δ : ℝ} {h : ℕ → ℝ}
    {B : ℕ → Fin 3 → ScalarCoordinates 3 → ℝ} {w : ℕ → ScalarCoordinates 3 → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t, t ≤ a → χ t = 0) (hone : ∀ t, b ≤ t → χ t = 1) (ha : 0 < a)
    (hδ : 0 ≤ δ) (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hB : ∀ n i, ContDiff ℝ ∞ (B n i)) (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hc : ∀ n, HasCompactSupport (w n))
    (hforward : ∀ n t y, scalarSliceMap t y ∈ tsupport (w n) → 0 ≤ t)
    (κ : S) (hκ : ∀ n t y, scalarSliceMap t y ∈ tsupport (w n) → κ y = 1) :
    let H := fun n t ↦ carrierScale (h n) δ t
    let v := fun n ↦ compactDriftVelocitySlice (hB n) (hw n) (hc n)
    let W := fun n (p : ℝ × Space) ↦ carrierR (H n p.1) p.2 • unitaryAngularFourier (v n p.1) p.2
    let u := fun n t ↦ dilatedHighVelocitySlice χ (H n t) (v n t)
    let k := dilatedHighVelocityBump κ
    (∀ n, MemLp (W n) 2 (τ.prod volume)) →
    (∃ M : ℝ, ∀ n, lpNorm (W n) 2 (τ.prod volume) ≤ M) →
    (∀ n, Measurable (fun p : ℝ × Space ↦ u n p.1 p.2)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ u n p.1 p.2) 2 (τ.prod volume)) ∧
    (∀ n, MemLp (fun p : ℝ × Space ↦ (1 - k p.2) * u n p.1 p.2) 2 (τ.prod volume)) ∧
    Tendsto (fun n ↦ lpNorm (fun p : ℝ × Space ↦ (1 - k p.2) * u n p.1 p.2)
      2 (τ.prod volume)) atTop (𝓝 0) ∧
    free_of_bounded_frequencies (τ.prod volume)
      (fun n (p : ℝ × Space) ↦ (𝓕 (u n p.1) : S) p.2) := by
  intro H v W u k hW hM
  obtain ⟨hg, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hzero hone
  have hHm (n : ℕ) : Measurable (H n) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hH (n : ℕ) (t : ℝ) (ht : v n t ≠ 0) : 0 < H n t ∧ H n t ≤ 1 ∧ H n t ≤ h n := by
    have ht₀ : 0 ≤ t := by
      by_contra hn
      apply ht
      ext y
      rw [compactDriftVelocitySlice_apply, zero_apply]
      apply image_eq_zero_of_notMem_tsupport
      exact fun hs ↦ hn (hforward n t y (tsupport_scalarTransport_subset (B n) (w n) hs))
    have hu := (carrierScale_mem_Icc (hh n).1.le hδ ht₀).2
    exact ⟨mul_pos (hh n).1 (Real.exp_pos _), hu.trans (hh n).2, hu⟩
  exact dilatedHighVelocitySlice_tightness hg hL hχb hzero ha (fun n ↦ (hh n).1.le) hh₀ hHm hH
    (fun n ↦ measurable_compactDriftVelocitySlice (hB n) (hw n) (hc n)) κ
    (fun n ↦ .of_forall (mul_compactDriftVelocitySlice_of_eq_one (hB n) (hw n) (hc n) κ (hκ n)))
    hW hM

end NLW
