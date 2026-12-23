module

public import NLW.Scalar.TerminalTail
public import NLW.Scalar.FourierField
public import Mathlib.Analysis.Fourier.LpSpace

import NLW.Scalar.WeightedProduct

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Algebra and spatial representatives of scalar terminal tails -/

public section

open Filter FourierTransform MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

namespace NLW

local notation "τ" => (fun b : ℝ ↦ Measure.restrict volume (Ioi b))

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : ℝ → ℝ} {freq : X → ℝ} {b b' : ℝ} {ν : Measure X} {n k : ℕ}
  {u v : ℝ × X → E}

/-- Terminal decay depends only on the almost-everywhere class of the Fourier profile. -/
theorem scalarTailDecay.congr (hu : scalarTailDecay H freq n b ν u)
    (huv : u =ᵐ[(τ b).prod ν] v) : scalarTailDecay H freq n b ν v := by
  intro m hm
  refine (memLp_congr_ae ?_).1 (hu m hm)
  filter_upwards [huv] with z hz
  rw [hz]

/-- The zero profile has terminal decay at every spatial order. -/
theorem scalarTailDecay.zero : scalarTailDecay H freq n b ν (fun _ ↦ (0 : E)) := by
  intro m _
  simpa only [smul_zero] using
    (MemLp.zero' : MemLp (fun _ : ℝ × X ↦ (0 : E)) 2 ((τ b).prod ν))

/-- Two decaying profiles at the same spatial order have a decaying sum. -/
theorem scalarTailDecay.add (hu : scalarTailDecay H freq n b ν u)
    (hv : scalarTailDecay H freq n b ν v) : scalarTailDecay H freq n b ν (fun z ↦ u z + v z) :=
  fun m hm ↦ by
    simp only [smul_add]
    exact (hu m hm).add (hv m hm)

/-- Any finite sum of decaying profiles has the same terminal decay. -/
theorem scalarTailDecay.sum {ι : Type*} (s : Finset ι) (u : ι → ℝ × X → E)
    (hu : ∀ i ∈ s, scalarTailDecay H freq n b ν (u i)) :
    scalarTailDecay H freq n b ν (fun z ↦ ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (scalarTailDecay.zero : scalarTailDecay H freq n b ν (fun _ ↦ (0 : E)))
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hu i (Finset.mem_insert_self i s)).add
          (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- Moving the left endpoint of the time interval to the right preserves terminal decay. -/
theorem scalarTailDecay.restrict_time [SFinite ν] (hu : scalarTailDecay H freq n b ν u)
    (hb : b ≤ b') : scalarTailDecay H freq n b' ν u := by
  intro m hm
  exact (hu m hm).mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioi_subset_Ioi hb) le_rfl) le_rfl)

/-- Dropping spatial order preserves terminal decay when the frequency weight is at least one. -/
theorem scalarTailDecay.mono_order (hu : scalarTailDecay H freq n b ν u)
    (hfreq : Measurable freq) (hfreq₁ : ∀ x, 1 ≤ freq x) (hk : k ≤ n) :
    scalarTailDecay H freq k b ν u := by
  intro m hm
  let r := fun z : ℝ × X ↦ (freq z.2 ^ (n - k))⁻¹
  have hr : Measurable r := ((hfreq.comp measurable_snd).pow_const _).inv
  have heq (z : ℝ × X) :
      r z • ((H z.1 ^ (-m) * freq z.2 ^ n) • u z) =
        (H z.1 ^ (-m) * freq z.2 ^ k) • u z := by
    rw [← mul_smul]
    congr 1
    change (freq z.2 ^ (n - k))⁻¹ * (H z.1 ^ (-m) * freq z.2 ^ n) = _
    have hpow : freq z.2 ^ n = freq z.2 ^ (n - k) * freq z.2 ^ k :=
      (congrArg (fun j : ℕ ↦ freq z.2 ^ j) (Nat.sub_add_cancel hk).symm).trans (pow_add ..)
    rw [hpow, mul_left_comm, ← mul_assoc (freq z.2 ^ (n - k))⁻¹,
      inv_mul_cancel₀ (pow_ne_zero _ (zero_lt_one.trans_le (hfreq₁ z.2)).ne'), one_mul]
  refine (hu m hm).of_le_mul (c := 1) ?_ ?_
  · exact (hr.aestronglyMeasurable.smul (hu m hm).aestronglyMeasurable).congr
      (Eventually.of_forall heq)
  · refine Eventually.of_forall fun z ↦ ?_
    have hr₁ : ‖r z‖ ≤ 1 := by
      have hp : 1 ≤ freq z.2 ^ (n - k) := one_le_pow₀ (hfreq₁ z.2)
      exact (Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))).trans_le
        ((inv_le_one₀ (zero_lt_one.trans_le hp)).2 hp)
    rw [← heq z, norm_smul]
    exact mul_le_mul_of_nonneg_right hr₁ (norm_nonneg _)

/-- A measurable scalar multiplier bounded by a fixed inverse power of the positive time
scale preserves terminal decay. At exponent `m` the input is used at exponent `m + N`. -/
theorem scalarTailDecay.smul_of_norm_le_inv_rpow
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (hu : scalarTailDecay H freq n b ν u) (hH : Measurable H) (hH₀ : ∀ a, 0 < H a)
    {p : ℝ × X → 𝕜} (hp : AEStronglyMeasurable p ((τ b).prod ν)) {C N : ℝ} (hN : 0 ≤ N)
    (hpC : ∀ᵐ z ∂(τ b).prod ν, ‖p z‖ ≤ C * H z.1 ^ (-N)) :
    scalarTailDecay H freq n b ν (fun z ↦ p z • u z) := by
  intro m hm
  have hw := hu (m + N) (add_pos_of_pos_of_nonneg hm hN)
  let r := fun z : ℝ × X ↦ H z.1 ^ N • p z
  have hr : AEStronglyMeasurable r ((τ b).prod ν) :=
    ((hH.comp measurable_fst).pow_const N).aestronglyMeasurable.smul hp
  have hscale (a : ℝ) : H a ^ N * H a ^ (-(m + N)) = H a ^ (-m) := by
    rw [← Real.rpow_add (hH₀ a)]
    congr 1
    ring
  have heq (z : ℝ × X) :
      r z • ((H z.1 ^ (-(m + N)) * freq z.2 ^ n) • u z) =
        (H z.1 ^ (-m) * freq z.2 ^ n) • (p z • u z) := by
    change (H z.1 ^ N • p z) • _ = _
    rw [smul_assoc, ← smul_comm (H z.1 ^ (-(m + N)) * freq z.2 ^ n) (p z),
      ← mul_smul, ← mul_assoc, hscale]
  refine hw.of_le_mul (c := C) ?_ ?_
  · exact (hr.smul hw.aestronglyMeasurable).congr
      (Eventually.of_forall heq)
  · filter_upwards [hpC] with z hz
    have hbound : ‖r z‖ ≤ C := by
      change ‖H z.1 ^ N • p z‖ ≤ C
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hH₀ z.1).le _), mul_comm]
      calc
        _ ≤ (C * H z.1 ^ (-N)) * H z.1 ^ N :=
          mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (hH₀ z.1).le _)
        _ = C := by rw [mul_assoc, ← Real.rpow_add (hH₀ z.1), neg_add_cancel,
                        Real.rpow_zero, mul_one]
    rw [← heq z, norm_smul]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)


/-- Every positive inverse time weight gives weighted spatial `L²) slices at the same
spatial order for almost every time, by Fubini. -/
theorem scalarTailDecay.ae_memLp_weighted_slice [SFinite ν]
    (hu : scalarTailDecay H freq n b ν u) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ a ∂τ b, MemLp (fun ξ ↦ (H a ^ (-m) * freq ξ ^ n) • u (a, ξ)) 2 ν := by
  filter_upwards [(hu m hm).aestronglyMeasurable.prodMk_left,
    (hu.integrable_sq_norm hm).prod_right_ae] with a hmeas hint
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hint

/-- A positive time weight can be removed on each spatial slice. -/
theorem scalarTailDecay.ae_memLp_slice [SFinite ν]
    (hu : scalarTailDecay H freq n b ν u) (hH₀ : ∀ a, 0 < H a) :
    ∀ᵐ a ∂τ b, MemLp (fun ξ ↦ freq ξ ^ n • u (a, ξ)) 2 ν := by
  filter_upwards [hu.ae_memLp_weighted_slice zero_lt_one] with a ha
  have hw := Real.rpow_pos_of_pos (hH₀ a) (-1)
  refine (memLp_congr_ae ?_).1 (ha.const_smul (H a ^ (-(1 : ℝ)))⁻¹)
  refine Eventually.of_forall fun ξ ↦ ?_
  change (H a ^ (-(1 : ℝ)))⁻¹ • ((H a ^ (-(1 : ℝ)) * freq ξ ^ n) • u (a, ξ)) = _
  rw [← mul_smul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

/-- Spatial Cauchy–Schwarz converts an order-two terminal tail to spatial `L¹`
on almost every time slice, with a bound for every positive inverse time weight. -/
theorem scalarTailDecay.ae_integrable_fourier_slice
    {u : ℝ × Space → E} (hu : scalarTailDecay H japaneseBracket n b volume u)
    (hH₀ : ∀ a, 0 < H a) (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ a ∂τ b, Integrable (fun ξ ↦ u (a, ξ)) ∧
      H a ^ (-m) * (∫ ξ : Space, ‖u (a, ξ)‖) ≤ fourierL1Constant *
        Real.sqrt (∫ ξ : Space, ‖(H a ^ (-m) * japaneseBracket ξ ^ 2) • u (a, ξ)‖ ^ 2) := by
  have hu₂ := hu.mono_order lipschitzWith_japaneseBracket.continuous.measurable
    one_le_japaneseBracket hn
  filter_upwards [hu₂.ae_memLp_weighted_slice hm] with a ha
  have hw := Real.rpow_pos_of_pos (hH₀ a) (-m)
  have hsp : MemLp (fun ξ : Space ↦ japaneseBracket ξ ^ 2 • (H a ^ (-m) • u (a, ξ)))
      2 volume := by
    simpa only [← mul_smul, mul_comm (japaneseBracket _ ^ 2)] using ha
  obtain ⟨hint, hle⟩ := integrable_fourier_of_memLp_japaneseBracket_sq_weighted hsp
  have hnorm : ‖hsp.toLp _‖ =
      Real.sqrt (∫ ξ : Space, ‖(H a ^ (-m) * japaneseBracket ξ ^ 2) • u (a, ξ)‖ ^ 2) := by
    rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hsp,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _) _), Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, one_div, ← mul_smul, mul_comm (japaneseBracket _ ^ 2)]
  refine ⟨(hint.smul (H a ^ (-m))⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_), ?_⟩
  · change (H a ^ (-m))⁻¹ • (H a ^ (-m) • u (a, ξ)) = _
    rw [← mul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  · rw [hnorm] at hle
    simp_rw [norm_smul, Real.norm_of_nonneg hw.le, integral_const_mul] at hle
    simpa only [norm_smul] using hle

/-- The spatial Fourier `L¹` norm is square-integrable in time with every positive
inverse scale weight. The squared bound is the order-two weighted spacetime energy
times the squared spatial Cauchy–Schwarz constant. -/
theorem scalarTailDecay.integrable_sq_fourierL1
    {u : ℝ × Space → E} (hu : scalarTailDecay H japaneseBracket n b volume u)
    (hH₀ : ∀ a, 0 < H a) (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) :
    Integrable (fun a ↦ (H a ^ (-m) * (∫ ξ : Space, ‖u (a, ξ)‖)) ^ 2) (τ b) ∧
      (∫ a, (H a ^ (-m) * (∫ ξ : Space, ‖u (a, ξ)‖)) ^ 2 ∂τ b) ≤
        fourierL1Constant ^ 2 *
          ∫ z : ℝ × Space, ‖(H z.1 ^ (-m) * japaneseBracket z.2 ^ 2) • u z‖ ^ 2
            ∂(τ b).prod volume := by
  let w := fun z : ℝ × Space ↦ (H z.1 ^ (-m) * japaneseBracket z.2 ^ 2) • u z
  have hj : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hu₂ := hu.mono_order hj one_le_japaneseBracket hn
  have hw : MemLp w 2 ((τ b).prod volume) := hu₂ m hm
  have hsq : Integrable (fun z ↦ ‖w z‖ ^ 2) ((τ b).prod volume) :=
    hu₂.integrable_sq_norm hm
  have hweighted : AEStronglyMeasurable (fun z : ℝ × Space ↦ H z.1 ^ (-m) • u z)
      ((τ b).prod volume) := by
    have hmeas : Measurable (fun z : ℝ × Space ↦ (japaneseBracket z.2 ^ 2)⁻¹) :=
      ((hj.comp measurable_snd).pow_const 2).inv
    refine (hmeas.aestronglyMeasurable.smul hw.aestronglyMeasurable).congr
      (Eventually.of_forall fun z ↦ ?_)
    change (japaneseBracket z.2 ^ 2)⁻¹ •
      ((H z.1 ^ (-m) * japaneseBracket z.2 ^ 2) • u z) = _
    rw [← mul_smul, mul_left_comm, inv_mul_cancel₀
      (pow_ne_zero _ (japaneseBracket_pos z.2).ne'), mul_one]
  have hmeas : AEStronglyMeasurable (fun a ↦ H a ^ (-m) * ∫ ξ : Space, ‖u (a, ξ)‖) (τ b) := by
    refine hweighted.norm.integral_prod_right'.congr (Eventually.of_forall fun a ↦ ?_)
    simp_rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hH₀ a).le _), integral_const_mul]
  have hmajor : Integrable
      (fun a ↦ fourierL1Constant ^ 2 * ∫ ξ : Space, ‖w (a, ξ)‖ ^ 2) (τ b) :=
    hsq.integral_prod_left.const_mul _
  have hbound : ∀ᵐ a ∂τ b,
      (H a ^ (-m) * (∫ ξ : Space, ‖u (a, ξ)‖)) ^ 2 ≤
        fourierL1Constant ^ 2 * ∫ ξ : Space, ‖w (a, ξ)‖ ^ 2 := by
    filter_upwards [hu.ae_integrable_fourier_slice hH₀ hn hm] with a ha
    have hnonneg : 0 ≤ ∫ ξ : Space, ‖w (a, ξ)‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [← Real.sq_sqrt hnonneg, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg (hH₀ a).le _)
      (integral_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg fourierL1Constant_nonneg (Real.sqrt_nonneg _))).2 ha.2
  have hint := hmajor.mono' (hmeas.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable
    (hbound.mono fun a ha ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le ha)
  refine ⟨hint, (integral_mono_ae hint hmajor hbound).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_prod _ hsq]

/-- At almost every time the inverse Fourier integral is a bounded continuous spatial
representative of the `L²` inverse. Its supremum norm is bounded by the Fourier `L¹` norm. -/
theorem scalarTailDecay.ae_continuous_fourierInv
    {u : ℝ × Space → ℂ} (hu : scalarTailDecay H japaneseBracket n b volume u)
    (hH₀ : ∀ a, 0 < H a) (hn : 2 ≤ n) :
    ∀ᵐ a ∂τ b, ∃ h₂ : MemLp (fun ξ ↦ u (a, ξ)) 2 volume, ∃ U : Space →ᵇ ℂ,
      (U : Space → ℂ) = 𝓕⁻ (fun ξ ↦ u (a, ξ)) ∧
      ((𝓕⁻ h₂.toLp : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ) =ᵐ[volume] U ∧
      ‖U‖ ≤ ∫ ξ : Space, ‖u (a, ξ)‖ := by
  have hu₀ := hu.mono_order lipschitzWith_japaneseBracket.continuous.measurable
    one_le_japaneseBracket (Nat.zero_le n)
  filter_upwards [hu₀.ae_memLp_slice hH₀,
    hu.ae_integrable_fourier_slice hH₀ hn zero_lt_one] with a h₂ ha
  have h₂' : MemLp (fun ξ ↦ u (a, ξ)) 2 volume := by
    simpa only [pow_zero, one_smul] using h₂
  have h₁ := memLp_one_iff_integrable.mpr ha.1
  let U := Real.Lp.fourierTransformInv h₁.toLp
  have hU : (U : Space → ℂ) = 𝓕⁻ (fun ξ ↦ u (a, ξ)) :=
    Real.Lp.fourierTransformInv_toLp h₁
  refine ⟨h₂', U, hU, ?_, ?_⟩
  · rw [hU]
    exact fourierInv_toLp_ae_eq ha.1 h₂'
  · apply (BoundedContinuousFunction.norm_le (integral_nonneg fun ξ ↦ norm_nonneg _)).2
    intro x
    change ‖(U : Space → ℂ) x‖ ≤ _
    rw [hU, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _

end NLW
