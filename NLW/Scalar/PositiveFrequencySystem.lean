module

public import NLW.Scalar.AtomicTail
public import NLW.Scalar.CarrierCutoff
public import NLW.Scalar.WeylPairOrder

import NLW.Scalar.LowBracket
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High frequency cutoff estimates for the positive-frequency system

The spatial energy and saturated velocity bounds control the two high Fourier components. For a
left localization above the cutoff transition, the exact commutator kernel
lies on the large-shift tail, including at arbitrarily large output frequency.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ENNReal NNReal

local notation "norm₂" => (fun u : Space → ℂ ↦ lpNorm u 2 volume)

/-- A high cutoff supported above a positive scaled frequency is bounded by
the saturated multiplier on the entire frequency space. -/
theorem abs_high_carrierP_le_carrierR {χ : ℝ → ℝ} {H a : ℝ}
    (hH : 0 ≤ H) (ha : 0 < a) (hχ : ∀ t, |χ t| ≤ 1)
    (hzero : ∀ t, t ≤ a → χ t = 0) (ξ : Space) :
    |carrierP χ H ξ| ≤ (Real.sqrt 2 / min 1 a) * carrierR H ξ := by
  have hmin : 0 < min 1 a := lt_min zero_lt_one ha
  have hr := (carrierR_compare hH ξ).1
  have hr₀ : 0 ≤ Real.sqrt 2 * carrierR H ξ :=
    (le_min zero_le_one (mul_nonneg hH (japaneseBracket_pos ξ).le)).trans hr
  by_cases hs : H * japaneseBracket ξ ≤ a
  · rw [carrierP, hzero _ hs, abs_zero, div_mul_eq_mul_div]
    exact div_nonneg hr₀ hmin.le
  · refine (hχ _).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hmin, one_mul]
    exact (min_le_min le_rfl (le_of_not_ge hs)).trans hr

/-- The second component of the positive-frequency vector is controlled by
the Fourier representative of `q₀HDw`. The estimate has no upper frequency cutoff. -/
theorem memLp_high_carrierP_velocity {χ : ℝ → ℝ} {H a : ℝ} {v : Space → ℂ}
    (hH : 0 ≤ H) (ha : 0 < a) (hχm : Measurable χ) (hv : Measurable v)
    (hχ : ∀ t, |χ t| ≤ 1) (hzero : ∀ t, t ≤ a → χ t = 0)
    (hv₂ : MemLp (fun ξ ↦ carrierR H ξ • v ξ) 2 volume) :
    MemLp (fun ξ ↦ carrierP χ H ξ • v ξ) 2 volume ∧
      norm₂ (fun ξ ↦ carrierP χ H ξ • v ξ) ≤
        (Real.sqrt 2 / min 1 a) * norm₂ (fun ξ ↦ carrierR H ξ • v ξ) := by
  let C := Real.sqrt 2 / min 1 a
  have hC : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) (le_min zero_le_one ha.le)
  have hR (ξ : Space) : 0 ≤ carrierR H ξ :=
    mul_nonneg hH (carrierQ_pos_le_bracket H ξ).1.le
  have hm : Measurable (fun ξ : Space ↦ carrierP χ H ξ • v ξ) :=
    (hχm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul H)).smul hv
  have hdom (ξ : Space) : ‖carrierP χ H ξ • v ξ‖ ≤ ‖C • (carrierR H ξ • v ξ)‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (hR ξ)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_high_carrierP_le_carrierR hH ha hχ hzero ξ)
      (norm_nonneg _)
  have hB := hv₂.const_smul C
  have hnorm := lpNorm_mono_real hB.norm hdom
  change lpNorm (fun ξ ↦ carrierP χ H ξ • v ξ) 2 volume ≤
    lpNorm (fun ξ ↦ ‖(C • (fun ξ ↦ carrierR H ξ • v ξ)) ξ‖) 2 volume at hnorm
  rw [lpNorm_norm hB.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hC] at hnorm
  exact ⟨hB.of_le hm.aestronglyMeasurable (.of_forall hdom), hnorm⟩

/-- The first component `Op(λ) P₁ w` is bounded by the spatial
order-one energy of `w` whenever the dispersion amplitudes have order one.
This estimate is uniform in the high cutoff scale. -/
theorem memLp_weyl_high_carrierP_field {σ : Measure Space}
    {H : ℝ} {χ : ℝ → ℝ} {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ}
    (hχm : Measurable χ) (hχ : ∀ t, |χ t| ≤ 1)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ᵐ z ∂σ, ∀ x, ‖q z x‖ ≤ A z * japaneseBracket x)
    (hA : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hv : MemLp (fun x ↦ japaneseBracket x • v x) 2 volume) :
    let u := fun x ↦ carrierP χ H x • v x
    MemLp (weylFourierOp σ q u) 2 volume ∧
      norm₂ (weylFourierOp σ q u) ≤
        (∫ z, A z * (2 * japaneseBracket z) ∂σ) *
          norm₂ (fun x ↦ japaneseBracket x • v x) := by
  intro u
  let g (x : Space) := japaneseBracket x • v x
  let p (x : Space) := carrierP χ H x • g x
  have hp (x : Space) : ‖p x‖ ≤ ‖g x‖ := by
    simp only [p, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ _)
  have hχH : Measurable (carrierP χ H : Space → ℝ) :=
    hχm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul H)
  have hp₂ : MemLp p 2 volume :=
    hv.of_le (hχH.aestronglyMeasurable.smul hv.aestronglyMeasurable) (.of_forall hp)
  have hpn : norm₂ p ≤ norm₂ g := by
    have h := lpNorm_mono_real hv.norm hp
    rwa [lpNorm_norm hv.aestronglyMeasurable] at h
  have heq : (fun x ↦ japaneseBracket x • u x) = p := by
    funext x
    simp only [u, p, g, smul_smul, mul_comm]
  have hqA' : ∀ᵐ z ∂σ, ∀ x, ‖q z x‖ ≤ A z * japaneseBracket x ^ (1 : ℝ) := by
    simpa only [Real.rpow_one] using hqA
  have hA' : Integrable (fun z ↦ A z *
      (2 * japaneseBracket z) ^ (|(1 : ℝ) - 1| + |(1 : ℝ)|)) σ := by
    simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hA
  obtain ⟨_, hmem, hn⟩ := memLp_weylShiftIntegral (v := u) 1 1 hq hqA' hA'
    (by simpa only [Real.rpow_one, heq] using hp₂)
  simp only [sub_self, Real.rpow_zero, one_smul, abs_zero, abs_one, zero_add,
    Real.rpow_one, heq] at hmem hn
  have hpos : 0 ≤ ∫ z, A z * (2 * japaneseBracket z) ∂σ := by
    apply integral_nonneg_of_ae
    filter_upwards [hqA] with z hz
    have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hz 0))
      (japaneseBracket_pos (0 : Space))
    exact mul_nonneg hA₀ (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
  exact ⟨hmem, hn.trans (mul_le_mul_of_nonneg_left hpn hpos)⟩

/-- The shift between a high output and an input below the upper cutoff
plateau is at least the scaled frequency margin divided by `H`. -/
theorem high_cutoff_shift_separation {H b c : ℝ} (hH : 0 < H) (x z : Space)
    (hout : b + c ≤ H * japaneseBracket x)
    (hin : H * japaneseBracket (x - z) ≤ b) :
    c / H ≤ ‖z‖ := by
  have hdiff := abs_japaneseBracket_add_sub_le (x - z) z
  rw [sub_add_cancel] at hdiff
  apply (div_le_iff₀ hH).2
  calc
    c ≤ H * (japaneseBracket x - japaneseBracket (x - z)) := by linarith only [hout, hin]
    _ ≤ H * ‖z‖ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff) hH.le
    _ = ‖z‖ * H := mul_comm _ _

/-- The Lipschitz increment of the high cutoff absorbs one input derivative
against the saturated multiplier. For large shifts the cost grows only
quadratically in the shift norm. This is the bound used on the velocity
commutator before a left localization. -/
theorem abs_high_carrierP_sub_mul_bracket_le {H b : ℝ} {L : NNReal} {χ : ℝ → ℝ}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hχ : LipschitzWith L χ)
    (hplateau : ∀ t, b ≤ t → χ t = 1) (x z : Space) :
    |carrierP χ H (x - z) - carrierP χ H x| * japaneseBracket (x - z) ≤
      ((L : ℝ) * ‖z‖ * (1 + b + ‖z‖) * Real.sqrt 2) * carrierR H (x - z) := by
  let t := H * japaneseBracket (x - z)
  let u := H * japaneseBracket x
  have ht : 0 ≤ t := mul_nonneg hH (japaneseBracket_pos _).le
  have hR : 0 ≤ carrierR H (x - z) :=
    mul_nonneg hH (carrierQ_pos_le_bracket H _).1.le
  have hgap := abs_japaneseBracket_add_sub_le (x - z) z
  rw [sub_add_cancel] at hgap
  have htu : |u - t| ≤ H * ‖z‖ := by
    dsimp only [u, t]
    rw [← mul_sub, abs_mul, abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hgap hH
  change |χ t - χ u| * japaneseBracket (x - z) ≤ _
  by_cases htail : b + ‖z‖ ≤ t
  · have hu : b ≤ u := by
      have ht' := (neg_le_abs (u - t)).trans htu
      have hshift := mul_le_of_le_one_left (norm_nonneg z) hH₁
      linarith only [htail, ht', hshift]
    rw [hplateau _ (le_trans (le_add_of_nonneg_right (norm_nonneg z)) htail),
      hplateau _ hu, sub_self, abs_zero, zero_mul]
    positivity
  · have hdiff := hχ.dist_le_mul t u
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm t u] at hdiff
    have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left htu L.coe_nonneg)
    have hmin : t ≤ (1 + b + ‖z‖) * min 1 t := by
      by_cases ht₁ : t ≤ 1
      · rw [min_eq_right ht₁]
        exact le_mul_of_one_le_left ht (by linarith only [hb, norm_nonneg z])
      · rw [min_eq_left (le_of_not_ge ht₁), mul_one]
        linarith only [lt_of_not_ge htail]
    have hbound := hmin.trans (mul_le_mul_of_nonneg_left
      (carrierR_compare hH (x - z)).1 (by positivity : 0 ≤ 1 + b + ‖z‖))
    calc
      _ ≤ ((L : ℝ) * (H * ‖z‖)) * japaneseBracket (x - z) :=
        mul_le_mul_of_nonneg_right hdiff' (japaneseBracket_pos _).le
      _ = ((L : ℝ) * ‖z‖) * t := by dsimp only [t]; ring
      _ ≤ ((L : ℝ) * ‖z‖) * ((1 + b + ‖z‖) * (Real.sqrt 2 * carrierR H (x - z))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring

/-- The exact Fourier kernel of the localized commutator `[Op(q), P₁]`.
The output multiplier may select the entire upper half-line in scaled frequency. -/
@[expose] noncomputable def highCutoffCommutatorKernel (H : ℝ) (χ ℓ : ℝ → ℝ)
    (q : Space → Space → ℂ) (v : Space → ℂ) (x z : Space) : ℂ :=
  (carrierP ℓ H x : ℂ) *
    (q z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ H (x - z) - carrierP χ H x : ℝ) : ℂ)) * v (x - z)

private theorem measurable_highCutoffCommutatorKernel {H : ℝ} {χ ℓ : ℝ → ℝ}
    {q : Space → Space → ℂ} {v : Space → ℂ}
    (hχm : Measurable χ) (hℓm : Measurable ℓ) (hq : Measurable (Function.uncurry q))
    (hv : Measurable v) :
    Measurable (Function.uncurry (highCutoffCommutatorKernel H χ ℓ q v)) := by
  have hbr := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hχH : Measurable (carrierP χ H : Space → ℝ) := hχm.comp (hbr.const_mul H)
  have hℓH : Measurable (carrierP ℓ H : Space → ℝ) := hℓm.comp (hbr.const_mul H)
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hm : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_snd.fun_const_smul _))
  change Measurable (fun p : Space × Space ↦
      (carrierP ℓ H p.1 : ℂ) * (q p.2 (p.1 - (1 / 2 : ℝ) • p.2) *
      ((carrierP χ H (p.1 - p.2) - carrierP χ H p.1 : ℝ) : ℂ)) * v (p.1 - p.2))
  exact ((Complex.continuous_ofReal.measurable.comp (hℓH.comp measurable_fst)).mul
      ((hq.comp hm).mul (Complex.continuous_ofReal.measurable.comp
      ((hχH.comp hs).sub (hχH.comp measurable_fst))))).mul (hv.comp hs)

private theorem highCutoffCommutatorKernel_eq_zero_of_small_shift
    {H b c : ℝ} {χ ℓ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 < H) (hc : 0 < c)
    (hplateau : ∀ t, b ≤ t → χ t = 1) (hleft : ∀ t, t < b + c → ℓ t = 0)
    (x z : Space) (hz : ‖z‖ < c / H) :
    highCutoffCommutatorKernel H χ ℓ q v x z = 0 := by
  by_cases hout : b + c ≤ H * japaneseBracket x
  · have hin : b ≤ H * japaneseBracket (x - z) := by
      by_contra! h
      exact (not_le_of_gt hz) (high_cutoff_shift_separation hH x z hout h.le)
    rw [highCutoffCommutatorKernel,
      show carrierP χ H (x - z) = 1 from hplateau _ hin,
      show carrierP χ H x = 1 from hplateau _ (le_trans (by linarith only [hc]) hout)]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
  · rw [highCutoffCommutatorKernel, show carrierP ℓ H x = 0 from hleft _ (lt_of_not_ge hout)]
    simp only [Complex.ofReal_zero, zero_mul]

/-- A high left Fourier localization separated from the transition of `P₁`
gains `(H/c)^m` in the commutator. The coefficient is of order `j`;
the bound uses the input spatial `H^j` norm and the absolute shift moment
of degree `j+m`. The shift measure may contain the constant coefficient atom. -/
theorem memLp_high_cutoff_commutator {σ : Measure Space} [SFinite σ]
    {H b c A : ℝ} {χ ℓ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (j m : ℕ) (hH : 0 < H) (hc : 0 < c) (hA : 0 ≤ A)
    (hχm : Measurable χ) (hℓm : Measurable ℓ) (hv : Measurable v)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hℓ : ∀ t, |ℓ t| ≤ 1)
    (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hleft : ∀ t, t < b + c → ℓ t = 0)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ z x, ‖q z x‖ ≤ A * japaneseBracket x ^ j)
    (hmoment : Integrable (fun z : Space ↦ japaneseBracket z ^ (j + m)) σ)
    (hv₂ : MemLp (fun x ↦ japaneseBracket x ^ j • v x) 2 volume) :
    let K := highCutoffCommutatorKernel H χ ℓ q v
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) σ) ∧
      MemLp (fun x ↦ ∫ z, K x z ∂σ) 2 volume ∧
      norm₂ (fun x ↦ ∫ z, K x z ∂σ) ≤
        (A * 2 ^ j * (H / c) ^ m * ∫ z, japaneseBracket z ^ (j + m) ∂σ) *
          norm₂ (fun x ↦ japaneseBracket x ^ j • v x) := by
  let S := {z : Space | c / H ≤ ‖z‖}
  let B := S.indicator (fun z ↦ (A * 2 ^ j) * japaneseBracket z ^ j)
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hB : Integrable B σ :=
    ((integrable_japaneseBracket_pow_of_le hmoment (Nat.le_add_right j m)).const_mul
      (A * 2 ^ j)).indicator hS
  have hB₀ (z : Space) : 0 ≤ B z :=
    indicator_nonneg (fun z _ ↦ mul_nonneg (by positivity)
      (pow_nonneg (japaneseBracket_pos z).le j)) _
  have hor := measurable_highCutoffCommutatorKernel (H := H) hχm hℓm hq hv
  have hdom (x z : Space) :
      ‖highCutoffCommutatorKernel H χ ℓ q v x z‖ ≤
        B z * ‖japaneseBracket (x - z) ^ j • v (x - z)‖ := by
    by_cases hz : z ∈ S
    · rw [highCutoffCommutatorKernel]
      dsimp only [B]
      rw [indicator_of_mem hz]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        abs_of_nonneg (pow_nonneg (japaneseBracket_pos (x - z)).le j)]
      have hmid : x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z := by module
      have hb : japaneseBracket (x - (1 / 2 : ℝ) • z) ≤
          2 * japaneseBracket (x - z) * japaneseBracket z := by
        rw [hmid]
        have h := japaneseBracket_add_le_mul (x - z) ((1 / 2 : ℝ) • z)
        have ht : japaneseBracket ((1 / 2 : ℝ) • z) ≤ japaneseBracket z := by
          unfold japaneseBracket
          apply Real.sqrt_le_sqrt
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
          nlinarith only [sq_nonneg ‖z‖]
        calc
          _ ≤ (2 * japaneseBracket ((1 / 2 : ℝ) • z)) * japaneseBracket (x - z) := h
          _ ≤ (2 * japaneseBracket z) * japaneseBracket (x - z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
              (japaneseBracket_pos _).le
          _ = _ := by ring
      have hdiff : |carrierP χ H (x - z) - carrierP χ H x| ≤ 1 := by
        have hi := hχ (H * japaneseBracket (x - z))
        have ho := hχ (H * japaneseBracket x)
        refine abs_le.2 ⟨?_, ?_⟩
        · simpa only [carrierP, zero_sub] using sub_le_sub hi.1 ho.2
        · simpa only [carrierP, sub_zero] using sub_le_sub hi.2 ho.1
      rw [← mul_assoc (A * 2 ^ j * japaneseBracket z ^ j)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ‖q z (x - (1 / 2 : ℝ) • z)‖ * 1 := by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hℓ _)) hdiff
            (abs_nonneg _) (norm_nonneg _)
        _ ≤ A * (2 * japaneseBracket (x - z) * japaneseBracket z) ^ j := by
          rw [mul_one]
          exact (hqA _ _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (japaneseBracket_pos _).le hb _) hA)
        _ = _ := by simp only [mul_pow]; ring
    · have hzero : highCutoffCommutatorKernel H χ ℓ q v x z = 0 :=
        highCutoffCommutatorKernel_eq_zero_of_small_shift hH hc hplateau hleft x z
          (lt_of_not_ge hz)
      dsimp only [B]
      rw [hzero, indicator_of_notMem hz, zero_mul, norm_zero]
  obtain ⟨hi, hm₂, hnorm⟩ := memLp_integral_of_norm_le_shift hor.aestronglyMeasurable
    hB (.of_forall hB₀) hv₂ (.of_forall fun x ↦ .of_forall (hdom x))
  refine ⟨hi, hm₂, hnorm.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  dsimp only [B]
  rw [integral_indicator hS, integral_const_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (weyl_measure_shift_tail hc hH hmoment)
    (show 0 ≤ A * (2 : ℝ) ^ j by positivity)

/-- A coefficient of order `n+1` commuted with the high cutoff is bounded
by the saturated input of order `n`. Taking `n=0` controls the spatial
drift commutator on the velocity by `q₀HDw`. -/
theorem memLp_high_cutoff_commutator_saturated {σ : Measure Space} [SFinite σ]
    {H b A : ℝ} {L : NNReal} {χ ℓ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (n : ℕ) (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hℓm : Measurable ℓ) (hv : Measurable v)
    (hℓ : ∀ t, |ℓ t| ≤ 1) (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ z x, ‖q z x‖ ≤ A * japaneseBracket x ^ (n + 1))
    (hmoment : Integrable (fun z : Space ↦ japaneseBracket z ^ (n + 3)) σ)
    (hv₂ : MemLp (fun x ↦ japaneseBracket x ^ n • (carrierR H x • v x)) 2 volume) :
    let K := highCutoffCommutatorKernel H χ ℓ q v
    let C := A * 2 ^ (n + 1) * ((L : ℝ) * (2 + b) * Real.sqrt 2)
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) σ) ∧
      MemLp (fun x ↦ ∫ z, K x z ∂σ) 2 volume ∧
      norm₂ (fun x ↦ ∫ z, K x z ∂σ) ≤
        (C * ∫ z, japaneseBracket z ^ (n + 3) ∂σ) *
          norm₂ (fun x ↦ japaneseBracket x ^ n • (carrierR H x • v x)) := by
  let C := A * 2 ^ (n + 1) * ((L : ℝ) * (2 + b) * Real.sqrt 2)
  let B (z : Space) := C * japaneseBracket z ^ (n + 3)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hdom (x z : Space) :
      ‖highCutoffCommutatorKernel H χ ℓ q v x z‖ ≤ B z *
        ‖japaneseBracket (x - z) ^ n • (carrierR H (x - z) • v (x - z))‖ := by
    let y := x - z
    let J := japaneseBracket y
    let Z := japaneseBracket z
    let d := |carrierP χ H y - carrierP χ H x|
    let r := carrierR H y
    have hJ : 0 < J := japaneseBracket_pos _
    have hZ : 1 ≤ Z := one_le_japaneseBracket _
    have hr : 0 ≤ r := mul_nonneg hH (carrierQ_pos_le_bracket H _).1.le
    have hd : 0 ≤ d := abs_nonneg _
    have hmid : x - (1 / 2 : ℝ) • z = y + (1 / 2 : ℝ) • z := by
      dsimp only [y]
      module
    have hmidb : japaneseBracket (x - (1 / 2 : ℝ) • z) ≤ (2 * Z) * J := by
      rw [hmid]
      calc
        _ ≤ japaneseBracket y + ‖(1 / 2 : ℝ) • z‖ := japaneseBracket_add_le _ _
        _ ≤ J + Z := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
          exact add_le_add (le_refl J)
            ((mul_le_of_le_one_left (norm_nonneg z) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
              (norm_le_japaneseBracket z))
        _ ≤ (2 * Z) * J := by
          rw [two_mul, add_mul]
          exact add_le_add (le_mul_of_one_le_left hJ.le hZ)
            (le_mul_of_one_le_right (japaneseBracket_pos _).le (one_le_japaneseBracket y))
    have hdJ : d * J ≤ ((L : ℝ) * (2 + b) * Real.sqrt 2) * Z ^ 2 * r := calc
      _ ≤ ((L : ℝ) * ‖z‖ * (1 + b + ‖z‖) * Real.sqrt 2) * r :=
        abs_high_carrierP_sub_mul_bracket_le hH hH₁ hb hχ hplateau x z
      _ ≤ ((L : ℝ) * (2 + b) * Real.sqrt 2) * Z ^ 2 * r := by
        have hz : ‖z‖ ≤ Z := norm_le_japaneseBracket _
        have hbZ : 1 + b + ‖z‖ ≤ (2 + b) * Z := calc
          _ ≤ (1 + b) * Z + Z :=
            add_le_add (le_mul_of_one_le_right (by positivity) hZ) hz
          _ = _ := by ring
        have h := mul_le_mul hz hbZ (by positivity : 0 ≤ 1 + b + ‖z‖)
          (japaneseBracket_pos z).le
        calc
          _ = ((L : ℝ) * Real.sqrt 2) * (‖z‖ * (1 + b + ‖z‖)) * r := by ring
          _ ≤ ((L : ℝ) * Real.sqrt 2) * (Z * ((2 + b) * Z)) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hr
          _ = _ := by ring
    have hqJ : ‖q z (x - (1 / 2 : ℝ) • z)‖ ≤ A * ((2 * Z) * J) ^ (n + 1) :=
      (hqA _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos _).le hmidb _) hA)
    simp only [highCutoffCommutatorKernel, norm_mul, Complex.norm_real, norm_smul,
      Real.norm_eq_abs]
    change |carrierP ℓ H x| * (‖q z (x - (1 / 2 : ℝ) • z)‖ * d) * ‖v y‖ ≤
      B z * (|J ^ n| * (|r| * ‖v y‖))
    rw [abs_of_nonneg (pow_nonneg hJ.le n), abs_of_nonneg hr]
    calc
      _ ≤ (A * ((2 * Z) * J) ^ (n + 1)) * d * ‖v y‖ :=
        mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hd) (hℓ _)).trans
            (mul_le_mul_of_nonneg_right hqJ hd)) (norm_nonneg _)
      _ = (A * (2 * Z) ^ (n + 1) * J ^ n) * (d * J) * ‖v y‖ := by
        rw [mul_pow, pow_succ J]
        ring
      _ ≤ (A * (2 * Z) ^ (n + 1) * J ^ n) *
          (((L : ℝ) * (2 + b) * Real.sqrt 2) * Z ^ 2 * r) * ‖v y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdJ
          (mul_nonneg (mul_nonneg hA (pow_nonneg (by positivity) _)) (pow_nonneg hJ.le _)))
          (norm_nonneg _)
      _ = _ := by
        dsimp only [B, C, Z]
        rw [mul_pow, show n + 3 = (n + 1) + 2 by omega, pow_add]
        ring
  have hK := measurable_highCutoffCommutatorKernel (H := H) hχ.continuous.measurable hℓm hq hv
  obtain ⟨hi, hm, hn⟩ := memLp_integral_of_norm_le_shift (B := B) hK.aestronglyMeasurable
    (hmoment.const_mul C) (.of_forall fun z ↦ mul_nonneg hC
      (pow_nonneg (japaneseBracket_pos z).le _)) hv₂
    (.of_forall fun x ↦ .of_forall (hdom x))
  exact ⟨hi, hm, by simpa only [B, integral_const_mul] using hn⟩

/-- The separated transport commutator has an arbitrary fixed power of
smallness on the saturated velocity input, using further absolute shift
moments. The output localization can be one all the way to infinity. -/
theorem norm_high_cutoff_commutator_saturated_tail_le {σ : Measure Space} [SFinite σ]
    {H b c A : ℝ} {L : NNReal} {χ ℓ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ}
    (n m : ℕ) (hH : 0 < H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hc : 0 < c) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hℓm : Measurable ℓ) (hv : Measurable v)
    (hℓ : ∀ t, |ℓ t| ≤ 1)
    (hplateau : ∀ t, b ≤ t → χ t = 1) (hleft : ∀ t, t < b + c → ℓ t = 0)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ z x, ‖q z x‖ ≤ A * japaneseBracket x ^ (n + 1))
    (hmoment : Integrable (fun z : Space ↦ japaneseBracket z ^ (n + 3 + m)) σ)
    (hv₂ : MemLp (fun x ↦ japaneseBracket x ^ n • (carrierR H x • v x)) 2 volume) :
    let K := highCutoffCommutatorKernel H χ ℓ q v
    let C := A * 2 ^ (n + 1) * ((L : ℝ) * (2 + b) * Real.sqrt 2)
    MemLp (fun x ↦ ∫ z, K x z ∂σ) 2 volume ∧
      norm₂ (fun x ↦ ∫ z, K x z ∂σ) ≤
        (C * (H / c) ^ m * ∫ z, japaneseBracket z ^ (n + 3 + m) ∂σ) *
          norm₂ (fun x ↦ japaneseBracket x ^ n • (carrierR H x • v x)) := by
  intro K C
  let S := {z : Space | c / H ≤ ‖z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have heq (x : Space) : (∫ z, K x z ∂σ.restrict S) = ∫ z, K x z ∂σ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      exact (highCutoffCommutatorKernel_eq_zero_of_small_shift hH hc hplateau hleft
        x z (lt_of_not_ge hz) : K x z = 0).symm
  have hmoment' := integrable_japaneseBracket_pow_of_le hmoment (Nat.le_add_right (n + 3) m)
  obtain ⟨_, hm, hn⟩ := memLp_high_cutoff_commutator_saturated (σ := σ.restrict S) n
    hH.le hH₁ hb hA hχ hℓm hv hℓ hplateau hq hqA hmoment'.integrableOn hv₂
  change MemLp (fun x ↦ ∫ z, K x z ∂σ.restrict S) 2 volume at hm
  change norm₂ (fun x ↦ ∫ z, K x z ∂σ.restrict S) ≤ _ at hn
  simp only [heq] at hm hn
  refine ⟨hm, hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  change C * (∫ z in S, japaneseBracket z ^ (n + 3) ∂σ) ≤ _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (weyl_measure_shift_tail hc hH hmoment) hC

/-- The exact localized kernel is the difference of the two ordered Weyl
actions against the frequency multiplier. -/
theorem integral_high_cutoff_commutator_eq {σ : Measure Space} (H : ℝ)
    (χ ℓ : ℝ → ℝ) (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hv : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * v (x - z)) σ)
    (hχv : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ H (x - z) : ℂ) * v (x - z))) σ) :
    (∫ z, highCutoffCommutatorKernel H χ ℓ q v x z ∂σ) =
      (carrierP ℓ H x : ℂ) *
        (weylFourierOp σ q (fun y ↦ (carrierP χ H y : ℂ) * v y) x -
          (carrierP χ H x : ℂ) * weylFourierOp σ q v x) := by
  rw [weylFourierOp, weylFourierOp, ← integral_const_mul, ← integral_sub hχv
    (hv.const_mul (carrierP χ H x : ℂ)), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  rw [highCutoffCommutatorKernel, Complex.ofReal_sub]
  ring

/-- The first Weyl bracket of the reciprocal potential and the dispersion vanishes
where the reciprocal denominator is nonzero and the profiles are differentiable.
This applies for any cutoff value, including in the transition region. -/
theorem reciprocal_potential_bracket_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ d, B d d = 0) {lam : E → ℝ} {χ : ℝ → ℝ} {V H : ℝ} {x : E}
    (hH : H ≠ 0) (hlam₀ : lam x ≠ 0) (hlam : DifferentiableAt ℝ lam x)
    (hχ : DifferentiableAt ℝ χ (H * lam x)) :
    B (fderiv ℝ (fun y ↦ χ (H * lam y) * (V / (H * lam y))) x)
      (fderiv ℝ lam x) = 0 := by
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ H * t) (lam x) :=
    (differentiableAt_const H).mul differentiableAt_id
  have hprofile : DifferentiableAt ℝ (fun t : ℝ ↦ χ (H * t) * (V / (H * t))) (lam x) :=
    (hχ.comp (lam x) hd).mul ((differentiableAt_const V).div hd (mul_ne_zero hH hlam₀))
  simpa only [Function.comp_def, id_eq] using
    weyl_poisson_bracket_comp_eq_zero B hB hlam hprofile differentiableAt_id

/-- Where the reciprocal cutoff is one, the principal product is exactly `V/H`.
The first Weyl bracket vanishes under the hypotheses of `reciprocal_potential_bracket_zero`,
independently of the cutoff value. -/
theorem reciprocal_potential_principal_and_bracket {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ d, B d d = 0) {lam : E → ℝ} {χ : ℝ → ℝ} {V H : ℝ} {x : E}
    (hH : H ≠ 0) (hlam₀ : lam x ≠ 0) (hlam : DifferentiableAt ℝ lam x)
    (hχ : DifferentiableAt ℝ χ (H * lam x)) (hone : χ (H * lam x) = 1) :
    (χ (H * lam x) * (V / (H * lam x))) * lam x = V / H ∧
      B (fderiv ℝ (fun y ↦ χ (H * lam y) * (V / (H * lam y))) x)
        (fderiv ℝ lam x) = 0 := by
  constructor
  · rw [hone, one_mul]
    field_simp [hH, hlam₀]
  · exact reciprocal_potential_bracket_zero B hB hH hlam₀ hlam hχ

/-- The product of an order-minus-one reciprocal amplitude with the
order-one dispersion amplitude has a second-order Fourier shift remainder.
With high input support, its unweighted norm gains two powers of `H`.
Thus applying `H⁻²` to this remainder still costs only the unweighted input
norm. The bound requires no upper bound on the input frequency. -/
theorem memLp_high_reciprocal_pair_remainder {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {H a : ℝ}
    (hH : 0 < H) (ha : 0 < a)
    (hq : WeylAmplitudeBounds q (-1)) (hf : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hv : Measurable v) (hv₂ : MemLp v 2 volume)
    (hs : ∀ x, H * japaneseBracket x < a → v x = 0) :
    let R := weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v
    let C := ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
      ((∫ z, weylPairMoment (-2) (-2) z ∂μ) * (∫ z, weylPairMoment (-2) (-2) z ∂ν))
    MemLp R 2 volume ∧ norm₂ ((H ^ 2)⁻¹ • R) ≤ (C / a ^ 2) * norm₂ v := by
  let G (x : Space) := japaneseBracket x ^ (-2 : ℝ) • v x
  have hd : 0 ≤ (H / a) ^ 2 := sq_nonneg _
  have hbd (x : Space) : ‖G x‖ ≤ ‖((H / a) ^ 2 : ℝ) • v x‖ := by
    by_cases hx : H * japaneseBracket x < a
    · simp only [G, hs x hx, smul_zero, norm_zero, le_refl]
    · simp only [G, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd,
        abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hb : a / H ≤ japaneseBracket x := by
        rw [div_le_iff₀ hH, mul_comm]
        exact le_of_not_gt hx
      have h := (Real.rpow_le_rpow_of_nonpos (div_pos ha hH) hb
        (show (-2 : ℝ) ≤ 0 by norm_num))
      convert h using 1
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (div_nonneg ha.le hH.le),
        Real.rpow_two, ← inv_pow, inv_div]
  have hdom := hv₂.const_smul ((H / a) ^ 2)
  have hGi : MemLp G 2 volume :=
    hdom.of_le ((continuous_japaneseBracket_rpow (-2)).measurable.smul hv).aestronglyMeasurable
      (.of_forall hbd)
  have hGn : norm₂ G ≤ (H / a) ^ 2 * norm₂ v := by
    have h := lpNorm_mono_real hdom.norm hbd
    change norm₂ G ≤ lpNorm (fun x ↦ ‖(((H / a) ^ 2 : ℝ) • v) x‖) 2 volume at h
    rwa [lpNorm_norm hdom.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg hd] at h
  have ht : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  obtain ⟨_, hR, hRn⟩ := memLp_weyl_pair_remainder (v := v) (-2) hq hf
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by simpa only [ht] using hμ) (by simpa only [ht] using hν) hv hGi
  rw [ht] at hR hRn
  simp only [sub_self, Real.rpow_zero, one_smul] at hR hRn
  intro R C
  change norm₂ R ≤ C * norm₂ G at hRn
  have hC : 0 ≤ C := by
    have nonneg_bound {u c t : ℝ} (h : u ≤ c * japaneseBracket (0 : Space) ^ t)
        (hu : 0 ≤ u) : 0 ≤ c :=
      nonneg_of_mul_nonneg_left (hu.trans h)
        (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
    have hc₀ := nonneg_bound (hq.norm_le 0 0) (norm_nonneg _)
    have hc₁ := nonneg_bound (hq.norm_fderiv_le 0 0) (norm_nonneg _)
    have hc₂ := nonneg_bound (hq.norm_second_fderiv_le 0 0) (ContinuousLinearMap.opNorm_nonneg _)
    have hd₀ := nonneg_bound (hf.norm_le 0 0) (norm_nonneg _)
    have hd₁ := nonneg_bound (hf.norm_fderiv_le 0 0) (norm_nonneg _)
    have hd₂ := nonneg_bound (hf.norm_second_fderiv_le 0 0) (ContinuousLinearMap.opNorm_nonneg _)
    have hW (z : Space) : 0 ≤ weylPairMoment (-2) (-2) z := by
      unfold weylPairMoment
      exact Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _
    have hM := integral_nonneg (μ := μ) (f := weylPairMoment (-2) (-2)) hW
    have hN := integral_nonneg (μ := ν) (f := weylPairMoment (-2) (-2)) hW
    dsimp only [C]
    positivity
  refine ⟨hR, ?_⟩
  change lpNorm ((H ^ 2)⁻¹ • R) 2 volume ≤ _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg H))]
  calc
    _ ≤ (H ^ 2)⁻¹ * (C * ((H / a) ^ 2 * norm₂ v)) :=
      mul_le_mul_of_nonneg_left (hRn.trans (mul_le_mul_of_nonneg_left hGn hC))
        (inv_nonneg.mpr (sq_nonneg H))
    _ = _ := by field_simp [hH.ne', ha.ne']

end NLW
