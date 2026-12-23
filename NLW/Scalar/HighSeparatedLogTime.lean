module

public import NLW.Scalar.HighRiccatiWeylEnvelope
import Mathlib.Tactic.NormNum

/-! # The separated fast current on the positive time half-line -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

/-- The combined fast entry vanishes in the spacetime pairing on positive time
for the cutoff `N n t = Real.log (1 / H n t) / a` at the scale
`H n t = h n * Real.exp (-δ * t)`. The minimum cutoff at time zero tends
to infinity, and the amplitude is uniformly bounded by a constant times
`h n ^ (7 / 2 : ℝ)` for all sufficiently large indices. -/
theorem tendsto_integral_high_separated_fast_entry_log_time
    {K : Set Space} (hK : IsCompact K) {a δ : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hδ : 0 < δ) (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) {B D M : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    {q g : ℕ → ℝ → Space → Space → ℝ} {q₀ g₀ : ℕ → ℝ → Space → ℝ}
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ}
    (hhpos : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hq : ∀ n t, 0 < t → ∀ ξ, ContDiff ℝ ∞ (fun y ↦ q n t y ξ))
    (hg : ∀ n t, 0 < t → ∀ ξ, ContDiff ℝ ∞ (fun y ↦ g n t y ξ))
    (hext : ∀ n t, 0 < t → ∀ ξ y, y ∉ K → q n t y ξ = q₀ n t ξ ∧ g n t y ξ = g₀ n t ξ)
    (hqB : ∀ n t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m ≤ 12,
      ‖iteratedFDeriv ℝ m (fun x ↦ q n t x ξ) y‖ ≤ B)
    (hgD : ∀ n t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) → ∀ m, 1 ≤ m → m ≤ 12 →
      ‖iteratedFDeriv ℝ m (fun x ↦ g n t x ξ) y‖ ≤ D ^ m)
    (other : Bool) (i j : Fin 2) {u v : ℕ → ℝ × Space → ℂ}
    (hum : ∀ n, Measurable (u n)) :
    let H (n : ℕ) (t : ℝ) := h n * Real.exp (-δ * t)
    let N (n : ℕ) (t : ℝ) := Real.log (1 / H n t) / a
    let τ := (volume : Measure ℝ).restrict (Ioi 0)
    let A (n : ℕ) (p : ℝ × Space × Space) := highRiccatiShiftAmplitude
      (fun y ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g n p.1 y ξ)) (q n p.1 y ξ))
      (fun ξ ↦ highRiccatiFastDefect other a V (H n p.1) (θ n p.1)
        (Real.exp (g₀ n p.1 ξ)) (q₀ n p.1 ξ)) i j p.2.1 p.2.2
    (∀ᶠ n in atTop, ∀ t, 0 < t → ∀ ξ y, y ∈ tsupport (fun x ↦ q n t x ξ) →
      10 * N n t < Real.exp (g n t y ξ)) →
    (∀ n, MemLp (u n) 2 (τ.prod volume)) →
    (∀ n, MemLp (v n) 2 (τ.prod volume)) →
    (∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M) →
    (∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M) →
    (∀ n, Measurable (A n)) →
    Tendsto (fun n ↦ ∫ x, timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n) x *
      conj (v n x) ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro H N τ A hs hu hv huB hvB hAm
  obtain ⟨C, hC, hfast⟩ := exists_high_riccati_fast_amplitude_bound hK ha hV hper hreal hB hD
  have hHzero n : H n 0 = h n := by
    simp only [H, mul_zero, Real.exp_zero, mul_one]
  have hhwithin : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, hhpos⟩
  have hmin : Tendsto (fun n ↦ N n 0) atTop atTop := by
    simpa only [N, hHzero, one_div, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hhwithin)).atTop_div_const ha
  have hlarge : ∀ᶠ n in atTop,
      max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))) < 10 * N n 0 :=
    (hmin.const_mul_atTop (by norm_num : (0 : ℝ) < 10)).eventually_gt_atTop _
  let m := highSignedShiftMeasure.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hM : 0 ≤ M := lpNorm_nonneg.trans (huB 0)
  let ε (n : ℕ) := C * h n ^ (7 / 2 : ℝ)
  refine squeeze_zero_norm' (a := fun n ↦ (m * ε n) * M * M) ?_ ?_
  · filter_upwards [hhpos, hh.eventually_lt_const (by norm_num : (0 : ℝ) < 1), hlarge, hs]
      with n hn hn₁ hnN hns
    have hε : 0 ≤ ε n := mul_nonneg hC (Real.rpow_nonneg hn.le _)
    have hA (t : ℝ) (ht : 0 < t) (z ξ : Space) : ‖A n (t, z, ξ)‖ ≤ ε n := by
      have hHp : 0 < H n t := mul_pos hn (Real.exp_pos _)
      have hHle : H n t ≤ h n :=
        mul_le_of_le_one_right hn.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht.le))
      have hH₁ : H n t ≤ 1 := hHle.trans hn₁.le
      have hNt : N n 0 ≤ N n t := by
        simp only [N, hHzero]
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos one_pos hn) (one_div_le_one_div_of_le hHp hHle)) ha.le
      have hNlarge := hnN.trans_le (mul_le_mul_of_nonneg_left hNt (by norm_num))
      have hlog₀ : 0 ≤ Real.log (1 / H n t) :=
        Real.log_nonneg ((one_le_div₀ hHp).mpr hH₁)
      have hlog : 9 * Real.log (1 / H n t) ≤ a * (10 * N n t) := by
        have hcancel : N n t * a = Real.log (1 / H n t) := div_mul_cancel₀ _ ha.ne'
        rw [mul_comm a, mul_assoc, hcancel]
        exact mul_le_mul_of_nonneg_right (by norm_num) hlog₀
      refine (hfast (q n t) (g n t) (q₀ n t) (g₀ n t) (N n t) (H n t) (θ n t) other
        hNlarge hHp hH₁ hlog (hq n t ht) (hg n t ht) (hext n t ht) (hns t ht)
        (hqB n t ht) (hgD n t ht) i j z ξ).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHp.le hHle (by norm_num)) hC
    have hW : MemLp (timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n)) 2
          (τ.prod volume) ∧
        lpNorm (timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n)) 2 (τ.prod volume) ≤
          (m * ε n) * lpNorm (u n) 2 (τ.prod volume) := by
      have hae : ∀ᵐ t ∂τ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
      have hw := memLp_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (τ := τ)
        (A := fun _ ↦ ε n) 0 0 (hAm n) (hum n) (C := m * ε n)
        (hae.mono fun t ht ↦ .of_forall fun z ξ ↦ by
          simpa only [Real.rpow_zero, mul_one] using hA t ht z ξ)
        (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using
          (integrable_const (ε n) : Integrable (fun _ ↦ ε n) highSignedShiftMeasure))
        (mul_nonneg hm hε) (by simp [m, integral_const])
        (by simpa only [spatialFourierWeight_zero] using hu n)
      simpa only [sub_self, spatialFourierWeight_zero] using hw
    let W := timeWeylShiftIntegral highSignedShiftMeasure (A n) (u n)
    have hpair : ‖∫ x, W x * conj (v n x) ∂(τ.prod volume)‖ ≤
        lpNorm W 2 (τ.prod volume) * lpNorm (v n) 2 (τ.prod volume) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [norm_mul, Complex.norm_conj]
      have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hW₂ : MemLp W (ENNReal.ofReal (2 : ℝ)) (τ.prod volume) := by
        simpa only [h₂] using hW.1
      have hv₂ : MemLp (v n) (ENNReal.ofReal (2 : ℝ)) (τ.prod volume) := by
        simpa only [h₂] using hv n
      have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hW₂ hv₂
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hW.1.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
        ENNReal.ofNat_ne_top (hv n).aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofNat, one_div] using hCS
    exact hpair.trans
      (mul_le_mul ((hW.2).trans (mul_le_mul_of_nonneg_left (huB n) (mul_nonneg hm hε)))
        (hvB n) lpNorm_nonneg (mul_nonneg (mul_nonneg hm hε) hM))
  · have hz : Tendsto (fun n ↦ h n ^ (7 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_rpow_const 0 (7 / 2)
        (Or.inr (by norm_num))).tendsto.comp hh
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hz)).mul_const M).mul_const M

end NLW
