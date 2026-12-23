module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outgoing energy with zero radial commutations

The scalar estimate for the normalized squared energy uses an exponential
integrating factor and remains valid when the energy vanishes.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace NLW

private theorem primitive_hasDerivAt_on_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x := by
  have hcont := (hf x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun t ht => (hf t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)) x hx) hcont

/-- The integrating factor `exp (-∫ k)` gives an inhomogeneous scalar bound. -/
theorem le_exp_integral_mul_add_integral_of_hasDerivAt_le
    {u u' k f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hkn : ∀ t ∈ Icc a b, 0 ≤ k t) (hfn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hle : ∀ t ∈ Ioo a b, u' t ≤ k t * u t + f t) :
    u b ≤ Real.exp (∫ t in a..b, k t) * (u a + ∫ t in a..b, f t) := by
  let I := fun x => ∫ t in a..x, k t
  let w := fun x => Real.exp (-I x)
  have hcI : ContinuousOn I (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact continuousOn_primitive_interval' (hk.intervalIntegrable_of_Icc hab) left_mem_uIcc
  have hcw : ContinuousOn w (Icc a b) := Real.continuous_exp.comp_continuousOn hcI.neg
  have hcf : ContinuousOn (fun t => w t * f t) (Icc a b) := hcw.mul hf
  let v := fun x => w x * u x - ∫ t in a..x, w t * f t
  have hcv : ContinuousOn v (Icc a b) := by
    apply (hcw.mul hu).sub
    rw [← uIcc_of_le hab]
    exact continuousOn_primitive_interval' (hcf.intervalIntegrable_of_Icc hab) left_mem_uIcc
  have hv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt v ((w t * (-k t)) * u t + w t * u' t - w t * f t) t :=
    (((primitive_hasDerivAt_on_Ioo hk ht).neg.exp).mul (hd t ht)).sub
      (primitive_hasDerivAt_on_Ioo hcf ht)
  have hvanti : AntitoneOn v (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcv
    · rw [interior_Icc]
      exact fun t ht => (hv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hv t ht).deriv]
      have hh := mul_le_mul_of_nonneg_left (hle t ht) (Real.exp_pos (-I t)).le
      linarith only [show w t * u' t ≤ w t * (k t * u t + f t) from hh]
  have hvab := hvanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hwf : (∫ t in a..b, w t * f t) ≤ ∫ t in a..b, f t := by
    apply integral_mono_on hab (hcf.intervalIntegrable_of_Icc hab)
      (hf.intervalIntegrable_of_Icc hab)
    intro t ht
    have hI : 0 ≤ I t := integral_nonneg ht.1 (fun r hr =>
      hkn r (Icc_subset_Icc_right ht.2 hr))
    have hw : w t ≤ 1 := by simpa [w] using Real.exp_le_exp.mpr (neg_nonpos.mpr hI)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (hfn t ht)
  have hwab : w b * u b ≤ u a + ∫ t in a..b, f t := by
    change w b * u b - (∫ t in a..b, w t * f t) ≤
      w a * u a - (∫ t in a..a, w t * f t) at hvab
    have hwa : w a = 1 := by simp [w, I]
    rw [hwa, one_mul, integral_same, sub_zero] at hvab
    linarith only [hvab, hwf]
  have hcancel : Real.exp (I b) * w b = 1 := by
    dsimp only [w]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    u b = Real.exp (I b) * (w b * u b) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hwab (Real.exp_pos _).le

/-- A squared-energy differential inequality controls its square root,
including at zero energy, by regularizing with a positive constant. -/
theorem sqrt_le_exp_integral_mul_add_integral_of_energy
    {q q' k f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : ContinuousOn q (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hqn : ∀ t ∈ Icc a b, 0 ≤ q t)
    (hkn : ∀ t ∈ Icc a b, 0 ≤ k t) (hfn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt q (q' t) t)
    (hle : ∀ t ∈ Ioo a b, q' t ≤ 2 * k t * q t + 2 * f t * √(q t)) :
    √(q b) ≤ Real.exp (∫ t in a..b, k t) * (√(q a) + ∫ t in a..b, f t) := by
  have hreg (δ : ℝ) (hδ : 0 < δ) :
      √(q b + δ) ≤ Real.exp (∫ t in a..b, k t) * (√(q a + δ) + ∫ t in a..b, f t) := by
    apply le_exp_integral_mul_add_integral_of_hasDerivAt_le
      (u := fun t => √(q t + δ)) (u' := fun t => q' t / (2 * √(q t + δ)))
      hab (Real.continuous_sqrt.comp_continuousOn (hq.add_const δ)) hk hf hkn hfn
    · intro t ht
      exact ((hd t ht).add_const δ).sqrt (add_pos_of_nonneg_of_pos
        (hqn t (Ioo_subset_Icc_self ht)) hδ).ne'
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      have hp : 0 < √(q t + δ) := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hqn t ht') hδ)
      have hs := Real.sq_sqrt (add_nonneg (hqn t ht') hδ.le)
      have hm := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := q t) hδ.le))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hfn t ht'))
      have hkδ := mul_nonneg (hkn t ht') hδ.le
      apply (div_le_iff₀ (mul_pos (by norm_num) hp)).2
      calc
        q' t ≤ 2 * k t * q t + 2 * f t * √(q t) := hle t ht
        _ ≤ 2 * k t * (q t + δ) + 2 * f t * √(q t + δ) := by
          nlinarith only [hm, hkδ]
        _ = 2 * k t * √(q t + δ) ^ 2 + 2 * f t * √(q t + δ) := by rw [hs]
        _ = _ := by ring
  have hl : Continuous (fun δ : ℝ => √(q b + δ)) := by fun_prop
  have hr : Continuous (fun δ : ℝ =>
      Real.exp (∫ t in a..b, k t) * (√(q a + δ) + ∫ t in a..b, f t)) := by fun_prop
  have hlim := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt (s := Ioi 0) (x := 0))
    (hr.continuousWithinAt (s := Ioi 0) (x := 0))
    (eventually_nhdsWithin_of_forall fun δ hδ => hreg δ hδ)
  simpa only [add_zero] using hlim

/-- The six terms controlling the scalar coefficient in the outgoing low energy. -/
@[expose] noncomputable def outgoingLowCoefficient
    (a ε M : ℝ) (D : ℕ) (t : ℝ) : ℝ :=
  1 + 1 / √t + ε / t + M * ε * (1 + Real.log (t / a)) ^ D / (t * √t) +
    (1 + M * (1 + Real.log (t / a)) ^ D) * ε ^ 2 / t ^ 2 +
    M * ε ^ 2 * (1 + Real.log (t / a)) ^ D / t

/-- Continuity of the scalar coefficient on a positive outgoing interval. -/
theorem continuousOn_outgoingLowCoefficient {a b ε M : ℝ} (ha : 0 < a) (D : ℕ) :
    ContinuousOn (outgoingLowCoefficient a ε M D) (Icc a b) := by
  have ht (t : ℝ) (hm : t ∈ Icc a b) : 0 < t := ha.trans_le hm.1
  have hl : ContinuousOn (fun t => 1 + Real.log (t / a)) (Icc a b) :=
    continuousOn_const.add (Real.continuousOn_log.comp
      (continuousOn_id.div_const a) (fun t hm => (div_pos (ht t hm) ha).ne'))
  have hs : ContinuousOn (fun t : ℝ => √t) (Icc a b) := Real.continuous_sqrt.continuousOn
  have hi : ContinuousOn (fun t : ℝ => t) (Icc a b) := continuousOn_id
  unfold outgoingLowCoefficient
  exact (((((continuousOn_const.add
    (continuousOn_const.div hs (fun t hm => (Real.sqrt_pos.2 (ht t hm)).ne'))).add
    (continuousOn_const.div hi (fun t hm => (ht t hm).ne'))).add
    ((continuousOn_const.mul (hl.pow D)).div (hi.mul hs)
      (fun t hm => mul_ne_zero (ht t hm).ne' (Real.sqrt_pos.2 (ht t hm)).ne'))).add
    (((continuousOn_const.add (continuousOn_const.mul (hl.pow D))).mul continuousOn_const).div
      (hi.pow 2) (fun t hm => pow_ne_zero _ (ht t hm).ne'))).add
    ((continuousOn_const.mul (hl.pow D)).div hi (fun t hm => (ht t hm).ne')))

/-- Every term in the scalar coefficient is nonnegative for nonnegative parameters. -/
theorem outgoingLowCoefficient_nonneg {a ε M t : ℝ} (ha : 0 < a) (ht : a ≤ t)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (D : ℕ) : 0 ≤ outgoingLowCoefficient a ε M D t := by
  have ht' := ha.trans_le ht
  have hl := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using ht))
  unfold outgoingLowCoefficient
  positivity

private theorem continuousOn_log_ratio {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => Real.log (t / a)) (Icc a b) :=
  Real.continuousOn_log.comp (continuousOn_id.div_const a)
    (fun _ ht => (div_pos (ha.trans_le ht.1) ha).ne')

private theorem integral_log_decay_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, Real.exp (-Real.log (t / a) / 4) / t) ≤ 4 := by
  have hlog := continuousOn_log_ratio (b := b) ha
  have hexp : ContinuousOn (fun t => Real.exp (-Real.log (t / a) / 4)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (hlog.neg.div_const 4)
  have hint : IntervalIntegrable (fun t => Real.exp (-Real.log (t / a) / 4) / t) volume a b :=
    (hexp.div continuousOn_id
    (fun t (ht : t ∈ Icc a b) => (ha.trans_le ht.1).ne')).intervalIntegrable_of_Icc hab
  have hcont := hexp.const_mul (-4)
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => -4 * Real.exp (-Real.log (x / a) / 4))
        (Real.exp (-Real.log (t / a) / 4) / t) t := by
    have hp := ha.trans ht.1
    have hl : HasDerivAt (fun x => Real.log (x / a)) t⁻¹ t := by
      convert (Real.hasDerivAt_log (div_pos hp ha).ne').comp t
        ((hasDerivAt_id t).div_const a) using 1
      · rfl
      · rw [inv_div]
        field_simp
    convert ((hl.neg.div_const 4).exp.const_mul (-4)) using 1
    change Real.exp (-Real.log (t / a) / 4) / t =
      -4 * (Real.exp (-Real.log (t / a) / 4) * (-t⁻¹ / 4))
    ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hcont hder hint, div_self ha.ne',
    Real.log_one]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
  have := Real.exp_pos (-Real.log (b / a) / 4)
  linarith

private theorem integral_inv_sqrt_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / √t) ≤ 2 * √b := by
  have hint : IntervalIntegrable (fun t => (1 : ℝ) / √t) volume a b :=
    (continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun t (ht : t ∈ Icc a b) => (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne')
      ).intervalIntegrable_of_Icc hab
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => 2 * √x) (1 / √t) t := by
    convert (Real.hasDerivAt_sqrt (ha.trans ht.1).ne').const_mul 2 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hab
    (Real.continuous_sqrt.continuousOn.const_mul 2) hd hint]
  linarith only [Real.sqrt_nonneg a]

private noncomputable def logPowerConstant (D : ℕ) : ℝ :=
  4 ^ D * (D.factorial : ℝ) * Real.exp (1 / 4)

private theorem logPowerConstant_nonneg (D : ℕ) : 0 ≤ logPowerConstant D := by
  unfold logPowerConstant
  positivity

private theorem log_power_le_exp (D : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) ^ D ≤ logPowerConstant D * Real.exp (v / 4) := by
  have h := (div_le_iff₀ (show 0 < (D.factorial : ℝ) by exact_mod_cast D.factorial_pos)).1
    (Real.pow_div_factorial_le_exp _ (show 0 ≤ (1 + v) / 4 by positivity) D)
  calc
    (1 + v) ^ D = 4 ^ D * ((1 + v) / 4) ^ D := by rw [← mul_pow]; congr 1; ring
    _ ≤ 4 ^ D * (Real.exp ((1 + v) / 4) * (D.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [logPowerConstant, show (1 + v) / 4 = 1 / 4 + v / 4 by ring, Real.exp_add]
      ring

private theorem outgoingLowCoefficient_le_majorant {a ε M S t : ℝ} (D : ℕ)
    (ha : 0 < a) (hε : 0 ≤ ε)
    (hεa : ε ≤ √a) (hMa : M * ε ≤ √a) (ht : a ≤ t) (hS : t ≤ S) :
    outgoingLowCoefficient a ε M D t ≤
      1 + 1 / √t + ((√S + 3 + S) * logPowerConstant D) *
        (Real.exp (-Real.log (t / a) / 4) / t) := by
  let v := Real.log (t / a)
  let L : ℝ := (1 + v) ^ D
  let K := logPowerConstant D
  let Z := Real.exp (-v / 4)
  have hp := ha.trans_le ht
  have hv : 0 ≤ v := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using ht))
  have hL : 1 ≤ L := one_le_pow₀ (by linarith only [hv])
  have hK := logPowerConstant_nonneg D
  have hZ : 0 ≤ Z := (Real.exp_pos _).le
  have hhalf : Real.exp (-v / 2) = √a / √t := by
    rw [show -v / 2 = -(v / 2) by ring, Real.exp_neg]
    have hne := div_pos hp ha
    have hv' : Real.exp (v / 2) = √(t / a) := by
      dsimp only [v]
      rw [← Real.log_sqrt hne.le, Real.exp_log (Real.sqrt_pos.2 hne)]
    rw [hv', Real.sqrt_div hp.le, inv_div]
  have hfull : Real.exp (-v) = a / t := by
    dsimp only [v]
    rw [Real.exp_neg, Real.exp_log (div_pos hp ha), inv_div]
  have hdamp : L * Real.exp (-v / 2) ≤ K * Z := by
    calc
      L * Real.exp (-v / 2) ≤ (K * Real.exp (v / 4)) * Real.exp (-v / 2) :=
        mul_le_mul_of_nonneg_right (log_power_le_exp D hv) (Real.exp_pos _).le
      _ = K * Z := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdamp' : L * Real.exp (-v) ≤ K * Z :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hv]))
      (zero_le_one.trans hL)).trans hdamp
  have he : ε / √t ≤ Real.exp (-v / 2) := by
    rw [hhalf]
    exact div_le_div_of_nonneg_right hεa (Real.sqrt_nonneg _)
  have hm : M * ε / √t ≤ Real.exp (-v / 2) := by
    rw [hhalf]
    exact div_le_div_of_nonneg_right hMa (Real.sqrt_nonneg _)
  have hεsq : ε ^ 2 ≤ a := by
    rw [← Real.sq_sqrt ha.le]
    exact pow_le_pow_left₀ hε hεa 2
  have hMsq : M * ε ^ 2 ≤ a := by
    calc
      M * ε ^ 2 = (M * ε) * ε := by ring
      _ ≤ √a * √a := mul_le_mul hMa hεa hε (Real.sqrt_nonneg _)
      _ = a := Real.mul_self_sqrt ha.le
  have hf1 : ε ≤ √S * (K * Z) := by
    have h₁ : ε / √t ≤ K * Z :=
      he.trans ((le_mul_of_one_le_left (Real.exp_pos _).le hL).trans hdamp)
    have h₂ := (div_le_iff₀ (Real.sqrt_pos.2 hp)).1 h₁
    exact h₂.trans (by rw [mul_comm (√S)]; exact
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (mul_nonneg hK hZ))
  have hf2 : M * ε * L / √t ≤ K * Z := by
    rw [mul_comm (M * ε), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hm (zero_le_one.trans hL)).trans hdamp
  have hf3 : (1 + M * L) * ε ^ 2 / t ≤ 2 * (K * Z) := by
    have h₁ : ε ^ 2 / t ≤ L * Real.exp (-v) := by
      rw [hfull]
      exact (div_le_div_of_nonneg_right hεsq hp.le).trans
        (le_mul_of_one_le_left (by positivity) hL)
    have h₂ : L * (M * ε ^ 2 / t) ≤ L * Real.exp (-v) := by
      rw [hfull]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMsq hp.le)
        (zero_le_one.trans hL)
    calc
      (1 + M * L) * ε ^ 2 / t = ε ^ 2 / t + L * (M * ε ^ 2 / t) := by ring
      _ ≤ 2 * (K * Z) := by linarith only [h₁.trans hdamp', h₂.trans hdamp']
  have hf4 : M * ε ^ 2 * L ≤ S * (K * Z) := by
    have h₁ : M * ε ^ 2 * L / t ≤ K * Z := by
      rw [mul_comm (M * ε ^ 2), mul_div_assoc]
      apply le_trans _ hdamp'
      rw [hfull]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMsq hp.le)
        (zero_le_one.trans hL)
    calc
      M * ε ^ 2 * L ≤ (K * Z) * t := (div_le_iff₀ hp).1 h₁
      _ ≤ (K * Z) * S := mul_le_mul_of_nonneg_left hS (mul_nonneg hK hZ)
      _ = S * (K * Z) := mul_comm _ _
  change 1 + 1 / √t + ε / t + M * ε * L / (t * √t) +
    (1 + M * L) * ε ^ 2 / t ^ 2 + M * ε ^ 2 * L / t ≤
    1 + 1 / √t + ((√S + 3 + S) * K) * (Z / t)
  have hh : ε + M * ε * L / √t + (1 + M * L) * ε ^ 2 / t + M * ε ^ 2 * L ≤
      (√S + 3 + S) * (K * Z) := by linarith only [hf1, hf2, hf3, hf4]
  have := div_le_div_of_nonneg_right hh hp.le
  ring_nf at this ⊢
  linarith only [this]

/-- The six-term coefficient has uniformly bounded mass on every outgoing
subinterval. The two scale inequalities hold at `a = ε² R₀` for
`1 ≤ R₀` and `0 ≤ M ≤ √R₀`. -/
theorem exists_outgoingLowCoefficient_integral_bound (D : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b ε M : ℝ}, 0 < a → a ≤ b → b ≤ S →
      0 ≤ ε → 0 ≤ M → ε ≤ √a → M * ε ≤ √a →
      (∫ t in a..b, outgoingLowCoefficient a ε M D t) ≤ B := by
  let K := (√S + 3 + S) * logPowerConstant D
  have hK : 0 ≤ K := mul_nonneg (by positivity) (logPowerConstant_nonneg D)
  refine ⟨S + 2 * √S + 4 * K, by positivity, ?_⟩
  intro a b ε M ha hab hb hε hM hea hMa
  have hs : ContinuousOn (fun t : ℝ => (1 : ℝ) / √t) (Icc a b) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun t ht => (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne')
  have hz : ContinuousOn (fun t => Real.exp (-Real.log (t / a) / 4) / t) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn ((continuousOn_log_ratio ha).neg.div_const 4)).div
      continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')
  have hzero := continuousOn_const (c := (1 : ℝ)) (s := Icc a b)
  have hmaj := (hzero.add hs).add (hz.const_mul K)
  calc
    (∫ t in a..b, outgoingLowCoefficient a ε M D t) ≤
        ∫ t in a..b, 1 + 1 / √t + K * (Real.exp (-Real.log (t / a) / 4) / t) :=
      integral_mono_on hab ((continuousOn_outgoingLowCoefficient ha D).intervalIntegrable_of_Icc hab)
        (hmaj.intervalIntegrable_of_Icc hab) (fun _ ht =>
          outgoingLowCoefficient_le_majorant D ha hε hea hMa ht.1 (ht.2.trans hb))
    _ = (b - a) + (∫ t in a..b, 1 / √t) +
        K * ∫ t in a..b, Real.exp (-Real.log (t / a) / 4) / t := by
      have hsum : IntervalIntegrable (fun t => 1 + 1 / √t) volume a b :=
        (hzero.add hs).intervalIntegrable_of_Icc hab
      rw [integral_add hsum
        ((hz.const_mul K).intervalIntegrable_of_Icc hab),
        integral_add (hzero.intervalIntegrable_of_Icc hab) (hs.intervalIntegrable_of_Icc hab),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    _ ≤ _ := by
      have h₁ := integral_inv_sqrt_le ha hab
      have h₂ := mul_le_mul_of_nonneg_left (integral_log_decay_le ha hab) hK
      have h₃ := Real.sqrt_le_sqrt hb
      linarith only [h₁, h₂, h₃, hb, ha]

/-- At the outgoing start time, the bootstrap choice `R₀^(1/8)` satisfies
the two scale inequalities used in the uniform coefficient bound. -/
theorem outgoingLow_scales {ε R₀ : ℝ} (hε : 0 ≤ ε) (hR : 1 ≤ R₀) :
    ε ≤ √(ε ^ 2 * R₀) ∧ R₀ ^ (1 / 8 : ℝ) * ε ≤ √(ε ^ 2 * R₀) := by
  rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]
  have h1 : 1 ≤ √R₀ := by simpa using Real.sqrt_le_sqrt hR
  have h2 : R₀ ^ (1 / 8 : ℝ) ≤ √R₀ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  constructor
  · simpa using mul_le_mul_of_nonneg_left h1 hε
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hε

private theorem outgoing_low_normalized_derivative_le
    {a t ε M C J E E' AW AsW QW QP W P F H : ℝ} (D : ℕ)
    (ha : 0 < a) (hat : a ≤ t) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hJ : 1 ≤ J) (hE : 0 ≤ E) (hQP : 0 ≤ QP) (hP : 0 ≤ P)
    (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hbase : t * W ^ 2 + P ^ 2 ≤ J * E) (hsplit : E = AW + QP)
    (hA : let L := (1 + Real.log (t / a)) ^ D
      t * QW - AW ≤ C * (ε ^ 2 + M * ε ^ 2 * L) * W ^ 2)
    (hAs : let L := (1 + Real.log (t / a)) ^ D
      AsW - QW ≤ C * (ε + M * ε * L / √t + M * ε ^ 2 * L) * W ^ 2)
    (hd : E' ≤ AsW + C * (t * W ^ 2 + P ^ 2 + W * P + ε * W ^ 2 + W * F + P * H)) :
    E' / t - E / t ^ 2 ≤ (C * J ^ 2) *
      ((outgoingLowCoefficient a ε M D t + ε / t) * (E / t) + (F / t + H / √t) * √(E / t)) := by
  let L := (1 + Real.log (t / a)) ^ D
  let q := E / t
  let z := √q
  let d := ε + M * ε * L / √t + M * ε ^ 2 * L + (ε ^ 2 + M * ε ^ 2 * L) / t
  have ht := ha.trans_le hat
  have hst := Real.sqrt_pos.2 ht
  have hst2 := Real.sq_sqrt ht.le
  have hq : 0 ≤ q := div_nonneg hE ht.le
  have hqt : t * q = E := by dsimp only [q]; field_simp
  have hz := Real.sqrt_nonneg q
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hJJ : J ≤ J ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hJ hJ0
  have hL : 0 ≤ L := by
    have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hat))
    dsimp only [L]
    positivity
  have hdn : 0 ≤ d := by dsimp only [d]; positivity
  have hwsq : W ^ 2 ≤ J * q := by
    change W ^ 2 ≤ J * (E / t)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ht).2
    linarith only [hbase, sq_nonneg P]
  have hpsq : P ^ 2 ≤ J * E := by
    linarith only [hbase, mul_nonneg ht.le (sq_nonneg W)]
  have hw : W ≤ J * z := by
    have hh := hwsq.trans (mul_le_mul_of_nonneg_right hJJ hq)
    have heq : (J * z) ^ 2 = J ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]
    rw [← heq] at hh
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ J * z from mul_nonneg hJ0 hz)] using Real.le_sqrt_of_sq_le hh
  have hp : P ≤ J * (√t * z) := by
    have hh := hpsq.trans (mul_le_mul_of_nonneg_right hJJ hE)
    have heq : (J * (√t * z)) ^ 2 = J ^ 2 * E := by
      rw [mul_pow, mul_pow, hst2, Real.sq_sqrt hq, hqt]
    rw [← heq] at hh
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ J * (√t * z) by positivity)] using
      Real.le_sqrt_of_sq_le hh
  have hcross : W * P ≤ J ^ 2 * (√t * q) := by
    calc
      W * P ≤ (J * z) * (J * (√t * z)) := mul_le_mul hw hp hP (mul_nonneg hJ0 hz)
      _ = J ^ 2 * (√t * q) := by
        linear_combination J ^ 2 * √t * (Real.sq_sqrt hq)
  have hwf : W * F ≤ J ^ 2 * (F * z) := calc
    W * F ≤ (J * z) * F := mul_le_mul_of_nonneg_right hw hF
    _ = J * (F * z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJJ (mul_nonneg hF hz)
  have hph : P * H ≤ J ^ 2 * (√t * H * z) := calc
    P * H ≤ (J * (√t * z)) * H := mul_le_mul_of_nonneg_right hp hH
    _ = J * (√t * H * z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJJ (by positivity)
  have hw₂ := hwsq.trans (mul_le_mul_of_nonneg_right hJJ hq)
  have hbase₂ := hbase.trans (mul_le_mul_of_nonneg_right hJJ hE)
  have hdef : AsW - E / t ≤ C * d * W ^ 2 := by
    have hA' := div_le_div_of_nonneg_right hA ht.le
    have heq : AsW - E / t = (AsW - QW) + (t * QW - AW) / t - QP / t := by
      rw [hsplit]
      field_simp
      ring
    rw [heq]
    dsimp only [d]
    change AsW - QW ≤ C * (ε + M * ε * L / √t + M * ε ^ 2 * L) * W ^ 2 at hAs
    change (t * QW - AW) / t ≤ C * (ε ^ 2 + M * ε ^ 2 * L) * W ^ 2 / t at hA'
    have hqp := div_nonneg hQP ht.le
    ring_nf at hA' hAs hqp ⊢
    linarith only [hAs, hA', hqp]
  have hsum : E' - E / t ≤ C * (d * (J ^ 2 * q) +
      (J ^ 2 * E + J ^ 2 * (√t * q) + ε * (J ^ 2 * q) +
        J ^ 2 * (F * z) + J ^ 2 * (√t * H * z))) := by
    have h₁ := hdef.trans (mul_le_mul_of_nonneg_left hw₂ (mul_nonneg hC hdn))
    have h₂ := mul_le_mul_of_nonneg_left hw₂ hε
    have h₃ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add hbase₂ hcross) h₂) hwf) hph) hC
    linarith only [hd, h₁, h₃]
  calc
    E' / t - E / t ^ 2 = (E' - E / t) / t := by ring
    _ ≤ _ / t := div_le_div_of_nonneg_right hsum ht.le
    _ = _ := by
      have hroot : √t / t = 1 / √t := by
        field_simp
        nlinarith only [hst2]
      calc
        _ = C * J ^ 2 *
            ((1 + √t / t + 2 * ε / t + M * ε * L / (t * √t) +
              (1 + M * L) * ε ^ 2 / t ^ 2 + M * ε ^ 2 * L / t) * q +
              (F / t + (√t / t) * H) * z) := by
          nth_rw 1 [← hqt]
          dsimp only [d]
          field_simp
          ring
        _ = _ := by
          rw [hroot]
          unfold outgoingLowCoefficient
          change _ = C * J ^ 2 *
            ((1 + 1 / √t + ε / t + M * ε * L / (t * √t) +
              (1 + M * L) * ε ^ 2 / t ^ 2 + M * ε ^ 2 * L / t + ε / t) * q +
              (F / t + H / √t) * z)
          ring

/-- The normalized uncorrected outgoing energy for one localization center. -/
@[expose] noncomputable def outgoingLowSize (ε t W P : ℝ) : ℝ :=
  √(t * W ^ 2 + P ^ 2) / (ε ^ 2 * √t)

private theorem sqrt_div_le_of_comparable {t U V J : ℝ} (ht : 0 < t) (hJ : 1 ≤ J)
    (hV : 0 ≤ V) (h : U ≤ J * V) :
    √(U / t) ≤ J * √(V / t) := by
  have hJJ : J ≤ J ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hJ (zero_le_one.trans hJ)
  have hh := div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hJJ hV)) ht.le
  rw [mul_div_assoc] at hh
  calc
    √(U / t) ≤ √(J ^ 2 * (V / t)) := Real.sqrt_le_sqrt hh
    _ = J * √(V / t) := by rw [Real.sqrt_mul (sq_nonneg J), Real.sqrt_sq (zero_le_one.trans hJ)]

private theorem outgoing_low_size_bound
    {a b ε M C J B : ℝ} (D : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hε : 0 < ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hB : (∫ t in a..b, outgoingLowCoefficient a ε M D t) ≤ B)
    {E E' AW AsW QW QP W P F H : ℝ → ℝ}
    (hEc : ContinuousOn E (Icc a b))
    (hEd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hFc : ContinuousOn F (Icc a b)) (hHc : ContinuousOn H (Icc a b))
    (hn : ∀ t ∈ Icc a b, 0 ≤ W t ∧ 0 ≤ P t ∧ 0 ≤ F t ∧ 0 ≤ H t ∧ 0 ≤ QP t)
    (hcmp : ∀ t ∈ Icc a b, t * W t ^ 2 + P t ^ 2 ≤ J * E t ∧
      E t ≤ J * (t * W t ^ 2 + P t ^ 2))
    (hsplit : ∀ t ∈ Icc a b, E t = AW t + QP t)
    (hA : ∀ t ∈ Ioo a b, let L := (1 + Real.log (t / a)) ^ D
      t * QW t - AW t ≤ C * (ε ^ 2 + M * ε ^ 2 * L) * W t ^ 2)
    (hAs : ∀ t ∈ Ioo a b, let L := (1 + Real.log (t / a)) ^ D
      AsW t - QW t ≤ C * (ε + M * ε * L / √t + M * ε ^ 2 * L) * W t ^ 2)
    (hd : ∀ t ∈ Ioo a b, E' t ≤ AsW t + C *
      (t * W t ^ 2 + P t ^ 2 + W t * P t + ε * W t ^ 2 + W t * F t + P t * H t)) :
    let K := J ^ 2 * Real.exp (C * J ^ 2 * B) * (1 + C * J ^ 2)
    outgoingLowSize ε b (W b) (P b) ≤
      K * outgoingLowSize ε a (W a) (P a) +
      K * ε⁻¹ ^ 2 * (∫ t in a..b, F t / t + H t / √t) := by
  let G := fun t => F t / t + H t / √t
  let k := C * J ^ 2
  let e := Real.exp (k * B)
  let U := fun t => t * W t ^ 2 + P t ^ 2
  let q := fun t => E t / t
  have ht (t : ℝ) (hm : t ∈ Icc a b) : 0 < t := ha.trans_le hm.1
  have hU (t : ℝ) (hm : t ∈ Icc a b) : 0 ≤ U t := by
    dsimp only [U]
    exact add_nonneg (mul_nonneg (ht t hm).le (sq_nonneg _)) (sq_nonneg _)
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hE (t : ℝ) (hm : t ∈ Icc a b) : 0 ≤ E t :=
    nonneg_of_mul_nonneg_right ((hU t hm).trans (hcmp t hm).1) hJp
  have hG : ContinuousOn G (Icc a b) :=
    (hFc.div continuousOn_id (fun t hm => (ht t hm).ne')).add
      (hHc.div Real.continuous_sqrt.continuousOn (fun t hm => (Real.sqrt_pos.2 (ht t hm)).ne'))
  have hGn (t : ℝ) (hm : t ∈ Icc a b) : 0 ≤ G t :=
    add_nonneg (div_nonneg (hn t hm).2.2.1 (ht t hm).le)
      (div_nonneg (hn t hm).2.2.2.1 (Real.sqrt_nonneg _))
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hkc := (continuousOn_outgoingLowCoefficient (b := b) (ε := ε) (M := M) ha D).const_mul k
  have hq (t : ℝ) (hm : t ∈ Icc a b) : 0 ≤ q t := div_nonneg (hE t hm) (ht t hm).le
  have hdq (t : ℝ) (hm : t ∈ Ioo a b) :
      HasDerivAt q (E' t / t - E t / t ^ 2) t := by
    convert (hEd t hm).div (hasDerivAt_id t) (ha.trans hm.1).ne' using 1
    · rfl
    · change E' t / t - E t / t ^ 2 = (E' t * t - E t * 1) / t ^ 2
      field_simp
  have hineq (t : ℝ) (hm : t ∈ Ioo a b) :
      E' t / t - E t / t ^ 2 ≤
        2 * (k * outgoingLowCoefficient a ε M D t) * q t + 2 * (k * G t) * √(q t) := by
    have hmt := Ioo_subset_Icc_self hm
    obtain ⟨_, hP, hF, hH, hQP⟩ := hn t hmt
    have hh := outgoing_low_normalized_derivative_le D ha hm.1.le hε.le hM hC hJ (hE t hmt)
      hQP hP hF hH (hcmp t hmt).1 (hsplit t hmt) (hA t hm) (hAs t hm) (hd t hm)
    change _ ≤ k * ((outgoingLowCoefficient a ε M D t + ε / t) * q t + G t * √(q t)) at hh
    have hsmall : ε / t ≤ outgoingLowCoefficient a ε M D t := by
      let L := (1 + Real.log (t / a)) ^ D
      have htt := ht t hmt
      have hεn := hε.le
      have hL : 0 ≤ L := by
        have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hm.1.le))
        dsimp only [L]
        positivity
      have hh : 0 ≤ 1 + 1 / √t + M * ε * L / (t * √t) +
          (1 + M * L) * ε ^ 2 / t ^ 2 + M * ε ^ 2 * L / t := by positivity
      change ε / t ≤ 1 + 1 / √t + ε / t + M * ε * L / (t * √t) +
        (1 + M * L) * ε ^ 2 / t ^ 2 + M * ε ^ 2 * L / t
      linarith only [hh]
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (hq t hmt)) hk
    have h₂ := mul_nonneg hk (mul_nonneg (hGn t hmt) (Real.sqrt_nonneg (q t)))
    linarith only [hh, h₁, h₂]
  have hbound := sqrt_le_exp_integral_mul_add_integral_of_energy hab
    (hEc.div continuousOn_id (fun t hm => (ht t hm).ne')) hkc (hG.const_mul k) hq
      (fun t hm => mul_nonneg hk (outgoingLowCoefficient_nonneg ha hm.1 hε.le hM D))
      (fun t hm => mul_nonneg hk (hGn t hm)) hdq hineq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
  have hGi : 0 ≤ ∫ t in a..b, G t := integral_nonneg hab hGn
  have hqa : √(q a) ≤ J * √(U a / a) :=
    sqrt_div_le_of_comparable ha hJ (hU a (left_mem_Icc.mpr hab)) (hcmp a (left_mem_Icc.mpr hab)).2
  have hqb : √(U b / b) ≤ J * √(q b) :=
    sqrt_div_le_of_comparable (ha.trans_le hab) hJ (hE b (right_mem_Icc.mpr hab))
      (hcmp b (right_mem_Icc.mpr hab)).1
  have hbound' : √(q b) ≤ e * (J * √(U a / a) + k * ∫ t in a..b, G t) := by
    apply hbound.trans
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hk))
      (add_le_add hqa le_rfl) (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hk hGi))
      (Real.exp_pos _).le
  have hsize (t : ℝ) (hm : t ∈ Icc a b) :
      outgoingLowSize ε t (W t) (P t) = √(U t / t) / ε ^ 2 := by
    unfold outgoingLowSize
    rw [Real.sqrt_div (hU t hm)]
    change √(U t) / (ε ^ 2 * √t) = (√(U t) / √t) / ε ^ 2
    ring
  rw [hsize b (right_mem_Icc.mpr hab), hsize a (left_mem_Icc.mpr hab)]
  change √(U b / b) / ε ^ 2 ≤
    J ^ 2 * e * (1 + k) * (√(U a / a) / ε ^ 2) +
      J ^ 2 * e * (1 + k) * ε⁻¹ ^ 2 * ∫ t in a..b, G t
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hfinal := div_le_div_of_nonneg_right (hqb.trans (mul_le_mul_of_nonneg_left hbound' hJp.le))
    (sq_nonneg ε)
  apply hfinal.trans
  have hinit : 0 ≤ J ^ 2 * e * k * √(U a / a) / ε ^ 2 := by positivity
  have hforce : 0 ≤ (J ^ 2 * e * (1 + k) - J * e * k) * (∫ t in a..b, G t) / ε ^ 2 := by
    apply div_nonneg (mul_nonneg _ hGi) (sq_nonneg ε)
    have h₁ := mul_le_mul_of_nonneg_right
      (show J ≤ J ^ 2 by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hJ hJp.le)
      (mul_nonneg he hk)
    linarith only [h₁, mul_nonneg (sq_nonneg J) he]
  rw [inv_pow]
  ring_nf at hinit hforce ⊢
  linarith only [hinit, hforce]

/-- At `s₀ = ε² R₀`, the coefficient in the outgoing low-energy inequality
has a mass bound independent of `ε` and `R₀` through `S`. -/
theorem exists_outgoingLowCoefficient_integral_bound_at_scale
    (D : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε R₀ s : ℝ}, 0 < ε → 1 ≤ R₀ →
      ε ^ 2 * R₀ ≤ s → s ≤ S →
      (∫ t in (ε ^ 2 * R₀)..s,
        outgoingLowCoefficient (ε ^ 2 * R₀) ε (R₀ ^ (1 / 8 : ℝ)) D t) ≤ B := by
  obtain ⟨B, hBn, hB⟩ := exists_outgoingLowCoefficient_integral_bound D hS
  refine ⟨B, hBn, ?_⟩
  intro ε R₀ s hε hR hs hsS
  obtain ⟨h₁, h₂⟩ := outgoingLow_scales hε.le hR
  have hRpos : 0 < R₀ := zero_lt_one.trans_le hR
  exact hB (by positivity) hs hsS hε.le (Real.rpow_nonneg hRpos.le _) h₁ h₂

/-- The estimate (4.31) for `m = 0`, uniformly over localization centers.

Here `E` is the corrected energy, `AW` and `AsW` are the velocity
quadratic forms weighted by `A` and `A_s`, and `QW` is the same form
with weight one. The momentum part `QP` gives a nonpositive contribution
when differentiating `E / s`. The two defect bounds express the bootstrap
estimates for `A-s` and `A_s-1` in these forms. The constant depends only
on the upper time bound, the logarithmic power, and the energy constants.
The time dependence of the forcing is continuous on the integration interval,
and the initial energies and weighted integrals are bounded above over centers. -/
theorem exists_outgoing_low_energy_X_bound (D : ℕ) {S C J : ℝ}
    (hS : 0 ≤ S) (hC : 0 ≤ C) (hJ : 1 ≤ J) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type*} [Nonempty ι] {ε R₀ s : ℝ},
      0 < ε → 1 ≤ R₀ → ε ^ 2 * R₀ ≤ s → s ≤ S →
    ∀ (E E' AW AsW QW QP W P F H : ι → ℝ → ℝ),
      let a := ε ^ 2 * R₀
      let M := R₀ ^ (1 / 8 : ℝ)
      (∀ i, ContinuousOn (E i) (Icc a s)) →
      (∀ i t, t ∈ Ioo a s → HasDerivAt (E i) (E' i t) t) →
      (∀ i, ContinuousOn (F i) (Icc a s)) →
      (∀ i, ContinuousOn (H i) (Icc a s)) →
      (∀ i t, t ∈ Icc a s → 0 ≤ W i t ∧ 0 ≤ P i t ∧ 0 ≤ F i t ∧ 0 ≤ H i t ∧ 0 ≤ QP i t) →
      (∀ i t, t ∈ Icc a s →
        t * W i t ^ 2 + P i t ^ 2 ≤ J * E i t ∧ E i t ≤ J * (t * W i t ^ 2 + P i t ^ 2)) →
      (∀ i t, t ∈ Icc a s → E i t = AW i t + QP i t) →
      (∀ i t, t ∈ Ioo a s → let L := (1 + Real.log (t / a)) ^ D
        t * QW i t - AW i t ≤ C * (ε ^ 2 + M * ε ^ 2 * L) * W i t ^ 2) →
      (∀ i t, t ∈ Ioo a s → let L := (1 + Real.log (t / a)) ^ D
        AsW i t - QW i t ≤ C * (ε + M * ε * L / √t + M * ε ^ 2 * L) * W i t ^ 2) →
      (∀ i t, t ∈ Ioo a s → E' i t ≤ AsW i t + C *
        (t * W i t ^ 2 + P i t ^ 2 + W i t * P i t + ε * W i t ^ 2 +
          W i t * F i t + P i t * H i t)) →
      BddAbove (range fun i => outgoingLowSize ε a (W i a) (P i a)) →
      BddAbove (range fun i => ∫ t in a..s, F i t / t + H i t / √t) →
      (⨆ i, outgoingLowSize ε s (W i s) (P i s)) ≤
        K * (⨆ i, outgoingLowSize ε a (W i a) (P i a)) +
        K * ε⁻¹ ^ 2 * (⨆ i, ∫ t in a..s, F i t / t + H i t / √t) := by
  obtain ⟨B, _, hB⟩ := exists_outgoingLowCoefficient_integral_bound_at_scale D hS
  let K := J ^ 2 * Real.exp (C * J ^ 2 * B) * (1 + C * J ^ 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro ι hι ε R₀ s hε hR hs hsS E E' AW AsW QW QP W P F H
  dsimp only []
  intro hEc hEd hFc hHc hn hcmp hsplit hA hAs hd hinit hforce
  have hRpos : 0 < R₀ := zero_lt_one.trans_le hR
  have ha : 0 < ε ^ 2 * R₀ := by positivity
  apply ciSup_le
  intro i
  apply (outgoing_low_size_bound D ha hs hε (Real.rpow_nonneg hRpos.le _) hC hJ
    (hB hε hR hs hsS) (hEc i) (hEd i) (hFc i) (hHc i) (hn i) (hcmp i) (hsplit i)
    (hA i) (hAs i) (hd i)).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hinit i) hK)
    (mul_le_mul_of_nonneg_left (le_ciSup hforce i) (mul_nonneg hK (sq_nonneg _)))

end NLW
