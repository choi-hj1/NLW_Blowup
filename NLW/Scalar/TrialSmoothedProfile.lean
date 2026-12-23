module

public import NLW.Scalar.TrialPeriodic
public import NLW.Scalar.TrialReflectionStrip
import NLW.Scalar.TrialJointSmooth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing the finite trial graph and wave series

The convolution acts on the coefficient arguments at fixed scale. Additive periods
of the slow angles and of the oscillator angle can be prescribed separately.
-/

public section

noncomputable section

open Function MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators Nat

namespace NLW

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The logarithmic derivative in the independent positive scale variable. -/
@[expose] def trialLogDerivative (u : ℝ → ℝ) (H : ℝ) : ℝ :=
  H * deriv u H

/-- Smooth a coefficient at radius `√H` in all its argument directions. -/
@[expose] def trialRegularize (f : G → ℝ) (H : ℝ) : G → ℝ :=
  trialSpatialSmooth (Real.sqrt H) (trialKernel volume) f

/-- The finite sum of regularized coefficients with the specified scale degrees. -/
@[expose] def trialSmoothedSum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    (f : ι → G → ℝ) (H : ℝ) (x : G) : ℝ :=
  ∑ i ∈ s, H ^ degree i * trialRegularize (f i) H x

/-- The finite polynomial in the independent scale before regularization. -/
@[expose] def trialUnsmoothedSum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    (f : ι → G → ℝ) (H : ℝ) (x : G) : ℝ :=
  ∑ i ∈ s, H ^ degree i * f i x

private def trialEulerJet (f g : G → ℝ) (d : ℕ) (H : ℝ) : ℕ → ℕ → G → ℝ
  | 0, l => fun x => trialSpatialSmooth (Real.sqrt H)
      (kernelEulerDerivative^[l] (trialKernel volume)) f x - (if l = 0 then g x else 0)
  | j + 1, l => fun x => (d : ℝ) * trialEulerJet f g d H j l x +
      (1 / 2 : ℝ) * trialEulerJet f g d H j (l + 1) x

private theorem hasDerivAt_trialEulerJet {f g : G → ℝ} (hf : Continuous f)
    (d j l : ℕ) {H : ℝ} (hH : 0 < H) (x : G) :
    HasDerivAt (fun h => trialEulerJet f g d h j l x)
      ((2 * H)⁻¹ * trialEulerJet f g d H j (l + 1) x) H := by
  induction j generalizing l with
  | zero =>
    obtain ⟨hK, hcK, _⟩ := trialKernel_iterate_support (volume : Measure G) l
    simpa only [trialEulerJet, Nat.succ_ne_zero, ite_false, sub_zero, iterate_succ_apply'] using
      (hasDerivAt_trialSpatialSmooth_sqrt hH hK hcK hf x).sub_const
        (if l = 0 then g x else 0)
  | succ j ih =>
    convert ((ih l).const_mul (d : ℝ)).add ((ih (l + 1)).const_mul (1 / 2 : ℝ)) using 1
    · rfl
    · rw [trialEulerJet]
      ring

private theorem hasDerivAt_pow_trialEulerJet {f g : G → ℝ} (hf : Continuous f)
    (d j : ℕ) {H : ℝ} (hH : 0 < H) (x : G) :
    HasDerivAt (fun h => h ^ d * trialEulerJet f g d h j 0 x)
      (H⁻¹ * (H ^ d * trialEulerJet f g d H (j + 1) 0 x)) H := by
  have hp := (hasDerivAt_id H).pow d
  convert hp.mul (hasDerivAt_trialEulerJet (g := g) hf d j 0 hH x) using 1
  · rfl
  · rw [trialEulerJet]
    simp only [id_eq, zero_add, mul_one, Pi.pow_apply]
    cases d with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, zero_mul, zero_add, one_mul]
      field_simp [hH.ne']
    | succ d =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hH.ne']

private theorem trialLogDerivative_iterate_sum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    (f g : ι → G → ℝ) (hf : ∀ i ∈ s, Continuous (f i))
    (j : ℕ) {H : ℝ} (hH : 0 < H) (x : G) :
    (trialLogDerivative^[j] (fun h => ∑ i ∈ s,
        h ^ degree i * (trialRegularize (f i) h x - g i x))) H =
      ∑ i ∈ s, H ^ degree i * trialEulerJet (f i) (g i) (degree i) H j 0 x := by
  induction j generalizing H with
  | zero => simp only [trialEulerJet, trialRegularize, ite_eq_left, iterate_zero_apply]
  | succ j ih =>
    have heq : (trialLogDerivative^[j] (fun h => ∑ i ∈ s,
        h ^ degree i * (trialRegularize (f i) h x - g i x))) =ᶠ[𝓝 H]
        fun h => ∑ i ∈ s, h ^ degree i * trialEulerJet (f i) (g i) (degree i) h j 0 x := by
      filter_upwards [Ioi_mem_nhds hH] with h hh
      exact ih hh
    have hd := HasDerivAt.fun_sum
      (u := s) (fun i hi => hasDerivAt_pow_trialEulerJet (g := g i) (hf i hi) (degree i) j hH x)
    rw [iterate_succ_apply', trialLogDerivative, heq.deriv_eq, hd.deriv, ← Finset.mul_sum,
      ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]

private theorem contDiff_trialEulerJet {f g : G → ℝ} (hf : Continuous f)
    {m : ℕ} (hg : ContDiff ℝ m g) (d j l : ℕ) {H : ℝ} (hH : 0 < H) :
    ContDiff ℝ m (trialEulerJet f g d H j l) := by
  induction j generalizing l with
  | zero =>
    obtain ⟨hk, hkc, _⟩ := trialKernel_iterate_support (volume : Measure G) l
    have hs := (contDiff_trialSpatialSmooth (Real.sqrt_pos.2 hH) hk hkc hf).of_le
      (by simp : (m : ℕ∞ω) ≤ ∞)
    by_cases hl : l = 0
    · simpa only [trialEulerJet, ite_eq_left hl] using hs.sub hg
    · simpa only [trialEulerJet, ite_eq_right hl, sub_zero] using hs
  | succ j ih => exact (contDiff_const.mul (ih l)).add (contDiff_const.mul (ih (l + 1)))

private theorem exists_trialEulerJet_bound {f g : G → ℝ} (hf : Continuous f)
    {m : ℕ} (hg : ContDiff ℝ m g) (d j l : ℕ) {R : ℝ → Prop} {w : ℝ → ℝ}
    (hpos : ∀ H, R H → 0 < H)
    (hbase : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ H, R H → ∀ x,
      ‖iteratedFDeriv ℝ m (trialEulerJet f g d H 0 l) x‖ ≤ C * w H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, R H → ∀ x,
      ‖iteratedFDeriv ℝ m (trialEulerJet f g d H j l) x‖ ≤ C * w H := by
  induction j generalizing l with
  | zero => exact hbase l
  | succ j ih =>
    obtain ⟨A, hA, hbdA⟩ := ih l
    obtain ⟨B, hB, hbdB⟩ := ih (l + 1)
    refine ⟨(d : ℝ) * A + (1 / 2 : ℝ) * B, by positivity, ?_⟩
    intro H hH x
    have hcd := contDiff_trialEulerJet hf hg d j
    change ‖iteratedFDeriv ℝ m (fun z => (d : ℝ) • trialEulerJet f g d H j l z +
      (1 / 2 : ℝ) • trialEulerJet f g d H j (l + 1) z) x‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply ((hcd l (hpos H hH)).const_smul _).contDiffAt
      ((hcd (l + 1) (hpos H hH)).const_smul _).contDiffAt,
      iteratedFDeriv_const_smul_apply' (hcd l (hpos H hH)).contDiffAt,
      iteratedFDeriv_const_smul_apply' (hcd (l + 1) (hpos H hH)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d),
      Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), add_mul]
    simp only [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbdA H hH x) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hbdB H hH x) (by norm_num : 0 ≤ (1 / 2 : ℝ)))

private theorem exists_trialLogDerivative_sum_bound {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (f g : ι → G → ℝ) (hf : ∀ i ∈ s, Continuous (f i))
    {m : ℕ} (hg : ∀ i ∈ s, ContDiff ℝ m (g i)) (j : ℕ)
    {R : ℝ → Prop} {w : ℝ → ℝ} (v : ι → ℝ → ℝ) (hpos : ∀ H, R H → 0 < H)
    (hweight : ∀ i ∈ s, ∀ H, R H → H ^ degree i * v i H ≤ w H)
    (hbase : ∀ i ∈ s, ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ H, R H → ∀ x,
      ‖iteratedFDeriv ℝ m (trialEulerJet (f i) (g i) (degree i) H 0 l) x‖ ≤ C * v i H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, R H → ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j] (fun h =>
        ∑ i ∈ s, h ^ degree i * (trialRegularize (f i) h x - g i x))) H) x‖ ≤ C * w H := by
  classical
  have hc i (hi : i ∈ s) := exists_trialEulerJet_bound (hf i hi) (hg i hi) (degree i) j 0
    hpos (hbase i hi)
  let c (i : ι) := if hi : i ∈ s then (hc i hi).choose else 0
  have hc₀ (i : ι) (hi : i ∈ s) : 0 ≤ c i := by
    dsimp only [c]
    rw [dite_eq_left hi]
    exact (hc i hi).choose_spec.1
  refine ⟨∑ i ∈ s, c i, Finset.sum_nonneg hc₀, ?_⟩
  intro H hH x
  rw [funext (trialLogDerivative_iterate_sum s degree f g hf j (hpos H hH))]
  change ‖iteratedFDeriv ℝ m (fun z => ∑ i ∈ s, H ^ degree i •
    trialEulerJet (f i) (g i) (degree i) H j 0 z) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (fun i hi =>
    ((contDiff_trialEulerJet (hf i hi) (hg i hi) (degree i) j 0 (hpos H hH)).const_smul
      (H ^ degree i)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  change ‖iteratedFDeriv ℝ m (fun z => H ^ degree i •
    trialEulerJet (f i) (g i) (degree i) H j 0 z) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
      (contDiff_trialEulerJet (hf i hi) (hg i hi) (degree i) j 0 (hpos H hH)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (pow_nonneg (hpos H hH).le _)]
  calc
    _ ≤ H ^ degree i * (c i * v i H) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hpos H hH).le _)
      simpa only [c, dite_eq_left hi] using (hc i hi).choose_spec.2 H hH x
    _ = c i * (H ^ degree i * v i H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hweight i hi H hH) (hc₀ i hi)

private theorem exists_trialEulerJet_error_bound {f : G → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (801 + m : ℕ) f)
    (hbd : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) f x‖ ≤ B) (d l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (trialEulerJet f f d H 0 l) x‖ ≤ C * H ^ (400 : ℕ) := by
  obtain ⟨B, hB⟩ := hbd
  have hB₀ := (norm_nonneg _).trans (hB 0)
  refine ⟨B / (800 ! : ℝ) *
    (∫ y : G, ‖(kernelEulerDerivative^[l] (trialKernel volume)) y‖ * ‖y‖ ^ (801 : ℕ)),
    by positivity, ?_⟩
  intro H hH x
  obtain ⟨hK, hcK, _⟩ := trialKernel_iterate_support (volume : Measure G) l
  have hs := (contDiff_trialSpatialSmooth (Real.sqrt_pos.2 hH.1) hK hcK hf.continuous).of_le
    (by simp : (m : ℕ∞ω) ≤ ∞)
  have hm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_add_left m 801)
  have he := norm_iteratedFDeriv_trialSmooth_trialKernel_iterate_sqrt_sub_le_H_pow_400
    (volume : Measure G) hH.1.le hH.2 l m hf hB x
  rw [← trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH.1)] at he
  by_cases hl : l = 0
  · simpa only [trialEulerJet, ite_eq_left hl, fun_iteratedFDeriv_sub_apply hs.contDiffAt hm.contDiffAt,
      one_smul] using he
  · simpa only [trialEulerJet, ite_eq_right hl, sub_zero, zero_smul] using he

private theorem exists_trialEulerJet_growth_bound {f : G → ℝ} (n k : ℕ)
    (hf : ContDiff ℝ k f)
    (hbd : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B) (d l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ (n + k) (trialEulerJet f (fun _ => 0) d H 0 l) x‖ ≤
        C * H ^ (-(n : ℝ) / 2) := by
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨hK, hcK, _⟩ := trialKernel_spec (volume : Measure G)
  let A := ∫ z : G, ‖iteratedFDeriv ℝ n (kernelEulerDerivative^[l] (trialKernel volume)) z‖
  refine ⟨A * B, mul_nonneg (integral_nonneg fun _ => norm_nonneg _) ((norm_nonneg _).trans (hB 0)), ?_⟩
  intro H hH x
  have he := norm_iteratedFDeriv_trialSmooth_kernelEuler_sqrt_add_le
    (μ := volume) hH.1 hK hcK l n k hf hB x
  rw [← trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH.1)] at he
  simp only [trialEulerJet, ite_self, sub_zero]
  exact he.trans_eq (by change H ^ (-(n : ℝ) / 2) * A * B = _; ring)

/-- Smoothing the finite sum changes every prescribed mixed argument and
logarithmic scale derivative by at most a constant times `H^400`. -/
theorem exists_trialSmoothedSum_error_bound {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (f : ι → G → ℝ) (j m : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ (801 + m : ℕ) (f i))
    (hbd : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j] (fun h =>
        trialSmoothedSum s degree f h x - trialUnsmoothedSum s degree f h x)) H) x‖ ≤
        C * H ^ (400 : ℕ) := by
  have heq (x : G) : (fun h => trialSmoothedSum s degree f h x -
      trialUnsmoothedSum s degree f h x) =
      fun h => ∑ i ∈ s, h ^ degree i * (trialRegularize (f i) h x - f i x) := by
    funext H
    simp only [trialSmoothedSum, trialUnsmoothedSum, mul_sub, Finset.sum_sub_distrib]
  simp_rw [heq]
  exact exists_trialLogDerivative_sum_bound s degree f f (fun i hi => (hf i hi).continuous)
    (fun i hi => (hf i hi).of_le (by exact_mod_cast Nat.le_add_left m 801))
    j (fun _ H => H ^ (400 : ℕ)) (fun _ H => H.1)
    (fun i _ H hH => mul_le_of_le_one_left (pow_nonneg hH.1.le _)
      (pow_le_one₀ hH.1.le hH.2))
    (fun i hi l => exists_trialEulerJet_error_bound (hf i hi) (hbd i hi) (degree i) l)

/-- With `k` derivatives on the input and `n` further derivatives, the regularized
sum costs `H^(-n/2)`. Logarithmic scale derivatives only change the constant. -/
theorem exists_trialSmoothedSum_growth_bound {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (f : ι → G → ℝ) (j n k : ℕ)
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i))
    (hbd : ∀ i ∈ s, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ (n + k) (fun x => (trialLogDerivative^[j]
        (fun h => trialSmoothedSum s degree f h x)) H) x‖ ≤ C * H ^ (-(n : ℝ) / 2) := by
  simpa only [trialSmoothedSum, sub_zero] using
    exists_trialLogDerivative_sum_bound s degree f (fun _ _ => 0)
      (fun i hi => (hf i hi).continuous) (fun _ _ => contDiff_const) j
      (fun _ H => H ^ (-(n : ℝ) / 2)) (R := fun H => H ∈ Ioc (0 : ℝ) 1)
      (fun _ H => H.1)
      (fun i _ H hH => mul_le_of_le_one_left (Real.rpow_nonneg hH.1.le _)
        (pow_le_one₀ hH.1.le hH.2))
      (fun i hi l => exists_trialEulerJet_growth_bound n k (hf i hi) (hbd i hi) (degree i) l)

/-- Additive periods of the coefficients persist independently in the smoothed sum. -/
theorem periodic_trialSmoothedSum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    (f : ι → G → ℝ) {p : G} (hp : ∀ i ∈ s, Periodic (f i) p) {H : ℝ} (hH : 0 < H) :
    Periodic (trialSmoothedSum s degree f H) p := by
  intro x
  apply Finset.sum_congr rfl
  intro i hi
  unfold trialRegularize
  rw [trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH)]
  rw [periodic_trialSmooth (hp i hi) (trialKernel volume) (Real.sqrt H) x]

/-- The finite sum is jointly smooth in positive scale and its coefficient arguments. -/
theorem contDiffOn_trialSmoothedSum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    (f : ι → G → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × G => trialSmoothedSum s degree f z.1 z.2) (Ioi 0 ×ˢ univ) := by
  apply ContDiffOn.sum
  intro i hi
  exact (contDiff_fst.pow _).contDiffOn.mul (contDiffOn_trialSpatialSmooth_trialKernel_sqrt (hf i hi))

/-- The base graph occupies degree zero and the corrections occupy degrees 2 through 199. -/
@[expose] def trialGraphCoefficient (base : G → ℝ) (f : ℕ → G → ℝ) (i : ℕ) : G → ℝ :=
  if i = 0 then base else f i

/-- The smoothed graph correction, including regularization of the base graph. -/
@[expose] def trialSmoothedGraph (base : G → ℝ) (f : ℕ → G → ℝ) (H : ℝ) (x : G) : ℝ :=
  trialSmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base f) H x

/-- The wave with its unchanged leading oscillation and regularized degrees 2 through 200. -/
@[expose] def trialSmoothedWave (P : G → ℝ) (V : ℕ → G → ℝ) (H : ℝ) (x : G) : ℝ :=
  P x + trialSmoothedSum (Finset.Icc 2 200) id V H x

/-- The quotient of the wave correction by the quadratic scale, extended by its finite sum. -/
@[expose] def trialSmoothedWaveQuotient (V : ℕ → G → ℝ) (H : ℝ) (x : G) : ℝ :=
  trialSmoothedSum (Finset.Icc 2 200) (fun i => i - 2) V H x

/-- The graph value is the smoothed base plus the smoothed terms of degrees 2 through 199. -/
theorem trialSmoothedGraph_eq (base : G → ℝ) (f : ℕ → G → ℝ) (H : ℝ) (x : G) :
    trialSmoothedGraph base f H x =
      trialRegularize base H x + trialSmoothedSum (Finset.Icc 2 199) id f H x := by
  rw [trialSmoothedGraph, trialSmoothedSum, Finset.sum_insert (by decide)]
  simp only [id_eq, pow_zero, one_mul]
  apply congrArg (fun z => trialRegularize base H x + z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [trialGraphCoefficient, ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega : i ≠ 0), id_eq]

/-- For positive scale the reindexed sum is exactly `(V - P) / H^2`. -/
theorem trialSmoothedWave_sub_div (P : G → ℝ) (V : ℕ → G → ℝ) {H : ℝ}
    (hH : 0 < H) (x : G) :
    (trialSmoothedWave P V H x - P x) / H ^ (2 : ℕ) = trialSmoothedWaveQuotient V H x := by
  rw [trialSmoothedWave, add_sub_cancel_left, trialSmoothedWaveQuotient, trialSmoothedSum,
    trialSmoothedSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hpow : H ^ i = H ^ (i - 2) * H ^ (2 : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  change (H ^ i * trialRegularize (V i) H x) / H ^ (2 : ℕ) = _
  rw [hpow, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hH.ne')]

/-- The graph moves by order `H^2` through `m` argument and `j` scale derivatives.
Only the base graph uses the higher-order moment estimate. -/
theorem exists_trialSmoothedGraph_perturbation_bound (base : G → ℝ) (f : ℕ → G → ℝ)
    (j m : ℕ) (hbase : ContDiff ℝ (801 + m : ℕ) base)
    (hbaseBd : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) base x‖ ≤ B)
    (hf : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ m (f i))
    (hbd : ∀ i ∈ Finset.Icc 2 199, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j]
        (fun h => trialSmoothedGraph base f h x - base x)) H) x‖ ≤ C * H ^ (2 : ℕ) := by
  let s := insert 0 (Finset.Icc 2 199)
  let g (i : ℕ) : G → ℝ := if i = 0 then base else fun _ => 0
  let v (i : ℕ) (H : ℝ) : ℝ := if i = 0 then H ^ (400 : ℕ) else 1
  have heq (x : G) : (fun h => trialSmoothedGraph base f h x - base x) =
      fun h => ∑ i ∈ s, h ^ i * (trialRegularize (trialGraphCoefficient base f i) h x - g i x) := by
    funext H
    dsimp only [s]
    rw [trialSmoothedGraph_eq, add_sub_right_comm, Finset.sum_insert (by decide)]
    simp only [trialGraphCoefficient, g, ite_eq_left rfl, pow_zero, one_mul, trialSmoothedSum, id_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [ite_eq_right hi₀, ite_eq_right hi₀, sub_zero]
  simp_rw [heq]
  apply exists_trialLogDerivative_sum_bound s id (trialGraphCoefficient base f) g
    (R := fun H => H ∈ Ioc (0 : ℝ) 1) (w := fun H => H ^ (2 : ℕ)) (m := m)
    (j := j) (v := v) (hpos := fun _ H => H.1)
  · intro i hi
    by_cases h : i = 0
    · simpa only [trialGraphCoefficient, ite_eq_left h] using hbase.continuous
    · exact (by simpa only [trialGraphCoefficient, ite_eq_right h] using
        (hf i ((Finset.mem_insert.mp hi).resolve_left h)).continuous)
  · intro i _
    by_cases h : i = 0
    · simpa only [g, ite_eq_left h] using
        (hbase.of_le (by exact_mod_cast Nat.le_add_left m 801) : ContDiff ℝ m base)
    · simp only [g, ite_eq_right h]
      exact contDiff_const
  · intro i hi H hH
    by_cases h : i = 0
    · subst i
      simp only [id_eq, pow_zero, v, ite_eq_left rfl, one_mul]
      exact pow_le_pow_of_le_one hH.1.le hH.2 (by decide)
    · simp only [v, ite_eq_right h, id_eq, mul_one]
      exact pow_le_pow_of_le_one hH.1.le hH.2
        (Finset.mem_Icc.mp ((Finset.mem_insert.mp hi).resolve_left h)).1
  · intro i hi l
    by_cases h : i = 0
    · subst i
      simpa only [g, v, trialGraphCoefficient, id_eq, ite_true] using
        exists_trialEulerJet_error_bound hbase hbaseBd 0 l
    · have hi' := (Finset.mem_insert.mp hi).resolve_left h
      obtain ⟨C, hC, hbound⟩ := exists_trialEulerJet_growth_bound 0 m (hf i hi') (hbd i hi') i l
      refine ⟨C, hC, fun H hH x => ?_⟩
      have hx := hbound H hH x
      rw [Nat.zero_add] at hx
      simpa only [g, v, trialGraphCoefficient, id_eq, ite_eq_right h, Nat.cast_zero,
        neg_zero, zero_div, Real.rpow_zero] using hx

/-- The profile quotient has a uniform low-order bound and costs only `H^(-n/2)`
for `n` further argument derivatives, including in pure spatial directions. -/
theorem exists_trialSmoothedWaveQuotient_bound (V : ℕ → G → ℝ) (j n k : ℕ)
    (hV : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ k (V i))
    (hbd : ∀ i ∈ Finset.Icc 2 200, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (V i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ (n + k) (fun x => (trialLogDerivative^[j]
        (fun h => trialSmoothedWaveQuotient V h x)) H) x‖ ≤ C * H ^ (-(n : ℝ) / 2) :=
  exists_trialSmoothedSum_growth_bound (Finset.Icc 2 200) (fun i => i - 2) V j n k hV hbd


section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_trialStrip_cutoff {a b r : ℝ} (hr : 0 < r) (hab : a + r ≤ b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo (a - r) b ∧ EqOn χ (fun _ => 1) (Icc (a - r / 4) (b - 3 * r / 4)) := by
  let c := (a + b - r) / 2
  let B : ContDiffBump c := ⟨(b - a) / 2 - r / 4, (b - a) / 2, by linarith, by linarith⟩
  refine ⟨B, B.contDiff, B.hasCompactSupport, ?_, ?_⟩
  · rw [B.tsupport_eq]
    intro t ht
    have ht' : |t - c| ≤ (b - a) / 2 := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht'
    constructor <;> dsimp [c] at h₁ h₂ <;> linarith
  · intro t ht
    apply B.one_of_mem_closedBall
    change dist t c ≤ (b - a) / 2 - r / 4
    rw [Real.dist_eq, abs_le]
    obtain ⟨ht₁, ht₂⟩ := ht
    dsimp [c]
    constructor <;> linarith

private theorem exists_trialCutoff_jet_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℝ × E, ‖iteratedFDeriv ℝ m (fun z : ℝ × E => χ z.1) z‖ ≤ A := by
  obtain ⟨D, hD₀, hD⟩ := hc.exists_bound_iteratedFDeriv hχ m
  let L := ContinuousLinearMap.fst ℝ ℝ E
  refine ⟨D * ‖L‖ ^ m, mul_nonneg hD₀ (pow_nonneg (norm_nonneg _) _), ?_⟩
  intro z
  change ‖iteratedFDeriv ℝ m (χ ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hχ z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hD m le_rfl (L z)) (pow_nonneg (norm_nonneg _) _)

omit [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)] in
/-- Bounded jets on a closed product strip have a global bounded extension. The
extension equals finite reflection on the indicated smaller joined strip and
preserves each prescribed tangential period. The linear equivalence gives
the inner product coordinates in which the trial kernel acts. -/
theorem exists_trialReflectedCoefficient (e : G ≃L[ℝ] ℝ × E) {a b r : ℝ} {k : ℕ}
    (hr : 0 < r) (hb : a + ((k : ℝ) + 1) * r ≤ b)
    {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ k f (trialReflectionStrip E a b))
    (hbd : ∀ m ≤ k, ∃ M : ℝ, ∀ z ∈ trialReflectionStrip E a b,
      ‖iteratedFDerivWithin ℝ m f (trialReflectionStrip E a b) z‖ ≤ M) :
    ∃ g : G → ℝ, ContDiff ℝ k g ∧
      (∀ m ≤ k, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ M) ∧
      EqOn (g ∘ e.symm) (trialReflectionProduct k a f)
        (trialReflectionStrip E (a - r / 4) (b - 3 * r / 4)) ∧
      ∀ p : E, (∀ t ∈ Icc a b, Periodic (fun y => f (t, y)) p) →
        Periodic g (e.symm (0, p)) := by
  have hab : a + r ≤ b := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨χ, hχ, hcχ, hsχ, hχ₁⟩ := exists_trialStrip_cutoff hr hab
  let u := trialReflectionProduct k a f
  let F (z : ℝ × E) := χ z.1 * u z
  let U := trialReflectionStrip E (a - r) b
  let A := (fun z : ℝ × E => z.1) ⁻¹' tsupport χ
  have hU (z : ℝ × E) (hz : z ∈ A) : z.1 ∈ Ioo (a - r) b := hsχ hz
  have hA : IsClosed A := (isClosed_tsupport χ).preimage continuous_fst
  have hχk : ContDiff ℝ k (fun z : ℝ × E => χ z.1) := (hχ.of_le (by simp)).comp contDiff_fst
  have hu : ContDiffOn ℝ k u U := contDiffOn_trialReflectionProduct_strip hr hb hf
  have hzero (z : ℝ × E) (hz : z ∉ A) : F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hA.isOpen_compl.mem_nhds hz] with w hw
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hw) _
  have hF : ContDiff ℝ k F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ A
    · exact hχk.contDiffAt.mul (contDiffAt_trialReflectionProduct_strip hr hb hf (hU z hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz)
  have huBd (m : ℕ) (hm : m ≤ k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ U,
      ‖iteratedFDerivWithin ℝ m u U z‖ ≤ B := by
    obtain ⟨M, hM⟩ := hbd m hm
    have hM₀ := (norm_nonneg _).trans (hM (a, 0)
      (mem_trialReflectionStrip.mpr ⟨le_rfl, by linarith⟩))
    have hC : 0 ≤ trialReflectionJetConstant k m :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
    refine ⟨M + trialReflectionJetConstant k m * M, add_nonneg hM₀ (mul_nonneg hC hM₀), ?_⟩
    intro z hz
    rcases le_total a z.1 with h | h
    · have hz' := mem_trialReflectionStrip.mpr ⟨h, (mem_trialReflectionStrip.mp hz).2⟩
      rw [iteratedFDerivWithin_trialReflectionProduct_strip_right hm hr hb hf hz']
      exact (hM z hz').trans (le_add_of_nonneg_right (mul_nonneg hC hM₀))
    · have hz' := mem_trialReflectionStrip.mpr ⟨(mem_trialReflectionStrip.mp hz).1, h⟩
      refine (norm_iteratedFDerivWithin_trialReflectionProduct_strip_le hm hr hb hf (x := z) hz'
        (fun w hw => hM w (mem_trialReflectionStrip.mpr
          ⟨(mem_trialReflectionStrip.mp hw).1, (mem_trialReflectionStrip.mp hw).2.trans hb⟩))).trans ?_
      exact le_add_of_nonneg_left hM₀
  have hFBd (m : ℕ) (hm : m ≤ k) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z,
      ‖iteratedFDeriv ℝ m F z‖ ≤ M := by
    classical
    choose D hD₀ hD using fun i => exists_trialCutoff_jet_bound (E := E) hχ hcχ i
    let B (i : ℕ) := if hi : i ≤ k then (huBd i hi).choose else 0
    have hB₀ (i : ℕ) (hi : i ≤ k) : 0 ≤ B i := by
      simpa only [B, dite_eq_left hi] using (huBd i hi).choose_spec.1
    refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * D i * B (m - i),
      Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ i))
        (hB₀ (m - i) ((Nat.sub_le _ _).trans hm))), ?_⟩
    intro z
    by_cases hz : z ∈ A
    · have hUn : U ∈ 𝓝 z := mem_of_superset
        ((isOpen_Ioo.preimage continuous_fst).mem_nhds (hU z hz))
        (fun _ hw => mem_trialReflectionStrip.mpr (Ioo_subset_Icc_self hw))
      have hzU : z ∈ U := mem_of_mem_nhds hUn
      have huniq : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc (by linarith : a - r < b)).prod uniqueDiffOn_univ
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv huniq
        (hF.contDiffAt.of_le (Nat.cast_le.mpr hm)) hzU]
      refine (norm_iteratedFDerivWithin_mul_le hχk.contDiffOn hu huniq hzU (Nat.cast_le.mpr hm)).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm
      have him : m - i ≤ k := (Nat.sub_le _ _).trans hm
      rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq
        (hχk.contDiffAt.of_le (Nat.cast_le.mpr hik)) hzU]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD i z) (Nat.cast_nonneg _))
        (by simpa only [B, dite_eq_left him] using (huBd (m - i) him).choose_spec.2 z hzU)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hD₀ i))
    · have heq := ((hzero z hz).filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
        (hzero z hz).eq_of_nhds m (𝕜 := ℝ)
      rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at heq
      rw [heq]
      change ‖iteratedFDeriv ℝ m (0 : ℝ × E → ℝ) z‖ ≤ _
      rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ i))
        (hB₀ (m - i) ((Nat.sub_le _ _).trans hm))
  refine ⟨F ∘ e, hF.comp e.contDiff, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨M, _, hM⟩ := hFBd m hm
    refine ⟨M * ‖e.toContinuousLinearMap‖ ^ m, fun x => ?_⟩
    change ‖iteratedFDeriv ℝ m (F ∘ e.toContinuousLinearMap) x‖ ≤ _
    rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right hF x (Nat.cast_le.mpr hm)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM (e x)) (pow_nonneg (norm_nonneg _) _)
  · intro z hz
    change F (e (e.symm z)) = u z
    rw [e.apply_symm_apply]
    change χ z.1 * u z = u z
    rw [hχ₁ (mem_trialReflectionStrip.mp hz), one_mul]
  · intro p hp x
    change F (e (x + e.symm (0, p))) = F (e x)
    rw [map_add, e.apply_symm_apply]
    by_cases hz : e x ∈ A
    · have hper := trialReflectionProduct_periodic_on_joined_strip hb hp
        (Ioo_subset_Icc_self (hU (e x) hz))
      change χ ((e x).1 + 0) * u ((e x).1 + 0, (e x).2 + p) = χ (e x).1 * u (e x)
      simp only [add_zero]
      exact congrArg (fun v => χ (e x).1 * v) (hper (e x).2)
    · change χ ((e x).1 + 0) * _ = χ (e x).1 * _
      rw [add_zero, image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]

end Strip


/-- The kernel samples only the region where the two coefficient lifts agree. This
identifies the convolution of a cut-off lift with the convolution of the raw
reflection whenever the sampling ball stays inside the reflection region. -/
theorem trialRegularize_eq_of_eqOn_ball {f g : G → ℝ} {H : ℝ} (hH : 0 < H) {x : G}
    (hfg : EqOn f g (Metric.ball x (Real.sqrt H))) :
    trialRegularize f H x = trialRegularize g H x := by
  simp only [trialRegularize, trialSpatialSmooth_eq_trialSmooth (Real.sqrt_pos.2 hH), trialSmooth]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change trialKernel volume y • f (x - Real.sqrt H • y) =
    trialKernel volume y • g (x - Real.sqrt H • y)
  by_cases hy : y ∈ tsupport (trialKernel (volume : Measure G))
  · rw [hfg]
    have hy' := (trialKernel_spec (volume : Measure G)).2.2.1 hy
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg H)]
    have hyn : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hy'
    exact mul_lt_of_lt_one_right (Real.sqrt_pos.2 hH) hyn
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

/-- The independent periods of all graph coefficients, including the base, persist
on the regularized graph. -/
theorem periodic_trialSmoothedGraph (base : G → ℝ) (f : ℕ → G → ℝ) {p : G}
    (hbase : Periodic base p) (hf : ∀ i ∈ Finset.Icc 2 199, Periodic (f i) p)
    {H : ℝ} (hH : 0 < H) : Periodic (trialSmoothedGraph base f H) p := by
  apply periodic_trialSmoothedSum _ _ _ _ hH
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hbase
  · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hf i hi

/-- Both slow-angle translations and the separate oscillator translation can be
used as periods of the wave whenever they are periods of its inputs. -/
theorem periodic_trialSmoothedWave (P : G → ℝ) (V : ℕ → G → ℝ) {p : G}
    (hP : Periodic P p) (hV : ∀ i ∈ Finset.Icc 2 200, Periodic (V i) p)
    {H : ℝ} (hH : 0 < H) : Periodic (trialSmoothedWave P V H) p := by
  intro x
  simp only [trialSmoothedWave, hP x,
    periodic_trialSmoothedSum (Finset.Icc 2 200) id V hV hH x]

/-- The wave smoothing error is bounded by `C H^400` after the specified mixed
derivatives. The leading oscillation cancels in the difference. -/
theorem exists_trialSmoothedWave_error_bound (P : G → ℝ) (V : ℕ → G → ℝ) (j m : ℕ)
    (hV : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (801 + m : ℕ) (V i))
    (hbd : ∀ i ∈ Finset.Icc 2 200, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) (V i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j] (fun h =>
        trialSmoothedWave P V h x - (P x + trialUnsmoothedSum (Finset.Icc 2 200) id V h x))) H)
        x‖ ≤ C * H ^ (400 : ℕ) := by
  simpa only [trialSmoothedWave, add_sub_add_left_eq_sub] using
    exists_trialSmoothedSum_error_bound (Finset.Icc 2 200) id V j m hV hbd

/-- The graph smoothing error includes the error in smoothing its base. -/
theorem exists_trialSmoothedGraph_error_bound (base : G → ℝ) (f : ℕ → G → ℝ) (j m : ℕ)
    (hbase : ContDiff ℝ (801 + m : ℕ) base)
    (hbaseBd : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) base x‖ ≤ B)
    (hf : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (801 + m : ℕ) (f i))
    (hbd : ∀ i ∈ Finset.Icc 2 199, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ (801 + m) (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j] (fun h =>
        trialSmoothedGraph base f h x -
          trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base f) h x))
        H) x‖ ≤ C * H ^ (400 : ℕ) := by
  apply exists_trialSmoothedSum_error_bound
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hbase
    · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hf i hi
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hbaseBd
    · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hbd i hi

private theorem exists_uniform_trial_bound {ι : Type*} [Fintype ι] (A : ι → Prop)
    (p : ι → ℝ → Prop) (h : ∀ i, A i → ∃ C : ℝ, 0 ≤ C ∧
      ∀ D ≥ C, p i D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, A i → p i C := by
  classical
  let c (i : ι) := if hi : A i then (h i hi).choose else 0
  have hc (i : ι) : 0 ≤ c i := by
    by_cases hi : A i
    · simpa only [c, dite_eq_left hi] using (h i hi).choose_spec.1
    · simp only [c, dite_eq_right hi, le_refl]
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro i hi
  apply (h i hi).choose_spec.2
  have hsum := Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ i)
  simpa only [c, dite_eq_left hi] using hsum

/-- One constant controls all 300 argument derivatives and 300 logarithmic scale
derivatives of the smoothing error for a finite coefficient sum. -/
theorem exists_trialSmoothedSum_error_bound_300 {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (f : ι → G → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ (1101 : ℕ) (f i))
    (hbd : ∀ i ∈ s, ∀ l ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, j ≤ 300 → m ≤ 300 →
      ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j] (fun h =>
        trialSmoothedSum s degree f h x - trialUnsmoothedSum s degree f h x)) H) x‖ ≤
        C * H ^ (400 : ℕ) := by
  let p (i : Fin 301 × Fin 301) (C : ℝ) := ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
    ‖iteratedFDeriv ℝ i.2.val (fun x => (trialLogDerivative^[i.1.val] (fun h =>
      trialSmoothedSum s degree f h x - trialUnsmoothedSum s degree f h x)) H) x‖ ≤
      C * H ^ (400 : ℕ)
  have h i : True → ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≥ C, p i D := by
    intro _
    have hi : 801 + i.2.val ≤ 1101 := by have := i.2.isLt; omega
    obtain ⟨C, hC, hbound⟩ := exists_trialSmoothedSum_error_bound s degree f i.1.val i.2.val
      (fun l hl => (hf l hl).of_le (Nat.cast_le.mpr hi)) (fun l hl => hbd l hl _ hi)
    exact ⟨C, hC, fun D hD H hH x => (hbound H hH x).trans
      (mul_le_mul_of_nonneg_right hD (pow_nonneg hH.1.le _))⟩
  obtain ⟨C, hC, hbound⟩ := exists_uniform_trial_bound (fun _ => True) p h
  exact ⟨C, hC, fun j m hj hm => hbound (⟨j, Nat.lt_succ_of_le hj⟩, ⟨m, Nat.lt_succ_of_le hm⟩) trivial⟩

/-- At spatial order `n`, a single constant works through 200 additional
argument and logarithmic scale derivatives of the profile quotient. Taking
 `n = 0` gives its uniform low-order bounds. -/
theorem exists_trialSmoothedWaveQuotient_bound_200 (V : ℕ → G → ℝ) (n : ℕ)
    (hV : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (V i))
    (hbd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 200, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (V i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, j + k ≤ 200 → ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ (n + k) (fun x => (trialLogDerivative^[j]
        (fun h => trialSmoothedWaveQuotient V h x)) H) x‖ ≤ C * H ^ (-(n : ℝ) / 2) := by
  let p (i : Fin 201 × Fin 201) (C : ℝ) := ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
    ‖iteratedFDeriv ℝ (n + i.2.val) (fun x => (trialLogDerivative^[i.1.val]
      (fun h => trialSmoothedWaveQuotient V h x)) H) x‖ ≤ C * H ^ (-(n : ℝ) / 2)
  have h i : True → ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≥ C, p i D := by
    intro _
    have hi := Nat.le_of_lt_succ i.2.isLt
    obtain ⟨C, hC, hbound⟩ := exists_trialSmoothedWaveQuotient_bound V i.1.val n i.2.val
      (fun l hl => (hV l hl).of_le (Nat.cast_le.mpr hi)) (fun l hl => hbd l hl _ hi)
    exact ⟨C, hC, fun D hD H hH x => (hbound H hH x).trans
      (mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hH.1.le _))⟩
  obtain ⟨C, hC, hbound⟩ := exists_uniform_trial_bound (fun _ => True) p h
  refine ⟨C, hC, fun j k hjk => hbound (⟨j, ?_⟩, ⟨k, ?_⟩) trivial⟩ <;> omega


section ReflectedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)] in
/-- On the original side of the reflecting face, the lift agrees with the original
coefficient wherever its cutoff is one. -/
theorem eqOn_trialReflectedCoefficient (e : G ≃L[ℝ] ℝ × E) {a b r : ℝ} {k : ℕ}
    (hr : 0 < r) {f : ℝ × E → ℝ} {g : G → ℝ}
    (hg : EqOn (g ∘ e.symm) (trialReflectionProduct k a f)
      (trialReflectionStrip E (a - r / 4) (b - 3 * r / 4))) :
    EqOn (g ∘ e.symm) f (trialReflectionStrip E a (b - 3 * r / 4)) := by
  intro z hz
  obtain ⟨ha, hb⟩ := mem_trialReflectionStrip.mp hz
  exact (hg (mem_trialReflectionStrip.mpr ⟨by linarith, hb⟩)).trans
    (trialReflectionProduct_eq_of_le ha)

/-- If the convolution ball stays inside the collar, smoothing the global lift
is exactly smoothing the finite reflection there. -/
theorem trialRegularize_reflectedCoefficient_eq (e : G ≃L[ℝ] ℝ × E)
    {a b r : ℝ} {k : ℕ} {f : ℝ × E → ℝ} {g : G → ℝ}
    (hg : EqOn (g ∘ e.symm) (trialReflectionProduct k a f)
      (trialReflectionStrip E (a - r / 4) (b - 3 * r / 4)))
    {H : ℝ} (hH : 0 < H) {x : G}
    (hx : MapsTo e (Metric.ball x (Real.sqrt H))
      (trialReflectionStrip E (a - r / 4) (b - 3 * r / 4))) :
    trialRegularize g H x = trialRegularize (trialReflectionProduct k a f ∘ e) H x := by
  apply trialRegularize_eq_of_eqOn_ball hH
  intro y hy
  simpa only [comp_apply, e.symm_apply_apply] using hg (hx hy)

end ReflectedSmoothing

/-- The smoothed wave is jointly smooth for positive scale and independent
arguments whenever its leading oscillation is smooth. -/
theorem contDiffOn_trialSmoothedWave (P : G → ℝ) (V : ℕ → G → ℝ)
    (hP : ContDiff ℝ ∞ P) (hV : ∀ i ∈ Finset.Icc 2 200, Continuous (V i)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × G => trialSmoothedWave P V z.1 z.2) (Ioi 0 ×ˢ univ) :=
  (hP.comp contDiff_snd).contDiffOn.add
    (contDiffOn_trialSmoothedSum (Finset.Icc 2 200) id V hV)

/-- The regularized graph is jointly smooth at positive scale. -/
theorem contDiffOn_trialSmoothedGraph (base : G → ℝ) (f : ℕ → G → ℝ)
    (hbase : Continuous base) (hf : ∀ i ∈ Finset.Icc 2 199, Continuous (f i)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × G => trialSmoothedGraph base f z.1 z.2) (Ioi 0 ×ˢ univ) := by
  simp only [trialSmoothedGraph_eq]
  exact (contDiffOn_trialSpatialSmooth_trialKernel_sqrt hbase).add
    (contDiffOn_trialSmoothedSum (Finset.Icc 2 199) id f hf)


/-- At scales with projected radius at most one quarter of the collar width,
smoothing uses only the finite reflection on the full inner strip through the face. -/
theorem trialRegularize_reflectedCoefficient_eq_of_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : G ≃L[ℝ] ℝ × E) {a b r : ℝ} {k : ℕ} {f : ℝ × E → ℝ} {g : G → ℝ}
    (hg : EqOn (g ∘ e.symm) (trialReflectionProduct k a f)
      (trialReflectionStrip E (a - r / 4) (b - 3 * r / 4)))
    {H : ℝ} (hH : 0 < H)
    (hscale : ‖e.toContinuousLinearMap‖ * Real.sqrt H ≤ r / 4)
    {x : G} (hx : e x ∈ trialReflectionStrip E a (b - r)) :
    trialRegularize g H x = trialRegularize (trialReflectionProduct k a f ∘ e) H x := by
  apply trialRegularize_reflectedCoefficient_eq e hg hH
  intro y hy
  have hd : ‖y - x‖ ≤ Real.sqrt H := (by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hy).le)
  have hn : |(e y).1 - (e x).1| ≤ r / 4 := by
    calc
      |(e y).1 - (e x).1| = ‖(e (y - x)).1‖ := by rw [map_sub, Prod.fst_sub, Real.norm_eq_abs]
      _ ≤ ‖e (y - x)‖ := norm_fst_le _
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖y - x‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖e.toContinuousLinearMap‖ * Real.sqrt H := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ ≤ r / 4 := hscale
  obtain ⟨h₁, h₂⟩ := abs_le.mp hn
  obtain ⟨ha, hb⟩ := mem_trialReflectionStrip.mp hx
  exact mem_trialReflectionStrip.mpr ⟨by linarith, by linarith⟩

/-- A common quadratic perturbation constant works through 300 argument and
300 scale derivatives of the smoothed graph. -/
theorem exists_trialSmoothedGraph_perturbation_bound_300
    (base : G → ℝ) (f : ℕ → G → ℝ) (hbase : ContDiff ℝ (1101 : ℕ) base)
    (hbaseBd : ∀ l ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l base x‖ ≤ B)
    (hf : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (300 : ℕ) (f i))
    (hbd : ∀ i ∈ Finset.Icc 2 199, ∀ l ≤ 300, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ l (f i) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, j ≤ 300 → m ≤ 300 → ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ m (fun x => (trialLogDerivative^[j]
        (fun h => trialSmoothedGraph base f h x - base x)) H) x‖ ≤ C * H ^ (2 : ℕ) := by
  let p (i : Fin 301 × Fin 301) (C : ℝ) := ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
    ‖iteratedFDeriv ℝ i.2.val (fun x => (trialLogDerivative^[i.1.val]
      (fun h => trialSmoothedGraph base f h x - base x)) H) x‖ ≤ C * H ^ (2 : ℕ)
  have h i : True → ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≥ C, p i D := by
    intro _
    have hm := Nat.le_of_lt_succ i.2.isLt
    have hi : 801 + i.2.val ≤ 1101 := by omega
    obtain ⟨C, hC, hbound⟩ := exists_trialSmoothedGraph_perturbation_bound base f i.1.val i.2.val
      (hbase.of_le (Nat.cast_le.mpr hi)) (hbaseBd _ hi)
      (fun l hl => (hf l hl).of_le (Nat.cast_le.mpr hm)) (fun l hl => hbd l hl _ hm)
    exact ⟨C, hC, fun D hD H hH x => (hbound H hH x).trans
      (mul_le_mul_of_nonneg_right hD (pow_nonneg hH.1.le _))⟩
  obtain ⟨C, hC, hbound⟩ := exists_uniform_trial_bound (fun _ => True) p h
  exact ⟨C, hC, fun j m hj hm => hbound (⟨j, Nat.lt_succ_of_le hj⟩, ⟨m, Nat.lt_succ_of_le hm⟩) trivial⟩

end NLW
