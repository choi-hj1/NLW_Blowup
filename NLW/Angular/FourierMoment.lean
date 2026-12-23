module

public import NLW.Statement
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute Fourier moments for Schwartz tests in three dimensions -/

public section

namespace NLW

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap LineDeriv InnerProductSpace

/-- The inverse fourth power of the inhomogeneous radial weight is integrable in dimension three. -/
theorem integrable_inv_one_add_norm_pow_four :
    Integrable (fun x : Space ↦ ((1 + ‖x‖) ^ (4 : ℕ))⁻¹) := by
  have hdim : (Module.finrank ℝ Space : ℝ) < 4 := by norm_num [finrank_euclideanSpace]
  have h := integrable_one_add_norm (μ := (volume : Measure Space)) hdim
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ (4 : ℕ))⁻¹
  rw [Real.rpow_neg (by positivity)]
  exact congrArg Inv.inv (Real.rpow_natCast _ 4)

private theorem inv_weight_memLp :
    MemLp (fun x : Space ↦ ((1 + ‖x‖) ^ (2 : ℕ))⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  simpa only [inv_pow, ← pow_mul] using integrable_inv_one_add_norm_pow_four

/-- Cauchy–Schwarz bounds an absolute moment by the square-integrable moment two orders higher.
The factor in front of the weighted (L^2) norm is independent of the moment order. -/
theorem weighted_l1_moment_le (j : ℕ) {g : Space → ℂ}
    (hg : AEStronglyMeasurable g volume)
    (h₂ : Integrable (fun ξ : Space ↦ ((1 + ‖ξ‖) ^ (j + 2) * ‖g ξ‖) ^ 2)) :
    Integrable (fun ξ : Space ↦ (1 + ‖ξ‖) ^ j * ‖g ξ‖) ∧
      (∫ ξ : Space, (1 + ‖ξ‖) ^ j * ‖g ξ‖) ≤
        Real.sqrt (∫ ξ : Space, ((1 + ‖ξ‖) ^ (4 : ℕ))⁻¹) *
          Real.sqrt (∫ ξ : Space, ((1 + ‖ξ‖) ^ (j + 2) * ‖g ξ‖) ^ 2) := by
  let a : Space → ℝ := fun ξ ↦ ((1 + ‖ξ‖) ^ (2 : ℕ))⁻¹
  let b : Space → ℝ := fun ξ ↦ (1 + ‖ξ‖) ^ (j + 2) * ‖g ξ‖
  have ha : MemLp a 2 volume := inv_weight_memLp
  have hb : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq ((by fun_prop : Continuous
      (fun ξ : Space ↦ (1 + ‖ξ‖) ^ (j + 2))).aestronglyMeasurable.mul hg.norm)).2 h₂
  have hab (ξ : Space) : (1 + ‖ξ‖) ^ j * ‖g ξ‖ = a ξ * b ξ := by
    dsimp [a, b]
    rw [pow_add]
    field_simp
  have ha₂ (ξ : Space) : a ξ ^ 2 = ((1 + ‖ξ‖) ^ (4 : ℕ))⁻¹ := by
    dsimp [a]
    rw [inv_pow, ← pow_mul]
  have ha₀ : 0 ≤ᵐ[volume] a := Eventually.of_forall fun ξ ↦ by dsimp [a]; positivity
  have hb₀ : 0 ≤ᵐ[volume] b := Eventually.of_forall fun ξ ↦ by dsimp [b]; positivity
  constructor
  · exact (ha.integrable_mul hb).congr (Eventually.of_forall fun ξ ↦ (hab ξ).symm)
  · have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two ha₀ hb₀
      (by simpa using ha) (by simpa using hb)
    simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, ha₂] at h
    simpa only [hab, b] using h

private theorem one_add_pow_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (1 + r) ^ n ≤ 2 ^ n * (1 + r ^ n) := by
  have h : 1 + r ≤ 2 * max 1 r := by
    linarith only [le_max_left (1 : ℝ) r, le_max_right (1 : ℝ) r]
  calc
    _ ≤ (2 * max 1 r) ^ n := pow_le_pow_left₀ (by positivity) h _
    _ = 2 ^ n * max 1 (r ^ n) := by rw [mul_pow, max_pow_of_nonneg zero_le_one hr, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (pow_nonneg hr _)) (le_add_of_nonneg_left zero_le_one))
      (by positivity)

/-- Every polynomially weighted squared norm of a Schwartz test is integrable. -/
theorem integrable_schwartz_weighted_sq (f : 𝓢(Space, ℂ)) (m : ℕ) :
    Integrable (fun ξ : Space ↦ ((1 + ‖ξ‖) ^ m * ‖f ξ‖) ^ 2) := by
  have h0 := (f.integrable (μ := (volume : Measure Space))).norm
  have hm := f.integrable_pow_mul volume (m * 2)
  have hcont : Continuous (fun ξ : Space ↦ ((1 + ‖ξ‖) ^ m * ‖f ξ‖) ^ 2) := by fun_prop
  refine ((h0.add hm).const_mul (2 ^ (m * 2) * SchwartzMap.seminorm ℝ 0 0 f)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  have h := f.norm_le_seminorm ℝ ξ
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← pow_mul, sq]
  change (1 + ‖ξ‖) ^ (m * 2) * (‖f ξ‖ * ‖f ξ‖) ≤
    (2 ^ (m * 2) * SchwartzMap.seminorm ℝ 0 0 f) *
      (‖f ξ‖ + ‖ξ‖ ^ (m * 2) * ‖f ξ‖)
  calc
    _ ≤ (2 ^ (m * 2) * (1 + ‖ξ‖ ^ (m * 2))) * (‖f ξ‖ * ‖f ξ‖) :=
      mul_le_mul_of_nonneg_right (one_add_pow_le _ (norm_nonneg _) _) (by positivity)
    _ ≤ (2 ^ (m * 2) * (1 + ‖ξ‖ ^ (m * 2))) *
        (SchwartzMap.seminorm ℝ 0 0 f * ‖f ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The absolute moment bound for the Fourier transform of a Schwartz test. -/
theorem schwartz_fourier_moment_le (f : 𝓢(Space, ℂ)) (j : ℕ) :
    Integrable (fun ξ : Space ↦ (1 + ‖ξ‖) ^ j * ‖𝓕 (f : Space → ℂ) ξ‖) ∧
      (∫ ξ : Space, (1 + ‖ξ‖) ^ j * ‖𝓕 (f : Space → ℂ) ξ‖) ≤
        Real.sqrt (∫ ξ : Space, ((1 + ‖ξ‖) ^ (4 : ℕ))⁻¹) *
          Real.sqrt (∫ ξ : Space, ((1 + ‖ξ‖) ^ (j + 2) * ‖𝓕 (f : Space → ℂ) ξ‖) ^ 2) := by
  rw [← SchwartzMap.fourier_coe]
  exact weighted_l1_moment_le j (𝓕 f).continuous.aestronglyMeasurable
    (integrable_schwartz_weighted_sq (𝓕 f) (j + 2))

/-- Fourier differentiation in a fixed direction multiplies the Fourier norm by the
corresponding frequency factor at every derivative order. -/
theorem schwartz_fourier_norm_iterated_lineDeriv (f : 𝓢(Space, ℂ)) (v ξ : Space) (m : ℕ) :
    ‖𝓕 (∂^{fun _ : Fin m ↦ v} f) ξ‖ =
      (2 * Real.pi * |inner ℝ ξ v|) ^ m * ‖𝓕 f ξ‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ht : (inner ℝ · v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    change ‖𝓕 (∂_{v} (∂^{fun _ : Fin m ↦ v} f)) ξ‖ = _
    rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul, norm_smul, ih, pow_succ]
    simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring

private theorem one_add_norm_pow_le_coord (ξ : Space) (n : ℕ) :
    (1 + ‖ξ‖) ^ n ≤ 3 ^ n * (1 + ∑ i : Fin 3, |ξ i| ^ n) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin 3 ↦ |ξ i|)
  have hmax (k : Fin 3) : |ξ k| ≤ |ξ i| :=
    hi ▸ Finset.le_sup' (fun i : Fin 3 ↦ |ξ i|) (Finset.mem_univ k)
  have hnorm : ‖ξ‖ ≤ 2 * |ξ i| := by
    rw [← sq_le_sq₀ (norm_nonneg ξ) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ k : Fin 3, ξ k ^ 2 ≤ ∑ _k : Fin 3, |ξ i| ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [← sq_abs (ξ k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmax k) _
      _ ≤ _ := by simp; nlinarith only [sq_nonneg (ξ i), sq_abs (ξ i)]
  have h : 1 + ‖ξ‖ ≤ 3 * max 1 |ξ i| := by
    linarith only [hnorm, le_max_left (1 : ℝ) |ξ i|, le_max_right (1 : ℝ) |ξ i|]
  calc
    _ ≤ (3 * max 1 |ξ i|) ^ n := pow_le_pow_left₀ (by positivity) h _
    _ = 3 ^ n * max 1 (|ξ i| ^ n) := by
      rw [mul_pow, max_pow_of_nonneg zero_le_one (abs_nonneg _), one_pow]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hterm : |ξ i| ^ n ≤ ∑ k : Fin 3, |ξ k| ^ n :=
        Finset.single_le_sum (fun k _ ↦ pow_nonneg (abs_nonneg (ξ k)) n) (Finset.mem_univ i)
      exact max_le
        (le_add_of_nonneg_right ((pow_nonneg (abs_nonneg _) _).trans hterm))
        (hterm.trans (le_add_of_nonneg_left zero_le_one))

private theorem schwartz_fourier_weighted_sq_le_pointwise
    (f : 𝓢(Space, ℂ)) (m : ℕ) (ξ : Space) :
    ((1 + ‖ξ‖) ^ m * ‖𝓕 f ξ‖) ^ 2 ≤
      3 ^ (m * 2) * (‖𝓕 f ξ‖ ^ 2 + ∑ i : Fin 3,
        ‖𝓕 (∂^{fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)} f) ξ‖ ^ 2) := by
  have hterm (i : Fin 3) : (|ξ i| ^ m * ‖𝓕 f ξ‖) ^ 2 ≤
      ‖𝓕 (∂^{fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)} f) ξ‖ ^ 2 := by
    rw [schwartz_fourier_norm_iterated_lineDeriv]
    have hinner : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.two_le_pi])
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ (3 ^ (m * 2) * (1 + ∑ i : Fin 3, |ξ i| ^ (m * 2))) * ‖𝓕 f ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (one_add_norm_pow_le_coord ξ _) (sq_nonneg _)
    _ = 3 ^ (m * 2) * (‖𝓕 f ξ‖ ^ 2 + ∑ i : Fin 3, (|ξ i| ^ m * ‖𝓕 f ξ‖) ^ 2) := by
      simp only [mul_pow, pow_mul, ← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (Finset.sum_le_sum fun i _ ↦ hterm i) _) (by positivity)

private theorem integrable_schwartz_norm_sq (f : 𝓢(Space, ℂ)) :
    Integrable (fun x : Space ↦ ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2 (by simp))

/-- Plancherel bounds the weighted Fourier square integral by the physical square integrals
of the test and its three pure coordinate derivatives of order m. -/
theorem schwartz_fourier_weighted_sq_le_derivatives (f : 𝓢(Space, ℂ)) (m : ℕ) :
    (∫ ξ : Space, ((1 + ‖ξ‖) ^ m * ‖𝓕 (f : Space → ℂ) ξ‖) ^ 2) ≤
      3 ^ (m * 2) * ((∫ x : Space, ‖f x‖ ^ 2) + ∑ i : Fin 3,
        ∫ x : Space, ‖(∂^{fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)} f) x‖ ^ 2) := by
  rw [← SchwartzMap.fourier_coe]
  let d : Fin 3 → 𝓢(Space, ℂ) :=
    fun i ↦ ∂^{fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)} f
  have hd (i : Fin 3) : Integrable (fun ξ : Space ↦ ‖𝓕 (d i) ξ‖ ^ 2) :=
    integrable_schwartz_norm_sq (𝓕 (d i))
  have hsum : Integrable (fun ξ : Space ↦ ∑ i : Fin 3, ‖𝓕 (d i) ξ‖ ^ 2) :=
    integrable_finsetSum _ (fun i _ ↦ hd i)
  calc
    _ ≤ ∫ ξ : Space, 3 ^ (m * 2) * (‖𝓕 f ξ‖ ^ 2 + ∑ i : Fin 3, ‖𝓕 (d i) ξ‖ ^ 2) :=
      integral_mono (integrable_schwartz_weighted_sq (𝓕 f) m)
        (((integrable_schwartz_norm_sq (𝓕 f)).add hsum).const_mul _) <|
          schwartz_fourier_weighted_sq_le_pointwise f m
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_schwartz_norm_sq (𝓕 f)) hsum,
        integral_finsetSum _ (fun i _ ↦ hd i)]
      simp only [SchwartzMap.integral_norm_sq_fourier]
      rfl

private theorem schwartz_sq_integral_le_of_support (f : 𝓢(Space, ℂ)) {c : Space} {R M : ℝ}
    (hs : tsupport (f : Space → ℂ) ⊆ Metric.closedBall c R)
    (hM : ∀ x ∈ Metric.closedBall c R, ‖f x‖ ≤ M) :
    (∫ x : Space, ‖f x‖ ^ 2) ≤ volume.real (Metric.closedBall c R) * M ^ 2 := by
  have hout (x : Space) (hx : x ∉ Metric.closedBall c R) : ‖f x‖ ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)), norm_zero, zero_pow (by decide)]
  calc
    _ = ∫ x in Metric.closedBall c R, ‖f x‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ ≤ ∫ _x in Metric.closedBall c R, M ^ 2 :=
      setIntegral_mono_on (integrable_schwartz_norm_sq f).integrableOn
        (integrableOn_const measure_closedBall_lt_top.ne) Metric.isClosed_closedBall.measurableSet
        (fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hM x hx) _)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- A test supported in a closed ball and vanishing at its center has an absolute Fourier
moment of order j controlled by the suprema of its derivatives of orders 1 and j + 2. -/
theorem schwartz_fourier_moment_le_of_support (f : 𝓢(Space, ℂ)) (j : ℕ) {c : Space} {R : ℝ}
    (hs : tsupport (f : Space → ℂ) ⊆ Metric.closedBall c R) (hc : f c = 0) :
    (∫ ξ : Space, (1 + ‖ξ‖) ^ j * ‖𝓕 (f : Space → ℂ) ξ‖) ≤
      Real.sqrt (∫ ξ : Space, ((1 + ‖ξ‖) ^ (4 : ℕ))⁻¹) *
        Real.sqrt (3 ^ ((j + 2) * 2) * volume.real (Metric.closedBall c R) *
          ((SchwartzMap.seminorm ℝ 0 1 f * R) ^ 2 +
            3 * SchwartzMap.seminorm ℝ 0 (j + 2) f ^ 2)) := by
  have hzero := schwartz_sq_integral_le_of_support f hs (M := SchwartzMap.seminorm ℝ 0 1 f * R)
    (fun x hx ↦ by
      have h := f.norm_sub_le_seminorm_mul_norm ℝ (x := c) (y := x)
      rw [hc, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hx) (apply_nonneg _ _)))
  have hd (i : Fin 3) :
      (∫ x : Space, ‖(∂^{fun _ : Fin (j + 2) ↦ EuclideanSpace.single i (1 : ℝ)} f) x‖ ^ 2) ≤
        volume.real (Metric.closedBall c R) * SchwartzMap.seminorm ℝ 0 (j + 2) f ^ 2 := by
    apply schwartz_sq_integral_le_of_support _
      ((SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hs)
    intro x _
    rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have h := (iteratedFDeriv ℝ (j + 2) f x).le_opNorm
      (fun _ ↦ EuclideanSpace.single i (1 : ℝ))
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at h
    exact h.trans (f.norm_iteratedFDeriv_le_seminorm ℝ _ _)
  refine (schwartz_fourier_moment_le f j).2.trans ?_
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  refine (schwartz_fourier_weighted_sq_le_derivatives f (j + 2)).trans ?_
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ ↦ hd i)
  have hsum' : (∑ i : Fin 3,
      ∫ x : Space, ‖(∂^{fun _ : Fin (j + 2) ↦ EuclideanSpace.single i (1 : ℝ)} f) x‖ ^ 2) ≤
      3 * (volume.real (Metric.closedBall c R) * SchwartzMap.seminorm ℝ 0 (j + 2) f ^ 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using hsum
  calc
    _ ≤ 3 ^ ((j + 2) * 2) *
        (volume.real (Metric.closedBall c R) * (SchwartzMap.seminorm ℝ 0 1 f * R) ^ 2 +
          3 * (volume.real (Metric.closedBall c R) * SchwartzMap.seminorm ℝ 0 (j + 2) f ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hzero hsum') (by positivity)
    _ = _ := by ring

end NLW
