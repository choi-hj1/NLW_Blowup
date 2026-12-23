module

public import NLW.Angular.MultiplierCommutator
public import NLW.Scalar.JoinCycleBracket
public import NLW.Scalar.WeylPairOrder

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The spatial metric product in the positive-frequency system

The angular Fourier shifts give the exact divergence-form Weyl correction.
The first Taylor term for the square of a scalar Weyl operator cancels after
interchanging the two shifts.
-/

public section

namespace NLW

open MeasureTheory LineDeriv
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

local notation "S" => 𝓢(Space, ℂ)
local notation "U" => unitaryAngularFourier
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

/-- The coordinate derivative on spatial Schwartz tests. -/
@[expose] noncomputable def metricCoordDeriv (i : Fin 3) (u : S) : S :=
  ∂_{EuclideanSpace.single i (1 : ℝ)} u

private theorem fourier_metricCoordDeriv (i : Fin 3) (u : S) (x : Space) :
    U (metricCoordDeriv i u) x = Complex.I * (x i : ℂ) * U u x := by
  rw [unitaryAngularFourier_apply, unitaryAngularFourier_apply]
  change _ * angularFourier ((JoinSpatialMonomial.first i).apply u) x = _
  rw [JoinSpatialMonomial.angularFourier_apply, JoinSpatialMonomial.symbol]
  ring

private theorem integrable_metric_conv (a u : S) (x : Space) :
    Integrable (fun z : Space ↦ U a z * U u (x - z)) :=
  (U a).integrable.mul_bdd ((U u).continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun z ↦ (U u).norm_le_seminorm ℝ (x - z))

private theorem metric_fourier_sub (x : Space) (f g : S) : U (f - g) x = U f x - U g x := by
  simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_sub, sub_apply, mul_sub]

private theorem metric_fourier_add (x : Space) (f g : S) : U (f + g) x = U f x + U g x := by
  simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_add, add_apply, mul_add]

private theorem metric_fourier_smul (x : Space) (b : ℂ) (f : S) : U (b • f) x = b * U f x := by
  simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul]
  ring

/-- The symmetric divergence contribution for a single metric entry. Summing this
over a symmetric matrix gives the negative divergence of the metric gradient. -/
@[expose] noncomputable def metricDivergenceEntry (a : S) (i j : Fin 3) (u : S) : S :=
  (- (1 / 2 : ℂ)) •
    (metricCoordDeriv i (schwartzMul a (metricCoordDeriv j u)) +
      metricCoordDeriv j (schwartzMul a (metricCoordDeriv i u)))

/-- Exact Weyl realization of one metric entry, including the correction
given by one quarter of the second derivative of the coefficient times the test. -/
theorem fourier_metricDivergenceEntry_sub_correction (a u : S) (i j : Fin 3) (x : Space) :
    U (metricDivergenceEntry a i j u -
      (1 / 4 : ℂ) • schwartzMul (metricCoordDeriv i (metricCoordDeriv j a)) u) x =
    (c₃ : ℂ) * ∫ z : Space, (((x - (1 / 2 : ℝ) • z) i : ℝ) : ℂ) *
      (((x - (1 / 2 : ℝ) • z) j : ℝ) : ℂ) * U a z * U u (x - z) := by
  rw [metric_fourier_sub, metricDivergenceEntry, metric_fourier_smul, metric_fourier_add,
    metric_fourier_smul, fourier_metricCoordDeriv i,
    fourier_metricCoordDeriv j]
  simp only [unitaryAngularFourier_schwartzMul_apply]
  let A : Space → ℂ := fun z ↦ U a z * U (metricCoordDeriv j u) (x - z)
  let B : Space → ℂ := fun z ↦ U a z * U (metricCoordDeriv i u) (x - z)
  let C : Space → ℂ := fun z ↦ U (metricCoordDeriv i (metricCoordDeriv j a)) z * U u (x - z)
  let α : ℂ := -(1 / 2 : ℂ) * (Complex.I * (x i : ℂ))
  let β : ℂ := -(1 / 2 : ℂ) * (Complex.I * (x j : ℂ))
  have hA : Integrable A := integrable_metric_conv a _ x
  have hB : Integrable B := integrable_metric_conv a _ x
  have hC : Integrable C := integrable_metric_conv _ u x
  calc
    _ = (c₃ : ℂ) * ((α * ∫ z, A z) + (β * ∫ z, B z) -
        (1 / 4 : ℂ) * ∫ z, C z) := by dsimp only [α, β, A, B, C]; ring
    _ = _ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hA.const_mul α) (hB.const_mul β)]
      erw [← integral_sub ((hA.const_mul α).add (hB.const_mul β))
        (hC.const_mul (1 / 4 : ℂ))]
      congr 1
      apply integral_congr_ae
      refine .of_forall fun z ↦ ?_
      dsimp only [α, β, A, B, C, Pi.add_apply]
      simp only [fourier_metricCoordDeriv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-- The symmetrized quadratic error in the square of a scalar Weyl frequency. -/
@[expose] noncomputable def weylSquareRemainderAmplitude (q : Space → Space → ℂ)
    (p : Space × Space) (x : Space) : ℂ :=
  (weylComposeAmplitude q q p.1 p.2 x + weylComposeAmplitude q q p.2 p.1 x) / 2 -
    q p.1 x * q p.2 x

private theorem weylSquareRemainder_eq (q : Space → Space → ℂ) (p : Space × Space) (x : Space) :
    weylSquareRemainderAmplitude q p x =
      (weylPairRemainderAmplitude q q p x + weylPairRemainderAmplitude q q p.swap x) / 2 := by
  simp only [weylSquareRemainderAmplitude, weylPairRemainderAmplitude, weylPairTaylorAmplitude,
    Prod.fst_swap, Prod.snd_swap, weyl_shift_correction_swap (q p.1) (q p.2)]
  ring

local notation "W" => (fun z : Space ↦ (2 * japaneseBracket z) ^ (6 : ℕ))
/-- The second-order coefficient in the square remainder estimate. -/
@[expose] noncomputable def weylSquareRemainderConstant {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) : ℝ :=
  (hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4

local notation "Cq" => weylSquareRemainderConstant

/-- The integrated linear term cancels under exchange of the shifts. The symmetric
remainder retains the order-zero bound, with the same constant as the two-factor formula. -/
theorem norm_weylSquareRemainderAmplitude_le {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) (p : Space × Space) (x : Space) :
    ‖weylSquareRemainderAmplitude q p x‖ ≤ Cq hq * (W p.1 * W p.2) := by
  have hI : (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
  have h := norm_weyl_pair_remainder_amplitude_le hq hq hI hI p x
  have h' := norm_weyl_pair_remainder_amplitude_le hq hq hI hI p.swap x
  norm_num only [add_sub_cancel_right, one_add_one_eq_two, sub_self, Real.rpow_zero,
    mul_one, Prod.fst_swap, Prod.snd_swap] at h h'
  rw [mul_comm (W p.2) (W p.1)] at h'
  rw [weylSquareRemainder_eq, norm_div, Complex.norm_ofNat]
  unfold weylSquareRemainderConstant
  exact (div_le_iff₀ (by norm_num)).2
    ((norm_add_le _ _).trans ((add_le_add h h').trans (by ring_nf; rfl)))

private theorem measurable_weylSquareRemainderAmplitude {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (weylSquareRemainderAmplitude q)) := by
  change Measurable (fun p : (Space × Space) × Space ↦
    (q p.1.1 (p.2 + (1 / 2 : ℝ) • p.1.2) * q p.1.2 (p.2 - (1 / 2 : ℝ) • p.1.1) +
      q p.1.2 (p.2 + (1 / 2 : ℝ) • p.1.1) * q p.1.1 (p.2 - (1 / 2 : ℝ) • p.1.2)) / 2 -
    q p.1.1 p.2 * q p.1.2 p.2)
  fun_prop

private theorem metric_remainder_constant_nonneg {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) : 0 ≤ Cq hq := by
  have h₀ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have h₂ := le_trans (b := ‖fderiv ℝ (fderiv ℝ (q 0)) 0‖)
    (norm_nonneg (fderiv ℝ (fderiv ℝ (q 0)) 0)) (hq.norm_second_fderiv_le 0 0)
  have h₀' := nonneg_of_mul_nonneg_left h₀ (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have h₂' := nonneg_of_mul_nonneg_left h₂ (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  unfold weylSquareRemainderConstant
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg h₂' h₀') (mul_nonneg h₀' h₂'))
    (by norm_num)) (div_nonneg (mul_self_nonneg _) (by norm_num))

/-- The scalar Weyl square error is bounded in Fourier L² by its two absolute shift moments. -/
theorem memLp_weyl_square_remainder {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {v : Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    (hμ : Integrable W μ) (hv : Measurable v) (hv₂ : MemLp v 2 volume) :
    MemLp (weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v) 2 volume ∧
      lpNorm (weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v) 2 volume ≤
        (Cq hq * (∫ z, W z ∂μ) ^ 2) * lpNorm v 2 volume := by
  have hW : Continuous W :=
    (continuous_const.mul lipschitzWith_japaneseBracket.continuous).pow _
  have hK : Measurable (fun s : Space × (Space × Space) ↦
      weylSquareRemainderAmplitude q s.2 (s.1 - (1 / 2 : ℝ) • (s.2.1 + s.2.2)) *
        v (s.1 - (s.2.1 + s.2.2))) := by
    have hm := measurable_weylSquareRemainderAmplitude hq.measurable
    fun_prop
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := μ.prod μ) (s := fun p : Space × Space ↦ p.1 + p.2)
    (B := fun p ↦ Cq hq * (W p.1 * W p.2)) (g := v)
    (K := fun x p ↦ weylSquareRemainderAmplitude q p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
      v (x - (p.1 + p.2)))
    (measurable_fst.add measurable_snd) hK
    (measurable_const.mul ((hW.measurable.comp measurable_fst).mul
      (hW.measurable.comp measurable_snd))) ((hμ.mul_prod hμ).const_mul _)
    (fun p ↦ mul_nonneg (metric_remainder_constant_nonneg hq) (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos p.1).le) _)
      (pow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos p.2).le) _)))
    hv hv₂ (fun x p ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_weylSquareRemainderAmplitude_le hq p _) (norm_nonneg _))
  refine ⟨hm, ?_⟩
  rw [pow_two]
  change lpNorm (weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v) 2 volume ≤
    (∫ p : Space × Space, Cq hq * (W p.1 * W p.2) ∂(μ.prod μ)) * lpNorm v 2 volume at hn
  rw [integral_const_mul, integral_prod_mul (f := W) (g := W)] at hn
  exact hn

private theorem metric_bracket_le_one_add (x : Space) : japaneseBracket x ≤ 1 + ‖x‖ := by
  simpa [japaneseBracket] using japaneseBracket_add_le (0 : Space) x

private theorem metric_shift_moment {μ : Measure Space} (hμ : Integrable W μ)
    (d : ℕ) (hd : d ≤ 6) : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ d) μ := by
  refine hμ.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
    simpa only [two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
  exact (pow_le_pow_left₀ (by positivity) hz d).trans
    (pow_le_pow_right₀ ((le_add_of_nonneg_right (norm_nonneg z)).trans hz) hd)

/-- The square equals its integrated principal product plus the symmetrized quadratic
remainder. Absolute integrability and symmetry justify cancellation on bounded
Fourier profiles, including the Fourier transforms of all Schwartz tests. -/
theorem weyl_fourier_op_square_eq_principal_add_remainder
    {μ : Measure Space} [IsFiniteMeasure μ] {q : Space → Space → ℂ} {v : Space → ℂ}
    (hq : WeylAmplitudeBounds q 1) (hμ : Integrable W μ)
    (hv : Measurable v) {B : ℝ} (hB : ∀ y, ‖v y‖ ≤ B) (x : Space) :
    Integrable (fun p : Space × Space ↦
      q p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        q p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))) (μ.prod μ) ∧
    weylFourierOp μ q (weylFourierOp μ q v) x =
      weylPairIntegral μ μ (fun p y ↦ q p.1 y * q p.2 y) v x +
        weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v x := by
  have hC : 0 ≤ hq.C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hq.norm_le 0 0)) (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hg (z y : Space) : ‖q z y‖ ≤ hq.C₀ * (1 + ‖z‖ + ‖y‖) ^ (1 : ℕ) := by
    rw [pow_one]
    have hs := hq.norm_le z y
    rw [Real.rpow_one] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left ((metric_bracket_le_one_add y).trans ?_) hC)
    simpa only [add_comm ‖y‖] using add_le_add_right (le_add_of_nonneg_right (a := (1 : ℝ)) (norm_nonneg z)) ‖y‖
  have h₂ := metric_shift_moment hμ 2 (by decide)
  have h₁ := metric_shift_moment hμ 1 (by decide)
  have hi := integrable_weyl_compose_integrand hq.measurable hq.measurable hv hC hC
    hg hg hB h₂ h₁ x
  let midpoint (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let shift (p : Space × Space) := x - (p.1 + p.2)
  let K (p : Space × Space) := weylComposeAmplitude q q p.1 p.2 (midpoint p) * v (shift p)
  let R (p : Space × Space) := weylSquareRemainderAmplitude q p (midpoint p) * v (shift p)
  have hK : Integrable K (μ.prod μ) := hi
  have hR : Integrable R (μ.prod μ) := by
    refine (((hμ.mul_prod hμ).const_mul (Cq hq)).mul_const B).mono' ?_
      (.of_forall fun p ↦ ?_)
    · have hm := measurable_weylSquareRemainderAmplitude hq.measurable
      have hmid : Measurable (fun p ↦ (p, midpoint p)) := by dsimp [midpoint]; fun_prop
      have hshift : Measurable shift := by dsimp [shift]; fun_prop
      exact ((hm.comp hmid).mul (hv.comp hshift)).aestronglyMeasurable
    · dsimp only [R]
      rw [norm_mul]
      exact mul_le_mul (norm_weylSquareRemainderAmplitude_le hq p _) (hB _) (norm_nonneg _)
        ((norm_nonneg _).trans (norm_weylSquareRemainderAmplitude_le hq p (midpoint p)))
  have hSwap : Integrable (fun p ↦ K p.swap) (μ.prod μ) := hK.swap
  have heq : (fun p ↦ (K p + K p.swap) / 2 - R p) =
      fun p ↦ (q p.1 (midpoint p) * q p.2 (midpoint p)) * v (shift p) := by
    funext p
    dsimp only [K, R, weylSquareRemainderAmplitude, Prod.fst_swap, Prod.snd_swap]
    rw [show midpoint p.swap = midpoint p by simp [midpoint, add_comm],
      show shift p.swap = shift p by simp [shift, add_comm]]
    ring
  have havg : Integrable (fun p ↦ (K p + K p.swap) / 2) (μ.prod μ) :=
    (hK.add hSwap).div_const _
  have hPrincipal : Integrable
      (fun p : Space × Space ↦ q p.1 (midpoint p) * q p.2 (midpoint p) * v (shift p))
      (μ.prod μ) := heq ▸ havg.sub hR
  refine ⟨hPrincipal, ?_⟩
  have hsym : (∫ p, K p.swap ∂(μ.prod μ)) = ∫ p, K p ∂(μ.prod μ) := integral_prod_swap K
  rw [weyl_fourier_op_comp hq.measurable hq.measurable hv hC hC hg hg hB h₂ h₁]
  change (∫ p, K p ∂(μ.prod μ)) = _ + ∫ p, R p ∂(μ.prod μ)
  rw [weylPairIntegral, ← integral_add hPrincipal hR]
  calc
    _ = ∫ p, (K p + K p.swap) / 2 ∂(μ.prod μ) := by
      rw [integral_div, integral_add hK hSwap, hsym]
      ring
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun p ↦ ?_
      exact (sub_add_cancel _ _).symm.trans
        (congrArg (· + R p) (congrFun heq p))

private theorem metric_fourier_sum {ι : Type*} (s : Finset ι) (f : ι → S) (x : Space) :
    U (∑ i ∈ s, f i) x = ∑ i ∈ s, U (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe, FourierTransform.fourier_zero, zero_apply, mul_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, metric_fourier_add, ih]

/-- The zeroth Taylor term away from the constant atom. At a fixed midpoint frequency,
the atom–density products and density–density convolution give the coefficient of the
square of the physical frequency. -/
theorem metric_square_principal_density
    (b : Fin 3 → Fin 3 → S) (a : S) (L : ℂ) (η z : Space)
    (hsquare : ∀ y : Space, (L + a y) ^ 2 = L ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) * b i j y) :
    (c₃ : ℂ) * ((2 * L) * U a z) +
      (c₃ : ℂ) ^ 2 * (∫ z' : Space, U a z' * U a (z - z')) =
      (c₃ : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) * U (b i j) z) := by
  have heq : (2 * L) • a + schwartzMul a a =
      ∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) • b i j := by
    ext y
    simp only [add_apply, smul_apply, smul_eq_mul, schwartzMul_apply, sum_apply]
    have h := hsquare y
    linear_combination h
  have ht := congrArg (fun f : S ↦ U f z) heq
  change U ((2 * L) • a + schwartzMul a a) z =
    U (∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) • b i j) z at ht
  simp only [metric_fourier_add, metric_fourier_smul, unitaryAngularFourier_schwartzMul_apply,
    metric_fourier_sum] at ht
  rw [← ht]
  ring

/-- A spatially constant oscillator potential acts by Fourier multiplication with
its scalar value at the frozen time and the prefactor of the physical equation. -/
theorem fourier_positive_principal_potential (V : ℂ) (H : ℝ) (u : S) (x : Space) :
    U ((((H : ℂ)⁻¹ ^ 2) * V) • u) x =
      ((H : ℂ)⁻¹ ^ 2) * V * U u x :=
  metric_fourier_smul x _ u

/-- For reciprocal frequency symbols, the principal atom is the whole
integrated potential. The two mixed atom–density terms and the
density–density convolution cancel at each midpoint. -/
theorem fourier_positive_principal_potential_of_reciprocal
    (a b : Space → S) (L J : Space → ℂ) (V : ℂ) (H : ℝ) (u : S) (x : Space)
    (hatom : ∀ η, L η * J η = ((H : ℂ)⁻¹ ^ 2) * V)
    (hprod : ∀ η y : Space, (L η + a η y) * (J η + b η y) = L η * J η) :
    let η (z : Space) := x - (1 / 2 : ℝ) • z
    L x * J x * U u x + (∫ z : Space,
      ((c₃ : ℂ) * (L (η z) * U (b (η z)) z + J (η z) * U (a (η z)) z) +
        (c₃ : ℂ) ^ 2 * (∫ w : Space, U (a (η z)) w * U (b (η z)) (z - w))) *
          U u (x - z)) =
      U ((((H : ℂ)⁻¹ ^ 2) * V) • u) x := by
  intro η
  have hzero (y z : Space) :
      (c₃ : ℂ) * (L y * U (b y) z + J y * U (a y) z) +
        (c₃ : ℂ) ^ 2 * (∫ w : Space, U (a y) w * U (b y) (z - w)) = 0 := by
    have heq : L y • b y + J y • a y + schwartzMul (a y) (b y) = 0 := by
      ext t
      simp only [add_apply, smul_apply, smul_eq_mul, schwartzMul_apply, zero_apply]
      linear_combination hprod y t
    have hf := congrArg (fun g : S ↦ U g z) heq
    change U (L y • b y + J y • a y + schwartzMul (a y) (b y)) z = U 0 z at hf
    simp only [metric_fourier_add, metric_fourier_smul, unitaryAngularFourier_schwartzMul_apply] at hf
    have hz : U 0 z = 0 := by
      simp only [unitaryAngularFourier_apply, angularFourier, ← SchwartzMap.fourier_coe,
        FourierTransform.fourier_zero, zero_apply, mul_zero]
    rw [hz] at hf
    linear_combination (c₃ : ℂ) * hf
  simp only [hzero, zero_mul, integral_zero, add_zero, hatom, fourier_positive_principal_potential]

private theorem metric_norm_mul_le {v g : Space → ℂ} (h : ∀ x, ‖v x‖ ≤ ‖g x‖)
    (hg : MemLp g 2 volume) : lpNorm v 2 volume ≤ lpNorm g 2 volume := by
  simpa only [lpNorm_norm hg.aestronglyMeasurable] using lpNorm_mono_real hg.norm h

/-- Cutting the input to positive scaled frequencies gives an explicit factor
of the scale in the zeroth-order square error. Any bounded left cutoff, including an
upper half-line cutoff, preserves that bound. -/
theorem memLp_left_weyl_square_remainder_of_high_input {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {v ℓ : Space → ℂ} {H a : ℝ}
    (hq : WeylAmplitudeBounds q 1) (hH : 0 ≤ H) (ha : 0 < a)
    (hμ : Integrable W μ) (hv : Measurable v)
    (hv₁ : MemLp (fun y ↦ japaneseBracket y • v y) 2 volume)
    (hzero : ∀ x, H * japaneseBracket x < a → v x = 0)
    (hℓ : Measurable ℓ) (hℓ₁ : ∀ x, ‖ℓ x‖ ≤ 1) :
    let R := fun x ↦ ℓ x * weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v x
    MemLp R 2 volume ∧ lpNorm R 2 volume ≤
      (Cq hq * (∫ z, W z ∂μ) ^ 2) * ((H / a) *
        lpNorm (fun y ↦ japaneseBracket y • v y) 2 volume) := by
  intro R
  let g (y : Space) := japaneseBracket y • v y
  have hd (x : Space) : ‖v x‖ ≤ ‖(H / a) • g x‖ := by
    by_cases hs : H * japaneseBracket x < a
    · rw [hzero x hs, norm_zero]
      exact norm_nonneg _
    · simp only [g, norm_smul, Real.norm_of_nonneg (div_nonneg hH ha.le),
        Real.norm_of_nonneg (japaneseBracket_pos _).le, ← mul_assoc]
      have hx : 1 ≤ (H / a) * japaneseBracket x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha, one_mul]
        exact le_of_not_gt hs
      exact le_mul_of_one_le_left (norm_nonneg _) hx
  have hg := hv₁.const_smul (H / a)
  have hv₂ : MemLp v 2 volume :=
    hg.mono hv.aestronglyMeasurable (.of_forall hd)
  have hvn := metric_norm_mul_le hd hg
  change lpNorm v 2 volume ≤ lpNorm ((H / a) • g) 2 volume at hvn
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (div_nonneg hH ha.le)] at hvn
  obtain ⟨hm, hn⟩ := memLp_weyl_square_remainder hq hμ hv hv₂
  have hR (x : Space) : ‖R x‖ ≤ ‖weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v x‖ := by
    dsimp only [R]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hℓ₁ x)
  refine ⟨hm.mono (hℓ.aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall hR), ?_⟩
  exact (metric_norm_mul_le hR hm).trans (hn.trans (mul_le_mul_of_nonneg_left hvn
    (mul_nonneg (metric_remainder_constant_nonneg hq) (sq_nonneg _))))

/-- The divergence-form metric operator on Schwartz tests, with a constant
background matrix and spatial Schwartz perturbation. -/
@[expose] noncomputable def positiveMetricDivergence (b₀ : Fin 3 → Fin 3 → ℂ)
    (b : Fin 3 → Fin 3 → S) (u : S) : S :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((-(b₀ i j)) •
    metricCoordDeriv i (metricCoordDeriv j u) + metricDivergenceEntry (b i j) i j u)

/-- On a symmetric metric the symmetric entry formula is exactly the ordinary
divergence-form expression. -/
theorem positiveMetricDivergence_eq_sum_of_symmetric
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S) (u : S)
    (hb : ∀ i j, b j i = b i j) :
    positiveMetricDivergence b₀ b u =
      ∑ i : Fin 3, ∑ j : Fin 3, ((-(b₀ i j)) • metricCoordDeriv i (metricCoordDeriv j u) -
        metricCoordDeriv i (schwartzMul (b i j) (metricCoordDeriv j u))) := by
  classical
  let T (i j : Fin 3) := metricCoordDeriv i (schwartzMul (b i j) (metricCoordDeriv j u))
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3,
      metricCoordDeriv j (schwartzMul (b i j) (metricCoordDeriv i u))) =
        ∑ i : Fin 3, ∑ j : Fin 3, T i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [T, hb j i]
  simp only [positiveMetricDivergence, metricDivergenceEntry, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_add, ← Finset.smul_sum]
  rw [hswap]
  change _ + ((-(1 / 2 : ℂ)) • (∑ i : Fin 3, ∑ j : Fin 3, T i j) +
    (-(1 / 2 : ℂ)) • (∑ i : Fin 3, ∑ j : Fin 3, T i j)) = _
  rw [← add_smul, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring, neg_one_smul, sub_eq_add_neg]

/-- The multiplication operator in the difference between the divergence-form metric
operator and the principal squared Weyl frequency. -/
@[expose] noncomputable def positiveMetricCorrection (b : Fin 3 → Fin 3 → S) (u : S) : S :=
  (∑ i : Fin 3, ∑ j : Fin 3,
    (1 / 4 : ℂ) • schwartzMul (metricCoordDeriv i (metricCoordDeriv j (b i j))) u) - u

/-- The principal Taylor action of the squared frequency is the corrected divergence
operator on Schwartz tests. The first term is the constant Fourier atom and the
remaining nine terms are evaluated at the midpoint of each coefficient shift. -/
theorem fourier_positiveMetricDivergence_sub_correction
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S) (u : S) (x : Space) :
    U (positiveMetricDivergence b₀ b u - positiveMetricCorrection b u) x =
      (1 + ∑ i : Fin 3, ∑ j : Fin 3, b₀ i j * (x i : ℂ) * (x j : ℂ)) * U u x +
      ∑ i : Fin 3, ∑ j : Fin 3,
        (c₃ : ℂ) * ∫ z : Space, (((x - (1 / 2 : ℝ) • z) i : ℝ) : ℂ) *
          (((x - (1 / 2 : ℝ) • z) j : ℝ) : ℂ) * U (b i j) z * U u (x - z) := by
  have h (i j : Fin 3) :
      U ((-(b₀ i j)) • metricCoordDeriv i (metricCoordDeriv j u)) x =
        (b₀ i j * (x i : ℂ) * (x j : ℂ)) * U u x := by
    rw [metric_fourier_smul, fourier_metricCoordDeriv, fourier_metricCoordDeriv]
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [positiveMetricDivergence, positiveMetricCorrection, metric_fourier_sub,
    metric_fourier_sum, metric_fourier_add, h, metric_fourier_smul]
  have hs (i j : Fin 3) :=
    fourier_metricDivergenceEntry_sub_correction (b i j) u i j x
  simp only [metric_fourier_sub, metric_fourier_smul] at hs
  simp only [← hs, Finset.sum_add_distrib, Finset.sum_mul, add_mul, one_mul,
    Finset.sum_sub_distrib]
  ring

/-- Combine the two nonconstant shifts into the total shift before identifying the
pointwise square of the symbol. This performs the integration at the moving midpoint,
so the convolution rule can be used at the same frequency for both factors. -/
theorem integral_weyl_square_principal_density
    (d : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (fun p : Space × Space ↦
      d p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        d p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)))
      ((volume : Measure Space).prod volume)) :
    (∫ p : Space × Space,
      d p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        d p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))
        ∂((volume : Measure Space).prod volume)) =
      ∫ z : Space, (∫ z' : Space,
        d z' (x - (1 / 2 : ℝ) • z) * d (z - z') (x - (1 / 2 : ℝ) • z)) * v (x - z) := by
  let T := MeasurableEquiv.shearAddRight Space
  have hT : MeasurePreserving T ((volume : Measure Space).prod volume)
      ((volume : Measure Space).prod volume) := measurePreserving_prod_add volume volume
  let F (p : Space × Space) := d p.1 (x - (1 / 2 : ℝ) • p.2) *
    d (p.2 - p.1) (x - (1 / 2 : ℝ) • p.2) * v (x - p.2)
  have hcomp (p : Space × Space) : F (T p) =
      d p.1 (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
        d p.2 (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2)) := by
    change F (p.1, p.1 + p.2) = _
    simp only [F, add_sub_cancel_left]
  have hF : Integrable (F ∘ T) ((volume : Measure Space).prod volume) :=
    hi.congr (.of_forall fun p ↦ (hcomp p).symm)
  have hFi := (hT.integrable_comp_emb T.measurableEmbedding).mp hF
  calc
    _ = ∫ p, F (T p) ∂((volume : Measure Space).prod volume) :=
      integral_congr_ae (.of_forall fun p ↦ (hcomp p).symm)
    _ = ∫ p, F p ∂((volume : Measure Space).prod volume) := hT.integral_comp' F
    _ = _ := by rw [integral_prod_symm _ hFi]; simp only [F, integral_mul_const]

private theorem integral_metricShift_prod {ρ : Space → ℝ} (hρ : Measurable ρ)
    (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ) {K : Space × Space → ℂ}
    (hK : Measurable K)
    (hKi : Integrable K ((Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))).prod
      (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))) :
    Integrable (fun z ↦ ρ z • K (0, z)) ∧
    Integrable (fun p ↦ (ρ p.1 * ρ p.2) • K p) ((volume : Measure Space).prod volume) ∧
    (∫ p, K p ∂((Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))).prod
      (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))) =
      K (0, 0) + (∫ z, ρ z • K (0, z)) + (∫ z, ρ z • K (z, 0)) +
        ∫ p, (ρ p.1 * ρ p.2) • K p ∂((volume : Measure Space).prod volume) := by
  let σ : Measure Space := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hρi.hasFiniteIntegral
  let δ : Measure Space := Measure.dirac 0
  change Integrable K ((δ + σ).prod (δ + σ)) at hKi
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add] at hKi
  have hρm := hρ.ennreal_ofReal
  have hpm : Measurable (fun p : Space × Space ↦ ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2)) :=
    (hρm.comp measurable_fst).mul (hρm.comp measurable_snd)
  have hpfin : ∀ᵐ p : Space × Space ∂((volume : Measure Space).prod volume),
      ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) < ∞ :=
    .of_forall fun _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨?_, ?_, ?_⟩
  · have hi := hKi.left_of_add_measure.right_of_add_measure
    change Integrable K ((Measure.dirac 0).prod σ) at hi
    rw [Measure.dirac_prod] at hi
    have hi' := (integrable_map_measure hK.aestronglyMeasurable
      (measurable_prodMk_left (x := (0 : Space))).aemeasurable).mp hi
    have hw := (integrable_withDensity_iff_integrable_smul' hρm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hi'
    simpa only [ENNReal.toReal_ofReal (hρ₀ _), Function.comp_apply] using hw
  · have hi := hKi.right_of_add_measure.right_of_add_measure
    change Integrable K (σ.prod σ) at hi
    dsimp only [σ] at hi
    rw [prod_withDensity hρm hρm] at hi
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ₀ _)] using
      (integrable_withDensity_iff_integrable_smul' hpm hpfin).mp hi
  change (∫ p, K p ∂((δ + σ).prod (δ + σ))) = _
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
  rw [integral_add_measure hKi.left_of_add_measure hKi.right_of_add_measure,
    integral_add_measure hKi.left_of_add_measure.left_of_add_measure
      hKi.left_of_add_measure.right_of_add_measure,
    integral_add_measure hKi.right_of_add_measure.left_of_add_measure
      hKi.right_of_add_measure.right_of_add_measure]
  have hδδ : δ.prod δ = Measure.dirac (0, 0) := Measure.dirac_prod_dirac
  rw [hδδ, integral_dirac]
  change K (0, 0) + (∫ p, K p ∂((Measure.dirac 0).prod σ)) +
    ((∫ p, K p ∂(σ.prod (Measure.dirac 0))) + ∫ p, K p ∂(σ.prod σ)) = _
  rw [Measure.dirac_prod, Measure.prod_dirac,
    integral_map (measurable_prodMk_left (x := (0 : Space))).aemeasurable hK.aestronglyMeasurable,
    integral_map (measurable_prodMk_right (y := (0 : Space))).aemeasurable hK.aestronglyMeasurable]
  dsimp only [σ]
  rw [prod_withDensity hρ.ennreal_ofReal hρ.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hpm hpfin]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ₀ _)]
  abel

private theorem integrable_metric_midpoint (a u : S) (i j : Fin 3) (x : Space) :
    Integrable (fun z : Space ↦ (((x - (1 / 2 : ℝ) • z) i : ℝ) : ℂ) *
      (((x - (1 / 2 : ℝ) • z) j : ℝ) : ℂ) * U a z * U u (x - z)) := by
  have hA := (integrable_metric_conv a (metricCoordDeriv j u) x).const_mul
    (-(1 / 2 : ℂ) * (Complex.I * (x i : ℂ)))
  have hB := (integrable_metric_conv a (metricCoordDeriv i u) x).const_mul
    (-(1 / 2 : ℂ) * (Complex.I * (x j : ℂ)))
  have hC := (integrable_metric_conv (metricCoordDeriv i (metricCoordDeriv j a)) u x).const_mul
    (1 / 4 : ℂ)
  refine ((hA.add hB).sub hC).congr (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, fourier_metricCoordDeriv, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The physical realization of the difference between the divergence operator and
the square of the positive-system Weyl frequency on Schwartz tests. The frequency
is represented by its constant atom and the angular Fourier densities of its
spatial Schwartz perturbations; the absolute moment controls the Taylor integrals. -/
theorem fourier_positiveMetric_sub_weyl_square
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S)
    (a : Space → S) (L : Space → ℂ) (u : S) (x : Space)
    {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1)
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ)
    (hμ : Integrable W (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))))
    (hatom : ∀ η, q 0 η = L η)
    (hdensity : ∀ z ≠ 0, ∀ η, ρ z • q z η = (c₃ : ℂ) * U (a η) z)
    (hconstant : ∀ η, L η ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3,
      b₀ i j * (η i : ℂ) * (η j : ℂ))
    (hsquare : ∀ η y : Space, (L η + a η y) ^ 2 = L η ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) * b i j y) :
    let μ : Measure Space := Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    U (positiveMetricDivergence b₀ b u) x -
      weylFourierOp μ q (weylFourierOp μ q (U u)) x =
    U (positiveMetricCorrection b u) x -
      weylPairIntegral μ μ (weylSquareRemainderAmplitude q) (U u) x := by
  intro μ
  let σ : Measure Space := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
  have : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hρi.hasFiniteIntegral
  have : IsFiniteMeasure μ := by change IsFiniteMeasure (Measure.dirac 0 + σ); infer_instance
  let v := U u
  let η (z : Space) := x - (1 / 2 : ℝ) • z
  let d (z y : Space) := (c₃ : ℂ) * U (a y) z
  let K (p : Space × Space) := q p.1 (η (p.1 + p.2)) * q p.2 (η (p.1 + p.2)) * v (x - (p.1 + p.2))
  obtain ⟨hKi, hsplit⟩ := weyl_fourier_op_square_eq_principal_add_remainder hq hμ
    v.continuous.measurable (v.norm_le_seminorm ℝ) x
  have hKm : Measurable K := by
    have hm := hq.measurable
    dsimp only [K, η]
    fun_prop
  obtain ⟨hcross, hpair, hsplitK⟩ := integral_metricShift_prod hρ hρ₀ hρi hKm hKi
  have hzero : K (0, 0) = L x ^ 2 * v x := by
    simp only [K, η, add_zero, smul_zero, sub_zero, hatom, pow_two]
  have hcrossEq : (fun z ↦ ρ z • K (0, z)) =ᵐ[volume]
      fun z ↦ L (η z) * d z (η z) * v (x - z) := by
    filter_upwards [(volume : Measure Space).ae_ne (0 : Space)] with z hz
    simp only [K, zero_add, hatom, ← hdensity z hz, d, Complex.real_smul]
    ring
  have hcrossSym : (fun z ↦ ρ z • K (z, 0)) = fun z ↦ ρ z • K (0, z) := by
    funext z
    simp only [K, add_zero, zero_add, mul_comm (q z (η z)) (q 0 (η z))]
  have hp₀ : ∀ᵐ p : Space × Space ∂((volume : Measure Space).prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
    filter_upwards [(volume : Measure Space).ae_ne (0 : Space)] with z hz
    filter_upwards [(volume : Measure Space).ae_ne (0 : Space)] with w hw
    exact ⟨hz, hw⟩
  have hpairEq : (fun p ↦ (ρ p.1 * ρ p.2) • K p) =ᵐ[(volume : Measure Space).prod volume]
      fun p ↦ d p.1 (η (p.1 + p.2)) * d p.2 (η (p.1 + p.2)) * v (x - (p.1 + p.2)) := by
    filter_upwards [hp₀] with p hp
    simp only [K, d, ← hdensity p.1 hp.1, ← hdensity p.2 hp.2, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hconvI : Integrable (fun z : Space ↦
      (∫ w : Space, d w (η z) * d (z - w) (η z)) * v (x - z)) := by
    let T := MeasurableEquiv.shearAddRight Space
    have hT : MeasurePreserving T ((volume : Measure Space).prod volume)
        ((volume : Measure Space).prod volume) := measurePreserving_prod_add volume volume
    let F (p : Space × Space) := d p.1 (η p.2) * d (p.2 - p.1) (η p.2) * v (x - p.2)
    have hF : Integrable (F ∘ T) ((volume : Measure Space).prod volume) := by
      refine (hpair.congr hpairEq).congr (.of_forall fun p ↦ ?_)
      change _ = F (p.1, p.1 + p.2)
      simp only [F, add_sub_cancel_left]
    have hFi := (hT.integrable_comp_emb T.measurableEmbedding).mp hF
    simpa only [F, integral_mul_const] using hFi.integral_prod_right
  have hKexact : (∫ p, K p ∂(μ.prod μ)) =
      L x ^ 2 * v x + ∫ z, (2 * L (η z) * d z (η z) +
        (∫ w : Space, d w (η z) * d (z - w) (η z))) * v (x - z) := by
    rw [hsplitK, hzero, hcrossSym, integral_congr_ae hcrossEq, integral_congr_ae hpairEq,
      integral_weyl_square_principal_density d v x (hpair.congr hpairEq)]
    simp_rw [show ∀ z : Space, (2 * L (η z) * d z (η z) + (∫ w : Space, d w (η z) * d (z - w) (η z))) *
        v (x - z) = (L (η z) * d z (η z) * v (x - z) + L (η z) * d z (η z) * v (x - z)) +
          (∫ w : Space, d w (η z) * d (z - w) (η z)) * v (x - z) by intro z; ring]
    let J (z : Space) := L (η z) * d z (η z) * v (x - z)
    let P (z : Space) := (∫ w : Space, d w (η z) * d (z - w) (η z)) * v (x - z)
    have hJ : Integrable J := hcross.congr hcrossEq
    have hP : Integrable P := hconvI
    change ((L x ^ 2 * v x + ∫ z, J z) + ∫ z, J z) + ∫ z, P z =
      L x ^ 2 * v x + ∫ z, ((J + J) + P) z
    have hJP := integral_add (hJ.add hJ) hP
    change (∫ z, ((J + J) + P) z) = (∫ z, (J + J) z) + ∫ z, P z at hJP
    have hJJ := integral_add hJ hJ
    change (∫ z, (J + J) z) = (∫ z, J z) + ∫ z, J z at hJJ
    rw [hJP, hJJ]
    ring
  have hphys : (∫ p, K p ∂(μ.prod μ)) =
      U (positiveMetricDivergence b₀ b u - positiveMetricCorrection b u) x := by
    rw [hKexact, fourier_positiveMetricDivergence_sub_correction, hconstant]
    congr 1
    have hterm (z : Space) :
        2 * L (η z) * d z (η z) + (∫ w : Space, d w (η z) * d (z - w) (η z)) =
          (c₃ : ℂ) * ∑ i : Fin 3, ∑ j : Fin 3, ((η z i : ℂ) * (η z j : ℂ)) * U (b i j) z := by
      dsimp only [d]
      simp_rw [show ∀ w : Space, ((c₃ : ℂ) * U (a (η z)) w) * ((c₃ : ℂ) * U (a (η z)) (z - w)) =
          (c₃ : ℂ) ^ 2 * (U (a (η z)) w * U (a (η z)) (z - w)) by intro w; ring]
      rw [integral_const_mul, ← metric_square_principal_density b (a (η z)) (L (η z)) (η z) z
        (hsquare (η z))]
      ring
    simp_rw [hterm, Finset.mul_sum, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun z ↦ by dsimp only [η, v]; ring
      · intro j _
        refine ((integrable_metric_midpoint (b i j) u i j x).const_mul (c₃ : ℂ)).congr ?_
        exact .of_forall fun z ↦ by dsimp only [η, v]; ring
    · intro i _
      refine integrable_finsetSum _ fun j _ ↦ ?_
      refine ((integrable_metric_midpoint (b i j) u i j x).const_mul (c₃ : ℂ)).congr ?_
      exact .of_forall fun z ↦ by dsimp only [η, v]; ring
  change _ = (∫ p, K p ∂(μ.prod μ)) + _ at hsplit
  rw [hsplit, hphys, metric_fourier_sub]
  ring

/-- The spatially varying part of the metric multiplication correction. -/
@[expose] noncomputable def positiveMetricCorrectionCoefficient (b : Fin 3 → Fin 3 → S) : S :=
  ∑ i : Fin 3, ∑ j : Fin 3, (1 / 4 : ℂ) • metricCoordDeriv i (metricCoordDeriv j (b i j))

private theorem metric_correction_eq (b : Fin 3 → Fin 3 → S) (u : S) :
    positiveMetricCorrection b u = schwartzMul (positiveMetricCorrectionCoefficient b) u - u := by
  ext y
  simp only [positiveMetricCorrection, positiveMetricCorrectionCoefficient, sub_apply, sum_apply,
    smul_apply, smul_eq_mul, schwartzMul_apply, Finset.sum_mul, mul_assoc]

private theorem metric_fourier_mul_norm_le (a u : S) :
    lpNorm (fun x ↦ U (schwartzMul a u) x) 2 volume ≤
      (c₃ * ∫ z, ‖U a z‖) * lpNorm (fun x ↦ U u x) 2 volume := by
  let K (x z : Space) := (c₃ : ℂ) * (U a z * U u (x - z))
  have hK : Measurable (Function.uncurry K) := by
    have ha := (U a).continuous.measurable
    have hu := (U u).continuous.measurable
    change Measurable (fun s : Space × Space ↦ K s.1 s.2)
    dsimp only [K]
    fun_prop
  obtain ⟨_, _, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := (volume : Measure Space)) (s := id) (K := K) (g := fun x ↦ U u x)
    (B := fun z ↦ c₃ * ‖U a z‖) measurable_id hK
    (measurable_const.mul (U a).continuous.measurable.norm)
    ((U a).integrable.norm.const_mul c₃) (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (U u).continuous.measurable ((U u).memLp 2 (by norm_num)) (fun x z ↦ by
      simp only [K, id_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_assoc, le_refl])
  have heq : (fun x ↦ ∫ z, K x z) = fun x ↦ U (schwartzMul a u) x := by
    funext x
    rw [unitaryAngularFourier_schwartzMul_apply, ← integral_const_mul]
  rw [heq, integral_const_mul] at hn
  exact hn

/-- The full order-zero metric error has an explicit bound after bounded left
localization on a high input. The first constant comes from the Fourier moment
of the multiplication correction, and the second from the integrated square error. -/
theorem memLp_left_positiveMetric_error_of_high_input {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {ℓ : Space → ℂ} {H a : ℝ}
    (b : Fin 3 → Fin 3 → S) (u : S) (hq : WeylAmplitudeBounds q 1)
    (hH : 0 ≤ H) (ha : 0 < a) (hμ : Integrable W μ)
    (hu₁ : MemLp (fun y ↦ japaneseBracket y • U u y) 2 volume)
    (hzero : ∀ x, H * japaneseBracket x < a → U u x = 0)
    (hℓ : Measurable ℓ) (hℓ₁ : ∀ x, ‖ℓ x‖ ≤ 1) :
    let F := fun x ↦ ℓ x * (U (positiveMetricCorrection b u) x -
      weylPairIntegral μ μ (weylSquareRemainderAmplitude q) (U u) x)
    MemLp F 2 volume ∧ lpNorm F 2 volume ≤
      ((1 + c₃ * ∫ z, ‖U (positiveMetricCorrectionCoefficient b) z‖) +
        Cq hq * (∫ z, W z ∂μ) ^ 2) *
        ((H / a) * lpNorm (fun y ↦ japaneseBracket y • U u y) 2 volume) := by
  intro F
  let v := U u
  let C := U (positiveMetricCorrection b u)
  let R := weylPairIntegral μ μ (weylSquareRemainderAmplitude q) v
  let g (y : Space) := japaneseBracket y • v y
  have hC : MemLp C 2 volume := C.memLp 2 (by norm_num)
  have hCdom (x : Space) : ‖ℓ x * C x‖ ≤ ‖C x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hℓ₁ x)
  have hCm : MemLp (fun x ↦ ℓ x * C x) 2 volume :=
    hC.mono (hℓ.aestronglyMeasurable.mul C.continuous.aestronglyMeasurable) (.of_forall hCdom)
  have hCn : lpNorm (fun x ↦ ℓ x * C x) 2 volume ≤
      (1 + c₃ * ∫ z, ‖U (positiveMetricCorrectionCoefficient b) z‖) * lpNorm (fun x ↦ v x) 2 volume := by
    refine (metric_norm_mul_le hCdom hC).trans ?_
    let A := U (schwartzMul (positiveMetricCorrectionCoefficient b) u)
    have hEq : (fun x ↦ C x) = (fun x ↦ A x) - fun x ↦ v x := by
      funext x
      simp only [C, A, v, metric_correction_eq, metric_fourier_sub, Pi.sub_apply]
    change lpNorm (fun x ↦ C x) 2 volume ≤ _
    rw [hEq]
    refine (lpNorm_sub_le (A.memLp 2 (by norm_num)) (g := fun x ↦ v x) (by norm_num)).trans ?_
    rw [add_mul, one_mul, add_comm]
    exact add_le_add_right (metric_fourier_mul_norm_le (positiveMetricCorrectionCoefficient b) u) _
  have hgn := hu₁.const_smul (H / a)
  have hdom (x : Space) : ‖v x‖ ≤ ‖(H / a) • g x‖ := by
    by_cases h : H * japaneseBracket x < a
    · rw [hzero x h, norm_zero]
      exact norm_nonneg _
    · simp only [g, norm_smul, Real.norm_of_nonneg (div_nonneg hH ha.le),
        Real.norm_of_nonneg (japaneseBracket_pos _).le, ← mul_assoc]
      have hx : 1 ≤ (H / a) * japaneseBracket x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha, one_mul]
        exact le_of_not_gt h
      exact le_mul_of_one_le_left (norm_nonneg _) hx
  have hvn := metric_norm_mul_le hdom hgn
  change lpNorm (fun x ↦ v x) 2 volume ≤ lpNorm ((H / a) • g) 2 volume at hvn
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (div_nonneg hH ha.le)] at hvn
  obtain ⟨hRm, hRn⟩ := memLp_left_weyl_square_remainder_of_high_input hq hH ha hμ
    v.continuous.measurable hu₁ hzero hℓ hℓ₁
  have hF : F = (fun x ↦ ℓ x * C x) - fun x ↦ ℓ x * R x := by
    funext x
    exact mul_sub _ _ _
  rw [hF, add_mul]
  refine ⟨hCm.sub hRm, (lpNorm_sub_le hCm (by norm_num)).trans ?_⟩
  refine add_le_add (hCn.trans (mul_le_mul_of_nonneg_left hvn ?_)) hRn
  exact add_nonneg zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))

end NLW
