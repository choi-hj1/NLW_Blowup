module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fourier Sobolev embedding on a flat torus

Three spare Sobolev orders control the sup norms of all derivatives through the
specified order in dimensions at most four. Derivatives are taken in the real
coordinates of the covering map of the torus of period (2π).
-/

public section

namespace NLW

open scoped BigOperators Topology ContDiff ENat ENNReal
open Filter

/-- The flat torus with period (2π) in each coordinate. -/
abbrev FlatTorus (d : ℕ) := Fin d → AddCircle (2 * Real.pi)

/-- The standard squared inhomogeneous frequency weight. -/
@[expose] noncomputable def torusSobolevWeight {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  1 + ∑ j, (k j : ℝ) ^ 2

/-- The inhomogeneous frequency weight is at least one. -/
theorem one_le_torusSobolevWeight {d : ℕ} (k : Fin d → ℤ) :
    1 ≤ torusSobolevWeight k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem one_add_coord_sq_le_weight {d : ℕ} (k : Fin d → ℤ) (j : Fin d) :
    1 + (k j : ℝ) ^ 2 ≤ torusSobolevWeight k :=
  add_le_add_right (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)) 1

private theorem summable_coordinate_rpow :
    Summable (fun z : ℤ => (1 + (z : ℝ) ^ 2) ^ (-(3 / 4) : ℝ)) := by
  have hzero : Summable (fun z : ℤ => if z = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro z hz
    simp only [Finset.mem_singleton] at hz
    exact ite_eq_right hz
  refine ((Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)).add hzero).of_nonneg_of_le
    (fun z => Real.rpow_nonneg (by positivity : 0 ≤ 1 + (z : ℝ) ^ 2) _) ?_
  intro z
  by_cases hz : z = 0
  · subst z
    norm_num
  · have ha : 0 < |(z : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
    change _ ≤ |(z : ℝ)| ^ (-(3 / 2) : ℝ) + (if z = 0 then 1 else 0)
    rw [ite_eq_right hz, add_zero]
    have hsq : |(z : ℝ)| ^ 2 ≤ 1 + (z : ℝ) ^ 2 := by rw [sq_abs]; linarith
    have h := Real.rpow_le_rpow_of_nonpos (pow_pos ha 2) hsq (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    rw [← Real.rpow_natCast_mul ha.le] at h
    norm_num at h ⊢
    exact h

private theorem summable_pi_product {f : ℤ → ℝ} (hf : Summable f) (hn : ∀ z, 0 ≤ f z)
    (d : ℕ) : Summable (fun k : Fin d → ℤ => ∏ i, f (k i)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm
    have h := hf.mul_of_nonneg ih hn (fun k => Finset.prod_nonneg fun i _ => hn (k i))
    have heq (k : Fin (d + 1) → ℤ) : f (e k).1 * (∏ i, f ((e k).2 i)) = ∏ i, f (k i) := by
      exact (Fin.prod_univ_succ (fun i => f (k i))).symm
    exact (h.comp_injective e.injective).congr heq

/-- The inverse cube of the squared frequency weight is summable in dimensions at most four. -/
theorem summable_inv_torusSobolevWeight_cube {d : ℕ} (hd : d ≤ 4) :
    Summable (fun k : Fin d → ℤ => (torusSobolevWeight k ^ 3)⁻¹) := by
  refine (summable_pi_product summable_coordinate_rpow (fun z => Real.rpow_nonneg
    (by positivity : 0 ≤ 1 + (z : ℝ) ^ 2) _) d).of_nonneg_of_le ?_ ?_
  · intro k
    exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_torusSobolevWeight k)) _)
  · intro k
    have hw := one_le_torusSobolevWeight k
    have hw₀ := zero_le_one.trans hw
    have hdℝ : (d : ℝ) ≤ 4 := by exact_mod_cast hd
    calc
      _ = torusSobolevWeight k ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg hw₀]
        norm_num
      _ ≤ torusSobolevWeight k ^ (-(3 / 4 : ℝ) * d) :=
        Real.rpow_le_rpow_of_exponent_le hw (by linarith)
      _ = ∏ _i : Fin d, torusSobolevWeight k ^ (-(3 / 4) : ℝ) := by
        rw [Real.rpow_mul_natCast hw₀, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hw₀ _) (fun j _ =>
        Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_coord_sq_le_weight k j) (by norm_num))

/-- The inverse cube is summable on the four-dimensional integer lattice. -/
theorem summable_inv_torusSobolevWeight_cube_four :
    Summable (fun k : Fin 4 → ℤ => (torusSobolevWeight k ^ 3)⁻¹) :=
  summable_inv_torusSobolevWeight_cube le_rfl

/-- The character of a lattice frequency on the flat torus. -/
@[expose] noncomputable def flatTorusCharacter {d : ℕ} (k : Fin d → ℤ) (x : FlatTorus d) : ℂ :=
  ∏ j, AddCircle.fourier (k j) (x j)

/-- Each flat torus character is continuous. -/
theorem continuous_flatTorusCharacter {d : ℕ} (k : Fin d → ℤ) :
    Continuous (flatTorusCharacter k) := by
  unfold flatTorusCharacter
  exact continuous_finsetProd _ fun j _ =>
    (AddCircle.fourier (T := 2 * Real.pi) (k j)).continuous.comp (continuous_apply j)

/-- Each flat torus character has modulus one. -/
theorem norm_flatTorusCharacter {d : ℕ} (k : Fin d → ℤ) (x : FlatTorus d) :
    ‖flatTorusCharacter k x‖ = 1 := by
  simp only [flatTorusCharacter, norm_prod, AddCircle.fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

/-- Fourier reconstruction on the flat torus. -/
@[expose] noncomputable def flatTorusFourier {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (x : FlatTorus d) : ℂ :=
  ∑' k, a k * flatTorusCharacter k x

/-- The coefficient square sum defining the inhomogeneous Sobolev norm of integer order. -/
@[expose] noncomputable def torusSobolevNorm {d : ℕ} (m : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ :=
  Real.sqrt (∑' k, torusSobolevWeight k ^ m * ‖a k‖ ^ 2)

/-- Weighting the coefficients by the square root of the Sobolev weight gives the
coefficient normalization used by weighted ℓ² compactness. Its ℓ² norm is the
Sobolev norm, and membership supplies the weighted summability hypothesis. -/
theorem torusSobolevNorm_eq_norm_lp {d m : ℕ} {a : (Fin d → ℤ) → ℂ}
    (A : lp (fun _ : Fin d → ℤ => ℂ) 2)
    (hA : ∀ k, A k = Real.sqrt (torusSobolevWeight k ^ (m : ℝ)) • a k) :
    torusSobolevNorm m a = ‖A‖ ∧ Summable (fun k => torusSobolevWeight k ^ m * ‖a k‖ ^ 2) := by
  have hterm (k : Fin d → ℤ) :
      ‖A k‖ ^ 2 = torusSobolevWeight k ^ m * ‖a k‖ ^ 2 := by
    rw [hA, Real.rpow_natCast, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (pow_nonneg (zero_le_one.trans (one_le_torusSobolevWeight k)) _)]
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) A
  have hr : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  simp_rw [hr, Real.rpow_natCast, hterm] at h
  exact ⟨by rw [torusSobolevNorm, h.tsum_eq, Real.sqrt_sq (norm_nonneg A)], h.summable⟩

/-- The real linear phase of a lattice frequency, before multiplication by (i). -/
@[expose] noncomputable def flatTorusPhase {d : ℕ} (k : Fin d → ℤ) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j, (k j : ℝ) • ContinuousLinearMap.proj j

/-- The phase is the coordinate pairing between a frequency and a real point. -/
theorem flatTorusPhase_apply {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    flatTorusPhase k x = ∑ j, (k j : ℝ) * x j := by
  simp [flatTorusPhase]

/-- On the real covering space the character is the exponential of its linear phase. -/
theorem flatTorusCharacter_coe {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    flatTorusCharacter k (fun j => (x j : AddCircle (2 * Real.pi))) =
      Complex.exp ((flatTorusPhase k x : ℂ) * Complex.I) := by
  rw [flatTorusPhase_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem norm_flatTorusPhase_le {d : ℕ} (k : Fin d → ℤ) :
    ‖flatTorusPhase k‖ ≤ (d : ℝ) * Real.sqrt (torusSobolevWeight k) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [flatTorusPhase_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, Real.sqrt (torusSobolevWeight k) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have hj := one_add_coord_sq_le_weight k j
      have hc : ‖(k j : ℝ)‖ ≤ Real.sqrt (torusSobolevWeight k) := by
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt ((le_add_of_nonneg_left zero_le_one).trans hj)
      exact mul_le_mul hc (norm_le_pi_norm x j) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private theorem hasDerivAt_exp_mul_I (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
    (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp (x := t)

private theorem iteratedDeriv_const_mul_exp_mul_I (a : ℂ) (r : ℕ) :
    (iteratedDeriv r fun t : ℝ => a * Complex.exp ((t : ℂ) * Complex.I)) =
      fun t : ℝ => (a * Complex.I ^ r) * Complex.exp ((t : ℂ) * Complex.I) := by
  induction r with
  | zero => simp only [iteratedDeriv_zero, pow_zero, mul_one]
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    rw [((hasDerivAt_exp_mul_I t).const_mul (a * Complex.I ^ r)).deriv, pow_succ]
    ring

/-- The Fourier mode on the real cover, including its coefficient. -/
@[expose] noncomputable def flatTorusFourierTerm {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  a k * Complex.exp ((flatTorusPhase k x : ℂ) * Complex.I)

/-- A single Fourier mode is smooth in the real coordinates. -/
theorem contDiff_flatTorusFourierTerm {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (n : ℕ∞ω) : ContDiff ℝ n (flatTorusFourierTerm a k) := by
  unfold flatTorusFourierTerm
  exact contDiff_const.mul
    (((Complex.ofRealCLM.contDiff.comp (flatTorusPhase k).contDiff).mul contDiff_const).cexp)

/-- The actual Fréchet derivatives of a Fourier mode are the differentiated character. -/
theorem iteratedFDeriv_flatTorusFourierTerm_apply {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (r : ℕ) (x : Fin d → ℝ) (v : Fin r → (Fin d → ℝ)) :
    iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x v =
      (∏ i, flatTorusPhase k (v i)) •
        ((a k * Complex.I ^ r) * Complex.exp ((flatTorusPhase k x : ℂ) * Complex.I)) := by
  let f : ℝ → ℂ := fun t => a k * Complex.exp ((t : ℂ) * Complex.I)
  have hf : ContDiff ℝ (r : ℕ∞ω) f :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  change iteratedFDeriv ℝ r (f ∘ flatTorusPhase k) x v = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  rw [show iteratedDeriv r f = _ from iteratedDeriv_const_mul_exp_mul_I (a k) r]

private theorem norm_iteratedFDeriv_flatTorusFourierTerm_le {d : ℕ} (a : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) (r : ℕ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x‖ ≤
      ‖a k‖ * ((d : ℝ) * Real.sqrt (torusSobolevWeight k)) ^ r := by
  let f : ℝ → ℂ := fun t => a k * Complex.exp ((t : ℂ) * Complex.I)
  have hf : ContDiff ℝ (r : ℕ∞ω) f :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  change ‖iteratedFDeriv ℝ r (f ∘ flatTorusPhase k) x‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show iteratedDeriv r f = _ from iteratedDeriv_const_mul_exp_mul_I (a k) r]
  simp only [Complex.norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    Complex.norm_exp_ofReal_mul_I, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_flatTorusPhase_le k) r) (norm_nonneg _)

/-- The constant for the absolute-summability bound, independent of the Sobolev order. -/
@[expose] noncomputable def torusSobolevEmbeddingConstant (d : ℕ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ, (torusSobolevWeight k ^ 3)⁻¹)

/-- Three spare Sobolev orders give a weighted absolute-sum bound on the Fourier coefficients. -/
theorem torus_sobolev_weighted_l1 {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    Summable (fun k => Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖) ∧
      (∑' k, Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖) ≤
        torusSobolevEmbeddingConstant d * torusSobolevNorm (s + 3) a := by
  let f : (Fin d → ℤ) → ℝ := fun k => (Real.sqrt (torusSobolevWeight k) ^ 3)⁻¹
  let g : (Fin d → ℤ) → ℝ := fun k => Real.sqrt (torusSobolevWeight k) ^ (s + 3) * ‖a k‖
  have hf (k : Fin d → ℤ) : f k ^ 2 = (torusSobolevWeight k ^ 3)⁻¹ := by
    dsimp only [f]
    rw [inv_pow, ← pow_mul, Nat.mul_comm 3 2, pow_mul,
      Real.sq_sqrt (zero_le_one.trans (one_le_torusSobolevWeight k))]
  have hg (k : Fin d → ℤ) : g k ^ 2 = torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2 := by
    dsimp only [g]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (s + 3) 2, pow_mul,
      Real.sq_sqrt (zero_le_one.trans (one_le_torusSobolevWeight k))]
  have hfg (k : Fin d → ℤ) : f k * g k = Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖ := by
    have hw : Real.sqrt (torusSobolevWeight k) ≠ 0 :=
      (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_torusSobolevWeight k))).ne'
    dsimp only [f, g]
    rw [pow_add, mul_comm (_ ^ s) (_ ^ 3), mul_assoc, ← mul_assoc (_⁻¹),
      inv_mul_cancel₀ (pow_ne_zero _ hw), one_mul]
  have hnonneg (k : Fin d → ℤ) : 0 ≤ Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖ :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)
  have hfinite (S : Finset (Fin d → ℤ)) :
      (∑ k ∈ S, Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖) ≤
        torusSobolevEmbeddingConstant d * torusSobolevNorm (s + 3) a := by
    simp_rw [← hfg]
    refine (Real.sum_mul_le_sqrt_mul_sqrt S f g).trans ?_
    simp_rw [hf, hg, torusSobolevEmbeddingConstant, torusSobolevNorm]
    exact mul_le_mul
      (Real.sqrt_le_sqrt ((summable_inv_torusSobolevWeight_cube hd).sum_le_tsum S
        (fun k _ => inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_torusSobolevWeight k)) _))))
      (Real.sqrt_le_sqrt (ha.sum_le_tsum S (fun k _ =>
        mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_torusSobolevWeight k)) _) (sq_nonneg _))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

private theorem one_le_sqrt_torusSobolevWeight {d : ℕ} (k : Fin d → ℤ) :
    1 ≤ Real.sqrt (torusSobolevWeight k) := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_torusSobolevWeight k)

private theorem summable_norm_coefficients {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    Summable (fun k => ‖a k‖) :=
  (torus_sobolev_weighted_l1 hd ha).1.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_sqrt_torusSobolevWeight k))

/-- The Fourier series converges absolutely at each torus point. -/
theorem summable_norm_flatTorusFourier {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2))
    (x : FlatTorus d) : Summable (fun k => ‖a k * flatTorusCharacter k x‖) := by
  simpa only [Complex.norm_mul, norm_flatTorusCharacter, mul_one] using
    summable_norm_coefficients hd ha

/-- The torus Fourier reconstruction is the sum of its character series. -/
theorem hasSum_flatTorusFourier {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2))
    (x : FlatTorus d) :
    HasSum (fun k => a k * flatTorusCharacter k x) (flatTorusFourier a x) :=
  (summable_norm_flatTorusFourier hd ha x).of_norm.hasSum

/-- The Fourier partial sums converge uniformly on the flat torus. -/
theorem tendstoUniformly_flatTorusFourier {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    TendstoUniformly (fun S : Finset (Fin d → ℤ) => fun x => ∑ k ∈ S, a k * flatTorusCharacter k x)
      (flatTorusFourier a) atTop :=
  tendstoUniformly_tsum (summable_norm_coefficients hd ha) fun k x => by
    rw [Complex.norm_mul, norm_flatTorusCharacter, mul_one]

/-- Weighted square summability gives a continuous Fourier sum on the torus. -/
theorem continuous_flatTorusFourier {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    Continuous (flatTorusFourier a) := by
  apply (tendstoUniformly_flatTorusFourier hd ha).continuous
  exact (Filter.Eventually.of_forall fun S : Finset (Fin d → ℤ) =>
    continuous_finsetSum S fun k _ => continuous_const.mul
      (continuous_flatTorusCharacter k) (f := fun _ => a k)).frequently

/-- The torus Fourier series lifts to the exponential series on the real cover. -/
theorem flatTorusFourier_coe {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    (fun x : Fin d → ℝ => flatTorusFourier a (fun j => (x j : AddCircle (2 * Real.pi)))) =
      fun x => ∑' k, flatTorusFourierTerm a k x := by
  funext x
  simp only [flatTorusFourier, flatTorusFourierTerm, flatTorusCharacter_coe]

private theorem norm_iteratedFDeriv_flatTorusFourierTerm_le_of_le {d s r : ℕ}
    (hd : d ≤ 4) (hr : r ≤ s) (a : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x‖ ≤
      (4 : ℝ) ^ s * (Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖) := by
  have hdℝ : (d : ℝ) ≤ 4 := by exact_mod_cast hd
  have hbase : (d : ℝ) * Real.sqrt (torusSobolevWeight k) ≤
      4 * Real.sqrt (torusSobolevWeight k) :=
    mul_le_mul_of_nonneg_right hdℝ (Real.sqrt_nonneg _)
  have hfour : 1 ≤ 4 * Real.sqrt (torusSobolevWeight k) := by
    linarith only [one_le_sqrt_torusSobolevWeight k]
  calc
    _ ≤ ‖a k‖ * ((d : ℝ) * Real.sqrt (torusSobolevWeight k)) ^ r :=
      norm_iteratedFDeriv_flatTorusFourierTerm_le a k r x
    _ ≤ ‖a k‖ * (4 * Real.sqrt (torusSobolevWeight k)) ^ s :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (by positivity) hbase r).trans (pow_le_pow_right₀ hfour hr))
        (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ac_rfl

/-- Fourier synthesis on the real cover is (C^s) for weighted square-summable coefficients
at order (s+3). -/
theorem contDiff_flatTorusFourier_coe {d s : ℕ} (hd : d ≤ 4) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    ContDiff ℝ (s : ℕ∞ω)
      (fun x : Fin d → ℝ => flatTorusFourier a (fun j => (x j : AddCircle (2 * Real.pi)))) := by
  rw [flatTorusFourier_coe]
  exact contDiff_tsum (fun k => contDiff_flatTorusFourierTerm a k _)
    (fun _ _ => (torus_sobolev_weighted_l1 hd ha).1.mul_left ((4 : ℝ) ^ s))
    (fun r k x hr => norm_iteratedFDeriv_flatTorusFourierTerm_le_of_le hd (by exact_mod_cast hr) a k x)

/-- Through order (s), the differentiated Fourier series converge absolutely and uniformly
on the real cover to the actual Fréchet derivatives. Each derivative has the stated uniform
operator norm bound, including order zero. -/
theorem flatTorusFourier_iteratedFDeriv_embedding {d s r : ℕ}
    (hd : d ≤ 4) (hr : r ≤ s) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    let D := iteratedFDeriv ℝ r
      (fun x : Fin d → ℝ => flatTorusFourier a (fun j => (x j : AddCircle (2 * Real.pi))))
    (∀ x, Summable (fun k => ‖iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x‖) ∧
      HasSum (fun k => iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x) (D x)) ∧
    TendstoUniformly
      (fun S : Finset (Fin d → ℤ) => fun x => ∑ k ∈ S, iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x)
      D atTop ∧
    ∀ x, ‖D x‖ ≤
      (4 : ℝ) ^ s * (torusSobolevEmbeddingConstant d * torusSobolevNorm (s + 3) a) := by
  dsimp only
  rw [flatTorusFourier_coe]
  let w : (Fin d → ℤ) → ℝ := fun k => (4 : ℝ) ^ s * (Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖)
  have hw : Summable w := (torus_sobolev_weighted_l1 hd ha).1.mul_left ((4 : ℝ) ^ s)
  have hbound := norm_iteratedFDeriv_flatTorusFourierTerm_le_of_le hd hr a
  have hD := iteratedFDeriv_tsum (N := (s : ℕ∞)) (fun k => contDiff_flatTorusFourierTerm a k _)
    (fun _ _ => hw)
    (fun j k x hj => norm_iteratedFDeriv_flatTorusFourierTerm_le_of_le hd (by exact_mod_cast hj) a k x)
    (k := r) (by exact_mod_cast hr)
  rw [hD]
  have hn (x : Fin d → ℝ) :
      Summable (fun k => ‖iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x‖) :=
    hw.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound k x)
  refine ⟨fun x => ⟨hn x, (hn x).of_norm.hasSum⟩, tendstoUniformly_tsum hw hbound, fun x => ?_⟩
  calc
    _ ≤ ∑' k, ‖iteratedFDeriv ℝ r (flatTorusFourierTerm a k) x‖ := norm_tsum_le_tsum_norm (hn x)
    _ ≤ ∑' k, w k := (hn x).tsum_le_tsum (fun k => hbound k x) hw
    _ = (4 : ℝ) ^ s * (∑' k, Real.sqrt (torusSobolevWeight k) ^ s * ‖a k‖) := by
      exact tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (torus_sobolev_weighted_l1 hd ha).2 (by positivity)

/-- The sup norm of each derivative through order (s) is bounded by the weighted
(H^{s+3}) norm. The supremum is over real representatives of the torus. -/
theorem iSup_norm_iteratedFDeriv_flatTorusFourier_le {d s r : ℕ}
    (hd : d ≤ 4) (hr : r ≤ s) {a : (Fin d → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) :
    (⨆ x : Fin d → ℝ, ‖iteratedFDeriv ℝ r
      (fun y : Fin d → ℝ => flatTorusFourier a (fun j => (y j : AddCircle (2 * Real.pi)))) x‖) ≤
      (4 : ℝ) ^ s * (torusSobolevEmbeddingConstant d * torusSobolevNorm (s + 3) a) :=
  ciSup_le (flatTorusFourier_iteratedFDeriv_embedding hd hr ha).2.2

/-- The uniform derivative estimate at the four-dimensional endpoint. -/
theorem norm_iteratedFDeriv_flatTorusFourier_le_four {s r : ℕ} (hr : r ≤ s)
    {a : (Fin 4 → ℤ) → ℂ}
    (ha : Summable (fun k => torusSobolevWeight k ^ (s + 3) * ‖a k‖ ^ 2)) (x : Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ r
      (fun y : Fin 4 → ℝ => flatTorusFourier a (fun j => (y j : AddCircle (2 * Real.pi)))) x‖ ≤
      (4 : ℝ) ^ s * (torusSobolevEmbeddingConstant 4 * torusSobolevNorm (s + 3) a) :=
  (flatTorusFourier_iteratedFDeriv_embedding (d := 4) le_rfl hr ha).2.2 x

end NLW
