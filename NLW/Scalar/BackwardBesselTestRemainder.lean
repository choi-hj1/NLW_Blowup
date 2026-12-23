module

public import NLW.Scalar.BackwardBesselPair

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bessel chart comparisons for forward test energies

The difference of two coefficient multipliers can be estimated in the chart
one order below the input. Telescoping the powers gives a bound by a low
absolute Fourier moment, with the spatially constant part cancelling.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

private theorem norm_ratio_difference_of_le (N : ℕ) (s r : ℤ) (hrs : r ≤ s)
    (hlo : 1 - (N : ℤ) ≤ r) (hhi : s ≤ (N : ℤ)) (ξ z : Space) :
    |japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s -
        japaneseBracket ξ ^ r / japaneseBracket (ξ - z) ^ r| ≤
      ((s - r).natAbs * (2 * japaneseBracket z) ^ N) * (japaneseBracket (ξ - z))⁻¹ := by
  let q := japaneseBracket ξ / japaneseBracket (ξ - z)
  let P := japaneseBracket ξ ^ r / japaneseBracket (ξ - z) ^ r
  let L := 2 * japaneseBracket z
  let n := (s - r).natAbs
  have hn : (n : ℤ) = s - r := by
    simp only [n, Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr hrs)]
  have hξ := japaneseBracket_pos ξ
  have hη := japaneseBracket_pos (ξ - z)
  have hq : 0 < q := div_pos hξ hη
  have hP : 0 < P := div_pos (zpow_pos hξ _) (zpow_pos hη _)
  have hL : 1 ≤ L := by
    dsimp only [L]
    have hz := one_le_japaneseBracket z
    linarith only [hz]
  have hcmp (k : ℤ) :
      japaneseBracket ξ ^ k / japaneseBracket (ξ - z) ^ k ≤ L ^ k.natAbs := by
    have h := japaneseBracket_add_zpow_le (ξ - z) z k
    rw [sub_add_cancel, ← Int.natCast_natAbs, zpow_natCast] at h
    exact (div_le_iff₀ (zpow_pos hη k)).2 h
  have hfactor (i : ℕ) :
      P * q ^ i = japaneseBracket ξ ^ (r + (i : ℤ)) / japaneseBracket (ξ - z) ^ (r + (i : ℤ)) := by
    dsimp only [P, q]
    rw [div_pow, div_mul_div_comm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ hξ.ne', ← zpow_add₀ hη.ne']
  have hdelta : |q - 1| ≤ L * (japaneseBracket (ξ - z))⁻¹ := by
    have h := abs_japaneseBracket_add_sub_le (ξ - z) z
    rw [sub_add_cancel] at h
    dsimp only [q]
    rw [← div_self hη.ne', ← sub_div, abs_div, abs_of_pos hη, div_eq_mul_inv]
    have hz : ‖z‖ ≤ L := (norm_le_japaneseBracket z).trans
      (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))
    exact mul_le_mul_of_nonneg_right (h.trans hz) (inv_nonneg.mpr hη.le)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, P * q ^ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg hP.le (pow_nonneg hq.le i)
  have hsum : ∑ i ∈ Finset.range n, P * q ^ i ≤ n * L ^ (N - 1) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, L ^ (N - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hx : (r + (i : ℤ)).natAbs ≤ N - 1 := by omega
        rw [hfactor]
        exact (hcmp _).trans (pow_le_pow_right₀ hL hx)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htop : japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s = P * q ^ n := by
    rw [hfactor n, hn, add_sub_cancel]
  change |japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s - P| ≤ _
  rw [htop, ← mul_sub_one, ← geom_sum_mul, ← mul_assoc, Finset.mul_sum, abs_mul,
    abs_of_nonneg hsum_nonneg]
  calc
    _ ≤ (n * L ^ (N - 1)) * (L * (japaneseBracket (ξ - z))⁻¹) :=
      mul_le_mul hsum hdelta (abs_nonneg _) (by positivity)
    _ = _ := by
      have hN : N - 1 + 1 = N := by omega
      rw [← mul_assoc, mul_assoc (n : ℝ), ← pow_succ, hN]

private theorem natAbs_order_diff_comm (r s : ℤ) : (r - s).natAbs = (s - r).natAbs := by
  rw [← Int.natAbs_neg (r - s), neg_sub]

private theorem norm_ratio_difference (N : ℕ) (s r : ℤ)
    (hlo : 1 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ)) (ξ z : Space) :
    |japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s -
        japaneseBracket ξ ^ r / japaneseBracket (ξ - z) ^ r| ≤
      ((s - r).natAbs * (2 * japaneseBracket z) ^ N) * (japaneseBracket (ξ - z))⁻¹ := by
  rcases le_total r s with hrs | hsr
  · exact norm_ratio_difference_of_le N s r hrs (hlo.trans (min_le_right _ _))
      ((le_max_left _ _).trans hhi) ξ z
  · rw [abs_sub_comm, natAbs_order_diff_comm s r]
    exact norm_ratio_difference_of_le N r s hsr (hlo.trans (min_le_left _ _))
      ((le_max_right _ _).trans hhi) ξ z

/-- The absolute Fourier moment bound for a coefficient chart difference.
The admissible chart orders both lie between `1 - N` and `N`. -/
@[expose] noncomputable def backwardBesselTestCoefficientBound (N : ℕ) (s r : ℤ) (a : S) : ℝ :=
  ((s - r).natAbs * (2 : ℝ) ^ N) * backwardBesselMoment (N : ℤ) a

private theorem testCoefficientBound_nonneg (N : ℕ) (s r : ℤ) (a : S) :
    0 ≤ backwardBesselTestCoefficientBound N s r a := by
  unfold backwardBesselTestCoefficientBound backwardBesselMoment
  exact mul_nonneg (by positivity)
    (integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))
/-- A coefficient multiplication difference between any admissible orders gains one
input Bessel order. This also applies to constant plus Schwartz coefficients. -/
theorem norm_backwardBesselCoefficient_test_difference (N : ℕ) (s r : ℤ)
    (hlo : 1 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ)) (c : ℂ) (a : S) (u : L²) :
    ‖backwardBesselCoefficient s c a u - backwardBesselCoefficient r c a u‖ ≤
      backwardBesselTestCoefficientBound N s r a * ‖backwardBesselLower 1 u‖ := by
  let ha : AEStronglyMeasurable a volume := a.continuous.aestronglyMeasurable
  let hs := integrable_backwardBesselMoment_schwartz s a
  let hr := integrable_backwardBesselMoment_schwartz r a
  let p := backwardBesselProduct s a ha hs
  let q := backwardBesselProduct r a ha hr
  have heq : backwardBesselCoefficient s c a u - backwardBesselCoefficient r c a u =
      p u - q u := by
    simp only [backwardBesselCoefficient, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, add_sub_add_left_eq_sub, p, q]
  rw [heq]
  let K (ξ z : Space) := backwardBesselProductIntegrand s a u ξ z -
    backwardBesselProductIntegrand r a u ξ z
  let B (z : Space) := (((s - r).natAbs : ℝ) * (2 : ℝ) ^ N) * (japaneseBracket z ^ N * ‖a z‖)
  let f (ξ : Space) := japaneseBracket ξ ^ (-(1 : ℤ)) • u ξ
  have hf : MemLp f 2 volume := (Lp.memLp (backwardBesselLower 1 u)).ae_eq
    (backwardBesselLower_ae 1 u)
  have hB : Integrable B := by
    exact (integrable_backwardBesselMoment_schwartz (N : ℤ) a).const_mul _
  have hsub : QuasiMeasurePreserving (fun x : Space × Space ↦ x.1 - x.2)
      ((volume : Measure Space).prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hJ (r : ℤ) : Continuous (fun x : Space ↦ japaneseBracket x ^ r) := by
    simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (r : ℝ)
  have hratio (r : ℤ) : Continuous (fun x : Space × Space ↦
      ((japaneseBracket x.1 ^ r / japaneseBracket (x.1 - x.2) ^ r : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hJ r).comp continuous_fst |>.div
      ((hJ r).comp (continuous_fst.sub continuous_snd))
      (fun _ ↦ (zpow_pos (japaneseBracket_pos _) _).ne'))
  have hI (r : ℤ) :
      AEStronglyMeasurable (Function.uncurry (backwardBesselProductIntegrand r a u))
        ((volume : Measure Space).prod volume) :=
    ((ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hratio r).aestronglyMeasurable).mul ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hsub)
  have hdom (ξ z : Space) : ‖K ξ z‖ ≤ B z * ‖f (ξ - z)‖ := by
    change ‖a z * ((japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s : ℝ) : ℂ) * u (ξ - z) -
      a z * ((japaneseBracket ξ ^ r / japaneseBracket (ξ - z) ^ r : ℝ) : ℂ) *
        u (ξ - z)‖ ≤ _
    rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      _ ≤ ‖a z‖ * ((((s - r).natAbs : ℝ) * (2 * japaneseBracket z) ^ N) * (japaneseBracket (ξ - z))⁻¹) *
          ‖u (ξ - z)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_ratio_difference N s r hlo hhi ξ z) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        dsimp only [B, f]
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos (ξ - z)) _).le,
          zpow_neg, zpow_one, mul_pow]
        ring
  have hK : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure Space).prod volume) :=
    (hI s).sub (hI r)
  have h := (memLp_integral_of_norm_le_shift hK hB
    (.of_forall fun z ↦ mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))) hf
    (.of_forall fun ξ ↦ .of_forall (hdom ξ))).2.2
  have hrep : ⇑(p u - q u) =ᵐ[volume] fun ξ ↦ ∫ z, K ξ z := by
    filter_upwards [Lp.coeFn_sub (p u) (q u), coeFn_backwardBesselProduct_apply s a ha hs u,
      coeFn_backwardBesselProduct_apply r a ha hr u,
      (memLp_backwardBesselProductFourier s ha hs (Lp.memLp u)).1,
      (memLp_backwardBesselProductFourier r ha hr (Lp.memLp u)).1]
      with ξ hsub hξp hξq hip hiq
    rw [hsub, Pi.sub_apply, show p u ξ = _ from hξp, show q u ξ = _ from hξq,
      backwardBesselProductFourier, backwardBesselProductFourier, ← integral_sub hip hiq]
  have hin : lpNorm f 2 volume = ‖backwardBesselLower 1 u‖ := by
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae (backwardBesselLower_ae 1 u)]
    rfl
  have hout : ‖p u - q u‖ = lpNorm (fun ξ ↦ ∫ z, K ξ z) 2 volume := by
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae hrep]
  have hB_eq : (∫ z, B z) = backwardBesselTestCoefficientBound N s r a := by
    rw [backwardBesselTestCoefficientBound, backwardBesselMoment]
    simp only [B, integral_const_mul, Int.natAbs_natCast]
  rwa [hout, ← hin, ← hB_eq]

private theorem norm_deriv_le (i : Fin 3) (x : L²) :
    ‖backwardBesselDeriv i x‖ ≤ (2 * Real.pi) * ‖x‖ :=
  ((backwardBesselDeriv i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_backwardBesselDeriv_le i) (norm_nonneg _))

private theorem norm_coefficient_diff_deriv (N : ℕ) (s r : ℤ)
    (hlo : 1 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ)) (c : ℂ) (a : S) (i : Fin 3) (u : L²) :
    ‖backwardBesselCoefficient s c a (backwardBesselDeriv i u) -
      backwardBesselCoefficient r c a (backwardBesselDeriv i u)‖ ≤
      ((2 * Real.pi) * backwardBesselTestCoefficientBound N s r a) * ‖backwardBesselLower 1 u‖ := by
  calc
    _ ≤ backwardBesselTestCoefficientBound N s r a *
        ‖backwardBesselLower 1 (backwardBesselDeriv i u)‖ :=
      norm_backwardBesselCoefficient_test_difference N s r hlo hhi c a _
    _ ≤ backwardBesselTestCoefficientBound N s r a * ((2 * Real.pi) * ‖backwardBesselLower 1 u‖) := by
      rw [backwardBesselLower_deriv]
      exact mul_le_mul_of_nonneg_left (norm_deriv_le i _) (testCoefficientBound_nonneg N s r a)
    _ = _ := by rw [mul_left_comm, ← mul_assoc]

private theorem norm_deriv_coefficient_diff (N : ℕ) (s r : ℤ)
    (hlo : 1 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ)) (c : ℂ) (a : S) (i : Fin 3) (u : L²) :
    ‖backwardBesselDeriv i (backwardBesselCoefficient s c a u -
      backwardBesselCoefficient r c a u)‖ ≤
      ((2 * Real.pi) * backwardBesselTestCoefficientBound N s r a) * ‖backwardBesselLower 1 u‖ := by
  calc
    _ ≤ (2 * Real.pi) *
        ‖backwardBesselCoefficient s c a u - backwardBesselCoefficient r c a u‖ :=
      norm_deriv_le _ _
    _ ≤ (2 * Real.pi) * (backwardBesselTestCoefficientBound N s r a * ‖backwardBesselLower 1 u‖) :=
      mul_le_mul_of_nonneg_left (norm_backwardBesselCoefficient_test_difference N s r hlo hhi c a u) (by positivity)
    _ = _ := by ring

/-- An upper bound for the drift remainder per unit lowered input norm. -/
@[expose] noncomputable def backwardBesselTestDriftBound (N : ℕ) (s r : ℤ) (a : Fin 3 → S) : ℝ :=
  ∑ i : Fin 3, (2 * Real.pi) *
    (backwardBesselTestCoefficientBound N (s - 1) (r - 1) (a i) + backwardBesselTestCoefficientBound N s r (a i))

/-- The half-divergence drift chart difference is bounded on the
one-order-lower input chart. -/
theorem norm_backwardBesselDrift_test_difference (N : ℕ) (s r : ℤ)
    (hlo : 2 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ)) (c : Fin 3 → ℂ) (a : Fin 3 → S) (u : L²) :
    ‖backwardBesselDrift s c a u - backwardBesselDrift r c a u‖ ≤
      backwardBesselTestDriftBound N s r a * ‖backwardBesselLower 1 u‖ := by
  let p (i : Fin 3) :=
    backwardBesselCoefficient (s - 1) (c i) (a i) (backwardBesselDeriv i u) -
      backwardBesselCoefficient (r - 1) (c i) (a i) (backwardBesselDeriv i u)
  let q (i : Fin 3) := backwardBesselDeriv i
    (backwardBesselCoefficient s (c i) (a i) u - backwardBesselCoefficient r (c i) (a i) u)
  have h : backwardBesselDrift s c a u - backwardBesselDrift r c a u =
      (1 / 2 : ℂ) • ∑ i : Fin 3, (p i + q i) := by
    simp only [backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ← smul_sub, ← Finset.sum_sub_distrib, p, q, map_sub]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  rw [h, norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by rw [norm_div, norm_one, Complex.norm_two]; norm_num
  calc
    _ ≤ ‖∑ i : Fin 3, (p i + q i)‖ := mul_le_of_le_one_left (norm_nonneg _) hh
    _ ≤ ∑ i : Fin 3, ‖p i + q i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ((2 * Real.pi) *
          (backwardBesselTestCoefficientBound N (s - 1) (r - 1) (a i) + backwardBesselTestCoefficientBound N s r (a i))) *
          ‖backwardBesselLower 1 u‖ := by
      refine Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add (norm_coefficient_diff_deriv N _ _ (by omega) (by omega) _ _ _ _) (norm_deriv_coefficient_diff N _ _ (by omega) hhi _ _ _ _)
    _ = _ := by rw [backwardBesselTestDriftBound, Finset.sum_mul]

/-- An upper bound for the divergence-form remainder per unit lowered input norm. -/
@[expose] noncomputable def backwardBesselTestDivergenceBound
    (N : ℕ) (s r : ℤ) (a : Fin 3 → Fin 3 → S) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (2 * Real.pi) ^ 2 * backwardBesselTestCoefficientBound N (s - 1) (r - 1) (a i j)

/-- The divergence-form chart difference is bounded on the
one-order-lower input chart. -/
theorem norm_backwardBesselDivergence_test_difference (N : ℕ) (s r : ℤ)
    (hlo : 2 - (N : ℤ) ≤ min s r) (hhi : max s r ≤ (N : ℤ) + 1)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S) (u : L²) :
    ‖backwardBesselDivergence s c a u - backwardBesselDivergence r c a u‖ ≤
      backwardBesselTestDivergenceBound N s r a * ‖backwardBesselLower 1 u‖ := by
  let p (i j : Fin 3) := backwardBesselDeriv i
    (backwardBesselCoefficient (s - 1) (c i j) (a i j) (backwardBesselDeriv j u) -
      backwardBesselCoefficient (r - 1) (c i j) (a i j) (backwardBesselDeriv j u))
  have h : backwardBesselDivergence s c a u - backwardBesselDivergence r c a u =
      - ∑ i : Fin 3, ∑ j : Fin 3, p i j := by
    simp only [backwardBesselDivergence, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply]
    rw [show ∀ x y : L², -x - -y = -(x - y) by intro x y; abel]
    simp only [← Finset.sum_sub_distrib,
      p, map_sub]
  rw [h, norm_neg]
  calc
    _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, p i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖p i j‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ((2 * Real.pi) ^ 2 * backwardBesselTestCoefficientBound N (s - 1) (r - 1) (a i j)) *
            ‖backwardBesselLower 1 u‖ := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine (norm_deriv_le i _).trans ?_
      calc
        _ ≤ (2 * Real.pi) * (((2 * Real.pi) * backwardBesselTestCoefficientBound N (s - 1) (r - 1) (a i j)) *
            ‖backwardBesselLower 1 u‖) :=
          mul_le_mul_of_nonneg_left (norm_coefficient_diff_deriv N _ _ (by omega) (by omega) _ _ _ _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp only [backwardBesselTestDivergenceBound, Finset.sum_mul]


private theorem testCoefficientBound_le_of_gap (N d : ℕ) {s r : ℤ} (a : S)
    (hgap : (s - r).natAbs ≤ d) :
    backwardBesselTestCoefficientBound N s r a ≤
      ((d : ℝ) * 2 ^ N) * backwardBesselMoment (N : ℤ) a := by
  have hmoment : 0 ≤ backwardBesselMoment (N : ℤ) a :=
    integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hgap) (by positivity)) hmoment

private theorem testDriftBound_le_of_gap (N d : ℕ) {s r : ℤ} (a : Fin 3 → S)
    (hgap : (s - r).natAbs ≤ d) :
    backwardBesselTestDriftBound N s r a ≤
      ((2 * Real.pi) * (2 * ((d : ℝ) * 2 ^ N))) *
        ∑ i : Fin 3, backwardBesselMoment (N : ℤ) (a i) := by
  rw [backwardBesselTestDriftBound, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hgap' : ((s - 1) - (r - 1)).natAbs ≤ d := by simpa only [sub_sub_sub_cancel_right] using hgap
  calc
    _ ≤ (2 * Real.pi) * (((d : ℝ) * 2 ^ N) * backwardBesselMoment (N : ℤ) (a i) +
        ((d : ℝ) * 2 ^ N) * backwardBesselMoment (N : ℤ) (a i)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (testCoefficientBound_le_of_gap N d (a i) hgap')
          (testCoefficientBound_le_of_gap N d (a i) hgap)) (by positivity)
    _ = _ := by ring

private theorem testDivergenceBound_le_of_gap (N d : ℕ) {s r : ℤ} (a : Fin 3 → Fin 3 → S)
    (hgap : (s - r).natAbs ≤ d) :
    backwardBesselTestDivergenceBound N s r a ≤
      ((2 * Real.pi) ^ 2 * ((d : ℝ) * 2 ^ N)) *
        ∑ i : Fin 3, ∑ j : Fin 3, backwardBesselMoment (N : ℤ) (a i j) := by
  simp only [backwardBesselTestDivergenceBound, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hgap' : ((s - 1) - (r - 1)).natAbs ≤ d := by simpa only [sub_sub_sub_cancel_right] using hgap
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (testCoefficientBound_le_of_gap N d (a i j) hgap') (by positivity)

/-- Uniform in the forward test orders from minus one to four, the two drift
differences and the divergence-form difference are bounded on the lowered input
charts. The displacement drift uses fifth Fourier moments, and the velocity
drift and stiffness use fourth Fourier moments. -/
theorem norm_backwardBesselTest_remainders
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4)
    (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (d : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S) (Z w : L²) :
    ‖backwardBesselDrift 2 c a Z - backwardBesselDrift (j + 1) c a Z‖ ≤
      (((2 * Real.pi) * 192) * ∑ i : Fin 3, backwardBesselMoment 5 (a i)) *
        ‖backwardBesselLower 1 Z‖ ∧
    ‖backwardBesselDrift 1 c a w - backwardBesselDrift j c a w‖ ≤
      (((2 * Real.pi) * 96) * ∑ i : Fin 3, backwardBesselMoment 4 (a i)) *
        ‖backwardBesselLower 1 w‖ ∧
    ‖backwardBesselDivergence 2 d b Z - backwardBesselDivergence (j + 1) d b Z‖ ≤
      (((2 * Real.pi) ^ 2 * 48) *
        ∑ i : Fin 3, ∑ k : Fin 3, backwardBesselMoment 4 (b i k)) * ‖backwardBesselLower 1 Z‖ := by
  have hgap₂ : ((2 : ℤ) - (j + 1)).natAbs ≤ 3 := by omega
  have hgap₁ : ((1 : ℤ) - j).natAbs ≤ 3 := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_backwardBesselDrift_test_difference 5 2 (j + 1) (by omega) (by omega) c a Z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (3 * 2 ^ (5 : ℕ)) = 192 by norm_num] using
      testDriftBound_le_of_gap 5 3 a hgap₂
  · refine (norm_backwardBesselDrift_test_difference 4 1 j (by omega) (by omega) c a w).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [Nat.cast_ofNat, show (2 : ℝ) * (3 * 2 ^ (4 : ℕ)) = 96 by norm_num] using
      testDriftBound_le_of_gap 4 3 a hgap₁
  · refine (norm_backwardBesselDivergence_test_difference 4 2 (j + 1)
      (by omega) (by omega) d b Z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [Nat.cast_ofNat, show (3 : ℝ) * 2 ^ (4 : ℕ) = 48 by norm_num] using
      testDivergenceBound_le_of_gap 4 3 b hgap₂

end NLW
