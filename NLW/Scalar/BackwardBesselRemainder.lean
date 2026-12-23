module

public import NLW.Scalar.BackwardBesselConjugate

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NLW.Scalar.FourierField

/-! # One-order gain in the Bessel-conjugated spatial remainders

A difference between coefficient multipliers whose chart orders differ by
seven gains one input bracket. The constant terms cancel.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

private theorem norm_ratio_sub_ratio (s : ℤ) (ξ z : Space) :
    |japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s -
        japaneseBracket ξ ^ (s - 7) / japaneseBracket (ξ - z) ^ (s - 7)| ≤
      (7 * (2 * japaneseBracket z) ^ ((s - 7).natAbs + 7)) *
        (japaneseBracket (ξ - z))⁻¹ := by
  let q := japaneseBracket ξ / japaneseBracket (ξ - z)
  let P := japaneseBracket ξ ^ (s - 7) / japaneseBracket (ξ - z) ^ (s - 7)
  let L := 2 * japaneseBracket z
  have hξ := japaneseBracket_pos ξ
  have hη := japaneseBracket_pos (ξ - z)
  have hq : 0 < q := div_pos hξ hη
  have hP : 0 < P := div_pos (zpow_pos hξ _) (zpow_pos hη _)
  have hL : 1 ≤ L := by
    dsimp only [L]
    have hz := one_le_japaneseBracket z
    linarith only [hz]
  have hcmp (r : ℤ) :
      japaneseBracket ξ ^ r / japaneseBracket (ξ - z) ^ r ≤ L ^ r.natAbs := by
    have h := japaneseBracket_add_zpow_le (ξ - z) z r
    rw [sub_add_cancel, ← Int.natCast_natAbs, zpow_natCast] at h
    exact (div_le_iff₀ (zpow_pos hη r)).2 h
  have hqL : q ≤ L := by simpa only [Int.natAbs_one, zpow_one, pow_one] using hcmp 1
  have hP_le : P ≤ L ^ (s - 7).natAbs := hcmp (s - 7)
  have hfactor : japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s = P * q ^ (7 : ℕ) := by
    dsimp only [P, q]
    rw [div_pow, div_mul_div_comm, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ hξ.ne', ← zpow_add₀ hη.ne', show s - 7 + (↑(7 : ℕ) : ℤ) = s by omega]
  have hdelta : |q - 1| ≤ L * (japaneseBracket (ξ - z))⁻¹ := by
    have h := abs_japaneseBracket_add_sub_le (ξ - z) z
    rw [sub_add_cancel] at h
    dsimp only [q]
    rw [← div_self hη.ne', ← sub_div, abs_div, abs_of_pos hη, div_eq_mul_inv]
    have hz : ‖z‖ ≤ L := (norm_le_japaneseBracket z).trans
      (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))
    exact mul_le_mul_of_nonneg_right (h.trans hz) (inv_nonneg.mpr hη.le)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range 7, q ^ i :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq.le _
  have hsum : ∑ i ∈ Finset.range 7, q ^ i ≤ 7 * L ^ (6 : ℕ) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 7, L ^ (6 : ℕ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact (pow_le_pow_left₀ hq.le hqL i).trans
          (pow_le_pow_right₀ hL (by have := Finset.mem_range.mp hi; omega))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hfactor, ← mul_sub_one, abs_mul, abs_of_pos hP, ← geom_sum_mul, abs_mul, abs_of_nonneg hsum_nonneg]
  calc
    _ ≤ L ^ (s - 7).natAbs * ((7 * L ^ (6 : ℕ)) * (L * (japaneseBracket (ξ - z))⁻¹)) :=
      mul_le_mul hP_le (mul_le_mul hsum hdelta (abs_nonneg _) (by positivity))
        (mul_nonneg hsum_nonneg (abs_nonneg _)) (by positivity)
    _ = _ := by
      rw [show (s - 7).natAbs + 7 = (s - 7).natAbs + 6 + 1 by omega, pow_add, pow_add, pow_one]
      dsimp only [L]
      ring

/-- The absolute Fourier moment used in the order-seven chart comparison. -/
@[expose] noncomputable def backwardBesselRemainderBound (s : ℤ) (a : S) : ℝ :=
  (7 * (2 : ℝ) ^ ((s - 7).natAbs + 7)) *
    backwardBesselMoment (((s - 7).natAbs + 7 : ℕ) : ℤ) a

private theorem remainderBound_nonneg (s : ℤ) (a : S) :
    0 ≤ backwardBesselRemainderBound s a := by
  unfold backwardBesselRemainderBound backwardBesselMoment
  exact mul_nonneg (by positivity)
    (integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))

/-- A coefficient multiplication difference across an order-seven gap gains one
input Bessel order. This also applies to constant plus Schwartz coefficients. -/
theorem norm_backwardBesselCoefficient_gap_seven (s : ℤ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardBesselCoefficient s c a u - backwardBesselCoefficient (s - 7) c a u‖ ≤
      backwardBesselRemainderBound s a * ‖backwardBesselLower 1 u‖ := by
  let ha : AEStronglyMeasurable a volume := a.continuous.aestronglyMeasurable
  let hs := integrable_backwardBesselMoment_schwartz s a
  let hr := integrable_backwardBesselMoment_schwartz (s - 7) a
  let p := backwardBesselProduct s a ha hs
  let q := backwardBesselProduct (s - 7) a ha hr
  have heq : backwardBesselCoefficient s c a u - backwardBesselCoefficient (s - 7) c a u =
      p u - q u := by
    simp only [backwardBesselCoefficient, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, add_sub_add_left_eq_sub, p, q]
  rw [heq]
  let K (ξ z : Space) := backwardBesselProductIntegrand s a u ξ z -
    backwardBesselProductIntegrand (s - 7) a u ξ z
  let n := (s - 7).natAbs + 7
  let B (z : Space) := (7 * (2 : ℝ) ^ n) * (japaneseBracket z ^ n * ‖a z‖)
  let f (ξ : Space) := japaneseBracket ξ ^ (-(1 : ℤ)) • u ξ
  have hf : MemLp f 2 volume := (Lp.memLp (backwardBesselLower 1 u)).ae_eq
    (backwardBesselLower_ae 1 u)
  have hB : Integrable B := by
    exact (integrable_backwardBesselMoment_schwartz (n : ℤ) a).const_mul _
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
      a z * ((japaneseBracket ξ ^ (s - 7) / japaneseBracket (ξ - z) ^ (s - 7) : ℝ) : ℂ) *
        u (ξ - z)‖ ≤ _
    rw [← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      _ ≤ ‖a z‖ * ((7 * (2 * japaneseBracket z) ^ n) * (japaneseBracket (ξ - z))⁻¹) *
          ‖u (ξ - z)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_ratio_sub_ratio s ξ z) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        dsimp only [B, f]
        rw [norm_smul, Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos (ξ - z)) _).le,
          zpow_neg, zpow_one, mul_pow]
        ring
  have hK : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure Space).prod volume) :=
    (hI s).sub (hI (s - 7))
  have h := (memLp_integral_of_norm_le_shift hK hB
    (.of_forall fun z ↦ mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))) hf
    (.of_forall fun ξ ↦ .of_forall (hdom ξ))).2.2
  have hrep : ⇑(p u - q u) =ᵐ[volume] fun ξ ↦ ∫ z, K ξ z := by
    filter_upwards [Lp.coeFn_sub (p u) (q u), coeFn_backwardBesselProduct_apply s a ha hs u,
      coeFn_backwardBesselProduct_apply (s - 7) a ha hr u,
      (memLp_backwardBesselProductFourier s ha hs (Lp.memLp u)).1,
      (memLp_backwardBesselProductFourier (s - 7) ha hr (Lp.memLp u)).1]
      with ξ hsub hξp hξq hip hiq
    rw [hsub, Pi.sub_apply, show p u ξ = _ from hξp, show q u ξ = _ from hξq,
      backwardBesselProductFourier, backwardBesselProductFourier, ← integral_sub hip hiq]
  have hin : lpNorm f 2 volume = ‖backwardBesselLower 1 u‖ := by
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae (backwardBesselLower_ae 1 u)]
    rfl
  have hout : ‖p u - q u‖ = lpNorm (fun ξ ↦ ∫ z, K ξ z) 2 volume := by
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae hrep]
  have hB_eq : (∫ z, B z) = backwardBesselRemainderBound s a := by
    rw [backwardBesselRemainderBound, backwardBesselMoment]
    simp only [B, integral_const_mul, Int.natAbs_natCast, n]
  rwa [hout, ← hin, ← hB_eq]

private theorem norm_deriv_le (i : Fin 3) (x : L²) :
    ‖backwardBesselDeriv i x‖ ≤ (2 * Real.pi) * ‖x‖ :=
  ((backwardBesselDeriv i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_backwardBesselDeriv_le i) (norm_nonneg _))

private theorem lower_deriv (i : Fin 3) (x : L²) :
    backwardBesselLower 1 (backwardBesselDeriv i x) =
      backwardBesselDeriv i (backwardBesselLower 1 x) := by
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae 1 (backwardBesselDeriv i x),
    backwardBesselDeriv_ae i (backwardBesselLower 1 x), backwardBesselLower_ae 1 x,
    backwardBesselDeriv_ae i x] with ξ hu hv hl hd
  rw [hu, hv, hl, hd, Complex.real_smul, Complex.real_smul]
  ring

private theorem norm_coefficient_diff_deriv (s : ℤ) (c : ℂ) (a : S) (i : Fin 3) (u : L²) :
    ‖backwardBesselCoefficient s c a (backwardBesselDeriv i u) -
      backwardBesselCoefficient (s - 7) c a (backwardBesselDeriv i u)‖ ≤
      ((2 * Real.pi) * backwardBesselRemainderBound s a) * ‖backwardBesselLower 1 u‖ := by
  calc
    _ ≤ backwardBesselRemainderBound s a *
        ‖backwardBesselLower 1 (backwardBesselDeriv i u)‖ :=
      norm_backwardBesselCoefficient_gap_seven s c a _
    _ ≤ backwardBesselRemainderBound s a * ((2 * Real.pi) * ‖backwardBesselLower 1 u‖) := by
      rw [lower_deriv]
      exact mul_le_mul_of_nonneg_left (norm_deriv_le i _) (remainderBound_nonneg s a)
    _ = _ := by rw [mul_left_comm, ← mul_assoc]

private theorem norm_deriv_coefficient_diff (s : ℤ) (c : ℂ) (a : S) (i : Fin 3) (u : L²) :
    ‖backwardBesselDeriv i (backwardBesselCoefficient s c a u -
      backwardBesselCoefficient (s - 7) c a u)‖ ≤
      ((2 * Real.pi) * backwardBesselRemainderBound s a) * ‖backwardBesselLower 1 u‖ := by
  calc
    _ ≤ (2 * Real.pi) *
        ‖backwardBesselCoefficient s c a u - backwardBesselCoefficient (s - 7) c a u‖ :=
      norm_deriv_le _ _
    _ ≤ (2 * Real.pi) * (backwardBesselRemainderBound s a * ‖backwardBesselLower 1 u‖) :=
      mul_le_mul_of_nonneg_left (norm_backwardBesselCoefficient_gap_seven s c a u) (by positivity)
    _ = _ := by ring

/-- An upper bound for the drift remainder per unit lowered input norm. -/
@[expose] noncomputable def backwardBesselDriftRemainderBound (s : ℤ) (a : Fin 3 → S) : ℝ :=
  ∑ i : Fin 3, (2 * Real.pi) *
    (backwardBesselRemainderBound (s - 1) (a i) + backwardBesselRemainderBound s (a i))

/-- The Bessel-conjugated half-divergence drift difference is bounded on the
one-order-lower input chart. -/
theorem norm_backwardBesselDrift_gap_seven (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S) (u : L²) :
    ‖backwardBesselDrift s c a u - backwardBesselDrift (s - 7) c a u‖ ≤
      backwardBesselDriftRemainderBound s a * ‖backwardBesselLower 1 u‖ := by
  let p (i : Fin 3) :=
    backwardBesselCoefficient (s - 1) (c i) (a i) (backwardBesselDeriv i u) -
      backwardBesselCoefficient (s - 1 - 7) (c i) (a i) (backwardBesselDeriv i u)
  let q (i : Fin 3) := backwardBesselDeriv i
    (backwardBesselCoefficient s (c i) (a i) u - backwardBesselCoefficient (s - 7) (c i) (a i) u)
  have h : backwardBesselDrift s c a u - backwardBesselDrift (s - 7) c a u =
      (1 / 2 : ℂ) • ∑ i : Fin 3, (p i + q i) := by
    simp only [backwardBesselDrift, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ← smul_sub, ← Finset.sum_sub_distrib, p, q, map_sub, show s - 7 - 1 = s - 1 - 7 by omega]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  rw [h, norm_smul]
  have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by rw [norm_div, norm_one, Complex.norm_two]; norm_num
  calc
    _ ≤ ‖∑ i : Fin 3, (p i + q i)‖ := mul_le_of_le_one_left (norm_nonneg _) hh
    _ ≤ ∑ i : Fin 3, ‖p i + q i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ((2 * Real.pi) *
          (backwardBesselRemainderBound (s - 1) (a i) + backwardBesselRemainderBound s (a i))) *
          ‖backwardBesselLower 1 u‖ := by
      refine Finset.sum_le_sum fun i _ ↦ (norm_add_le _ _).trans ?_
      rw [mul_add, add_mul]
      exact add_le_add (norm_coefficient_diff_deriv _ _ _ _ _) (norm_deriv_coefficient_diff _ _ _ _ _)
    _ = _ := by rw [backwardBesselDriftRemainderBound, Finset.sum_mul]

/-- An upper bound for the divergence-form remainder per unit lowered input norm. -/
@[expose] noncomputable def backwardBesselDivergenceRemainderBound
    (s : ℤ) (a : Fin 3 → Fin 3 → S) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (2 * Real.pi) ^ 2 * backwardBesselRemainderBound (s - 1) (a i j)

/-- The Bessel-conjugated divergence-form difference is bounded on the
one-order-lower input chart. -/
theorem norm_backwardBesselDivergence_gap_seven (s : ℤ)
    (c : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → Fin 3 → S) (u : L²) :
    ‖backwardBesselDivergence s c a u - backwardBesselDivergence (s - 7) c a u‖ ≤
      backwardBesselDivergenceRemainderBound s a * ‖backwardBesselLower 1 u‖ := by
  let p (i j : Fin 3) := backwardBesselDeriv i
    (backwardBesselCoefficient (s - 1) (c i j) (a i j) (backwardBesselDeriv j u) -
      backwardBesselCoefficient (s - 1 - 7) (c i j) (a i j) (backwardBesselDeriv j u))
  have h : backwardBesselDivergence s c a u - backwardBesselDivergence (s - 7) c a u =
      - ∑ i : Fin 3, ∑ j : Fin 3, p i j := by
    simp only [backwardBesselDivergence, FunLike.coe_neg, Pi.neg_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply]
    rw [show ∀ x y : L², -x - -y = -(x - y) by intro x y; abel]
    simp only [← Finset.sum_sub_distrib,
      p, map_sub, show s - 7 - 1 = s - 1 - 7 by omega]
  rw [h, norm_neg]
  calc
    _ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, p i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖p i j‖ := Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
          ((2 * Real.pi) ^ 2 * backwardBesselRemainderBound (s - 1) (a i j)) *
            ‖backwardBesselLower 1 u‖ := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine (norm_deriv_le i _).trans ?_
      calc
        _ ≤ (2 * Real.pi) * (((2 * Real.pi) * backwardBesselRemainderBound (s - 1) (a i j)) *
            ‖backwardBesselLower 1 u‖) :=
          mul_le_mul_of_nonneg_left (norm_coefficient_diff_deriv _ _ _ _ _) (by positivity)
        _ = _ := by ring
    _ = _ := by simp only [backwardBesselDivergenceRemainderBound, Finset.sum_mul]

private noncomputable def weightedProfile (k : ℕ) : S →L[ℂ] S :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : Space ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ))

private theorem weightedProfile_apply (k : ℕ) (f : S) (ξ : Space) :
    weightedProfile k f ξ = ((japaneseBracket ξ ^ k : ℝ) : ℂ) • f ξ := by
  have hg : (fun ξ : Space ↦ japaneseBracket ξ ^ k).HasTemperateGrowth := by
    have heq (ξ : Space) :
        japaneseBracket ξ ^ k = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      simp only [div_eq_mul_inv, one_mul, mul_comm]
    simp_rw [heq]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  have hc : (fun ξ : Space ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hg
  exact SchwartzMap.smulLeftCLM_apply_apply hc f ξ

/-- Each absolute weighted Fourier moment of a coefficient family is uniformly
bounded on every closed time interval. -/
theorem exists_backwardBesselRemainderBound_le_on_Icc (s : ℤ)
    (f : BackwardBesselCoefficientFamily) {l r : ℝ} (hlr : l ≤ r) :
    ∃ C ≥ 0, ∀ t ∈ Icc l r, backwardBesselRemainderBound s (f.profile t) ≤ C := by
  let n := (s - 7).natAbs + 7
  let k := n + 4
  let p := SchwartzMap.seminorm ℝ 0 0 (E := Space) (F := ℂ)
  have hcont : Continuous (fun t ↦ p (weightedProfile k (f.profileDeriv t))) :=
    (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 0).comp
      ((weightedProfile k).continuous.comp f.continuous_profileDeriv)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  let L := max M 0 * (r - l) + p (weightedProfile k (f.profile l))
  have hL : 0 ≤ L := add_nonneg
    (mul_nonneg (le_max_right M 0) (sub_nonneg.mpr hlr)) (apply_nonneg _ _)
  have hweighted (t : ℝ) (ht : t ∈ Icc l r) (ξ : Space) :
      japaneseBracket ξ ^ k * ‖f.profile t ξ‖ ≤ L := by
    have hm := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ) • f.profile u ξ)
      (f' := fun u ↦ ((japaneseBracket ξ ^ k : ℝ) : ℂ) • f.profileDeriv u ξ)
      (C := max M 0)
      (fun u _ ↦ ((f.hasDerivAt_profile ξ u).const_smul
        (((japaneseBracket ξ ^ k : ℝ) : ℂ))).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [← weightedProfile_apply]
        exact (SchwartzMap.norm_le_seminorm ℝ _ ξ).trans
          ((hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)))
      (left_mem_Icc.mpr hlr) ht
    have hstart := SchwartzMap.norm_le_seminorm ℝ (weightedProfile k (f.profile l)) ξ
    rw [weightedProfile_apply] at hstart
    have hdist : ‖t - l‖ ≤ r - l := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_sub_right ht.2 _
    have htri := norm_add_le
      (((japaneseBracket ξ ^ k : ℝ) : ℂ) • f.profile t ξ -
        ((japaneseBracket ξ ^ k : ℝ) : ℂ) • f.profile l ξ)
      (((japaneseBracket ξ ^ k : ℝ) : ℂ) • f.profile l ξ)
    rw [sub_add_cancel, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)] at htri
    exact htri.trans (add_le_add
      (hm.trans (mul_le_mul_of_nonneg_left hdist (le_max_right _ _))) hstart)
  have hI := integrable_japaneseBracket_neg_four.const_mul L
  refine ⟨(7 * (2 : ℝ) ^ n) * (∫ x : Space, L * japaneseBracket x ^ (-4 : ℤ)), ?_, ?_⟩
  · exact mul_nonneg (by positivity)
      (integral_nonneg fun ξ ↦ mul_nonneg hL (zpow_pos (japaneseBracket_pos ξ) _).le)
  intro t ht
  simp only [backwardBesselRemainderBound, backwardBesselMoment, Int.natAbs_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono (integrable_backwardBesselMoment_schwartz (n : ℤ) (f.profile t)) hI
    fun ξ ↦ ?_
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) _),
    mul_right_comm, ← pow_add]
  exact hweighted t ht ξ

/-- The two drift remainders and the stiffness remainder in the order-minus-seven
conjugation obey uniform lowered-input bounds on a closed time interval. -/
theorem exists_backwardBessel_gap_seven_bound_on_Icc
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) {l r : ℝ} (hlr : l ≤ r) :
    ∃ C ≥ 0, ∀ t ∈ Icc l r, ∀ Z w : L²,
      ‖backwardBesselDrift 2 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) Z -
        backwardBesselDrift (-5) (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) Z‖ ≤
          C * ‖backwardBesselLower 1 Z‖ ∧
      ‖backwardBesselDrift 1 (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) w -
        backwardBesselDrift (-6) (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) w‖ ≤
          C * ‖backwardBesselLower 1 w‖ ∧
      ‖backwardBesselDivergence 2 (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) Z -
        backwardBesselDivergence (-5) (fun i j ↦ (g i j).constant t) (fun i j ↦ (g i j).profile t) Z‖ ≤
          C * ‖backwardBesselLower 1 Z‖ := by
  choose C₀ hC₀ h₀ using fun i ↦ exists_backwardBesselRemainderBound_le_on_Icc 0 (β i) hlr
  choose C₁ hC₁ h₁ using fun i ↦ exists_backwardBesselRemainderBound_le_on_Icc 1 (β i) hlr
  choose C₂ hC₂ h₂ using fun i ↦ exists_backwardBesselRemainderBound_le_on_Icc 2 (β i) hlr
  choose Cg hCg hg using fun i j ↦ exists_backwardBesselRemainderBound_le_on_Icc 1 (g i j) hlr
  let D₁ := ∑ i : Fin 3, (2 * Real.pi) * (C₀ i + C₁ i)
  let D₂ := ∑ i : Fin 3, (2 * Real.pi) * (C₁ i + C₂ i)
  let G := ∑ i : Fin 3, ∑ j : Fin 3, (2 * Real.pi) ^ 2 * Cg i j
  let C := max D₁ (max D₂ G)
  have hD₁ : 0 ≤ D₁ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by positivity) (add_nonneg (hC₀ i) (hC₁ i))
  refine ⟨C, hD₁.trans (le_max_left _ _), fun t ht Z w ↦ ?_⟩
  have hd₁ : backwardBesselDriftRemainderBound 1 (fun i ↦ (β i).profile t) ≤ D₁ := by
    simp only [backwardBesselDriftRemainderBound, D₁, Int.reduceSub]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (add_le_add (h₀ i t ht) (h₁ i t ht))
      (by positivity)
  have hd₂ : backwardBesselDriftRemainderBound 2 (fun i ↦ (β i).profile t) ≤ D₂ := by
    simp only [backwardBesselDriftRemainderBound, D₂, Int.reduceSub]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (add_le_add (h₁ i t ht) (h₂ i t ht))
      (by positivity)
  have hG : backwardBesselDivergenceRemainderBound 2 (fun i j ↦ (g i j).profile t) ≤ G := by
    simp only [backwardBesselDivergenceRemainderBound, G, Int.reduceSub]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hg i j t ht) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_backwardBesselDrift_gap_seven 2 _ _ Z).trans ?_
    exact mul_le_mul_of_nonneg_right (hd₂.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · refine (norm_backwardBesselDrift_gap_seven 1 _ _ w).trans ?_
    exact mul_le_mul_of_nonneg_right (hd₁.trans (le_max_left _ _)) (norm_nonneg _)
  · refine (norm_backwardBesselDivergence_gap_seven 2 _ _ Z).trans ?_
    exact mul_le_mul_of_nonneg_right (hG.trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

/-- The two remainders in the conjugated energy equations share a bound of the form
`R (‖u‖ + ‖v‖)` on every closed time interval. -/
theorem exists_backwardBesselEnergy_remainder_bound_on_Icc (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily) {l r : ℝ} (hlr : l ≤ r) :
    ∃ R ≥ 0, ∀ t ∈ Icc l r, ∀ Z Y : ℝ → L²,
      ‖backwardBesselEnergyDisplacementRemainder b β Z t‖ ≤
        R * (‖backwardBesselLower 1 (Z t)‖ +
          ‖backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y t)‖) ∧
      ‖backwardBesselEnergyVelocityRemainder b β g Z Y t‖ ≤
        R * (‖backwardBesselLower 1 (Z t)‖ +
          ‖backwardBesselLower 1 (backwardBesselEnergyVelocityLift b β Z Y t)‖) := by
  obtain ⟨C, hC, h⟩ := exists_backwardBessel_gap_seven_bound_on_Icc β g hlr
  refine ⟨C + |b|, add_nonneg hC (abs_nonneg _), fun t ht Z Y ↦ ?_⟩
  let w := backwardBesselEnergyVelocityLift b β Z Y t
  obtain ⟨h₁, h₂, h₃⟩ := h t ht (Z t) w
  have hb (x : L²) : ‖(b : ℂ) • x‖ = |b| * ‖x‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · unfold backwardBesselEnergyDisplacementRemainder
    refine (norm_sub_le _ _).trans ?_
    rw [hb]
    refine (add_le_add h₁ le_rfl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (add_nonneg hC (abs_nonneg _))
  · unfold backwardBesselEnergyVelocityRemainder
    refine (norm_sub_le _ _).trans ?_
    rw [hb]
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add h₂ h₃)) le_rfl).trans ?_
    change C * ‖backwardBesselLower 1 w‖ + C * ‖backwardBesselLower 1 (Z t)‖ +
      |b| * ‖backwardBesselLower 1 w‖ ≤
        (C + |b|) * (‖backwardBesselLower 1 (Z t)‖ + ‖backwardBesselLower 1 w‖)
    have hz := mul_nonneg (abs_nonneg b) (norm_nonneg (backwardBesselLower 1 (Z t)))
    linarith only [hz]

end NLW
