module

public import NLW.Scalar.BackwardCap
public import NLW.Scalar.BackwardBesselTestRemainder

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Capped coefficient commutators in backward Fourier coordinates

The cap difference gains one input Bessel order. Two weighted convolution
bounds keep the low coefficient moment and the lower input cap separate.
-/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

private theorem norm_cap_lower_ae {R : ℝ} (hR : 1 ≤ R) (j : ℕ) (u : L²) :
    ∀ᵐ η ∂(volume : Measure Space),
      ‖backwardCapMap R j (backwardBesselLower 1 u) η‖ =
        backwardCap R j η * (japaneseBracket η)⁻¹ * ‖u η‖ := by
  filter_upwards [backwardCapMap_ae R j (backwardBesselLower 1 u),
    backwardBesselLower_ae 1 u] with η hc hl
  rw [hc, hl, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (zero_le_one.trans (one_le_backwardCap hR j η)), norm_smul, zpow_neg, Nat.cast_one, zpow_one,
    Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos η).le), mul_assoc]

private theorem cap_commutator_ae (R : ℝ) (j : ℕ) (s : ℤ) (c : ℂ) (a : S) (u : L²) :
    ⇑(backwardCapMap R j (backwardBesselCoefficient s c a u) -
      backwardBesselCoefficient s c a (backwardCapMap R j u)) =ᵐ[volume]
    fun ξ ↦ ∫ z, ((backwardCap R j ξ - backwardCap R j (ξ - z) : ℝ) : ℂ) *
      backwardBesselProductIntegrand s a u ξ z := by
  let P := backwardCapMap R j
  let ha := a.continuous.aestronglyMeasurable (μ := (volume : Measure Space))
  let hm := integrable_backwardBesselMoment_schwartz s a
  let A := backwardBesselProduct s a ha hm
  have heq : P (backwardBesselCoefficient s c a u) -
      backwardBesselCoefficient s c a (P u) = P (A u) - A (P u) := by
    simp only [backwardBesselCoefficient, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      add_sub_add_left_eq_sub, A]
  change ⇑(P (backwardBesselCoefficient s c a u) -
    backwardBesselCoefficient s c a (P u)) =ᵐ[volume] _
  rw [heq]
  filter_upwards [Lp.coeFn_sub (P (A u)) (A (P u)), backwardCapMap_ae R j (A u),
    coeFn_backwardBesselProduct_apply s a ha hm u,
    coeFn_backwardBesselProduct_apply s a ha hm (P u),
    (memLp_backwardBesselProductFourier s ha hm (Lp.memLp u)).1,
    (memLp_backwardBesselProductFourier s ha hm (Lp.memLp (P u))).1]
    with ξ hsub hcap hu hPu hi hj
  rw [hsub, Pi.sub_apply, show P (A u) ξ = _ from hcap, show A u ξ = _ from hu,
    show A (P u) ξ = _ from hPu, backwardBesselProductFourier,
    backwardBesselProductFourier, ← integral_const_mul, ← integral_sub (hi.const_mul _) hj]
  apply integral_congr_ae
  have ht := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving
  filter_upwards [ht.ae_eq_comp (backwardCapMap_ae R j u)] with z hz
  change (backwardCap R j ξ : ℂ) * backwardBesselProductIntegrand s a u ξ z -
    backwardBesselProductIntegrand s a (P u) ξ z = _
  simp only [backwardBesselProductIntegrand, show P u (ξ - z) = (backwardCap R j (ξ - z) : ℂ) * u (ξ - z) from hz, Complex.ofReal_sub]
  ring

private theorem cap_positive_convolution (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (a : S) (v : L²) :
    let B := fun z : Space ↦ C * (japaneseBracket z ^ m * ‖a z‖)
    let K := fun ξ z : Space ↦ ((B z * ‖v (ξ - z)‖ : ℝ) : ℂ)
    (∀ᵐ ξ ∂(volume : Measure Space), Integrable (K ξ)) ∧
      MemLp (fun ξ ↦ ∫ z, K ξ z) 2 volume ∧
      lpNorm (fun ξ ↦ ∫ z, K ξ z) 2 volume ≤
        (C * backwardBesselMoment (m : ℤ) a) * ‖v‖ := by
  dsimp only
  let B := fun z : Space ↦ C * (japaneseBracket z ^ m * ‖a z‖)
  have hB : Integrable B := by
    simpa only [B, Int.natAbs_natCast] using
      (integrable_backwardBesselMoment_schwartz (m : ℤ) a).const_mul C
  have hB₀ (z : Space) : 0 ≤ B z :=
    mul_nonneg hC (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))
  have hshift : QuasiMeasurePreserving (fun p : Space × Space ↦ p.1 - p.2)
      ((volume : Measure Space).prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hK : AEStronglyMeasurable
      (fun p : Space × Space ↦ ((B p.2 * ‖v (p.1 - p.2)‖ : ℝ) : ℂ))
      ((volume : Measure Space).prod volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hB.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving hshift).norm)
  have h := memLp_integral_of_norm_le_shift (μ := (volume : Measure Space))
    (K := fun ξ z ↦ ((B z * ‖v (ξ - z)‖ : ℝ) : ℂ)) hK hB (.of_forall hB₀) (Lp.memLp v)
    (.of_forall fun ξ ↦ .of_forall fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hB₀ z) (norm_nonneg _))])
  simpa only [B, integral_const_mul, backwardBesselMoment, Int.natAbs_natCast,
    Lp.norm_def, toReal_eLpNorm] using h

private theorem norm_cap_commutator_of_symbol_bound {R : ℝ} (hR : 1 ≤ R)
    (k m n : ℕ) (s : ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hcap : ∀ ξ z : Space,
      (|backwardCap R (k + 1) ξ - backwardCap R (k + 1) (ξ - z)| * japaneseBracket (ξ - z)) *
          (japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s) ≤
        C * (japaneseBracket z ^ m * backwardCap R (k + 1) (ξ - z) +
          japaneseBracket z ^ n * backwardCap R k (ξ - z)))
    (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient s c a u) -
      backwardBesselCoefficient s c a (backwardCapMap R (k + 1) u)‖ ≤
      (C * backwardBesselMoment (m : ℤ) a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (C * backwardBesselMoment (n : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  let v₁ := backwardCapMap R (k + 1) (backwardBesselLower 1 u)
  let v₂ := backwardCapMap R k (backwardBesselLower 1 u)
  let K (ξ z : Space) := ((backwardCap R (k + 1) ξ -
    backwardCap R (k + 1) (ξ - z) : ℝ) : ℂ) * backwardBesselProductIntegrand s a u ξ z
  let b (j : ℕ) (v : L²) (ξ z : Space) := (C * (japaneseBracket z ^ j * ‖a z‖)) * ‖v (ξ - z)‖
  let G (j : ℕ) (v : L²) (ξ : Space) := ∫ z, (b j v ξ z : ℂ)
  have hb (j : ℕ) (v : L²) (ξ z : Space) : 0 ≤ b j v ξ z :=
    mul_nonneg (mul_nonneg hC (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)))
      (norm_nonneg _)
  obtain ⟨hi₁, hG₁, hn₁⟩ := cap_positive_convolution m C hC a v₁
  obtain ⟨hi₂, hG₂, hn₂⟩ := cap_positive_convolution n C hC a v₂
  change MemLp (G m v₁) 2 volume at hG₁
  change MemLp (G n v₂) 2 volume at hG₂
  let g₁ := hG₁.toLp (G m v₁)
  let g₂ := hG₂.toLp (G n v₂)
  have hdom (ξ : Space) : ∀ᵐ z ∂(volume : Measure Space),
      ‖K ξ z‖ ≤ b m v₁ ξ z + b n v₂ ξ z := by
    let ht := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving
    filter_upwards [ht.ae (norm_cap_lower_ae hR (k + 1) u),
      ht.ae (norm_cap_lower_ae hR k u)] with z hv₁ hv₂
    change ‖v₁ (ξ - z)‖ = _ at hv₁
    change ‖v₂ (ξ - z)‖ = _ at hv₂
    have hJ := japaneseBracket_pos (ξ - z)
    have hratio : 0 ≤ japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s :=
      div_nonneg (zpow_pos (japaneseBracket_pos _) _).le (zpow_pos hJ _).le
    dsimp only [K, b]
    rw [backwardBesselProductIntegrand, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hratio, Real.norm_eq_abs,
      hv₁, hv₂]
    calc
      _ = ((|backwardCap R (k + 1) ξ - backwardCap R (k + 1) (ξ - z)| *
          japaneseBracket (ξ - z)) * (japaneseBracket ξ ^ s / japaneseBracket (ξ - z) ^ s)) *
          (‖a z‖ * (japaneseBracket (ξ - z))⁻¹ * ‖u (ξ - z)‖) := by
        field_simp [hJ.ne']
      _ ≤ (C * (japaneseBracket z ^ m * backwardCap R (k + 1) (ξ - z) +
          japaneseBracket z ^ n * backwardCap R k (ξ - z))) *
          (‖a z‖ * (japaneseBracket (ξ - z))⁻¹ * ‖u (ξ - z)‖) :=
        mul_le_mul_of_nonneg_right (hcap ξ z)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hJ.le)) (norm_nonneg _))
      _ = _ := by ring
  have hnorm : ‖backwardCapMap R (k + 1) (backwardBesselCoefficient s c a u) -
      backwardBesselCoefficient s c a (backwardCapMap R (k + 1) u)‖ ≤ ‖g₁ + g₂‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cap_commutator_ae R (k + 1) s c a u, hi₁, hi₂, Lp.coeFn_add g₁ g₂,
      hG₁.coeFn_toLp, hG₂.coeFn_toLp] with ξ hξ hI₁ hI₂ hsum hg₁ hg₂
    rw [hξ, hsum, Pi.add_apply, hg₁, hg₂]
    change ‖∫ z, K ξ z‖ ≤ ‖G m v₁ ξ + G n v₂ ξ‖
    have hreal (j : ℕ) (v : L²) :
        G j v ξ = Complex.ofReal (∫ z, b j v ξ z) := integral_complex_ofReal
    rw [hreal, hreal, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (integral_nonneg (hb m v₁ ξ)) (integral_nonneg (hb n v₂ ξ)))]
    have hIb (j : ℕ) (v : L²) (hI : Integrable (fun z ↦ (b j v ξ z : ℂ))) :
        Integrable (b j v ξ) := by
      refine hI.norm.congr (.of_forall fun z ↦ ?_)
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (hb j v ξ z))
    have hI := (hIb m v₁ hI₁).add (hIb n v₂ hI₂)
    rw [← integral_add (hIb m v₁ hI₁) (hIb n v₂ hI₂)]
    exact norm_integral_le_of_norm_le hI (hdom ξ)
  refine hnorm.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [show ‖g₁‖ = lpNorm (G m v₁) 2 volume from Lp.norm_toLp _ _]
    exact hn₁
  · rw [show ‖g₂‖ = lpNorm (G n v₂) 2 volume from Lp.norm_toLp _ _]
    exact hn₂

/-- In the order-zero spatial chart the cap commutator uses moments 1 and
k + 2, with the latter multiplying the input cap of order k. -/
theorem norm_backwardCapMap_commutator_coefficient_zero_le {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient 0 c a u) -
      backwardBesselCoefficient 0 c a (backwardCapMap R (k + 1) u)‖ ≤
      (2 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment 1 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (2 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment ((k + 2 : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  refine norm_cap_commutator_of_symbol_bound hR k 1 (k + 2) 0 _ (by positivity) ?_ c a u
  intro ξ z
  simpa only [zpow_zero, div_one, mul_one, pow_one, sub_sub_cancel] using
    backwardCap_tame hR k ξ (ξ - z)

/-- In the order-one spatial chart the Bessel ratio costs one additional
coefficient moment in each term. Both constants are uniform in the radius. -/
theorem norm_backwardCapMap_commutator_coefficient_one_le {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient 1 c a u) -
      backwardBesselCoefficient 1 c a (backwardCapMap R (k + 1) u)‖ ≤
      (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment 2 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment ((k + 3 : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  refine norm_cap_commutator_of_symbol_bound hR k 2 (k + 3) 1 _ (by positivity) ?_ c a u
  intro ξ z
  simpa only [zpow_one, sub_sub_cancel] using backwardCap_tame_ratio hR k ξ (ξ - z)

/-- A common commutator bound in the order-zero and order-one spatial charts. -/
theorem norm_backwardCapMap_commutator_coefficient_le {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) {s : ℤ} (hs : s = 0 ∨ s = 1) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient s c a u) -
      backwardBesselCoefficient s c a (backwardCapMap R (k + 1) u)‖ ≤
      (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment 2 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment ((k + 3 : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ := by
  rcases hs with rfl | rfl
  · have hC : 2 * ((k : ℝ) + 1) * 3 ^ k ≤ 4 * ((k : ℝ) + 1) * 3 ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    have hmoment {p q : ℤ} (hpq : p.natAbs ≤ q.natAbs) :
        backwardBesselMoment p a ≤ backwardBesselMoment q a :=
      integral_mono (integrable_backwardBesselMoment_schwartz p a)
        (integrable_backwardBesselMoment_schwartz q a) fun ξ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) hpq)
            (norm_nonneg _)
    have hnonneg (p : ℤ) : 0 ≤ backwardBesselMoment p a :=
      integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _)
    refine (norm_backwardCapMap_commutator_coefficient_zero_le hR k c a u).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    · exact mul_le_mul hC (hmoment (by norm_num)) (hnonneg _) (by positivity)
    · exact mul_le_mul hC (hmoment (by simp only [Int.natAbs_natCast]; omega))
        (hnonneg _) (by positivity)
  · exact norm_backwardCapMap_commutator_coefficient_one_le hR k c a u

/-- Changing the order of the coefficient acting on the capped input from
one to zero adds a first-moment remainder on the same lowered cap. -/
theorem norm_backwardCapMap_coefficient_one_sub_zero_le {R : ℝ} (hR : 1 ≤ R)
    (k : ℕ) (c : ℂ) (a : S) (u : L²) :
    ‖backwardCapMap R (k + 1) (backwardBesselCoefficient 1 c a u) -
      backwardBesselCoefficient 0 c a (backwardCapMap R (k + 1) u)‖ ≤
      (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment 2 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ +
        (4 * ((k : ℝ) + 1) * 3 ^ k * backwardBesselMoment ((k + 3 : ℕ) : ℤ) a) *
          ‖backwardCapMap R k (backwardBesselLower 1 u)‖ +
        (2 * backwardBesselMoment 1 a) *
          ‖backwardCapMap R (k + 1) (backwardBesselLower 1 u)‖ := by
  let P := backwardCapMap R (k + 1)
  let x := P (backwardBesselCoefficient 1 c a u)
  let y := backwardBesselCoefficient 1 c a (P u)
  let z := backwardBesselCoefficient 0 c a (P u)
  change ‖x - z‖ ≤ _
  rw [← sub_add_sub_cancel x y z]
  refine (norm_add_le _ _).trans
    (add_le_add (norm_backwardCapMap_commutator_coefficient_one_le hR k c a u) ?_)
  have h := norm_backwardBesselCoefficient_test_difference 1 1 0 (by norm_num) (by norm_num)
    c a (P u)
  rw [← backwardCapMap_commute_lower R (k + 1) 1 u] at h
  norm_num [backwardBesselTestCoefficientBound] at h
  exact h

end NLW
