module

public import NLW.Acoustic.ScaledModelEstimate
public import NLW.Angular.InwardRadialTaper
public import NLW.Angular.InwardSpherePatch
public import NLW.Angular.InwardVaryResidual
public import NLW.Angular.ProfileCoefficient
public import NLW.Angular.FrameChart
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

import NLW.Angular.ProjectionLaplacian

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiated rational tails for the inward model

The expansion parameter is frozen when taking profile derivatives. The first
retained power in the numerator remains available after the quotient rule.
Within derivatives permit the same estimate at the initial radial endpoint.
-/

public section

open Set Finset Filter
open scoped ContDiff BigOperators Topology Pointwise

namespace NLW

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds for the derivatives of a finite series follow from bounds for the
coefficient jets. The truncation starts at `m` and the parameter is held fixed. -/
theorem norm_iteratedFDerivWithin_inward_series_tail_le
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s)
    (f : ℕ → E → ℂ) (m L n e : ℕ) {ε W B : ℝ}
    (hε : 0 ≤ ε) (hW : 0 ≤ W) (hsmall : ε * W ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ j ∈ Finset.Ico m L, ContDiffOn ℝ n (f j) s)
    (hcoeff : ∀ j ∈ Finset.Ico m L,
      ‖iteratedFDerivWithin ℝ n (f j) s x‖ ≤ B * W ^ (j + e)) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ ∑ j ∈ Finset.Ico m L, ε ^ j • f j z) s x‖ ≤
      (L : ℝ) * B * W ^ e * (ε * W) ^ m := by
  rw [iteratedFDerivWithin_fun_sum_apply hs hx
    (fun j hj ↦ ((hf j hj).const_smul (ε ^ j)) x hx)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.Ico m L, B * W ^ e * (ε * W) ^ m := by
      refine sum_le_sum fun j hj ↦ ?_
      change ‖iteratedFDerivWithin ℝ n ((ε ^ j) • f j) s x‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply (hf j hj x hx) hs hx, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hε _)]
      calc
        _ ≤ ε ^ j * (B * W ^ (j + e)) :=
          mul_le_mul_of_nonneg_left (hcoeff j hj) (pow_nonneg hε _)
        _ = B * W ^ e * (ε * W) ^ j := by rw [pow_add, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (mul_nonneg hε hW) hsmall (Finset.mem_Ico.mp hj).1) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc (L : ℝ) B, mul_assoc (L : ℝ)]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
      exact (Finset.card_le_card (fun j hj ↦ mem_range.mpr (Finset.mem_Ico.mp hj).2)).trans_eq (card_range L)

private theorem exists_inverse_outer_bound (n : ℕ) :
    ∃ A ≥ (1 : ℝ), ∀ k ≤ n, ∀ y : ℂ, (1 / 2 : ℝ) ≤ ‖y‖ → ‖y‖ ≤ 2 →
      ‖iteratedFDeriv ℝ k (Inv.inv : ℂ → ℂ) y‖ ≤ A := by
  let U : Set ℂ := ({0} : Set ℂ)ᶜ
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 2 ∩ {y | (1 / 2 : ℝ) ≤ ‖y‖}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hKU : K ⊆ U := by
    intro y hy
    refine fun he ↦ ?_
    have hy' : (1 / 2 : ℝ) ≤ ‖y‖ := hy.2
    rw [Set.mem_singleton_iff.mp he, norm_zero] at hy'
    norm_num at hy'
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hd : ContDiffOn ℝ ∞ (Inv.inv : ℂ → ℂ) U := contDiffOn_inv ℝ
  have hb (k : ℕ) : ∃ a : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (Inv.inv : ℂ → ℂ) y‖ ≤ a := by
    have hc := (hd.continuousOn_iteratedFDerivWithin (by simp : (k : ℕ∞ω) ≤ ∞)
      hU.uniqueDiffOn).norm
    obtain ⟨a, ha⟩ := hK.bddAbove_image (hc.mono hKU)
    refine ⟨a, fun y hy ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen _ hU (hKU hy)]
    exact ha (mem_image_of_mem _ hy)
  choose C hC using hb
  refine ⟨1 + ∑ k ∈ range (n + 1), max 0 (C k), le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _), ?_⟩
  intro k hk y hlow hhigh
  have hy : y ∈ K := ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hhigh, hlow⟩
  exact (hC k y hy).trans ((le_max_right _ _).trans
    ((single_le_sum (fun j _ ↦ le_max_left 0 (C j)) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_add_of_nonneg_left zero_le_one)))

/-- Division by a uniformly nondegenerate denominator preserves a small
numerator jet bound. If each derivative costs one factor of `T`, the
quotient has the same cost and retains the numerator's prefactor `B`. -/
theorem exists_norm_iteratedFDerivWithin_inward_div_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {f g : E → ℂ}, ContDiffOn ℝ n f s → ContDiffOn ℝ n g s →
      (∀ z ∈ s, g z ≠ 0) → (1 / 2 : ℝ) ≤ ‖g x‖ → ‖g x‖ ≤ 2 →
      ∀ {B T : ℝ}, 0 ≤ B → 1 ≤ T →
      (∀ k ≤ n, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ B * T ^ k) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDerivWithin ℝ k g s x‖ ≤ T ^ k) →
      ‖iteratedFDerivWithin ℝ n (fun z ↦ f z / g z) s x‖ ≤ C * B * T ^ n := by
  obtain ⟨A, hA, houter⟩ := exists_inverse_outer_bound n
  refine ⟨2 ^ n * (n.factorial : ℝ) * A, by positivity, ?_⟩
  intro s hs x hx f g hf hg hg₀ hlow hhigh B T hB hT hfj hgj
  let U : Set ℂ := ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hmap : MapsTo g s U := fun z hz ↦ hg₀ z hz
  have hi : ContDiffOn ℝ n (fun z ↦ (g z)⁻¹) s := hg.inv hg₀
  have hrecip (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k (fun z ↦ (g z)⁻¹) s x‖ ≤
        (n.factorial : ℝ) * A * T ^ k := by
    have hkn : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    have h := norm_iteratedFDerivWithin_comp_le (contDiffOn_inv ℝ (𝕜' := ℂ) (n := n))
      hg hkn hU.uniqueDiffOn hs hmap hx (C := A) (D := T)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen _ hU (hmap hx)]
        exact houter i (hi.trans hk) (g x) hlow hhigh)
      (fun i hi hik ↦ hgj i hi (hik.trans hk))
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) (by positivity))
      (by positivity))
  simp only [div_eq_mul_inv]
  refine (norm_iteratedFDerivWithin_mul_le hf hi hs hx le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (B * ((n.factorial : ℝ) * A) * T ^ n) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul (hfj i hin)
        (hrecip (n - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)) ?_) (by positivity)
      apply le_of_eq
      calc
        _ = B * ((n.factorial : ℝ) * A) * (T ^ i * T ^ (n - i)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- Differentiated rational remainder for an evaluated numerator tail beginning
at degree `m + 2`. The denominator is one plus a series beginning at degree
one. The coefficient growth margins are four and two, respectively. The
smallness condition on the slab both bounds the inverse and controls all its
jets through order `n` at the same derivative scale `T`. -/
theorem exists_norm_iteratedFDerivWithin_inward_rational_tail_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s →
      ∀ (q v : ℕ → E → ℂ) (m Lq Lv : ℕ) (W : E → ℝ) {ε Bq Bv T : ℝ},
      0 < ε → 0 ≤ Bq → 0 ≤ Bv → 1 ≤ T →
      (∀ x ∈ s, 1 ≤ W x) →
      (∀ x ∈ s, ((Lv : ℝ) * Bv + 1) * (ε * W x ^ 3) ≤ 1 / 2) →
      (∀ j ∈ Finset.Ico (m + 2) Lq, ContDiffOn ℝ n (q j) s) →
      (∀ j ∈ Finset.Ico 1 Lv, ContDiffOn ℝ n (v j) s) →
      (∀ x ∈ s, ∀ k ≤ n, ∀ j ∈ Finset.Ico (m + 2) Lq,
        ‖iteratedFDerivWithin ℝ k (q j) s x‖ ≤ (Bq * T ^ k) * W x ^ (j + 4)) →
      (∀ x ∈ s, ∀ k ≤ n, ∀ j ∈ Finset.Ico 1 Lv,
        ‖iteratedFDerivWithin ℝ k (v j) s x‖ ≤ (Bv * T ^ k) * W x ^ (j + 2)) →
      ∀ x ∈ s,
        let g : E → ℂ := fun z ↦ 1 + ∑ j ∈ Finset.Ico 1 Lv, ε ^ j • v j z
        (1 / 2 : ℝ) ≤ ‖g x‖ ∧
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          ((∑ j ∈ Finset.Ico (m + 2) Lq, ε ^ j • q j z) / g z) / (ε : ℂ) ^ 2) s x‖ ≤
          C * (Lq : ℝ) * Bq * W x ^ 6 * (ε * W x) ^ m * T ^ n := by
  obtain ⟨C, hC, hdiv⟩ := exists_norm_iteratedFDerivWithin_inward_div_le (E := E) n
  refine ⟨C, hC, ?_⟩
  intro s hs q v m Lq Lv W ε Bq Bv T hε hBq hBv hT hW hsmall hq hv hqj hvj x hx g
  let u : E → ℂ := fun z ↦ ∑ j ∈ Finset.Ico 1 Lv, ε ^ j • v j z
  let f : E → ℂ := fun z ↦ ∑ j ∈ Finset.Ico (m + 2) Lq, ε ^ j • q j z
  have hu : ContDiffOn ℝ n u s := ContDiffOn.sum fun j hj ↦ (hv j hj).const_smul _
  have hf : ContDiffOn ℝ n f s := ContDiffOn.sum fun j hj ↦ (hq j hj).const_smul _
  have hg : ContDiffOn ℝ n g s := contDiffOn_const.add hu
  have hsmall' (z : E) (hz : z ∈ s) :
      ε * W z ≤ 1 ∧ (Lv : ℝ) * Bv * (ε * W z ^ 3) ≤ 1 / 2 := by
    have hWz := hW z hz
    have hnonneg : 0 ≤ ε * W z ^ 3 := by positivity
    have hb : 0 ≤ (Lv : ℝ) * Bv := by positivity
    have hbase : ε * W z ^ 3 ≤ 1 / 2 :=
      (le_mul_of_one_le_left hnonneg (le_add_of_nonneg_left hb)).trans (hsmall z hz)
    refine ⟨?_, ?_⟩
    · exact ((mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_right₀ hWz (show 1 ≤ 3 by decide)) hε.le).trans
        hbase).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnonneg).trans
        (hsmall z hz)
  have huj (z : E) (hz : z ∈ s) (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k u s z‖ ≤ (1 / 2) * T ^ k := by
    have hWz := zero_le_one.trans (hW z hz)
    have ht := norm_iteratedFDerivWithin_inward_series_tail_le hs hz v 1 Lv k 2
      hε.le hWz (hsmall' z hz).1 (B := Bv * T ^ k) (by positivity)
      (fun j hj ↦ (hv j hj).of_le (by exact_mod_cast hk)) (hvj z hz k hk)
    refine ht.trans ?_
    rw [pow_one]
    calc
      _ = ((Lv : ℝ) * Bv * (ε * W z ^ 3)) * T ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall' z hz).2 (by positivity)
  have habs (z : E) (hz : z ∈ s) : ‖u z‖ ≤ 1 / 2 := by
    simpa only [norm_iteratedFDerivWithin_zero, pow_zero, mul_one] using huj z hz 0 (Nat.zero_le n)
  have hlow (z : E) (hz : z ∈ s) : (1 / 2 : ℝ) ≤ ‖g z‖ := by
    have ht := norm_sub_le (g z) (u z)
    have he : g z - u z = 1 := by change 1 + u z - u z = 1; ring
    rw [he, norm_one] at ht
    linarith only [ht, habs z hz]
  have hhigh : ‖g x‖ ≤ 2 := by
    change ‖1 + u x‖ ≤ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [habs x hx]
  have hgj (k : ℕ) (hk₀ : 1 ≤ k) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k g s x‖ ≤ T ^ k := by
    have hck : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
    change ‖iteratedFDerivWithin ℝ k (fun z ↦ 1 + u z) s x‖ ≤ _
    rw [fun_iteratedFDerivWithin_add_apply contDiffWithinAt_const ((hu x hx).of_le hck) hs hx,
      iteratedFDerivWithin_const_of_ne (Nat.ne_of_gt hk₀)]
    simp only [Pi.zero_apply, zero_add]
    exact (huj x hx k hk).trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  have hW₀ := zero_le_one.trans (hW x hx)
  have hfj (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDerivWithin ℝ k f s x‖ ≤
        ((Lq : ℝ) * Bq * W x ^ 4 * (ε * W x) ^ (m + 2)) * T ^ k := by
    have ht := norm_iteratedFDerivWithin_inward_series_tail_le hs hx q (m + 2) Lq k 4
      hε.le hW₀ (hsmall' x hx).1 (B := Bq * T ^ k) (by positivity)
      (fun j hj ↦ (hq j hj).of_le (by exact_mod_cast hk)) (hqj x hx k hk)
    exact ht.trans_eq (by ring)
  have hne (z : E) (hz : z ∈ s) : g z ≠ 0 := by
    intro he
    have hb := hlow z hz
    rw [he, norm_zero] at hb
    norm_num at hb
  have hquot := hdiv hs hx hf hg hne (hlow x hx) hhigh (by positivity) hT hfj hgj
  have hd : ContDiffWithinAt ℝ n (fun z ↦ f z / g z) s x :=
    by simpa only [div_eq_mul_inv, Pi.inv_apply] using (hf x hx).mul ((hg x hx).inv (hne x hx))
  refine ⟨hlow x hx, ?_⟩
  have heq : (fun z ↦ (f z / g z) / (ε : ℂ) ^ 2) =
      ((ε ^ 2)⁻¹ : ℝ) • (fun z ↦ f z / g z) := by
    funext z
    simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      div_eq_mul_inv, mul_comm ((_ : ℂ) ^ 2)⁻¹]
  change ‖iteratedFDerivWithin ℝ n (fun z ↦ (f z / g z) / (ε : ℂ) ^ 2) s x‖ ≤ _
  rw [heq, iteratedFDerivWithin_const_smul_apply hd hs hx, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left hquot (by positivity)).trans_eq ?_
  rw [pow_add, mul_pow ε (W x) 2]
  field_simp [hε.ne']

open Polynomial

private theorem layerPolynomialEval_sub_profilePolynomial_eq_sum {A : Type*} [CommRing A]
    (φ : A →+* ℂ) (ε : ℝ) (p : A[X]) (m L : ℕ)
    (hL : ∀ j ≥ L, p.coeff j = 0) :
    layerPolynomialEval φ ε (p - profilePolynomial m p.coeff) =
      ∑ j ∈ Finset.Ico m L, ε ^ j • φ (p.coeff j) := by
  let r := p - profilePolynomial m p.coeff
  have hr (j : ℕ) : r.coeff j = if j < m then 0 else p.coeff j := by
    simp only [r, coeff_sub, coeff_profilePolynomial]
    split <;> simp only [sub_self, sub_zero]
  have he : profilePolynomial L r.coeff = r := by
    ext j
    rw [coeff_profilePolynomial]
    by_cases hj : j < L
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, hr, hL j (le_of_not_gt hj), ite_self]
  change layerPolynomialEval φ ε r = _
  calc
    _ = ∑ j ∈ range L, ε ^ j • φ (r.coeff j) := by
      conv_lhs => rw [← he]
      simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom,
        eval₂_monomial, Complex.real_smul, Complex.ofReal_pow, mul_comm]
    _ = ∑ j ∈ Finset.Ico m L, ε ^ j • φ (r.coeff j) := by
      symm
      refine sum_subset (fun j hj ↦ mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
      intro j hj hji
      have hjm : j < m := lt_of_not_ge fun hjm ↦
        hji (Finset.mem_Ico.mpr ⟨hjm, mem_range.mp hj⟩)
      rw [hr, ite_eq_left hjm, map_zero, smul_zero]
    _ = _ := sum_congr rfl fun j hj ↦ by
      rw [hr, ite_eq_right (not_lt_of_ge (Finset.mem_Ico.mp hj).1)]

/-- Jet estimate for the exact flat rational truncation error. Here `φ` is
the reconstruction map at each evaluation point and the jet hypotheses are
on individual reconstructed polynomial coefficients. The same estimate
applies to physical phase substitution when the coefficient budgets include
the corresponding derivative cost. -/
theorem exists_norm_iteratedFDerivWithin_inward_flat_remainder_le
    {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s →
      ∀ (φ : E → A →+* ℂ) (N : ℕ) (O : ProfileOperators A) (κ b ℓ : A)
        (F H Gb : ℕ → A) (m Lq Lv : ℕ) (W : E → ℝ) {ε Bq Bv T : ℝ},
      κ * b = 1 → 0 < ε → 0 ≤ Bq → 0 ≤ Bv → 1 ≤ T →
      (∀ x ∈ s, 1 ≤ W x) →
      (∀ x ∈ s, ((Lv : ℝ) * Bv + 1) * (ε * W x ^ 3) ≤ 1 / 2) →
      let Q := inwardFlatNumerator N O κ ℓ F H Gb
      let V := Polynomial.C κ * profileVelocityPolynomial N O F H Gb
      (∀ j ≥ Lq, Q.coeff j = 0) →
      (∀ j ≥ Lv, V.coeff j = 0) →
      (∀ j ∈ Finset.Ico (m + 2) Lq, ContDiffOn ℝ n (fun x ↦ φ x (Q.coeff j)) s) →
      (∀ j ∈ Finset.Ico 1 Lv, ContDiffOn ℝ n (fun x ↦ φ x (V.coeff j)) s) →
      (∀ x ∈ s, ∀ k ≤ n, ∀ j ∈ Finset.Ico (m + 2) Lq,
        ‖iteratedFDerivWithin ℝ k (fun z ↦ φ z (Q.coeff j)) s x‖ ≤
          (Bq * T ^ k) * W x ^ (j + 4)) →
      (∀ x ∈ s, ∀ k ≤ n, ∀ j ∈ Finset.Ico 1 Lv,
        ‖iteratedFDerivWithin ℝ k (fun z ↦ φ z (V.coeff j)) s x‖ ≤
          (Bv * T ^ k) * W x ^ (j + 2)) →
      ∀ x ∈ s,
        let v : E → ℂ := fun z ↦
          1 + φ z κ * layerPolynomialEval (φ z) ε (profileVelocityPolynomial N O F H Gb)
        (1 / 2 : ℝ) ≤ ‖v x‖ ∧
          ‖iteratedFDerivWithin ℝ n (fun z ↦
            (inwardScaledFlatResidual N O κ b ℓ F H Gb (φ z) ε -
              layerPolynomialEval (φ z) ε (profilePolynomial (m + 2) Q.coeff) / v z) /
                (ε : ℂ) ^ 2) s x‖ ≤
            C * (Lq : ℝ) * Bq * W x ^ 6 * (ε * W x) ^ m * T ^ n := by
  obtain ⟨B, hB, htail⟩ := exists_norm_iteratedFDerivWithin_inward_rational_tail_le (E := E) n
  refine ⟨B, hB, ?_⟩
  intro s hs φ N O κ b ℓ F H Gb m Lq Lv W ε Bq Bv T hb hε hBq hBv hT hW hsmall
    Q V hLq hLv hq hv hqj hvj x hx v
  let q (j : ℕ) (z : E) := φ z (Q.coeff j)
  let u (j : ℕ) (z : E) := φ z (V.coeff j)
  have h := htail hs q u m Lq Lv W hε hBq hBv hT hW hsmall hq hv hqj hvj
  have hv₀ : V.coeff 0 = 0 := by
    simp [V, profileVelocityPolynomial]
  have hV₁ : profilePolynomial 1 V.coeff = 0 := by
    ext j
    rw [coeff_profilePolynomial, coeff_zero]
    split
    · rw [show j = 0 by omega, hv₀]
    · rfl
  let g : E → ℂ := fun z ↦ 1 + ∑ j ∈ Finset.Ico 1 Lv, ε ^ j • u j z
  have hvg (z : E) : v z = g z := by
    have he := layerPolynomialEval_sub_profilePolynomial_eq_sum (φ z) ε V 1 Lv hLv
    rw [hV₁, sub_zero] at he
    change 1 + φ z κ * layerPolynomialEval (φ z) ε (profileVelocityPolynomial N O F H Gb) =
      1 + ∑ j ∈ Finset.Ico 1 Lv, ε ^ j • u j z
    rw [← he, show V = Polynomial.C κ * profileVelocityPolynomial N O F H Gb by rfl, map_mul]
    rw [show layerPolynomialEval (φ z) ε (Polynomial.C κ) = φ z κ from
      eval₂_C (φ z) (ε : ℂ)]
  have hnz (z : E) (hz : z ∈ s) : v z ≠ 0 := by
    have hz' := (h z hz).1
    change (1 / 2 : ℝ) ≤ ‖g z‖ at hz'
    rw [← hvg z] at hz'
    intro he
    rw [he, norm_zero] at hz'
    norm_num at hz'
  have heq : EqOn
      (fun z ↦ (inwardScaledFlatResidual N O κ b ℓ F H Gb (φ z) ε -
        layerPolynomialEval (φ z) ε (profilePolynomial (m + 2) Q.coeff) / v z) / (ε : ℂ) ^ 2)
      (fun z ↦ ((∑ j ∈ Finset.Ico (m + 2) Lq, ε ^ j • q j z) / g z) / (ε : ℂ) ^ 2) s := by
    intro z hz
    have hflat := inwardScaledFlatResidual_eq_div_numerator N O κ b ℓ F H Gb (φ z) ε hb (hnz z hz)
    change inwardScaledFlatResidual N O κ b ℓ F H Gb (φ z) ε =
      layerPolynomialEval (φ z) ε Q / v z at hflat
    dsimp only
    rw [hflat, ← sub_div, ← map_sub,
      layerPolynomialEval_sub_profilePolynomial_eq_sum (φ z) ε Q (m + 2) Lq hLq, hvg]
  refine ⟨?_, ?_⟩
  · rw [hvg]
    exact (h x hx).1
  · rw [iteratedFDerivWithin_congr heq hx n]
    exact (h x hx).2

/-- The denominator smallness threshold is uniform on the moving radial slab
for every fixed coefficient budget. -/
theorem exists_inward_rational_tail_smallness (L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ η ∈ Set.Ioc (0 : ℝ) 1, ∀ {ε D₁ κ : ℝ}, ε ∈ Set.Ioc 0 η →
      1 ≤ D₁ → 0 ≤ κ → D₁ ^ 8 ≤ ε ^ (-(1 / 16) : ℝ) →
      κ ≤ 2 * ε ^ (-(1 / 32) : ℝ) →
      ((L : ℝ) * B + 1) * (ε * (D₁ ^ 8 * (1 + κ)) ^ 3) ≤ 1 / 2 := by
  let b := (L : ℝ) * B + 1
  have hb : 0 < b := by dsimp only [b]; positivity
  let η := min 1 ((54 * b)⁻¹ ^ (32 / 23 : ℝ))
  have hη : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, ⟨hη, min_le_left _ _⟩, ?_⟩
  intro ε D₁ κ hε hD₁ hκ hD hκK
  have hε₁ := hε.2.trans (min_le_left (1 : ℝ) _)
  have hscale := (inward_flat_remainder_scale_le hε.1 hε₁ hD₁ hκ hD hκK 0).1
  have hε' : ε ≤ (54 * b)⁻¹ ^ (32 / 23 : ℝ) :=
    hε.2.trans (min_le_right _ _)
  have hp : (ε ^ (23 / 32 : ℝ)) ≤ (54 * b)⁻¹ := by
    refine (Real.rpow_le_rpow hε.1.le hε' (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity : 0 ≤ (54 * b)⁻¹)]
    norm_num
  change b * (ε * (D₁ ^ 8 * (1 + κ)) ^ 3) ≤ 1 / 2
  calc
    _ ≤ b * (27 * ε ^ (23 / 32 : ℝ)) := mul_le_mul_of_nonneg_left hscale hb.le
    _ ≤ b * (27 * (54 * b)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num)) hb.le
    _ = _ := by field_simp [hb.ne']; norm_num

/-- Every fixed polynomial loss from differentiating the physical phase can
be paid for by retaining sufficiently many numerator coefficients on the
moving radial slab. The estimate is uniform in the slab point. -/
theorem exists_inward_rational_tail_scale_le_rpow (n : ℕ) (loss accuracy : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {ε D₁ κ T B : ℝ}, 0 < ε → ε ≤ 1 →
      1 ≤ D₁ → 0 ≤ κ → D₁ ^ 8 ≤ ε ^ (-(1 / 16) : ℝ) →
      κ ≤ 2 * ε ^ (-(1 / 32) : ℝ) → 0 ≤ T → T ≤ B * ε ^ (-loss) →
      let W := D₁ ^ 8 * (1 + κ)
      W ^ 6 * (ε * W) ^ m * T ^ n ≤
        3 ^ (m + 6) * B ^ n * ε ^ accuracy := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((accuracy + 9 / 16 + loss * n) * (32 / 29 : ℝ))
  refine ⟨M, ?_⟩
  intro m hm ε D₁ κ T B hε hε₁ hD₁ hκ hD hκK hT hTB W
  have hB : 0 ≤ B :=
    nonneg_of_mul_nonneg_left (hT.trans hTB) (Real.rpow_pos_of_pos hε _)
  have hw : 0 ≤ W ^ 6 * (ε * W) ^ m := by dsimp only [W]; positivity
  have hscale := (inward_flat_remainder_scale_le hε hε₁ hD₁ hκ hD hκK m).2
  have hpow := pow_le_pow_left₀ hT hTB n
  have hq : (ε ^ (-loss)) ^ n = ε ^ (-loss * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have hmn : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hexp : accuracy ≤ (29 / 32 : ℝ) * m - 9 / 16 + -loss * n := by
    linarith only [hM, hmn]
  calc
    _ ≤ (3 ^ (m + 6) * ε ^ ((29 / 32 : ℝ) * m - 9 / 16)) * (B * ε ^ (-loss)) ^ n :=
      mul_le_mul hscale hpow (pow_nonneg hT _) (by positivity)
    _ = 3 ^ (m + 6) * B ^ n * ε ^ ((29 / 32 : ℝ) * m - 9 / 16 + -loss * n) := by
      rw [mul_pow, hq, Real.rpow_add hε]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ hexp) (by positivity)

/-- The model residual depends only on the ambient germ of the graph. This
allows a locally disjoint patch sum to be evaluated using its active summand
plus the global slow profile. -/
theorem acousticModelGraphRhs_eq_of_eventuallyEq
    {J L δ t κ : ℝ} {y : UnitSphere} {F G : ℝ × ℝ × Space → ℝ}
    (h : F =ᶠ[𝓝 (t, κ, (y : Space))] G) :
    acousticModelGraphRhs J L δ F t κ y = acousticModelGraphRhs J L δ G t κ y := by
  have hR : phaseGraphRadial F =ᶠ[𝓝 (t, κ, (y : Space))] phaseGraphRadial G :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hz ↦ by simp only [phaseGraphRadial, hz]
  have hD := hR.fderiv_eq (𝕜 := ℝ)
  have hslice : (fun z : Space ↦ F (t, κ, z)) =ᶠ[𝓝 (y : Space)] (fun z ↦ G (t, κ, z)) := by
    have hc : Continuous (fun z : Space ↦ (t, κ, z)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact h.comp_tendsto (hc.continuousAt (x := (y : Space)).tendsto)
  have hL := (InnerProductSpace.laplacian_congr_nhds hslice).eq_of_nhds
  have hF := hslice.fderiv_eq (𝕜 := ℝ)
  have hF₂ := (hslice.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hV := hR.eq_of_nhds
  simp only [acousticModelGraphRhs, sphericalLaplaceAtRadius, sphericalLaplaceAt,
    hD, hV, hL, hF, hF₂]

/-- Equality of ambient graph germs transfers every model residual jet
after continuous pullback, including jets taken within a closed slab. -/
theorem iteratedFDerivWithin_acousticModelGraphRhs_eq_of_eventuallyEq
    {J L δ : ℝ} {F G : ℝ × ℝ × Space → ℝ} {s : Set E} {x : E}
    (t κ : E → ℝ) (y : E → UnitSphere)
    (hc : ContinuousWithinAt (fun z ↦ (t z, κ z, (y z : Space))) s x)
    (h : F =ᶠ[𝓝 (t x, κ x, (y x : Space))] G) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun z ↦ acousticModelGraphRhs J L δ F (t z) (κ z) (y z)) s x =
      iteratedFDerivWithin ℝ n (fun z ↦ acousticModelGraphRhs J L δ G (t z) (κ z) (y z)) s x := by
  have he : ∀ᶠ z in 𝓝[s] x, F =ᶠ[𝓝 (t z, κ z, (y z : Space))] G :=
    hc.eventually h.eventually_nhds
  have hj : (fun z ↦ acousticModelGraphRhs J L δ F (t z) (κ z) (y z)) =ᶠ[𝓝[s] x]
      (fun z ↦ acousticModelGraphRhs J L δ G (t z) (κ z) (y z)) :=
    he.mono fun _ hz ↦ acousticModelGraphRhs_eq_of_eventuallyEq hz
  exact hj.iteratedFDerivWithin_eq (acousticModelGraphRhs_eq_of_eventuallyEq h) n

/-- Passing from a half-slab to a closed subslab preserves the same
multilinear derivatives, including at either boundary of the subslab. -/
theorem iteratedFDerivWithin_inward_closed_slab {a b c : ℝ}
    (hab : a ≤ b) (hbc : b < c) {f : ℝ × E → ℂ} (n : ℕ)
    (hf : ContDiffOn ℝ n f (Ici a ×ˢ univ)) {z : ℝ × E} (hz : z.1 ∈ Set.Icc b c) :
    iteratedFDerivWithin ℝ n f (Set.Icc b c ×ˢ univ) z =
      iteratedFDerivWithin ℝ n f (Ici a ×ˢ univ) z := by
  exact iteratedFDerivWithin_subset (fun _ hp ↦ ⟨hab.trans hp.1.1, hp.2⟩)
    ((uniqueDiffOn_Icc hbc).prod uniqueDiffOn_univ) ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
    hf ⟨hz, mem_univ _⟩

/-- On a chart core the transport and radial terms are exactly those of the
planar graph in physical coordinates. The two displayed terms involving the
planar position give the entire round-metric defect of its Laplacian. -/
theorem acousticModelGraphRhs_frameProjection {J L δ : ℝ} (hJ : J ≠ 0)
    (p y : UnitSphere) (t κ : ℝ) {F : ℝ × ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    let w := frameProjection p (J • (y : Space))
    let q := (t, κ, w)
    let G := fun z : ℝ × ℝ × Space ↦ F (z.1, z.2.1, frameProjection p (J • z.2.2))
    let R := fun z : ℝ × ℝ × (ℝ × ℝ) ↦ 2 * fderiv ℝ F z (0, 1, 0)
    let ψ := fun u ↦ F (t, κ, u)
    acousticModelGraphRhs J L δ G t κ y =
      fderiv ℝ R q (1, 0, 0) + (κ - 1 / R q) * fderiv ℝ R q (0, 1, 0) +
        (iteratedFDeriv ℝ 2 ψ w ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 ψ w ![(0, 1), (0, 1)]) / 2 + δ * R q + 2 * L -
        (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 ψ w ![w, w] + 2 * fderiv ℝ ψ w w) / 2 := by
  intro w q G R ψ
  let P : Space →L[ℝ] ℝ × ℝ :=
    J • planeProjection.comp (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap
  let M : (ℝ × ℝ × Space) →L[ℝ] ℝ × ℝ × (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      (((ContinuousLinearMap.fst ℝ ℝ Space).prod
        (P.comp (ContinuousLinearMap.snd ℝ ℝ Space))).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hP (u : Space) : P u = frameProjection p (J • u) := by
    change J • planeProjection (sphereFrame p u) = _
    rw [frameProjection, map_smul, planeProjection_apply]
    rfl
  have hM (z : ℝ × ℝ × Space) : M z = (z.1, z.2.1, P z.2.2) := rfl
  have hG : G = F ∘ M := by funext z; rw [Function.comp_apply, hM, hP]
  have hq : M (t, κ, (y : Space)) = q := by rw [hM, hP]
  have ha : M (1, 0, 0) = (1, 0, 0) := by rw [hM, map_zero]
  have hr : M (0, 1, 0) = (0, 1, 0) := by rw [hM, map_zero]
  have hRd : ContDiff ℝ 1 R := by
    exact contDiff_const.mul ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hR : phaseGraphRadial G = R ∘ M := by
    funext z
    rw [phaseGraphRadial, hG, fderiv_comp z (hF.differentiable (by norm_num) (M z))
      M.differentiableAt, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hr]
    rfl
  have hψ : ContDiff ℝ 2 ψ :=
    hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hround := inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry (sphereFrame p) hψ hJ y
  change sphericalLaplaceAtRadius J (fun u ↦ G (t, κ, u)) y =
    iteratedFDeriv ℝ 2 ψ w ![(1, 0), (1, 0)] + iteratedFDeriv ℝ 2 ψ w ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 ψ w ![w, w] + 2 * fderiv ℝ ψ w w) at hround
  simp only [acousticModelGraphRhs, hround, hR]
  rw [fderiv_comp _ (hRd.differentiable (by norm_num) _) M.differentiableAt,
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ha, hr, Function.comp_apply, hq]
  ring

/-- Subtracting the nonlinear radial drifts factors the change in velocity
and the change in its radial derivative. This identity applies before
differentiating the radial replacement or taper errors. -/
theorem inward_radial_drift_sub {κ R S Rκ Sκ : ℝ} (hR : R ≠ 0) (hS : S ≠ 0) :
    (κ - 1 / R) * Rκ - (κ - 1 / S) * Sκ =
      (κ - 1 / R) * (Rκ - Sκ) + ((R - S) / (R * S)) * Sκ := by
  field_simp [hR, hS]
  ring

/-- Apply the radial taper and exact background, then evaluate the torus
angles at physical time. The correction takes radius, ambient sphere label
and independent torus angles in that order. -/
@[expose] def inwardPhysicalTaperedGraph (K ε : ℝ) (Ω : ℝ × ℝ) (Gb : ℝ → ℝ)
    (U : InwardSpherePoint → ℝ) (z : ℝ × ℝ × Space) : ℝ :=
  inwardTaperedGraph K Gb U (z.2.1, z.2.2, (z.1 / ε) • Ω)

private theorem inwardPhysicalTaperedGraph_eventuallyEq {K ε : ℝ} {Ω : ℝ × ℝ}
    {Gb : ℝ → ℝ} {F G : InwardSpherePoint → ℝ} {z : ℝ × ℝ × Space}
    (h : F =ᶠ[𝓝 (z.2.1, z.2.2, (z.1 / ε) • Ω)] G) :
    inwardPhysicalTaperedGraph K ε Ω Gb F =ᶠ[𝓝 z] inwardPhysicalTaperedGraph K ε Ω Gb G := by
  have hcont : Continuous (fun z : ℝ × ℝ × Space ↦
      (z.2.1, z.2.2, (z.1 / ε) • Ω) : (ℝ × ℝ × Space) → InwardSpherePoint) :=
    (continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk
      ((continuous_fst.div_const ε).smul continuous_const))
  exact (h.comp_tendsto (hcont.continuousAt (x := z)).tendsto).mono
    (fun _ hz ↦ by
      simp only [Function.comp_apply] at hz
      simp only [inwardPhysicalTaperedGraph, inwardTaperedGraph, hz])

/-- In the open outer radial region the model residual is exactly that of
the radial graph, since the radial taper vanishes on an ambient neighborhood. -/
theorem acousticModelGraphRhs_inwardPhysicalTaperedGraph_outer
    {J L δ K ε t κ : ℝ} {Ω : ℝ × ℝ} {y : UnitSphere}
    (hK : 0 < K) (hκ : K / 2 < κ) (Gb : ℝ → ℝ) (U : InwardSpherePoint → ℝ) :
    acousticModelGraphRhs J L δ (inwardPhysicalTaperedGraph K ε Ω Gb U) t κ y =
      acousticModelGraphRhs J L δ (fun z ↦ Gb z.2.1) t κ y := by
  apply acousticModelGraphRhs_eq_of_eventuallyEq
  have hcont : Continuous (fun z : ℝ × ℝ × Space ↦ z.2.1) :=
    continuous_fst.comp continuous_snd
  filter_upwards [hcont.continuousAt (x := (t, κ, (y : Space)))
    (Ioi_mem_nhds hκ)] with z hz
  exact inwardTaperedGraph_eq_radial hK Gb U (z.2.1, z.2.2, (z.1 / ε) • Ω)
    (le_of_lt hz)

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- On a core the model residual jets use the uncut fast profile of its
own chart and the global slow sum. On a closed outer ball they use the
tapered fast profile of that chart. Off all closed outer balls they use the
global slow sum. The identities after physical phase evaluation hold
within the estimating set, including at the radial endpoints. -/
theorem iteratedFDerivWithin_acousticModelGraphRhs_sphereCorrection_local
    (A : IncidentLabels N Λ) (r n : ℕ) (ε K L δ : ℝ) (Ω : ℝ × ℝ) (Gb : ℝ → ℝ)
    {s : Set E} {x : E} (t κ : E → ℝ) (y : E → UnitSphere)
    (hc : ContinuousWithinAt (fun z ↦ (t z, κ z, (y z : Space))) s x) :
    let jet := fun U ↦ iteratedFDerivWithin ℝ n (fun z ↦
      acousticModelGraphRhs J L δ (inwardPhysicalTaperedGraph K ε Ω Gb U) (t z) (κ z) (y z)) s x
    (∀ i : Fin P.count, dist (y x : Space) (P.centers i : Space) < 3 * D / J →
      jet (S.sphereCorrection P A r ε) =
        jet (fun z ↦ S.sphereSlow P r ε z + S.sphereChartFast P A r ε i z)) ∧
    (∀ i : Fin P.count, dist (y x : Space) (P.centers i : Space) ≤ 4 * D / J →
      jet (S.sphereCorrection P A r ε) =
        jet (fun z ↦ S.sphereSlow P r ε z + S.sphereTaperedFast P A r ε i z)) ∧
    ((∀ i : Fin P.count, 4 * D / J < dist (y x : Space) (P.centers i : Space)) →
      jet (S.sphereCorrection P A r ε) = jet (S.sphereSlow P r ε)) := by
  intro jet
  let z : InwardSpherePoint := (κ x, (y x : Space), (t x / ε) • Ω)
  have hlocal {U : InwardSpherePoint → ℝ}
      (h : S.sphereCorrection P A r ε =ᶠ[𝓝 z] U) :
      jet (S.sphereCorrection P A r ε) = jet U :=
    iteratedFDerivWithin_acousticModelGraphRhs_eq_of_eventuallyEq t κ y hc
      (inwardPhysicalTaperedGraph_eventuallyEq (z := (t x, κ x, (y x : Space))) h) n
  exact ⟨fun i hi ↦ hlocal (S.sphereCorrection_eventuallyEq_add_chartFast P A r ε i z hi),
    fun i hi ↦ hlocal (S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε i z hi),
    fun hy ↦ hlocal (S.sphereCorrection_eventuallyEq_sphereSlow P A r ε z hy)⟩

end InwardSequenceStage

end

end NLW
