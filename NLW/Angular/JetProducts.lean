module

public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.LogCoefficient

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of slow profile jets

The convolution Leibniz rule gives a factor of the number of positions per
derivative. The incident monomials include one copy of slow time per velocity
factor, and the decay budgets account for derivatives of those copies as well.
-/

public section

open scoped BigOperators

namespace NLW
namespace SlowProfile

variable {a : ℝ}

/-- Positive order jets of the convolution unit vanish. -/
theorem jetSeminorm_one_of_ne (n j : ℕ) (z : profileDomain a) (hn : n ≠ 0) :
    (1 : SlowProfile a).jetSeminorm n j z = 0 := by
  rw [jetSeminorm_eq_of_representative 1 (fun _ q ↦ latticeDelta q) (fun _ _ ↦ rfl)]
  simp only [profileJetSeminorm, iteratedFDerivWithin_const_of_ne hn, Pi.zero_apply,
    norm_zero, mul_zero, tsum_zero]

/-- The unit has jet seminorm one at order zero. -/
@[simp] theorem jetSeminorm_one_zero (j : ℕ) (z : profileDomain a) :
    (1 : SlowProfile a).jetSeminorm 0 j z = 1 := by
  rw [jetSeminorm_zero_order]
  change (1 : RapidSeries).weightedMass j = 1
  exact RapidSeries.weightedMass_one j

/-- Geometric bounds in derivative order combine by adding their rates. -/
theorem jetSeminorm_mul_le_of_pow_le (u v : SlowProfile a) (n j : ℕ) (z : profileDomain a)
    {A B X Y : ℝ} (hX : 0 ≤ X)
    (hu : ∀ k ≤ n, u.jetSeminorm k j z ≤ X ^ k * A)
    (hv : ∀ k ≤ n, v.jetSeminorm k j z ≤ Y ^ k * B) :
    (u * v).jetSeminorm n j z ≤ (X + Y) ^ n * (A * B) := by
  have hA : 0 ≤ A := (u.jetSeminorm_nonneg 0 j z).trans
    (by simpa only [pow_zero, one_mul] using hu 0 (Nat.zero_le n))
  refine (u.jetSeminorm_mul_le v n j z).trans ?_
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc
    _ ≤ (n.choose k : ℝ) * ((X ^ k * A) * (Y ^ (n - k) * B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hu k hkn) (hv _ (Nat.sub_le n k)) (v.jetSeminorm_nonneg _ j z)
          (mul_nonneg (pow_nonneg hX _) hA)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A finite product retains the same frequency weight. Geometric derivative
rates add over the positions, including the empty product. -/
theorem jetSeminorm_prod_le_of_pow_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (n j : ℕ) (z : profileDomain a) (A X : ι → ℝ) (hX : ∀ v ∈ s, 0 ≤ X v)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤ X v ^ k * A v) :
    (∏ v ∈ s, f v).jetSeminorm n j z ≤ (∑ v ∈ s, X v) ^ n * ∏ v ∈ s, A v := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_one]
    cases n with
    | zero => rw [pow_zero, jetSeminorm_one_zero]
    | succ n => rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv, Finset.prod_insert hv]
    refine jetSeminorm_mul_le_of_pow_le _ _ n j z (hX v (Finset.mem_insert_self _ _))
      (hf v (Finset.mem_insert_self _ _)) ?_
    intro k hk
    exact ih k (fun w hw ↦ hX w (Finset.mem_insert_of_mem hw))
      (fun w hw m hm ↦ hf w (Finset.mem_insert_of_mem hw) m (hm.trans hk))

/-- Bounds through order `n` on the factors give the finite convolution bound
with constant `s.card ^ n`. Positions may carry repeated profiles. -/
theorem jetSeminorm_prod_le_of_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (n j : ℕ) (z : profileDomain a) (A : ι → ℝ)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤ A v) :
    (∏ v ∈ s, f v).jetSeminorm n j z ≤ (s.card : ℝ) ^ n * ∏ v ∈ s, A v := by
  simpa only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using
    jetSeminorm_prod_le_of_pow_le s f n j z A (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (by simpa only [one_pow, one_mul] using hf)

/-- The triangle inequality for a finite sum of slow profiles. -/
theorem jetSeminorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (∑ v ∈ s, f v).jetSeminorm n j z ≤ ∑ v ∈ s, (f v).jetSeminorm n j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, jetSeminorm_zero, le_refl]
  | insert v s hv ih =>
    rw [Finset.sum_insert hv, Finset.sum_insert hv]
    exact (jetSeminorm_add_le _ _ n j z).trans (add_le_add_right ih _)

/-- Finite sums with rational coefficients use the absolute values of those coefficients. -/
theorem jetSeminorm_sum_rat_smul_le_of_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (r : ι → ℚ) (n j : ℕ) (z : profileDomain a) (A : ι → ℝ)
    (hf : ∀ v ∈ s, (f v).jetSeminorm n j z ≤ A v) :
    (∑ v ∈ s, r v • f v).jetSeminorm n j z ≤ ∑ v ∈ s, ‖(r v : ℂ)‖ * A v := by
  refine (jetSeminorm_sum_le s _ n j z).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  rw [jetSeminorm_rat_smul]
  exact mul_le_mul_of_nonneg_left (hf v hv) (norm_nonneg _)

/-- The time profile is affine. Every jet is bounded by `1 + κ` at nonnegative time. -/
theorem jetSeminorm_kappa_le (n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (kappa a).jetSeminorm n j z ≤ 1 + z.val.1 := by
  let L : ProfilePoint →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hL (y : ProfilePoint) : L y = (y.1 : ℂ) := rfl
  rw [jetSeminorm_eq_of_representative _ (fun y q ↦ if q = 0 then L y else 0)
    (fun y q ↦ by by_cases h : q = 0 <;> simp [h, hL, latticeDelta])]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hweight : latticeWeight (0 : WaveLattice) = 1 := by
      norm_num [latticeWeight, quadHeight]
    simp only [ite_true, hweight, one_pow, one_mul]
    have hdiff := uniqueDiffOn_profile_domain a
    have hderiv : Set.EqOn (fderivWithin ℝ (fun y ↦ L y) (profileDomain a))
        (fun _ ↦ L) (profileDomain a) := fun y hy ↦
      L.hasFDerivWithinAt.fderivWithin (hdiff y hy)
    cases n with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero, hL, Complex.norm_real, Real.norm_of_nonneg hz]
      exact le_add_of_nonneg_left zero_le_one
    | succ n =>
      rw [← norm_iteratedFDerivWithin_fderivWithin hdiff z.property,
        hderiv.iteratedFDerivWithin (𝕜 := ℝ) n z.property]
      cases n with
      | zero =>
        rw [norm_iteratedFDerivWithin_zero]
        calc
          ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            (fun y ↦ by rw [hL, Complex.norm_real, one_mul]; exact norm_fst_le y)
          _ ≤ 1 + z.val.1 := le_add_of_nonneg_right hz
      | succ n =>
        rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero]
        exact add_nonneg zero_le_one hz
  · intro q hq
    simp only [ite_eq_right hq]
    cases n with
    | zero => rw [norm_iteratedFDerivWithin_zero, norm_zero, mul_zero]
    | succ n =>
      rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _), Pi.zero_apply, norm_zero,
        mul_zero]

/-- The actual logarithmic monomial `κ^l ∏ f_v` includes derivatives of the
time prefactor. At any jet order `n`, its bound has rate `(2l)^n`. -/
theorem jetSeminorm_incident_monomial_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) (A : ι → ℝ)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤ A v) :
    (kappa a ^ s.card * ∏ v ∈ s, f v).jetSeminorm n j z ≤
      (2 * (s.card : ℝ)) ^ n * ((1 + z.val.1) ^ s.card * ∏ v ∈ s, A v) := by
  have h := jetSeminorm_prod_le_of_pow_le s (fun v ↦ kappa a * f v) n j z
    (fun v ↦ (1 + z.val.1) * A v) (fun _ ↦ 2) (fun _ _ ↦ by norm_num) (by
      intro v hv k hk
      have hv' := jetSeminorm_mul_le_of_le (kappa a) (f v) k j z
        (fun m _ ↦ jetSeminorm_kappa_le m j z hz) (fun m hm ↦ hf v hv m (hm.trans hk))
      exact hv')
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (s.card : ℝ) 2,
    Finset.prod_mul_distrib, Finset.prod_const] using h


/-- The decay exponents must cover the growth exponents, the time prefactor,
and the desired output decay. The time prefactor costs one power of the decay
scale per position. -/
theorem jetSeminorm_incident_prod_le {ι : Type*} (s : Finset ι) (f : ι → SlowProfile a)
    (n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (C : ι → ℝ) {D b : ℝ} (hD : 1 ≤ D) (hb : 1 ≤ b)
    (e p d : ι → ℕ) (hdecay : s.card + (∑ v ∈ s, p v) + h ≤ ∑ v ∈ s, d v)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤
      C v * D ^ e v * (1 + z.val.1 / b) ^ p v / (1 + z.val.1 / b) ^ d v) :
    (kappa a ^ s.card * ∏ v ∈ s, f v).jetSeminorm n j z ≤
      (2 * (s.card : ℝ)) ^ n *
        ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v) * b ^ s.card / (1 + z.val.1 / b) ^ h) := by
  let q := 1 + z.val.1 / b
  have hb₀ := zero_lt_one.trans_le hb
  have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hz hb₀.le)
  have hq₀ := zero_lt_one.trans_le hq
  have hD₀ := zero_lt_one.trans_le hD
  have htime : 1 + z.val.1 ≤ b * q := by
    dsimp only [q]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb₀.ne']
    exact add_le_add_left hb _
  have hC (v : ι) (hv : v ∈ s) : 0 ≤ C v := by
    have H := ((f v).jetSeminorm_nonneg 0 j z).trans (hf v hv 0 (Nat.zero_le n))
    change 0 ≤ C v * D ^ e v * q ^ p v / q ^ d v at H
    rw [le_div_iff₀ (pow_pos hq₀ _), zero_mul] at H
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left H (pow_pos hq₀ _)) (pow_pos hD₀ _)
  refine (jetSeminorm_incident_monomial_le s f n j z hz _ hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1 + z.val.1) ^ s.card * (∏ v ∈ s, C v * D ^ e v * q ^ p v / q ^ d v) ≤ _
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hpoly : (1 + z.val.1) ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h ≤
      b ^ s.card * q ^ (∑ v ∈ s, d v) := by
    calc
      _ ≤ (b * q) ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (add_nonneg zero_le_one hz) htime _) (pow_nonneg hq₀.le _))
          (pow_nonneg hq₀.le _)
      _ = b ^ s.card * q ^ (s.card + (∑ v ∈ s, p v) + h) := by
        rw [mul_pow, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hdecay) (pow_nonneg hb₀.le _)
  apply (le_div_iff₀ (pow_pos hq₀ h)).2
  calc
    _ = ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v)) *
        ((1 + z.val.1) ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h) / q ^ (∑ v ∈ s, d v) := by
      ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hq₀ _)).2 (calc
      _ ≤ ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v)) *
          (b ^ s.card * q ^ (∑ v ∈ s, d v)) :=
        mul_le_mul_of_nonneg_left hpoly
          (mul_nonneg (Finset.prod_nonneg hC) (pow_nonneg hD₀.le _))
      _ = _ := by ring)

/-- A distinguished fast factor pays for all polynomial losses at unit scale.
For total perturbation order `u` and length `l`, the scale cost is
`D^(8(u-l))` at every slow jet order. -/
theorem jetSeminorm_incident_fast_prod_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → SlowProfile a) (n j h : ℕ)
    (z : profileDomain a) (hz : 0 ≤ z.val.1) (C : ι → ℝ)
    {D : ℝ} (hD : 1 ≤ D) (i p : ι → ℕ)
    (hi : ∀ v ∈ s, 1 ≤ i v) {v₀ : ι} (hv₀ : v₀ ∈ s)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤ C v * D ^ (8 * (i v - 1)) *
      (1 + z.val.1) ^ p v / (1 + z.val.1) ^
        (if v = v₀ then s.card + (∑ w ∈ s, p w) + h else 0)) :
    (kappa a ^ s.card * ∏ v ∈ s, f v).jetSeminorm n j z ≤
      (2 * (s.card : ℝ)) ^ n *
        ((∏ v ∈ s, C v) * D ^ (8 * ((∑ v ∈ s, i v) - s.card)) / (1 + z.val.1) ^ h) := by
  have he : (∑ v ∈ s, 8 * (i v - 1)) = 8 * ((∑ v ∈ s, i v) - s.card) := by
    rw [← Finset.mul_sum, Finset.sum_tsub_distrib s hi, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hd : s.card + (∑ v ∈ s, p v) + h ≤
      ∑ v ∈ s, (if v = v₀ then s.card + (∑ w ∈ s, p w) + h else 0) := by
    rw [Finset.sum_ite_eq', ite_eq_left hv₀]
  have hprod := jetSeminorm_incident_prod_le s f n j h z hz C hD (b := 1) le_rfl
    (fun v ↦ 8 * (i v - 1)) p _ hd (by simpa only [div_one] using hf)
  simpa only [div_one, one_pow, mul_one, he] using hprod

/-- For an all-slow monomial, radial factors carry their radial growth and the
distinguished nonradial factor supplies decay at scale `D²`.
For total order `u` and length `l`, the scale cost is `D^(8(u-2l)+4l)`. -/
theorem jetSeminorm_incident_slow_prod_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → SlowProfile a) (n j h : ℕ)
    (z : profileDomain a) (hz : 0 ≤ z.val.1) (C : ι → ℝ)
    {D : ℝ} (hD : 1 ≤ D) (i : ι → ℕ) (radial : ι → Bool)
    (hi : ∀ v ∈ s, 2 ≤ i v) {v₀ : ι} (hv₀ : v₀ ∈ s) (hvr : radial v₀ = false)
    (hf : ∀ v ∈ s, ∀ k ≤ n, (f v).jetSeminorm k j z ≤
      if radial v then C v * (1 + z.val.1) ^ (i v - 2)
      else C v * D ^ (8 * (i v - 2) + 2) / (1 + z.val.1 / D ^ 2) ^
        (if v = v₀ then s.card + (∑ w ∈ s, if radial w then i w - 2 else 0) + h else 0)) :
    (kappa a ^ s.card * ∏ v ∈ s, f v).jetSeminorm n j z ≤
      (2 * (s.card : ℝ)) ^ n *
        ((∏ v ∈ s, C v) * D ^ (8 * ((∑ v ∈ s, i v) - 2 * s.card) + 4 * s.card) /
          (1 + z.val.1 / D ^ 2) ^ h) := by
  let p (v : ι) := if radial v then i v - 2 else 0
  let d (v : ι) := if v = v₀ then s.card + (∑ w ∈ s, p w) + h else 0
  let q := 1 + z.val.1 / D ^ 2
  have hD₂ : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD₂₀ := zero_lt_one.trans_le hD₂
  have hq : 0 ≤ q := add_nonneg zero_le_one (div_nonneg hz hD₂₀.le)
  have htime : 1 + z.val.1 ≤ D ^ 2 * q := by
    dsimp only [q]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hD₂₀.ne']
    exact add_le_add_left hD₂ _
  have hd : s.card + (∑ v ∈ s, p v) + h ≤ ∑ v ∈ s, d v := by
    simp only [d, Finset.sum_ite_eq', ite_eq_left hv₀, le_refl]
  have he : (∑ v ∈ s, (8 * (i v - 2) + 2)) =
      8 * ((∑ v ∈ s, i v) - 2 * s.card) + 2 * s.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_tsub_distrib s hi]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm s.card 2]
  have hbound (v : ι) (hv : v ∈ s) (k : ℕ) (hk : k ≤ n) :
      (f v).jetSeminorm k j z ≤ C v * D ^ (8 * (i v - 2) + 2) * q ^ p v / q ^ d v := by
    have hvf := hf v hv k hk
    cases hv' : radial v with
    | false =>
      simpa only [hv', Bool.false_eq_true, ite_false, p, d, q, pow_zero, mul_one] using hvf
    | true =>
      have hne : v ≠ v₀ := fun h ↦ by rw [h, hvr] at hv'; contradiction
      simp only [hv', ite_true] at hvf
      simp only [p, d, hv', ite_true, ite_eq_right hne, pow_zero, div_one]
      have hCv := nonneg_of_mul_nonneg_left (((f v).jetSeminorm_nonneg k j z).trans hvf)
        (pow_pos (zero_lt_one.trans_le (le_add_of_nonneg_right hz)) _)
      apply hvf.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hCv
      calc
        _ ≤ (D ^ 2 * q) ^ (i v - 2) :=
          pow_le_pow_left₀ (add_nonneg zero_le_one hz) htime _
        _ = D ^ (2 * (i v - 2)) * q ^ (i v - 2) := by rw [mul_pow, pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) (pow_nonneg hq _)
  have hprod := jetSeminorm_incident_prod_le s f n j h z hz C hD hD₂
    (fun v ↦ 8 * (i v - 2) + 2) p d hd hbound
  rw [he, ← pow_mul, mul_assoc, ← pow_add] at hprod
  simpa only [Nat.add_assoc, ← Nat.add_mul, show 2 + 2 = 4 from rfl] using hprod

/-- Transfer per-position jet bounds to a finite rational sum of logarithmic
monomials. The constants track the length of each monomial separately. -/
theorem jetSeminorm_sum_rat_smul_incident_monomial_le {ι σ : Type*}
    (s : Finset ι) (t : ι → Finset σ) (f : ι → σ → SlowProfile a) (r : ι → ℚ)
    (n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1) (A : ι → σ → ℝ)
    (hf : ∀ v ∈ s, ∀ w ∈ t v, ∀ k ≤ n, (f v w).jetSeminorm k j z ≤ A v w) :
    (∑ v ∈ s, r v • (kappa a ^ (t v).card * ∏ w ∈ t v, f v w)).jetSeminorm n j z ≤
      ∑ v ∈ s, ‖(r v : ℂ)‖ * ((2 * ((t v).card : ℝ)) ^ n *
        ((1 + z.val.1) ^ (t v).card * ∏ w ∈ t v, A v w)) :=
  jetSeminorm_sum_rat_smul_le_of_le s _ r n j z _ fun v hv ↦
    jetSeminorm_incident_monomial_le (t v) (f v) n j z hz (A v) (hf v hv)


/-- The incident power budget sums over any finite rational collection of
monomials. A common output decay is retained, while the scale exponent and
derivative constant are tracked for each term. -/
theorem jetSeminorm_sum_rat_smul_incident_prod_le {ι σ : Type*}
    (s : Finset ι) (t : ι → Finset σ) (f : ι → σ → SlowProfile a) (r : ι → ℚ)
    (n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (C : ι → σ → ℝ) {D b : ℝ} (hD : 1 ≤ D) (hb : 1 ≤ b)
    (e p d : ι → σ → ℕ)
    (hd : ∀ v ∈ s, (t v).card + (∑ w ∈ t v, p v w) + h ≤ ∑ w ∈ t v, d v w)
    (hf : ∀ v ∈ s, ∀ w ∈ t v, ∀ k ≤ n, (f v w).jetSeminorm k j z ≤
      C v w * D ^ e v w * (1 + z.val.1 / b) ^ p v w / (1 + z.val.1 / b) ^ d v w) :
    (∑ v ∈ s, r v • (kappa a ^ (t v).card * ∏ w ∈ t v, f v w)).jetSeminorm n j z ≤
      (∑ v ∈ s, ‖(r v : ℂ)‖ * ((2 * ((t v).card : ℝ)) ^ n *
        ((∏ w ∈ t v, C v w) * D ^ (∑ w ∈ t v, e v w) * b ^ (t v).card))) /
          (1 + z.val.1 / b) ^ h := by
  rw [Finset.sum_div]
  refine (jetSeminorm_sum_rat_smul_le_of_le s _ r n j z _ fun v hv ↦
    jetSeminorm_incident_prod_le (t v) (f v) n j h z hz (C v) hD hb
      (e v) (p v) (d v) (hd v hv) (hf v hv)).trans ?_
  apply Finset.sum_le_sum
  intro v _
  simp only [div_eq_mul_inv, mul_assoc, le_refl]

/-- The degree-`u` coefficient of the `l`th Cauchy power of `κR` has an
explicit jet majorant obtained by the same Cauchy power of the input bounds. -/
theorem jetSeminorm_cauchyPowCoeff_kappa_le (R : ℕ → SlowProfile a) (A : ℕ → ℝ)
    (l u n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (hR : ∀ v ≤ u, ∀ k ≤ n, (R v).jetSeminorm k j z ≤ A v) :
    (cauchyPowCoeff (fun v ↦ kappa a * R v) l u).jetSeminorm n j z ≤
      (2 * (l : ℝ)) ^ n * ((1 + z.val.1) ^ l * cauchyPowCoeff A l u) := by
  induction l generalizing u n with
  | zero =>
    simp only [cauchyPowCoeff_zero, Nat.cast_zero, mul_zero, pow_zero, one_mul]
    by_cases hu : u = 0
    · simp only [hu, ite_true, mul_one]
      cases n with
      | zero => rw [pow_zero, jetSeminorm_one_zero]
      | succ n =>
        rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _)]
    · simp only [ite_eq_right hu, jetSeminorm_zero, mul_zero, le_refl]
  | succ l ih =>
    rw [cauchyPowCoeff_succ, cauchyPowCoeff_succ, Finset.mul_sum, Finset.mul_sum]
    refine (jetSeminorm_sum_le _ _ n j z).trans (Finset.sum_le_sum fun v hv ↦ ?_)
    have hvu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    calc
      _ ≤ (2 + 2 * (l : ℝ)) ^ n *
          (((1 + z.val.1) * A v) * ((1 + z.val.1) ^ l * cauchyPowCoeff A l (u - v))) :=
        jetSeminorm_mul_le_of_pow_le _ _ n j z (by norm_num)
          (fun k hk ↦ jetSeminorm_mul_le_of_le _ _ k j z
            (fun m _ ↦ jetSeminorm_kappa_le m j z hz) (fun m hm ↦ hR v hvu m (hm.trans hk)))
          (fun k hk ↦ ih (u - v) k fun w hw m hm ↦
            hR w (hw.trans (Nat.sub_le _ _)) m (hm.trans hk))
      _ = _ := by rw [Nat.cast_succ, pow_succ']; ring

/-- Direct jet estimate for the logarithmic coefficient `T_u` of Section 3.5, with the exact
rational weights and a separate derivative constant for each length. -/
theorem jetSeminorm_logCoeff_kappa_le (R : ℕ → SlowProfile a) (A : ℕ → ℝ)
    (u n j : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (hR : ∀ v ≤ u, ∀ k ≤ n, (R v).jetSeminorm k j z ≤ A v) :
    (logCoeff (kappa a) R u).jetSeminorm n j z ≤
      ∑ l ∈ Finset.Ico 2 (u + 1), ‖(((-1 : ℚ) ^ l / (l : ℚ) : ℚ) : ℂ)‖ *
        ((2 * (l : ℝ)) ^ n * ((1 + z.val.1) ^ l * cauchyPowCoeff A l u)) := by
  unfold logCoeff
  simp only [← Algebra.smul_def]
  exact jetSeminorm_sum_rat_smul_le_of_le _ _ _ n j z _ fun l _ ↦
    jetSeminorm_cauchyPowCoeff_kappa_le R A l u n j z hz hR

end SlowProfile
end NLW
