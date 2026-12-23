module

public import NLW.Angular.RapidAlgebra
public import NLW.Angular.InverseBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Power counting in the higher inward incident equations

A finite set indexes the positions of a product, so perturbation orders may repeat.
The estimates retain a polynomial Fourier weight throughout the convolutions.
-/

public section

open Finset
open scoped BigOperators ContDiff

namespace NLW

namespace RapidSeries

/-- The absolute coefficient sum with a polynomial lattice weight. -/
@[expose] noncomputable def weightedMass (j : ℕ) (f : RapidSeries) : ℝ :=
  ∑' n, latticeWeight n ^ j * ‖f n‖

/-- The family defining the weighted mass is summable. -/
theorem summable_weightedMass (j : ℕ) (f : RapidSeries) :
    Summable (fun n ↦ latticeWeight n ^ j * ‖f n‖) :=
  f.rapid j

/-- The weighted absolute coefficient sum is nonnegative. -/
theorem weightedMass_nonneg (j : ℕ) (f : RapidSeries) : 0 ≤ f.weightedMass j :=
  tsum_nonneg fun n ↦ mul_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight n)) _) (norm_nonneg _)

/-- The weighted mass controls each individual mode, including the joint constant. -/
theorem norm_apply_le_weightedMass (j : ℕ) (f : RapidSeries) (n : WaveLattice) :
    ‖f n‖ ≤ f.weightedMass j :=
  (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_lattice_weight n))).trans
    ((f.summable_weightedMass j).le_tsum n (fun m _ ↦ mul_nonneg
      (pow_nonneg (zero_le_one.trans (one_le_lattice_weight m)) _) (norm_nonneg _)))

/-- The convolution unit has weighted mass one. -/
@[simp] theorem weightedMass_one (j : ℕ) : (1 : RapidSeries).weightedMass j = 1 := by
  unfold weightedMass
  rw [tsum_eq_single (0 : WaveLattice)]
  · simp [latticeDelta, latticeWeight, quadHeight]
  · intro n hn
    simp [latticeDelta, hn]

/-- The weighted absolute sum is submultiplicative for lattice convolution. -/
theorem weightedMass_mul_le (j : ℕ) (f g : RapidSeries) :
    (f * g).weightedMass j ≤ f.weightedMass j * g.weightedMass j :=
  tsum_weighted_norm_lattice_conv_le (f.rapid j) (g.rapid j)

/-- A rational coefficient in a logarithmic expansion contributes its
absolute size to the weighted sum. -/
theorem weightedMass_rat_smul (j : ℕ) (q : ℚ) (f : RapidSeries) :
    (q • f).weightedMass j = ‖(q : ℂ)‖ * f.weightedMass j := by
  unfold weightedMass
  rw [← (f.summable_weightedMass j).tsum_mul_left]
  apply tsum_congr
  intro n
  rw [rat_smul_apply, Complex.norm_mul, mul_left_comm]

/-- The weighted mass of a sum is bounded by the sum of the weighted masses. -/
theorem weightedMass_add_le (j : ℕ) (f g : RapidSeries) :
    (f + g).weightedMass j ≤ f.weightedMass j + g.weightedMass j := by
  unfold weightedMass
  rw [← (f.summable_weightedMass j).tsum_add (g.summable_weightedMass j)]
  refine ((f + g).summable_weightedMass j).tsum_le_tsum (fun n ↦ ?_)
    ((f.summable_weightedMass j).add (g.summable_weightedMass j))
  rw [add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (pow_nonneg (zero_le_one.trans (one_le_lattice_weight n)) _)

/-- Weighted convolution bounds can be summed over any finite set of
multiindices. -/
theorem weightedMass_sum_le {ι : Type*} (s : Finset ι) (f : ι → RapidSeries) (j : ℕ) :
    (∑ v ∈ s, f v).weightedMass j ≤ ∑ v ∈ s, (f v).weightedMass j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedMass]
  | insert v s hv ih =>
    rw [Finset.sum_insert hv, Finset.sum_insert hv]
    exact (weightedMass_add_le _ _ _).trans (add_le_add_right ih _)

/-- The weighted sum of any finite lattice convolution is bounded by the product
of the corresponding weighted input sums. -/
theorem weightedMass_prod_le {ι : Type*} (s : Finset ι) (f : ι → RapidSeries) (j : ℕ) :
    (∏ v ∈ s, f v).weightedMass j ≤ ∏ v ∈ s, (f v).weightedMass j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact (weightedMass_mul_le _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (weightedMass_nonneg _ _))

/-- A finite rationally weighted sum of multiindex products is bounded by the
sum of their absolute product majorants. -/
theorem weightedMass_sum_rat_smul_prod_le {ι σ : Type*} (s : Finset ι) (t : ι → Finset σ)
    (f : ι → σ → RapidSeries) (q : ι → ℚ) (j : ℕ) :
    (∑ v ∈ s, q v • (∏ w ∈ t v, f v w)).weightedMass j ≤
      ∑ v ∈ s, ‖(q v : ℂ)‖ * (∏ w ∈ t v, (f v w).weightedMass j) := by
  refine (weightedMass_sum_le s _ j).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [weightedMass_rat_smul]
  exact mul_le_mul_of_nonneg_left (weightedMass_prod_le (t v) (f v) j) (norm_nonneg _)

end RapidSeries

/-- Product bound when the available decay powers cover the growth powers, one
factor of `κ` per position, and the requested output decay. The decay scale
`b` costs one power of `b` per factor of `κ`. -/
theorem weightedMass_incident_prod_le {ι : Type*} (s : Finset ι) (f : ι → RapidSeries)
    (j h : ℕ) (C : ι → ℝ) {D κ b : ℝ} (hD : 1 ≤ D) (hκ : 0 ≤ κ) (hb : 0 < b)
    (e p d : ι → ℕ)
    (hdecay : s.card + (∑ v ∈ s, p v) + h ≤ ∑ v ∈ s, d v)
    (hf : ∀ v ∈ s, (f v).weightedMass j ≤
      C v * D ^ e v * (1 + κ / b) ^ p v / (1 + κ / b) ^ d v) :
    κ ^ s.card * (∏ v ∈ s, f v).weightedMass j ≤
      (∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v) * b ^ s.card / (1 + κ / b) ^ h := by
  let q := 1 + κ / b
  have hq : 1 ≤ q := le_add_of_nonneg_right (div_nonneg hκ hb.le)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hC : ∀ v ∈ s, 0 ≤ C v := by
    intro v hv
    have h := (RapidSeries.weightedMass_nonneg j (f v)).trans (hf v hv)
    change 0 ≤ C v * D ^ e v * q ^ p v / q ^ d v at h
    rw [div_eq_mul_inv] at h
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (inv_pos.mpr (pow_pos hq₀ _)))
        (pow_pos hq₀ _)) (pow_pos (zero_lt_one.trans_le hD) _)
  have hκq : κ ≤ b * q := by
    dsimp only [q]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne']
    exact le_add_of_nonneg_left hb.le
  have hprod : (∏ v ∈ s, f v).weightedMass j ≤
      (∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v) * q ^ (∑ v ∈ s, p v) /
        q ^ (∑ v ∈ s, d v) := by
    refine (RapidSeries.weightedMass_prod_le s f j).trans ?_
    calc
      _ ≤ ∏ v ∈ s, C v * D ^ e v * q ^ p v / q ^ d v :=
        Finset.prod_le_prod₀ (fun v _ ↦ RapidSeries.weightedMass_nonneg j (f v)) hf
      _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum]
  have hpoly : κ ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h ≤
      b ^ s.card * q ^ (∑ v ∈ s, d v) := by
    calc
      _ ≤ (b * q) ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hκ hκq _) (pow_nonneg hq₀.le _)) (pow_nonneg hq₀.le _)
      _ = b ^ s.card * q ^ (s.card + (∑ v ∈ s, p v) + h) := by
        rw [mul_pow, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hdecay) (pow_nonneg hb.le _)
  apply (le_div_iff₀ (pow_pos hq₀ _)).2
  calc
    _ ≤ (κ ^ s.card * ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v) *
        q ^ (∑ v ∈ s, p v) / q ^ (∑ v ∈ s, d v))) * q ^ h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (pow_nonneg hκ _))
        (pow_nonneg hq₀.le _)
    _ = ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v)) *
        (κ ^ s.card * q ^ (∑ v ∈ s, p v) * q ^ h) / q ^ (∑ v ∈ s, d v) := by ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hq₀ _)).2 (calc
      _ ≤ ((∏ v ∈ s, C v) * D ^ (∑ v ∈ s, e v)) * (b ^ s.card * q ^ (∑ v ∈ s, d v)) :=
        mul_le_mul_of_nonneg_left hpoly
          (mul_nonneg (Finset.prod_nonneg hC) (pow_nonneg (zero_le_one.trans hD) _))
      _ = _ := by ring)

/-- A unit-scale rapidly decreasing factor pays for every polynomial loss in
its multiindex. The remaining scale cost is `D^(8(u-l))`, where `u` is the
sum of the perturbation orders and `l` the number of positions. -/
theorem weightedMass_incident_fast_prod_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → RapidSeries) (j h : ℕ) (C : ι → ℝ)
    {D κ : ℝ} (hD : 1 ≤ D) (hκ : 0 ≤ κ) (i p : ι → ℕ)
    (hi : ∀ v ∈ s, 1 ≤ i v) {a : ι} (ha : a ∈ s)
    (hf : ∀ v ∈ s, (f v).weightedMass j ≤ C v * D ^ (8 * (i v - 1)) *
      (1 + κ) ^ p v / (1 + κ) ^ (if v = a then s.card + (∑ w ∈ s, p w) + h else 0)) :
    κ ^ s.card * (∏ v ∈ s, f v).weightedMass j ≤
      (∏ v ∈ s, C v) * D ^ (8 * ((∑ v ∈ s, i v) - s.card)) / (1 + κ) ^ h := by
  have he : (∑ v ∈ s, 8 * (i v - 1)) = 8 * ((∑ v ∈ s, i v) - s.card) := by
    rw [← Finset.mul_sum, Finset.sum_tsub_distrib s hi, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
  have hd : s.card + (∑ v ∈ s, p v) + h ≤
      ∑ v ∈ s, (if v = a then s.card + (∑ w ∈ s, p w) + h else 0) := by
    rw [Finset.sum_ite_eq', ite_eq_left ha]
  have hprod := weightedMass_incident_prod_le s f j h C hD hκ (b := 1) zero_lt_one
    (fun v ↦ 8 * (i v - 1)) p _ hd (by simpa only [div_one] using hf)
  simpa only [div_one, one_pow, mul_one, he] using hprod

/-- Slow products use decay on scale `D²`. Radial inputs carry only the
polynomial growth of degree `i v - 2`. The distinguished slow nonradial
input supplies the decay needed for the entire product. -/
theorem weightedMass_incident_slow_prod_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → RapidSeries) (j h : ℕ) (C : ι → ℝ)
    {D κ : ℝ} (hD : 1 ≤ D) (hκ : 0 ≤ κ) (i : ι → ℕ)
    (radial : ι → Bool) (hi : ∀ v ∈ s, 2 ≤ i v)
    (hC : ∀ v ∈ s, 0 ≤ C v) {a : ι} (ha : a ∈ s) (ha' : radial a = false)
    (hf : ∀ v ∈ s, (f v).weightedMass j ≤
      if radial v then C v * (1 + κ) ^ (i v - 2)
      else C v * D ^ (8 * (i v - 2) + 2) /
        (1 + κ / D ^ 2) ^ (if v = a then
          s.card + (∑ w ∈ s, if radial w then i w - 2 else 0) + h else 0)) :
    κ ^ s.card * (∏ v ∈ s, f v).weightedMass j ≤
      (∏ v ∈ s, C v) * D ^ (8 * ((∑ v ∈ s, i v) - 2 * s.card) + 4 * s.card) /
        (1 + κ / D ^ 2) ^ h := by
  let p (v : ι) := if radial v then i v - 2 else 0
  let d (v : ι) := if v = a then s.card + (∑ w ∈ s, p w) + h else 0
  let q := 1 + κ / D ^ 2
  have hD₂ : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hD₂₀ : 0 < D ^ 2 := zero_lt_one.trans_le hD₂
  have hq : 0 ≤ q := add_nonneg zero_le_one (div_nonneg hκ hD₂₀.le)
  have hκq : 1 + κ ≤ D ^ 2 * q := by
    dsimp only [q]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hD₂₀.ne']
    exact add_le_add_left hD₂ _
  have hd : s.card + (∑ v ∈ s, p v) + h ≤ ∑ v ∈ s, d v := by
    simp only [d, Finset.sum_ite_eq', ite_eq_left ha, le_refl]
  have he : (∑ v ∈ s, (8 * (i v - 2) + 2)) =
      8 * ((∑ v ∈ s, i v) - 2 * s.card) + 2 * s.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_tsub_distrib s hi]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm s.card 2]
  have hbound (v : ι) (hv : v ∈ s) :
      (f v).weightedMass j ≤ C v * D ^ (8 * (i v - 2) + 2) * q ^ p v / q ^ d v := by
    have hvf := hf v hv
    cases hv' : radial v with
    | false =>
      simpa only [hv', Bool.false_eq_true, ite_false, p, d, q, pow_zero, mul_one] using hvf
    | true =>
      have hva : v ≠ a := fun hva ↦ by simp [hva, ha'] at hv'
      simp only [hv', ite_true] at hvf
      simp only [p, d, hv', ite_true, ite_eq_right hva, pow_zero, div_one]
      apply hvf.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hC v hv)
      calc
        _ ≤ (D ^ 2 * q) ^ (i v - 2) :=
          pow_le_pow_left₀ (add_nonneg zero_le_one hκ) hκq _
        _ = D ^ (2 * (i v - 2)) * q ^ (i v - 2) := by rw [mul_pow, pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (by omega)) (pow_nonneg hq _)
  have hprod := weightedMass_incident_prod_le s f j h C hD hκ hD₂₀
    (fun v ↦ 8 * (i v - 2) + 2) p d hd hbound
  rw [he, ← pow_mul, mul_assoc, ← pow_add] at hprod
  simpa only [Nat.add_assoc, ← Nat.add_mul, show 2 + 2 = 4 from rfl] using hprod

/-- For a nonlinear all-slow product, the scale exponent including the radial
growth and the factors of `κ` is at most `8(u-2)`. -/
theorem incident_slow_exponent_le {u l : ℕ} (hl : 2 ≤ l) (hu : 2 * l ≤ u) :
    8 * (u - 2 * l) + 4 * l ≤ 8 * (u - 2) := by
  omega

/-- Every product of length at least two in degrees `i` and `i+1`
lies within the fast scale budget for `F_(i-1)`. -/
theorem incident_fast_exponent_le {i u l : ℕ} (hl : 2 ≤ l) (hu : u ≤ i + 1) :
    8 * (u - l) ≤ 8 * (i - 1) := by
  omega

/-- The spherical heat inverse sends a source of size `D^(8(u-2))` on the
slow time scale to a profile of size `D^(8(u-2)+2)` on that scale. -/
theorem exists_abs_angularHeatInverse_incident_slow_le (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → Space → ℝ} {A r D a x M : ℝ} (u : ℕ) (y : UnitSphere),
        0 < r → 1 ≤ D → 0 ≤ a → a ≤ x →
        Continuous (Function.uncurry f) → (∀ t, ContDiff ℝ ∞ (f t)) →
        0 ≤ A → HasHeatSourceDecay A a (D ^ 2) f →
        (∀ t ≥ a, ∀ z : UnitSphere,
          |f t (z : Space)| ≤ M * D ^ (8 * (u - 2)) * ((1 + t / D ^ 2) ^ (h + 2))⁻¹) →
        |angularHeatInverse r (D ^ 2) a f x y| ≤
          C * M * D ^ (8 * (u - 2) + 2) * ((1 + x / D ^ 2) ^ h)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_angularHeatInverse_le_of_scaled_time_decay h
  refine ⟨C, hC, ?_⟩
  intro f A r D a x M u y hr hD ha hx hcont hf hA hdec hsize
  have h := hbound y hr (one_le_pow₀ hD) ha hx hcont hf hA hdec hsize
  rw [pow_add]
  simpa only [mul_assoc] using h

/-- On the inward slab, a velocity coefficient with the indicated scale and
radial growth contributes at most a constant times `ε^(3i/4)` to `κR`. -/
theorem incident_epsilon_velocity_term_le {ε κ C M : ℝ} {i : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hκ : 0 ≤ κ) (hi : 1 ≤ i) (hC : 0 ≤ C)
    (hslab : κ ≤ 2 * ε ^ (-1 / 32 : ℝ))
    (hM : M ≤ C * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (i - 1)) * (1 + κ) ^ (i - 1)) :
    ε ^ i * κ * M ≤ C * 3 ^ i * ε ^ (3 * (i : ℝ) / 4) := by
  let D := ε ^ (-1 / 128 : ℝ)
  have hD : 1 ≤ D :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₈ : D ^ 8 = ε ^ (-1 / 16 : ℝ) := by
    dsimp only [D]
    rw [← Real.rpow_mul_natCast hε.le]
    norm_num
  have hK : 1 ≤ ε ^ (-1 / 32 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hκ' : 1 + κ ≤ 3 * ε ^ (-1 / 32 : ℝ) := by linarith only [hK, hslab]
  have hone : ε * D ^ 8 * (1 + κ) ≤ 3 * ε ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ ε * D ^ 8 * (3 * ε ^ (-1 / 32 : ℝ)) :=
        mul_le_mul_of_nonneg_left hκ' (mul_nonneg hε.le (pow_nonneg (zero_le_one.trans hD) _))
      _ = 3 * ε ^ (29 / 32 : ℝ) := by
        rw [hD₈, show (29 / 32 : ℝ) = (1 + (-1 / 16)) + (-1 / 32) by norm_num,
          Real.rpow_add hε, Real.rpow_add hε, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)) (by norm_num)
  have hradial : κ * (1 + κ) ^ (i - 1) ≤ (1 + κ) ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc
    _ ≤ ε ^ i * κ * (C * D ^ (8 * (i - 1)) * (1 + κ) ^ (i - 1)) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ ε ^ i * κ * (C * D ^ (8 * i) * (1 + κ) ^ (i - 1)) := by
      gcongr
      omega
    _ = (C * ε ^ i * D ^ (8 * i)) * (κ * (1 + κ) ^ (i - 1)) := by ring
    _ ≤ (C * ε ^ i * D ^ (8 * i)) * (1 + κ) ^ i :=
      mul_le_mul_of_nonneg_left hradial (by positivity)
    _ = C * (ε * D ^ 8 * (1 + κ)) ^ i := by rw [mul_pow, mul_pow, pow_mul]; ring
    _ ≤ C * (3 * ε ^ (3 / 4 : ℝ)) ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hone i) hC
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hε.le,
        show (3 / 4 : ℝ) * i = 3 * (i : ℝ) / 4 by ring, mul_assoc]

/-- At and above the start of the radial taper, each slow decay power gains
one factor of `ε^(1/64)`, up to the fixed factor four. -/
theorem incident_slow_decay_le_of_taper {ε κ : ℝ} (hε : 0 < ε) (h : ℕ)
    (hκ : ε ^ (-1 / 32 : ℝ) / 4 ≤ κ) :
    ((1 + κ / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h)⁻¹ ≤
      4 ^ h * ε ^ ((h : ℝ) / 64) := by
  have hD : 0 < ε ^ (-1 / 128 : ℝ) := Real.rpow_pos_of_pos hε _
  have hD₂ : (ε ^ (-1 / 128 : ℝ)) ^ 2 = ε ^ (-1 / 64 : ℝ) := by
    rw [← Real.rpow_mul_natCast hε.le]
    norm_num
  have hratio : 0 < ε ^ (-1 / 64 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos hε _) (by norm_num)
  have hweight : ε ^ (-1 / 64 : ℝ) / 4 ≤ 1 + κ / (ε ^ (-1 / 128 : ℝ)) ^ 2 := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply (le_div_iff₀ (pow_pos hD _)).2
    rw [hD₂, div_mul_eq_mul_div, ← Real.rpow_add hε,
      show (-1 / 64 : ℝ) + -1 / 64 = -1 / 32 by norm_num]
    exact hκ
  rw [← inv_pow]
  calc
    _ ≤ (ε ^ (-1 / 64 : ℝ) / 4)⁻¹ ^ h :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hratio.le.trans hweight)) (inv_anti₀ hratio hweight) _
    _ = _ := by
      rw [inv_div, div_pow, ← Real.rpow_mul_natCast hε.le, div_eq_mul_inv,
        ← Real.rpow_neg hε.le, show -((-1 / 64 : ℝ) * h) = (h : ℝ) / 64 by ring]

/-- Truncating the reciprocal expansion for `1 + z` yields one factor of
`ε^(3/4)` per omitted order when `z` has that size. -/
theorem incident_reciprocal_remainder_le {ε C z : ℝ} (hε : 0 ≤ ε)
    (hz : |z| ≤ 1 / 2) (hzε : |z| ≤ C * ε ^ (3 / 4 : ℝ)) (n : ℕ) :
    |(1 + z)⁻¹ - ∑ k ∈ Finset.range n, (-z) ^ k| ≤
      2 * C ^ n * ε ^ (3 * (n : ℝ) / 4) := by
  have hz₀ : 1 / 2 ≤ 1 + z := by linarith only [neg_abs_le z, hz]
  have hp : 0 < 1 + z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz₀
  have hg : (∑ k ∈ Finset.range n, (-z) ^ k) * (1 + z) = 1 - (-z) ^ n := by
    simpa only [sub_neg_eq_add] using geom_sum_mul_neg (-z) n
  have hremainder : (1 + z)⁻¹ - (∑ k ∈ Finset.range n, (-z) ^ k) =
      (-z) ^ n / (1 + z) := by
    apply (eq_div_iff hp.ne').2
    rw [sub_mul, inv_mul_cancel₀ hp.ne', hg, sub_sub_cancel]
  rw [hremainder, abs_div, abs_pow, abs_neg, abs_of_pos hp]
  calc
    _ ≤ 2 * |z| ^ n := (div_le_iff₀ hp).2 (by
      calc
        |z| ^ n ≤ |z| ^ n * (2 * (1 + z)) :=
          le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) (by linarith only [hz₀])
        _ = _ := by ring)
    _ ≤ 2 * (C * ε ^ (3 / 4 : ℝ)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzε n) (by norm_num)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hε,
        show (3 / 4 : ℝ) * n = 3 * (n : ℝ) / 4 by ring, mul_assoc]

end NLW
