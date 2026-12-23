module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real power oscillator in pulse coordinates -/

public section

namespace NLW

/-- The reciprocal degree `s = 1/(p+1)` in the pulse change of coordinates. -/
@[expose] noncomputable def pulseExponent (p : ℕ) : ℝ := 1 / ((p : ℝ) + 1)

/-- The normalized displacement profile in the pulse coordinate. -/
@[expose] noncomputable def pulseProfile (p : ℕ) (x : ℝ) : ℝ :=
  Real.cosh x ^ (-2 * pulseExponent p)

/-- The velocity in rescaled oscillator time, evaluated in the pulse coordinate. -/
@[expose] noncomputable def pulseVelocity (p : ℕ) (x : ℝ) : ℝ :=
  -2 * pulseExponent p * Real.tanh x

/-- The pulse profile is positive at every finite pulse coordinate. -/
theorem pulseProfile_pos (p : ℕ) (x : ℝ) : 0 < pulseProfile p x :=
  Real.rpow_pos_of_pos (Real.cosh_pos x) _

/-- The pulse has unit displacement at its center. -/
@[simp] theorem pulseProfile_zero (p : ℕ) : pulseProfile p 0 = 1 := by
  simp only [pulseProfile, Real.cosh_zero, Real.one_rpow]

/-- The pulse has zero velocity at its center. -/
@[simp] theorem pulseVelocity_zero (p : ℕ) : pulseVelocity p 0 = 0 := by
  simp only [pulseVelocity, Real.tanh_zero, mul_zero]

/-- Differentiating the pulse displacement includes the time-change factor `R(x)`. -/
theorem hasDerivAt_pulseProfile (p : ℕ) (x : ℝ) :
    HasDerivAt (pulseProfile p) (pulseVelocity p x * pulseProfile p x) x := by
  have hx := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_cosh x).rpow_const (p := -2 * pulseExponent p) (Or.inl hx)
  change HasDerivAt (pulseProfile p)
    (Real.sinh x * (-2 * pulseExponent p) * Real.cosh x ^ (-2 * pulseExponent p - 1)) x at h
  rw [Real.rpow_sub_one hx] at h
  convert h using 1
  unfold pulseVelocity pulseProfile
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

private theorem pulseExponent_mul_degree (p : ℕ) :
    pulseExponent p * ((p : ℝ) + 1) = 1 := by
  have hd : (p : ℝ) + 1 ≠ 0 := by positivity
  exact div_mul_cancel₀ 1 hd

private theorem pulseProfile_pow_degree (p : ℕ) (x : ℝ) :
    pulseProfile p x ^ (p + 1) = (Real.cosh x ^ (2 : ℕ))⁻¹ := by
  rw [← Real.rpow_natCast, pulseProfile, ← Real.rpow_mul (Real.cosh_pos x).le, Nat.cast_add,
    Nat.cast_one, mul_assoc, pulseExponent_mul_degree, mul_one,
    Real.rpow_neg (Real.cosh_pos x).le, Real.rpow_two]

/-- Differentiating the pulse velocity includes the same time-change factor `R(x)`. -/
theorem hasDerivAt_pulseVelocity (p : ℕ) (x : ℝ) :
    HasDerivAt (pulseVelocity p)
      ((-2 * pulseExponent p) * pulseProfile p x ^ p * pulseProfile p x) x := by
  have h := ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').const_mul (-2 * pulseExponent p)
  simp only [← Real.tanh_eq_sinh_div_cosh] at h
  change HasDerivAt (pulseVelocity p) _ x at h
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div] at h
  rw [mul_assoc, ← pow_succ, pulseProfile_pow_degree]
  exact h

/-- The rescaled Hill potential is an explicit power of `cosh` in pulse coordinates. -/
theorem pulseProfile_potential (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    2 * (1 - pulseExponent p) * pulseProfile p x ^ (p - 1) =
      2 * (1 - pulseExponent p) * Real.cosh x ^ (-2 + 4 * pulseExponent p) := by
  rw [← Real.rpow_natCast, pulseProfile, ← Real.rpow_mul (Real.cosh_pos x).le,
    Nat.cast_sub hp, Nat.cast_one]
  have he : (-2 * pulseExponent p) * ((p : ℝ) - 1) = -2 + 4 * pulseExponent p := by
    calc
      _ = -2 * (pulseExponent p * ((p : ℝ) + 1)) + 4 * pulseExponent p := by ring
      _ = _ := by rw [pulseExponent_mul_degree, mul_one]
  rw [he]

/-- The pulse time map is strictly increasing whenever its derivative is the pulse profile. -/
theorem strictMono_of_hasDerivAt_pulseProfile {p : ℕ} {F : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (pulseProfile p x) x) : StrictMono F :=
  strictMono_of_hasDerivAt_pos hF (pulseProfile_pos p)

/-- A normalized oscillator in rescaled time agrees with the pulse profile and velocity
at every time in the image of the pulse coordinate map. -/
theorem oscillator_eq_pulseProfile {p : ℕ} {F P v : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (pulseProfile p x) x) (hF₀ : F 0 = 0)
    (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v ((-2 * pulseExponent p) * P t ^ p) t)
    (hP₀ : P 0 = 1) (hv₀ : v 0 = 0) (x : ℝ) :
    P (F x) = pulseProfile p x ∧ v (F x) = pulseVelocity p x := by
  let a := min x 0 - 1
  let b := max x 0 + 1
  have ha : a < min x 0 := sub_lt_self _ zero_lt_one
  have hb : max x 0 < b := lt_add_of_pos_right _ zero_lt_one
  have hx : x ∈ Set.Ioo a b :=
    ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
  have h₀ : 0 ∈ Set.Ioo a b :=
    ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩
  let force (z : ℝ × ℝ) : ℝ × ℝ := (z.2, (-2 * pulseExponent p) * z.1 ^ p)
  let f (y : ℝ) := (P (F y), v (F y))
  let g (y : ℝ) := (pulseProfile p y, pulseVelocity p y)
  have hf (y : ℝ) : HasDerivAt f (pulseProfile p y • force (f y)) y := by
    simpa only [force, f, Function.comp_apply, Prod.smul_mk, smul_eq_mul, mul_comm (pulseProfile p y)] using
      (((hP (F y)).comp y (hF y)).prodMk ((hv (F y)).comp y (hF y)))
  have hg (y : ℝ) : HasDerivAt g (pulseProfile p y • force (g y)) y := by
    simpa only [force, g, Prod.smul_mk, smul_eq_mul, mul_comm (pulseProfile p y)] using
      ((hasDerivAt_pulseProfile p y).prodMk (hasDerivAt_pulseVelocity p y))
  have hcompact : IsCompact (f '' Set.Icc a b ∪ g '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn fun y _ => hf y)).union
      (isCompact_Icc.image_of_continuousOn (HasDerivAt.continuousOn fun y _ => hg y))
  obtain ⟨M, hM⟩ := hcompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hforce : ContDiff ℝ 1 force :=
    contDiff_snd.prodMk (contDiff_const.mul (contDiff_fst.pow p))
  obtain ⟨K, hK⟩ := hforce.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ × ℝ) M) (isCompact_closedBall _ _)
  have hfield (y : ℝ) :
      LipschitzOnWith K (fun z => pulseProfile p y • force z) (Metric.closedBall 0 M) := by
    have hr : ‖pulseProfile p y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (pulseProfile_pos p y), pulseProfile]
      exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh y) (by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) (by
          unfold pulseExponent
          positivity))
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [dist_smul₀]
    calc
      _ ≤ 1 * dist (force z) (force w) := mul_le_mul_of_nonneg_right hr dist_nonneg
      _ = dist (force z) (force w) := one_mul _
      _ ≤ _ := hK.dist_le_mul z hz w hw
  have hinit : f 0 = g 0 := by
    simp only [f, g, hF₀, hP₀, hv₀, pulseProfile_zero, pulseVelocity_zero]
  have heq := ODE_solution_unique_of_mem_Ioo (fun y _ => hfield y) h₀
    (fun y hy => ⟨hf y, hM (Or.inl ⟨y, Set.Ioo_subset_Icc_self hy, rfl⟩)⟩)
    (fun y hy => ⟨hg y, hM (Or.inr ⟨y, Set.Ioo_subset_Icc_self hy, rfl⟩)⟩) hinit hx
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- The power oscillator with positive initial amplitude and zero initial velocity
has the pulse profile after scaling displacement by `P 0` and time by `η`.
Here `η² = (p+1)/2 * (P 0)^(p-1)` is the squared time scale. -/
theorem oscillator_at_pulseProfile {p : ℕ} {F P v : ℝ → ℝ} {η : ℝ}
    (hp : 1 ≤ p) (hη : 0 < η) (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hF : ∀ x, HasDerivAt F (pulseProfile p x) x) (hF₀ : F 0 = 0)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0) (x : ℝ) :
    P (F x / η) / P 0 = pulseProfile p x ∧
      v (F x / η) / (P 0 * η) = pulseVelocity p x := by
  have hd : (p : ℝ) + 1 ≠ 0 := by positivity
  have hcoef : P 0 ^ (p - 1) / η ^ 2 = 2 * pulseExponent p := by
    apply (div_eq_iff (pow_ne_zero 2 hη.ne')).2
    rw [hscale, pulseExponent]
    field_simp
  have htime (t : ℝ) : HasDerivAt (fun u : ℝ => u / η) (1 / η) t :=
    (hasDerivAt_id' t).div_const η
  have hQ (t : ℝ) : HasDerivAt (fun u => P (u / η) / P 0) (v (t / η) / (P 0 * η)) t := by
    simpa only [Function.comp_apply, mul_one_div, div_div, mul_comm η] using
      (((hP (t / η)).comp t (htime t)).div_const (P 0))
  have hw (t : ℝ) : HasDerivAt (fun u => v (u / η) / (P 0 * η))
      ((-2 * pulseExponent p) * (P (t / η) / P 0) ^ p) t := by
    have hpow : P (t / η) ^ p = P 0 * P 0 ^ (p - 1) * (P (t / η) / P 0) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp, ← mul_pow, mul_div_cancel₀ _ hP₀.ne']
    have hderiv : (-(P (t / η) ^ p) * (1 / η)) / (P 0 * η) =
        (-2 * pulseExponent p) * (P (t / η) / P 0) ^ p := by
      rw [neg_mul (2 : ℝ) (pulseExponent p), ← hcoef, hpow]
      field_simp
    simpa only [Function.comp_apply, hderiv] using
      (((hv (t / η)).comp t (htime t)).div_const (P 0 * η))
  apply oscillator_eq_pulseProfile hF hF₀ hQ hw _ _ x
  · rw [zero_div, div_self hP₀.ne']
  · rw [zero_div, hv₀, zero_div]

end NLW
