module

public import NLW.Angular.HeatMajorant
public import NLW.Angular.LegendreJets

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed jets of the zonal heat series

A summable degree bound is uniform on positive time half-lines and the closed
unit interval. It permits differentiation of the heat series in time.
-/

public section

namespace NLW

/-- The signed degree-`l` term of the heat jet with time order `j` and
Legendre derivative order `k`. -/
@[expose] noncomputable def heatJetTerm (a : ℕ → ℝ) (r : ℝ) (j k l : ℕ) (t x : ℝ) : ℝ :=
  (2 * (l : ℝ) + 1) * a l * Real.exp (-(zonalEigen r l) * t) *
    (-(zonalEigen r l)) ^ j * iteratedDeriv k (legendre l) x

/-- The signed sum of the time and angular jets of the zonal heat terms. -/
@[expose] noncomputable def heatJet (a : ℕ → ℝ) (r : ℝ) (j k : ℕ) (t x : ℝ) : ℝ :=
  ∑' l, heatJetTerm a r j k l t x

/-- The degree bound for the heat jet is uniform in the coefficients, in
`|x| ≤ 1`, and in time above the prescribed lower bound. -/
theorem abs_heatJetTerm_le {a : ℕ → ℝ} {r s t x : ℝ} {l : ℕ}
    (ha : |a l| ≤ 1) (hst : s ≤ t) (hx : |x| ≤ 1) (j k : ℕ) :
    |heatJetTerm a r j k l t x| ≤ (2 * (l : ℝ) + 1) * zonalEigen r l ^ j *
      ((l : ℝ) + 1) ^ (2 * k) * Real.exp (-(zonalEigen r l) * s) := by
  have hEigen : 0 ≤ zonalEigen r l := by unfold zonalEigen; positivity
  have hWeight : 0 ≤ 2 * (l : ℝ) + 1 := by positivity
  have hLegendre := abs_iteratedDeriv_legendre_le k l hx
  simp only [heatJetTerm, abs_mul, abs_pow, abs_neg, abs_of_nonneg hEigen,
    abs_of_nonneg hWeight, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ (2 * (l : ℝ) + 1) * 1 * Real.exp (-(zonalEigen r l) * t) *
        zonalEigen r l ^ j * ((l : ℝ) + 1) ^ (2 * k) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hWeight)
            (Real.exp_nonneg _)) (pow_nonneg hEigen _))
        hLegendre (abs_nonneg _) (by positivity)
    _ = (2 * (l : ℝ) + 1) * zonalEigen r l ^ j * ((l : ℝ) + 1) ^ (2 * k) *
        Real.exp (-(zonalEigen r l) * t) := by ring
    _ ≤ _ := (le_abs_self _).trans (abs_zonalHeat_weighted_le_at_start hst j (2 * k) l)

/-- One summable degree sequence bounds the heat jets for every coefficient
sequence bounded by one, every `t ≥ s`, and every `|x| ≤ 1`. -/
theorem exists_summable_heatJet_majorant {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j k : ℕ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (a : ℕ → ℝ) (l : ℕ) (t x : ℝ), |a l| ≤ 1 → s ≤ t → |x| ≤ 1 →
        |heatJetTerm a r j k l t x| ≤ M l :=
  ⟨_, summable_zonalHeat_weighted hr hs j (2 * k),
    fun _ _ _ _ ha hst hx => abs_heatJetTerm_le ha hst hx j k⟩

/-- The degree terms of the heat jet are absolutely summable at positive time
on the closed unit interval. -/
theorem summable_abs_heatJetTerm {a : ℕ → ℝ} {r t x : ℝ} (ha : ∀ l, |a l| ≤ 1)
    (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) (j k : ℕ) :
    Summable (fun l => |heatJetTerm a r j k l t x|) :=
  (summable_zonalHeat_weighted hr ht j (2 * k)).of_nonneg_of_le
    (fun _ => abs_nonneg _) (fun l => abs_heatJetTerm_le (ha l) le_rfl hx j k)

/-- The signed degree terms of the heat jet are summable at positive time on
the closed unit interval. -/
theorem summable_heatJetTerm {a : ℕ → ℝ} {r t x : ℝ} (ha : ∀ l, |a l| ≤ 1)
    (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) (j k : ℕ) :
    Summable (fun l => heatJetTerm a r j k l t x) :=
  .of_norm_bounded (summable_abs_heatJetTerm ha hr ht hx j k) (fun _ => (Real.norm_eq_abs _).le)

/-- Differentiation of a single heat term in time raises its time order by one. -/
theorem hasDerivAt_heatJetTerm_time (a : ℕ → ℝ) (r : ℝ) (j k l : ℕ) (t x : ℝ) :
    HasDerivAt (fun u => heatJetTerm a r j k l u x) (heatJetTerm a r (j + 1) k l t x) t := by
  have hExp : HasDerivAt (fun u => Real.exp (-(zonalEigen r l) * u))
      (Real.exp (-(zonalEigen r l) * t) * -(zonalEigen r l)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-(zonalEigen r l))).exp
  unfold heatJetTerm
  convert (((hExp.const_mul ((2 * (l : ℝ) + 1) * a l)).mul_const
    ((-(zonalEigen r l)) ^ j)).mul_const (iteratedDeriv k (legendre l) x)) using 1
  rw [pow_succ]
  ring

/-- At every positive time, the derivative in time of the signed heat jet
equals the heat jet with the next time order. The spatial parameter may be
either endpoint of the unit interval. -/
theorem hasDerivAt_heatJet_time {a : ℕ → ℝ} {r t x : ℝ} (ha : ∀ l, |a l| ≤ 1)
    (hr : 0 < r) (ht : 0 < t) (hx : |x| ≤ 1) (j k : ℕ) :
    HasDerivAt (fun u => heatJet a r j k u x) (heatJet a r (j + 1) k t x) t := by
  have hmem : t ∈ Set.Ioi (t / 2) := half_lt_self ht
  unfold heatJet
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_zonalHeat_weighted hr (half_pos ht) (j + 1) (2 * k))
    isOpen_Ioi isPreconnected_Ioi (fun l u _ => hasDerivAt_heatJetTerm_time a r j k l u x)
    (fun l u hu => ?_) hmem (summable_heatJetTerm ha hr ht hx j k) hmem
  rw [Real.norm_eq_abs]
  exact abs_heatJetTerm_le (ha l) (Set.mem_Ioi.mp hu).le hx (j + 1) k

end NLW
