module

public import NLW.Radial.Expansion
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import NLW.Radial.Damping

/-! # Transport of the radial expansion in the original radius variable -/

public section

open Set

namespace NLW

/-- The radial expansion approximates a solution of the damped transport
equation at the endpoint. The initial discrepancy decays exponentially, and
the remaining error is bounded by the transport forcing and the first omitted
term evaluated at the lower bound of the positive transport coordinate. -/
theorem abs_sub_radialExpansion_le_of_transport
    (n : ℕ) {a b D r₀ E : ℝ} {κ r : ℝ → ℝ}
    (hab : a < b) (hD : 0 < D) (hr₀ : 0 < r₀) (hE : 0 ≤ E)
    (hκ : ContinuousOn κ (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hκd : DifferentiableOn ℝ κ (Ioo a b)) (hrd : DifferentiableOn ℝ r (Ioo a b))
    (hmin : ∀ t ∈ Icc a b, r₀ ≤ r t)
    (hmono : ∀ t ∈ Ioo a b, 0 ≤ deriv r t)
    (hforcing : ∀ t ∈ Ioo a b,
      |D * deriv κ t + deriv r t * (κ t - 1 / r t)| ≤ deriv r t * E) :
    |κ b - radialExpansion D n (r b)| ≤
      |κ a - radialExpansion D n (r a)| * Real.exp ((r a - r b) / D) +
        (E + ((n + 1).factorial : ℝ) * D ^ (n + 1) / r₀ ^ (n + 2)) := by
  let y := fun t => κ t - radialExpansion D n (r t)
  let omitted := fun z : ℝ => ((n + 1).factorial : ℝ) * D ^ (n + 1) / z ^ (n + 2)
  have hnum : 0 ≤ ((n + 1).factorial : ℝ) * D ^ (n + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD.le _)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < r t := hr₀.trans_le (hmin t ht)
  have hexpansion : ContinuousOn (radialExpansion D n) (Ioi 0) := fun z hz =>
    (hasDerivAt_radial_expansion D n hz).continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc a b) := hκ.sub (hexpansion.comp hr hpos)
  have hyD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt y (deriv κ t - deriv (radialExpansion D n) (r t) * deriv r t) t := by
    have ht_near := isOpen_Ioo.mem_nhds ht
    have hκAt := (hκd.differentiableAt ht_near).hasDerivAt
    have hrAt := (hrd.differentiableAt ht_near).hasDerivAt
    have hExpansionAt := hasDerivAt_radial_expansion D n (hpos t (Ioo_subset_Icc_self ht))
    have houter := hExpansionAt.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s => radialExpansion D n (r s))
        (deriv (radialExpansion D n) (r t) * deriv r t) t := houter.comp t hrAt
    exact hκAt.fun_sub hcomp
  have hyd : DifferentiableOn ℝ y (Ioo a b) :=
    fun t ht => (hyD t ht).differentiableAt.differentiableWithinAt
  have hy_bound (t : ℝ) (ht : t ∈ Ioo a b) :
      |D * deriv y t + deriv r t * y t| ≤ deriv r t * (E + omitted r₀) := by
    have ht_closed := Ioo_subset_Icc_self ht
    have hrpos := hpos t ht_closed
    have htransport :
        D * deriv y t + deriv r t * y t =
          (D * deriv κ t + deriv r t * (κ t - 1 / r t)) + deriv r t * omitted (r t) := by
      rw [(hyD t ht).deriv]
      change D * (deriv κ t - deriv (radialExpansion D n) (r t) * deriv r t) +
        deriv r t * (κ t - radialExpansion D n (r t)) = _
      calc
        _ = D * deriv κ t + deriv r t *
            (κ t - (D * deriv (radialExpansion D n) (r t) + radialExpansion D n (r t))) := by ring
        _ = _ := by
          rw [radial_expansion_residual D n hrpos]
          dsimp only [omitted]
          ring
    have htail : omitted (r t) ≤ omitted r₀ :=
      div_le_div_of_nonneg_left hnum (pow_pos hr₀ _) (pow_le_pow_left₀ hr₀.le (hmin t ht_closed) _)
    have htail_nonneg : 0 ≤ omitted (r t) := div_nonneg hnum (pow_nonneg hrpos.le _)
    rw [htransport]
    calc
      _ ≤ |D * deriv κ t + deriv r t * (κ t - 1 / r t)| + |deriv r t * omitted (r t)| :=
        abs_add_le _ _
      _ ≤ deriv r t * E + deriv r t * omitted r₀ := by
        rw [abs_of_nonneg (mul_nonneg (hmono t ht) htail_nonneg)]
        exact add_le_add (hforcing t ht) (mul_le_mul_of_nonneg_left htail (hmono t ht))
      _ = _ := (mul_add _ _ _).symm
  exact abs_le_mul_exp_add_of_damping hab hD
    (add_nonneg hE (div_nonneg hnum (pow_nonneg hr₀.le _))) hr hy hrd hyd hy_bound

end NLW
