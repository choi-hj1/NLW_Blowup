module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FunProp

/-! # The radial interior vector field

The interior field and its scalar decay rate are smooth on a common open domain
containing the compact box of interior states.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The speed factor in the radial interior equations. -/
@[expose] noncomputable def interiorSpeed (v q w p : ℝ) : ℝ :=
  2 * p * (1 - q - v * w)

/-- The radial interior vector field in the coordinates `(v, q, w, p, t)`. -/
@[expose] noncomputable def interiorVectorField (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  let v := z.1
  let q := z.2.1
  let w := z.2.2.1
  let p := z.2.2.2.1
  let t := z.2.2.2.2
  let B := interiorSpeed v q w p
  (t * (1 - v) * B, t * q * B, w * (t * B - t ^ 2 * (2 + w * (1 - v))),
    4 * p ^ 2 * q * v * B / (1 + v) ^ 2, 0)

/-- The scalar decay rate in the coordinates `(v, q, w, p, t)`. -/
@[expose] noncomputable def interiorDecay (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -z.2.2.2.2 * interiorSpeed z.1 z.2.1 z.2.2.1 z.2.2.2.1

/-- The interior domain on which `1 + v` is positive. -/
@[expose] def interiorDomain : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {z | -1 < z.1}

/-- The closed coordinate box for the radial interior variables. -/
@[expose] noncomputable def interiorBox : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  Icc (0, 0, 0, 0, 0) (1, 1, 8, 1, 1)

/-- The radial interior domain is open. -/
theorem isOpen_interiorDomain : IsOpen interiorDomain :=
  isOpen_lt continuous_const continuous_fst

/-- The radial interior box is compact in the product topology. -/
theorem isCompact_interiorBox : IsCompact interiorBox := by
  simp only [interiorBox, Icc_prod_eq]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))

/-- Every state in the interior box lies in the interior domain. -/
theorem interiorBox_subset_domain : interiorBox ⊆ interiorDomain := by
  intro z hz
  have hv : 0 ≤ z.1 := hz.1.1
  exact (neg_lt_zero.mpr zero_lt_one).trans_le hv

/-- The radial interior vector field is smooth throughout the interior domain. -/
theorem contDiffOn_interiorVectorField : ContDiffOn ℝ ∞ interiorVectorField interiorDomain := by
  unfold interiorVectorField interiorSpeed
  dsimp only
  refine ContDiffOn.prodMk (by fun_prop) (ContDiffOn.prodMk (by fun_prop)
    (ContDiffOn.prodMk (by fun_prop) (ContDiffOn.prodMk ?_ (by fun_prop))))
  refine ContDiffOn.div (by fun_prop) (by fun_prop) ?_
  intro z hz
  have hv : -1 < z.1 := hz
  exact pow_ne_zero _ (neg_lt_iff_pos_add'.mp hv).ne'

/-- The scalar decay rate is smooth throughout the interior domain. -/
theorem contDiffOn_interiorDecay : ContDiffOn ℝ ∞ interiorDecay interiorDomain := by
  unfold interiorDecay interiorSpeed
  fun_prop

end NLW
