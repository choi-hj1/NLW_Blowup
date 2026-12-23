module

public import NLW.Scalar.BoxBootstrap
public import NLW.Scalar.BoxSwap

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Spatial differentiation of semilinear box sources

A source is a polynomial in the first spatial jet family plus terms linear in
the second spatial jet family with smooth coefficients. Its spatial derivatives
have the same form and represent the time derivatives of the second family.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

local notation "Coordinates" => Fin 4 → ℝ
local notation "JetFamily" => List (Fin 3) → Coordinates → ℝ

variable {Ω : Set Coordinates} {U V : JetFamily}

private theorem hasWeakPartialOn_of_smooth {a : Coordinates → ℝ}
    (ha : ContDiff ℝ ∞ a) (i : Fin 4) :
    HasWeakPartialOn Ω i a (boxPartial i a) := by
  refine ⟨ha.continuous.locallyIntegrable.locallyIntegrableOn Ω,
    (continuous_boxPartial ha i).locallyIntegrable.locallyIntegrableOn Ω, ?_⟩
  intro φ hφ hc _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single i 1)
    (((continuous_boxPartial ha i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((ha.continuous.mul (continuous_boxPartial hφ i)).integrable_of_hasCompactSupport
      (hasCompactSupport_boxPartial hc i).mul_left)
    ((ha.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ ↦ ha.differentiable (by simp) x) (fun x _ ↦ hφ.differentiable (by simp) x)

/-- A polynomial in the spatial jets of the first family with ambient smooth coefficients. -/
inductive BoxSpatialPolynomial (Ω : Set Coordinates) where
  /-- A smooth function of spacetime. -/
  | coeff (a : Coordinates → ℝ) (ha : ContDiff ℝ ∞ a)
  /-- A spatial jet of the first family. -/
  | u (s : List (Fin 3))
  /-- A sum of polynomials in the first family. -/
  | add (p q : BoxSpatialPolynomial Ω)
  /-- A product of polynomials in the first family. -/
  | mul (p q : BoxSpatialPolynomial Ω)

namespace BoxSpatialPolynomial

/-- Regard a polynomial in the first family as a polynomial in both families. -/
@[expose] def toJetPolynomial : BoxSpatialPolynomial Ω → BoxJetPolynomial Ω
  | .coeff a ha => .coeff a ha.contDiffOn
  | .u s => .u s
  | .add p q => .add p.toJetPolynomial q.toJetPolynomial
  | .mul p q => .mul p.toJetPolynomial q.toJetPolynomial

/-- Evaluate using the first family. -/
@[expose] def eval (p : BoxSpatialPolynomial Ω) (U : JetFamily) : Coordinates → ℝ :=
  p.toJetPolynomial.eval U 0

/-- Formally differentiate in spatial coordinate `i`, prepending it to each differentiated jet. -/
@[expose] noncomputable def spatialPartial (i : Fin 3) :
    BoxSpatialPolynomial Ω → BoxSpatialPolynomial Ω
  | .coeff a ha => .coeff (boxPartial i.succ a) (contDiff_boxPartial ha i.succ)
  | .u s => .u (i :: s)
  | .add p q => .add (p.spatialPartial i) (q.spatialPartial i)
  | .mul p q => .add (.mul (p.spatialPartial i) q) (.mul p (q.spatialPartial i))

/-- The value of a polynomial in the first family is independent of the second family. -/
theorem eval_toJetPolynomial (p : BoxSpatialPolynomial Ω) (U V : JetFamily) :
    p.toJetPolynomial.eval U V = p.eval U := by
  induction p with
  | coeff a ha => rfl
  | u s => rfl
  | add p q hp hq =>
    change p.toJetPolynomial.eval U V + q.toJetPolynomial.eval U V = p.eval U + q.eval U
    rw [hp, hq]
  | mul p q hp hq =>
    change p.toJetPolynomial.eval U V * q.toJetPolynomial.eval U V = p.eval U * q.eval U
    rw [hp, hq]

/-- Evaluation in a continuous first family gives a continuous function on the domain. -/
theorem continuousOn_eval (p : BoxSpatialPolynomial Ω)
    (hU : ∀ s, ContinuousOn (U s) Ω) : ContinuousOn (p.eval U) Ω := by
  induction p with
  | coeff a ha => exact ha.continuous.continuousOn
  | u s => exact hU s
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

/-- Spatial differentiation of the first-family polynomial follows its formal
derivative, given the weak product rule for continuous factors and partials. -/
theorem hasWeakPartialOn_eval (p : BoxSpatialPolynomial Ω) (i : Fin 3)
    (hU : ∀ s, ContinuousOn (U s) Ω)
    (hUs : ∀ j : Fin 3, ∀ s, HasWeakPartialOn Ω j.succ (U s) (U (j :: s)))
    (hMul : ∀ {f g df dg : Coordinates → ℝ},
      ContinuousOn f Ω → ContinuousOn g Ω → ContinuousOn df Ω → ContinuousOn dg Ω →
      HasWeakPartialOn Ω i.succ f df → HasWeakPartialOn Ω i.succ g dg →
      HasWeakPartialOn Ω i.succ (f * g) (df * g + f * dg)) :
    HasWeakPartialOn Ω i.succ (p.eval U) ((p.spatialPartial i).eval U) := by
  induction p with
  | coeff a ha => exact hasWeakPartialOn_of_smooth ha i.succ
  | u s => exact hUs i s
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq =>
    exact hMul (p.continuousOn_eval hU) (q.continuousOn_eval hU)
      ((p.spatialPartial i).continuousOn_eval hU) ((q.spatialPartial i).continuousOn_eval hU)
      hp hq

end BoxSpatialPolynomial

/-- A polynomial in the first spatial jet family plus a linear expression in
the second spatial jet family with smooth coefficients. -/
inductive BoxSemilinearPolynomial (Ω : Set Coordinates) where
  /-- A polynomial independent of the second family. -/
  | base (p : BoxSpatialPolynomial Ω)
  /-- A spatial jet of the second family. -/
  | v (s : List (Fin 3))
  /-- A sum of semilinear expressions. -/
  | add (p q : BoxSemilinearPolynomial Ω)
  /-- Multiplication by an ambient smooth coefficient. -/
  | scale (a : Coordinates → ℝ) (ha : ContDiff ℝ ∞ a) (p : BoxSemilinearPolynomial Ω)

namespace BoxSemilinearPolynomial

/-- Translate a semilinear source to the polynomial language of the bootstrap. -/
@[expose] def toJetPolynomial : BoxSemilinearPolynomial Ω → BoxJetPolynomial Ω
  | .base p => p.toJetPolynomial
  | .v s => .v s
  | .add p q => .add p.toJetPolynomial q.toJetPolynomial
  | .scale a ha p => .mul (.coeff a ha.contDiffOn) p.toJetPolynomial

/-- Evaluate the semilinear source in the two spatial jet families. -/
@[expose] def eval (p : BoxSemilinearPolynomial Ω) (U V : JetFamily) : Coordinates → ℝ :=
  p.toJetPolynomial.eval U V

/-- Evaluate the base constructor using the first family alone. -/
@[simp] theorem eval_base (p : BoxSpatialPolynomial Ω) (U V : JetFamily) :
    (base p).eval U V = p.eval U :=
  p.eval_toJetPolynomial U V

/-- Formally differentiate a source, using the coefficient product rule in the linear terms. -/
@[expose] noncomputable def spatialPartial (i : Fin 3) :
    BoxSemilinearPolynomial Ω → BoxSemilinearPolynomial Ω
  | .base p => .base (p.spatialPartial i)
  | .v s => .v (i :: s)
  | .add p q => .add (p.spatialPartial i) (q.spatialPartial i)
  | .scale a ha p =>
    .add (.scale a ha (p.spatialPartial i))
      (.scale (boxPartial i.succ a) (contDiff_boxPartial ha i.succ) p)

/-- Apply an ordered word of spatial derivatives, with the head acting outermost. -/
@[expose] noncomputable def spatialWord (p : BoxSemilinearPolynomial Ω) :
    List (Fin 3) → BoxSemilinearPolynomial Ω
  | [] => p
  | i :: s => (p.spatialWord s).spatialPartial i

/-- The weak partial of a semilinear source is its formal partial evaluated in the same
families. The second family enters through its weak spatial jet identities. -/
theorem hasWeakPartialOn_eval (p : BoxSemilinearPolynomial Ω) (i : Fin 3)
    (hU : ∀ s, ContinuousOn (U s) Ω)
    (hUs : ∀ j : Fin 3, ∀ s, HasWeakPartialOn Ω j.succ (U s) (U (j :: s)))
    (hVs : ∀ j : Fin 3, ∀ s, HasWeakPartialOn Ω j.succ (V s) (V (j :: s)))
    (hMul : ∀ {f g df dg : Coordinates → ℝ},
      ContinuousOn f Ω → ContinuousOn g Ω → ContinuousOn df Ω → ContinuousOn dg Ω →
      HasWeakPartialOn Ω i.succ f df → HasWeakPartialOn Ω i.succ g dg →
      HasWeakPartialOn Ω i.succ (f * g) (df * g + f * dg)) :
    HasWeakPartialOn Ω i.succ (p.eval U V) ((p.spatialPartial i).eval U V) := by
  induction p with
  | base p =>
    change HasWeakPartialOn Ω i.succ ((base p).eval U V) ((base (p.spatialPartial i)).eval U V)
    rw [eval_base, eval_base]
    exact p.hasWeakPartialOn_eval i hU hUs hMul
  | v s => exact hVs i s
  | add p q hp hq => exact hp.add hq
  | scale a ha p hp => exact hp.mul_smooth ha

/-- The time equation for the empty jet propagates to each spatial jet of the second family.
The source is the evaluation of the corresponding differentiated bootstrap polynomial. -/
theorem hasWeakPartialOn_time_spatial_word (p : BoxSemilinearPolynomial Ω)
    (hU : ∀ s, ContinuousOn (U s) Ω)
    (hUs : ∀ i : Fin 3, ∀ s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ i : Fin 3, ∀ s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hMul : ∀ (i : Fin 3) {f g df dg : Coordinates → ℝ},
      ContinuousOn f Ω → ContinuousOn g Ω → ContinuousOn df Ω → ContinuousOn dg Ω →
      HasWeakPartialOn Ω i.succ f df → HasWeakPartialOn Ω i.succ g dg →
      HasWeakPartialOn Ω i.succ (f * g) (df * g + f * dg))
    (hTime : HasWeakPartialOn Ω 0 (V []) (p.eval U V)) (s : List (Fin 3)) :
    HasWeakPartialOn Ω 0 (V s) (((p.spatialWord s).toJetPolynomial).eval U V) := by
  induction s with
  | nil => exact hTime
  | cons i s ih =>
    exact ih.swap (hVs i s) ((p.spatialWord s).hasWeakPartialOn_eval i hU hUs hVs (hMul i))

/-- For continuous jet families the undifferentiated time equations suffice to invoke
the box bootstrap. The classical second time derivative uses the formal spatial source. -/
theorem contDiffOn_infty_and_time_partials (p : BoxSemilinearPolynomial Ω)
    (hΩ : IsOpen Ω) (hU : ∀ s, ContinuousOn (U s) Ω) (hV : ∀ s, ContinuousOn (V s) Ω)
    (hUs : ∀ i : Fin 3, ∀ s, HasWeakPartialOn Ω i.succ (U s) (U (i :: s)))
    (hVs : ∀ i : Fin 3, ∀ s, HasWeakPartialOn Ω i.succ (V s) (V (i :: s)))
    (hMul : ∀ (i : Fin 3) {f g df dg : Coordinates → ℝ},
      ContinuousOn f Ω → ContinuousOn g Ω → ContinuousOn df Ω → ContinuousOn dg Ω →
      HasWeakPartialOn Ω i.succ f df → HasWeakPartialOn Ω i.succ g dg →
      HasWeakPartialOn Ω i.succ (f * g) (df * g + f * dg))
    (hTimeU : HasWeakPartialOn Ω 0 (U []) (V []))
    (hTimeV : HasWeakPartialOn Ω 0 (V []) (p.eval U V)) (s : List (Fin 3)) :
    ContDiffOn ℝ ∞ (U s) Ω ∧ ContDiffOn ℝ ∞ (V s) Ω ∧
      EqOn (boxPartial 0 (U s)) (V s) Ω ∧
      EqOn (boxPartial 0 (boxPartial 0 (U s))) ((p.spatialWord s).eval U V) Ω :=
  contDiffOn_infty_and_time_partials_of_box_semilinear hΩ hU hV
    (fun s i ↦ hUs i s) (fun s i ↦ hVs i s)
    (NLW.hasWeakPartialOn_time_spatial_word hUs hVs hTimeU)
    (p.hasWeakPartialOn_time_spatial_word hU hUs hVs hMul hTimeV)
    (fun t ↦ ⟨(p.spatialWord t).toJetPolynomial, fun _ _ ↦ rfl⟩) s

end BoxSemilinearPolynomial

end NLW
