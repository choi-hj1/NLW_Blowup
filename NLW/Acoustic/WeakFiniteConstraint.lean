module

public import NLW.Acoustic.FiniteConstraint
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Characteristics of the finite-graph constraint

The scalar displacement defines trajectories along the fixed angular direction.
They descend to the two-angle torus, where the Duhamel formula uses the inverse
trajectory to select the initial angle. The sphere coordinate is a passive parameter.
On the lift, differentiating the displacement along the angular direction gives
the affine line Jacobian and the homogeneous line estimate.
-/

public section

open Set
open scoped NNReal

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a T η : ℝ} {d : E} {b : ℝ × E → ℝ} {B L : ℝ≥0}

/-- Coefficient regularity and uniform speed and directional derivative bounds on the slab. -/
structure FiniteConstraintCoefficient (a T : ℝ) (d : E) (b : ℝ × E → ℝ)
    (B L : ℝ≥0) : Prop where
  differentiable : ∀ s ∈ Icc a T, ∀ x, DifferentiableAt ℝ b (s, x)
  norm_le : ∀ s ∈ Icc a T, ∀ x, ‖b (s, x)‖ ≤ B
  directional_norm_le : ∀ s ∈ Icc a T, ∀ x, ‖fderiv ℝ b (s, x) (0, d)‖ ≤ L

variable (h : FiniteConstraintCoefficient a T d b B L)
include h

private theorem finite_constraint_speed_lipschitz (x : E) {s : ℝ} (hs : s ∈ Icc a T) :
    LipschitzWith (‖η‖₊ * L) (fun q : ℝ => η * b (s, x + q • d)) := by
  have hder (q : ℝ) : HasDerivAt (fun u : ℝ => η * b (s, x + u • d))
      (η * fderiv ℝ b (s, x + q • d) (0, d)) q := by
    have hspace := ((hasDerivAt_id' q).smul_const d).const_add x
    rw [one_smul] at hspace
    have hline : HasDerivAt (fun u : ℝ => (s, x + u • d)) (0, d) q :=
      (hasDerivAt_const q s).prodMk hspace
    exact ((h.differentiable s hs _).hasFDerivAt.comp_hasDerivAt q
      hline).const_mul η
  apply lipschitzWith_of_nnNorm_deriv_le (fun q => (hder q).differentiableAt)
  intro q
  rw [(hder q).deriv]
  change ‖η * fderiv ℝ b (s, x + q • d) (0, d)‖ ≤ ‖η‖ * L
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.directional_norm_le s hs _) (norm_nonneg η)

/-- A scalar displacement on the slab can be anchored at any time in the slab. -/
theorem exists_finite_constraint_displacement (r : Icc a T) (x : E) :
    ∃ γ : ℝ → ℝ, γ r = 0 ∧ ∀ s ∈ Icc a T,
      HasDerivWithinAt γ (η * b (s, x + γ s • d)) (Icc a T) s := by
  obtain ⟨leftPath, hleftStart, hleftPath⟩ := exists_finite_constraint_characteristic (η := η) r.2.1 d x b
    (fun s hs => h.differentiable s ⟨hs.1, hs.2.trans r.2.2⟩)
    (fun s hs => h.norm_le s ⟨hs.1, hs.2.trans r.2.2⟩)
    (fun s hs => h.directional_norm_le s ⟨hs.1, hs.2.trans r.2.2⟩)
  let rev : ℝ × E → ℝ × E := fun q => (-q.1, q.2)
  have href (q : ℝ × E) : HasFDerivAt rev
      ((-(ContinuousLinearMap.fst ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E)) q := by
    exact ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.neg).prodMk
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have hrev {s : ℝ} (hs : s ∈ Icc (-T) (-(r : ℝ))) : -s ∈ Icc a T :=
    ⟨r.2.1.trans (le_neg.mp hs.2), neg_le.mp hs.1⟩
  obtain ⟨rightPath, hrightStart, hrightPath⟩ := exists_finite_constraint_characteristic
    (η := -η) (neg_le_neg r.2.2) d x (b ∘ rev)
    (fun s hs y => ((h.differentiable (-s) (hrev hs) y).hasFDerivAt.comp (s, y)
      (href (s, y))).differentiableAt)
    (fun s hs y => h.norm_le (-s) (hrev hs) y)
    (fun s hs y => by
      have hc := ((h.differentiable (-s) (hrev hs) y).hasFDerivAt.comp (s, y)
        (href (s, y))).fderiv
      rw [hc]
      simpa [rev] using h.directional_norm_le (-s) (hrev hs) y)
  let γ : ℝ → ℝ := fun s => if s ≤ r then leftPath s else rightPath (-s)
  have heLeft : EqOn leftPath γ (Icc a (r : ℝ)) := fun s hs => (ite_eq_left hs.2).symm
  have heRight : EqOn (fun s => rightPath (-s)) γ (Icc (r : ℝ) T) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with he | hslt
    · subst s
      simp only [γ, le_refl, ite_true, hleftStart, hrightStart]
    · exact (ite_eq_right hslt.not_ge).symm
  refine ⟨γ, (heLeft ⟨r.2.1, le_rfl⟩).symm.trans hleftStart, ?_⟩
  have hdLeft (s : ℝ) (hs : s ∈ Icc a (r : ℝ)) :
      HasDerivWithinAt γ (η * b (s, x + γ s • d)) (Icc a (r : ℝ)) s := by
    rw [← heLeft hs]
    exact (hleftPath s hs).congr (fun q hq => (heLeft hq).symm) (heLeft hs).symm
  have hdRight (s : ℝ) (hs : s ∈ Icc (r : ℝ) T) :
      HasDerivWithinAt γ (η * b (s, x + γ s • d)) (Icc (r : ℝ) T) s := by
    have hs' : -s ∈ Icc (-T) (-(r : ℝ)) := ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
    have hn : MapsTo (fun u : ℝ => -u) (Icc (r : ℝ) T) (Icc (-T) (-(r : ℝ))) :=
      fun _ hu => ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
    have hc := (hrightPath (-s) hs').scomp s (hasDerivAt_neg s).hasDerivWithinAt hn
    rw [← heRight hs]
    apply HasDerivWithinAt.congr _ (fun q hq => (heRight hq).symm) (heRight hs).symm
    simpa [Function.comp_def, rev] using hc
  intro s hs
  rcases lt_trichotomy s (r : ℝ) with hsr | rfl | hrs
  · apply (hdLeft s ⟨hs.1, hsr.le⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (r : ℝ), Iio_mem_nhds hsr, fun y hy => ⟨hy.2.1, hy.1.le⟩⟩
  · have he := Icc_union_Icc_eq_Icc r.2.1 r.2.2
    exact Eq.mp (congrArg (fun S => HasDerivWithinAt γ (η * b (r, x + γ r • d)) S r) he)
      ((hdLeft r ⟨r.2.1, le_rfl⟩).union (hdRight r ⟨le_rfl, r.2.2⟩))
  · apply (hdRight s ⟨hrs.le, hs.2⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (r : ℝ), Ioi_mem_nhds hrs, fun y hy => ⟨hy.1.le, hy.2.2⟩⟩

/-- Scalar trajectories that meet at a time in the slab agree throughout the slab. -/
theorem finite_constraint_displacement_eqOn (r : Icc a T) (x : E) {γ δ : ℝ → ℝ}
    (hγ : ∀ s ∈ Icc a T,
      HasDerivWithinAt γ (η * b (s, x + γ s • d)) (Icc a T) s)
    (hδ : ∀ s ∈ Icc a T,
      HasDerivWithinAt δ (η * b (s, x + δ s • d)) (Icc a T) s)
    (hr : γ r = δ r) : EqOn γ δ (Icc a T) := by
  have lip (s : ℝ) (hs : s ∈ Icc a T) :=
    (finite_constraint_speed_lipschitz (η := η) h x hs).lipschitzOnWith (s := univ)
  have left : Icc a (r : ℝ) ⊆ Icc a T := Icc_subset_Icc_right r.2.2
  have right : Icc (r : ℝ) T ⊆ Icc a T := Icc_subset_Icc_left r.2.1
  rw [← Icc_union_Icc_eq_Icc r.2.1 r.2.2]
  apply EqOn.union
  · exact ODE_solution_unique_of_mem_Icc_left
      (fun s hs => lip s (left (mem_Icc_of_Ioc hs)))
      (fun s hs => (hγ s (left hs)).continuousWithinAt.mono left)
      (fun s hs => ((hγ s (left (mem_Icc_of_Ioc hs))).mono left).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ => mem_univ _)
      (fun s hs => (hδ s (left hs)).continuousWithinAt.mono left)
      (fun s hs => ((hδ s (left (mem_Icc_of_Ioc hs))).mono left).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ => mem_univ _) hr
  · exact ODE_solution_unique_of_mem_Icc_right
      (fun s hs => lip s (right (mem_Icc_of_Ico hs)))
      (fun s hs => (hγ s (right hs)).continuousWithinAt.mono right)
      (fun s hs => ((hγ s (right (mem_Icc_of_Ico hs))).mono right).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _)
      (fun s hs => (hδ s (right hs)).continuousWithinAt.mono right)
      (fun s hs => ((hδ s (right (mem_Icc_of_Ico hs))).mono right).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) hr


/-- The scalar displacement from `x` anchored at time `r`. -/
noncomputable def finiteConstraintDisplacement (η : ℝ) (r : Icc a T) (x : E) : ℝ → ℝ :=
  (exists_finite_constraint_displacement (η := η) h r x).choose

/-- The displacement vanishes at its anchor. -/
theorem finite_constraint_displacement_self (r : Icc a T) (x : E) :
    finiteConstraintDisplacement h η r x r = 0 :=
  (exists_finite_constraint_displacement (η := η) h r x).choose_spec.1

/-- The displacement solves the scalar characteristic ODE. -/
theorem hasDerivWithinAt_finiteConstraintDisplacement (r : Icc a T) (x : E)
    {s : ℝ} (hs : s ∈ Icc a T) :
    HasDerivWithinAt (finiteConstraintDisplacement h η r x)
      (η * b (s, x + finiteConstraintDisplacement h η r x s • d)) (Icc a T) s :=
  (exists_finite_constraint_displacement (η := η) h r x).choose_spec.2 s hs

/-- The characteristic at time `s` through `x` at time `r`, in lifted coordinates. -/
@[expose] noncomputable def finiteConstraintFlow (η : ℝ) (r : Icc a T) (s : ℝ) (x : E) : E :=
  x + finiteConstraintDisplacement h η r x s • d

/-- At the initial time the lifted flow is the identity. -/
@[simp] theorem finite_constraint_flow_self (r : Icc a T) (x : E) :
    finiteConstraintFlow h η r r x = x := by
  rw [finiteConstraintFlow, finite_constraint_displacement_self, zero_smul, add_zero]

/-- The lifted flow solves the vector characteristic ODE. -/
theorem hasDerivWithinAt_finiteConstraintFlow (r : Icc a T) (x : E)
    {s : ℝ} (hs : s ∈ Icc a T) :
    HasDerivWithinAt (fun q => finiteConstraintFlow h η r q x)
      ((η * b (s, finiteConstraintFlow h η r s x)) • d) (Icc a T) s :=
  ((hasDerivWithinAt_finiteConstraintDisplacement (η := η) h r x hs).smul_const d).const_add x

/-- Reanchoring a characteristic gives the composition rule on the whole slab. -/
theorem finite_constraint_flow_comp (r s t : Icc a T) (x : E) :
    finiteConstraintFlow h η s t (finiteConstraintFlow h η r s x) =
      finiteConstraintFlow h η r t x := by
  let γ := finiteConstraintDisplacement h η r x
  let y := finiteConstraintFlow h η r s x
  let δ := finiteConstraintDisplacement h η s y
  have hy (q : ℝ) : x + (γ s + δ q) • d = y + δ q • d := by
    rw [add_smul, ← add_assoc]
    rfl
  have hδ (q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt (fun v => γ s + δ v)
        (η * b (q, x + (γ s + δ q) • d)) (Icc a T) q := by
    rw [hy]
    exact (hasDerivWithinAt_finiteConstraintDisplacement (η := η) h s y hq).const_add (γ s)
  have he : γ s = γ s + δ s := by
    dsimp only [δ]
    rw [finite_constraint_displacement_self, add_zero]
  have heq := finite_constraint_displacement_eqOn (η := η) h s x
    (fun q hq => hasDerivWithinAt_finiteConstraintDisplacement h r x hq) hδ he t.2
  change y + δ t • d = x + γ t • d
  change γ t = γ s + δ t at heq
  rw [← hy, heq]

/-- The lifted forward map and reverse map are inverse bijections. -/
@[expose] noncomputable def finiteConstraintFlowEquiv (η : ℝ) (r s : Icc a T) : E ≃ E where
  toFun := finiteConstraintFlow h η r s
  invFun := finiteConstraintFlow h η s r
  left_inv x := (finite_constraint_flow_comp h r s r x).trans (finite_constraint_flow_self h r x)
  right_inv x := (finite_constraint_flow_comp h s r s x).trans (finite_constraint_flow_self h s x)

/-- Every translation symmetry of the coefficient is a translation symmetry of the flow. -/
theorem finite_constraint_flow_add_of_period (r s : Icc a T) (x p : E)
    (hp : ∀ q ∈ Icc a T, ∀ y, b (q, y + p) = b (q, y)) :
    finiteConstraintFlow h η r s (x + p) = finiteConstraintFlow h η r s x + p := by
  let γ := finiteConstraintDisplacement h η r x
  have hγ (q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt γ (η * b (q, x + p + γ q • d)) (Icc a T) q := by
    rw [add_right_comm x p, hp q hq]
    exact hasDerivWithinAt_finiteConstraintDisplacement h r x hq
  have heq := finite_constraint_displacement_eqOn (η := η) h r (x + p) hγ
    (fun q hq => hasDerivWithinAt_finiteConstraintDisplacement h r (x + p) hq)
    ((finite_constraint_displacement_self (η := η) h r x).trans
      (finite_constraint_displacement_self (η := η) h r (x + p)).symm) s.2
  change x + p + finiteConstraintDisplacement h η r (x + p) s • d = x + γ s • d + p
  rw [← heq, add_right_comm x p]


section Torus

omit [NormedAddCommGroup E] [NormedSpace ℝ E] h

/-- Projection from the angular lift to the two period-`P` angles. -/
@[expose] def finiteConstraintTorusQuotient (P : ℝ) (x : ℝ × ℝ) :
    AddCircle P × AddCircle P := (x.1, x.2)

/-- Every pair of angles has a real representative. -/
theorem finite_constraint_torus_quotient_surjective (P : ℝ) :
    Function.Surjective (finiteConstraintTorusQuotient P) := by
  intro θ
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective θ.1
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective θ.2
  exact ⟨(u, v), Prod.ext hu hv⟩

/-- The characteristic descends through the two angle quotients. -/
noncomputable def finiteConstraintTorusFlow {P : ℝ} (β : ℝ × (AddCircle P × AddCircle P) → ℝ)
    {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (η : ℝ) (r s : Icc a T) (θ : AddCircle P × AddCircle P) : AddCircle P × AddCircle P :=
  finiteConstraintTorusQuotient P
    (finiteConstraintFlow hc η r s ((finite_constraint_torus_quotient_surjective P θ).choose))

/-- The quotient flow agrees with the lifted characteristic on every representative. -/
theorem finite_constraint_torus_flow_quotient {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (r s : Icc a T) (x : ℝ × ℝ) :
    finiteConstraintTorusFlow β hc η r s (finiteConstraintTorusQuotient P x) =
      finiteConstraintTorusQuotient P (finiteConstraintFlow hc η r s x) := by
  let y := (finite_constraint_torus_quotient_surjective P (finiteConstraintTorusQuotient P x)).choose
  have hy : finiteConstraintTorusQuotient P y = finiteConstraintTorusQuotient P x :=
    (finite_constraint_torus_quotient_surjective P _).choose_spec
  have hadd (u w : ℝ × ℝ) :
      finiteConstraintTorusQuotient P (u + w) =
        finiteConstraintTorusQuotient P u + finiteConstraintTorusQuotient P w :=
    Prod.ext (AddCircle.coe_add P u.1 w.1) (AddCircle.coe_add P u.2 w.2)
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hp : finiteConstraintTorusQuotient P (y - x) = 0 := by
    have he := hadd x (y - x)
    rw [hxy, hy] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hper (q : ℝ) (_ : q ∈ Icc a T) (w : ℝ × ℝ) :
      β (q, finiteConstraintTorusQuotient P (w + (y - x))) =
        β (q, finiteConstraintTorusQuotient P w) := by
    rw [hadd, hp, add_zero]
  have he := finite_constraint_flow_add_of_period (η := η) hc r s x (y - x) hper
  rw [hxy] at he
  change finiteConstraintTorusQuotient P (finiteConstraintFlow hc η r s y) = _
  rw [he, hadd, hp, add_zero]

/-- Reanchoring commutes with projection to the two-angle torus. -/
theorem finite_constraint_torus_flow_comp {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (r q s : Icc a T) (θ : AddCircle P × AddCircle P) :
    finiteConstraintTorusFlow β hc η q s (finiteConstraintTorusFlow β hc η r q θ) =
      finiteConstraintTorusFlow β hc η r s θ := by
  obtain ⟨x, rfl⟩ := finite_constraint_torus_quotient_surjective P θ
  rw [finite_constraint_torus_flow_quotient, finite_constraint_torus_flow_quotient,
    finite_constraint_torus_flow_quotient, finite_constraint_flow_comp]

/-- The characteristic forward and inverse maps on the two-angle torus. -/
noncomputable def finiteConstraintTorusFlowEquiv {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (η : ℝ) (r s : Icc a T) : (AddCircle P × AddCircle P) ≃ (AddCircle P × AddCircle P) where
  toFun := finiteConstraintTorusFlow β hc η r s
  invFun := finiteConstraintTorusFlow β hc η s r
  left_inv θ := by
    obtain ⟨x, rfl⟩ := finite_constraint_torus_quotient_surjective P θ
    rw [finite_constraint_torus_flow_quotient, finite_constraint_torus_flow_quotient,
      finite_constraint_flow_comp, finite_constraint_flow_self]
  right_inv θ := by
    obtain ⟨x, rfl⟩ := finite_constraint_torus_quotient_surjective P θ
    rw [finite_constraint_torus_flow_quotient, finite_constraint_torus_flow_quotient,
      finite_constraint_flow_comp, finite_constraint_flow_self]


/-- A test on the two-angle torus transported backward from its terminal value. -/
@[expose] noncomputable def finiteConstraintTorusBackwardTest {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (η : ℝ) (s : Icc a T) (φ : AddCircle P × AddCircle P → ℝ)
    (r : Icc a T) (θ : AddCircle P × AddCircle P) : ℝ :=
  φ (finiteConstraintTorusFlow β hc η r s θ)

/-- A torus terminal test propagated backward is constant along the characteristic. -/
theorem finite_constraint_torus_backward_test_flow {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (r q s : Icc a T) (φ : AddCircle P × AddCircle P → ℝ) (θ : AddCircle P × AddCircle P) :
    finiteConstraintTorusBackwardTest β hc η s φ q (finiteConstraintTorusFlow β hc η r q θ) =
      finiteConstraintTorusBackwardTest β hc η s φ r θ :=
  congrArg φ (finite_constraint_torus_flow_comp β hc r q s θ)

end Torus

open MeasureTheory in
omit h in
private theorem hasDerivWithinAt_integral_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a T)) (r : Icc a T) {s : ℝ} (hs : s ∈ Icc a T) :
    HasDerivWithinAt (fun t => ∫ q in (r : ℝ)..t, g q) (g s) (Icc a T) s := by
  let : Fact (s ∈ Icc a T) := ⟨hs⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right (t := Icc a T)
  · exact (hg.mono (uIcc_subset_Icc r.2 hs)).intervalIntegrable
  · exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
  · exact hg s hs

/-- The exponential integrating factor along the characteristic starting at `(r,x)`. -/
@[expose] noncomputable def finiteConstraintJacobian (η : ℝ) (r : Icc a T) (x : E) (s : ℝ) : ℝ :=
  Real.exp (∫ q in (r : ℝ)..s, η * fderiv ℝ b (q, finiteConstraintFlow h η r q x) (0, d))

/-- The initial integrating factor is one. -/
@[simp] theorem finite_constraint_jacobian_self (r : Icc a T) (x : E) :
    finiteConstraintJacobian h η r x r = 1 := by
  rw [finiteConstraintJacobian, intervalIntegral.integral_same, Real.exp_zero]

/-- The integrating factor is strictly positive. -/
theorem finite_constraint_jacobian_pos (r : Icc a T) (x : E) (s : ℝ) :
    0 < finiteConstraintJacobian h η r x s := Real.exp_pos _

/-- The integrating factor satisfies its scalar linear evolution equation. -/
theorem hasDerivWithinAt_finiteConstraintJacobian
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r : Icc a T) (x : E) {s : ℝ} (hs : s ∈ Icc a T) :
    HasDerivWithinAt (finiteConstraintJacobian h η r x)
      (η * fderiv ℝ b (s, finiteConstraintFlow h η r s x) (0, d) *
        finiteConstraintJacobian h η r x s) (Icc a T) s := by
  have hpath : ContinuousOn (fun q => finiteConstraintFlow h η r q x) (Icc a T) :=
    fun _ hq => (hasDerivWithinAt_finiteConstraintFlow (η := η) h r x hq).continuousWithinAt
  have hmap : MapsTo (fun q => (q, finiteConstraintFlow h η r q x))
      (Icc a T) ((Icc a T) ×ˢ (univ : Set E)) := fun _ hq => ⟨hq, mem_univ _⟩
  have hcomp : ContinuousOn
      (fun q => η * fderiv ℝ b (q, finiteConstraintFlow h η r q x) (0, d)) (Icc a T) :=
    continuousOn_const.mul (hc.comp (continuousOn_id.prodMk hpath) hmap)
  unfold finiteConstraintJacobian
  convert (hasDerivWithinAt_integral_Icc hcomp r hs).exp using 1
  ring

/-- The inverse square-root weight grows at rate at most half the divergence bound. -/
theorem finite_constraint_inv_sqrt_jacobian_le (r s : Icc a T) (x : E) (hrs : (r : ℝ) ≤ s) :
    (Real.sqrt (finiteConstraintJacobian h η r x s))⁻¹ ≤
      Real.exp (‖η‖ * L / 2 * ((s : ℝ) - r)) := by
  rw [finiteConstraintJacobian, ← Real.exp_half, ← Real.exp_neg, Real.exp_le_exp]
  have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (r : ℝ)) (b := (s : ℝ)) (C := ‖η‖ * L)
    (f := fun q => η * fderiv ℝ b (q, finiteConstraintFlow h η r q x) (0, d)) (fun q hq => by
      rw [uIoc_of_le hrs] at hq
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h.directional_norm_le q
        ⟨r.2.1.trans hq.1.le, hq.2.trans s.2.2⟩ _) (norm_nonneg η))
  rw [abs_of_nonneg (sub_nonneg.mpr hrs), Real.norm_eq_abs] at hbnd
  have hl := (abs_le.mp hbnd).1
  linarith

/-- Duhamel's expression along one lifted characteristic, with initial value `g x`. -/
@[expose] noncomputable def finiteConstraintAlong (η : ℝ) (r : Icc a T)
    (g : E → ℝ) (f : ℝ × E → ℝ) (x : E) (s : ℝ) : ℝ :=
  (g x + ∫ q in (r : ℝ)..s, finiteConstraintJacobian h η r x q *
    f (q, finiteConstraintFlow h η r q x)) / finiteConstraintJacobian h η r x s

/-- The Eulerian Duhamel expression uses the inverse characteristic to select its initial point. -/
@[expose] noncomputable def finiteConstraintSolution (η : ℝ) (r s : Icc a T)
    (g : E → ℝ) (f : ℝ × E → ℝ) (x : E) : ℝ :=
  finiteConstraintAlong h η r g f (finiteConstraintFlow h η s r x) s

/-- Pulling the Eulerian formula back by the forward characteristic gives the scalar formula. -/
theorem finite_constraint_solution_flow (r s : Icc a T) (g : E → ℝ) (f : ℝ × E → ℝ) (x : E) :
    finiteConstraintSolution h η r s g f (finiteConstraintFlow h η r s x) =
      finiteConstraintAlong h η r g f x s := by
  rw [finiteConstraintSolution, finite_constraint_flow_comp, finite_constraint_flow_self]

/-- The Eulerian expression attains the prescribed initial data. -/
@[simp] theorem finite_constraint_solution_self (r : Icc a T)
    (g : E → ℝ) (f : ℝ × E → ℝ) (x : E) :
    finiteConstraintSolution h η r r g f x = g x := by
  simp only [finiteConstraintSolution, finiteConstraintAlong, finite_constraint_flow_self,
    finite_constraint_jacobian_self, intervalIntegral.integral_same, add_zero, div_one]

/-- The homogeneous evolution preserves zero initial data. -/
@[simp] theorem finite_constraint_solution_zero (r s : Icc a T) (x : E) :
    finiteConstraintSolution h η r s 0 0 x = 0 := by
  simp only [finiteConstraintSolution, finiteConstraintAlong, Pi.zero_apply, mul_zero,
    intervalIntegral.integral_zero, add_zero, zero_div]

/-- Duhamel's expression solves the forced scalar equation on each characteristic. -/
theorem hasDerivWithinAt_finiteConstraintAlong
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r : Icc a T) (g : E → ℝ) (f : ℝ × E → ℝ)
    (hf : ContinuousOn f ((Icc a T) ×ˢ (univ : Set E)))
    (x : E) {s : ℝ} (hs : s ∈ Icc a T) :
    HasDerivWithinAt (finiteConstraintAlong h η r g f x)
      (f (s, finiteConstraintFlow h η r s x) -
        η * fderiv ℝ b (s, finiteConstraintFlow h η r s x) (0, d) *
          finiteConstraintAlong h η r g f x s) (Icc a T) s := by
  have hj (q : ℝ) (hq : q ∈ Icc a T) :=
    hasDerivWithinAt_finiteConstraintJacobian (η := η) h hc r x hq
  have hpath : ContinuousOn (fun q => finiteConstraintFlow h η r q x) (Icc a T) :=
    fun _ hq => (hasDerivWithinAt_finiteConstraintFlow (η := η) h r x hq).continuousWithinAt
  have hmap : MapsTo (fun q => (q, finiteConstraintFlow h η r q x))
      (Icc a T) ((Icc a T) ×ˢ (univ : Set E)) := fun _ hq => ⟨hq, mem_univ _⟩
  have hcont : ContinuousOn (finiteConstraintJacobian h η r x) (Icc a T) :=
    fun q hq => (hj q hq).continuousWithinAt
  have hsource : ContinuousOn (fun q => finiteConstraintJacobian h η r x q *
      f (q, finiteConstraintFlow h η r q x)) (Icc a T) :=
    hcont.mul (hf.comp (continuousOn_id.prodMk hpath) hmap)
  have hden := (finite_constraint_jacobian_pos (η := η) h r x s).ne'
  have hquot := ((hasDerivWithinAt_integral_Icc hsource r hs).const_add (g x)).div
    (hj s hs) hden
  apply hquot.congr_deriv
  unfold finiteConstraintAlong
  field_simp


omit h in
private theorem eq_mul_exp_of_hasDerivWithinAt_mul {C W : ℝ → ℝ}
    (hC : ContinuousOn C (Icc a T)) (r : Icc a T) {s : ℝ} (hs : s ∈ Icc (r : ℝ) T)
    (hW : ∀ q ∈ Icc a T, HasDerivWithinAt W (C q * W q) (Icc a T) q) :
    W s = W r * Real.exp (∫ q in (r : ℝ)..s, C q) := by
  let V : ℝ → ℝ := fun t => W t * Real.exp (-(∫ q in (r : ℝ)..t, C q))
  have hd (q : ℝ) (hq : q ∈ Icc a T) : HasDerivWithinAt V 0 (Icc a T) q := by
    have hp := (hW q hq).mul ((hasDerivWithinAt_integral_Icc hC r hq).neg.exp)
    apply hp.congr_deriv
    ring
  have hsub : Icc (r : ℝ) T ⊆ Icc a T := Icc_subset_Icc_left r.2.1
  have he := constant_of_has_deriv_right_zero
    (fun q hq => ((hd q (hsub hq)).mono hsub).continuousWithinAt)
    (fun q (hq : q ∈ Ico (r : ℝ) T) =>
      ((hd q (hsub (mem_Icc_of_Ico hq))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hq)) s hs
  have he' := congrArg (fun v => v * Real.exp (∫ q in (r : ℝ)..s, C q)) he
  simpa only [V, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, mul_assoc,
    ← Real.exp_add, neg_add_cancel] using he'

private theorem finite_constraint_offset_lipschitz (r : Icc a T) (x : E)
    {s : ℝ} (hs : s ∈ Icc (r : ℝ) T) :
    LipschitzWith (Real.toNNReal (Real.exp (‖η‖ * L * (T - r))))
      (fun u : ℝ => u + finiteConstraintDisplacement h η r (x + u • d) s) := by
  let U (u : ℝ) (q : ℝ) := u + finiteConstraintDisplacement h η r (x + u • d) q
  have hU (u q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt (U u) (η * b (q, x + U u q • d)) (Icc a T) q := by
    rw [show x + U u q • d = x + u • d + finiteConstraintDisplacement h η r (x + u • d) q • d by
      simp only [U, add_smul, add_assoc]]
    exact (hasDerivWithinAt_finiteConstraintDisplacement h r (x + u • d) hq).const_add u
  have hU0 (u : ℝ) : U u r = u := by
    simp only [U, finite_constraint_displacement_self, add_zero]
  have hsub : Icc (r : ℝ) T ⊆ Icc a T := Icc_subset_Icc_left r.2.1
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (fun q (hq : q ∈ Ico (r : ℝ) T) =>
      (finite_constraint_speed_lipschitz (η := η) h x (hsub (mem_Icc_of_Ico hq))).lipschitzOnWith
        (s := univ))
    (fun q hq => ((hU u q (hsub hq)).mono hsub).continuousWithinAt)
    (fun q hq => ((hU u q (hsub (mem_Icc_of_Ico hq))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hq))
    (fun _ _ => mem_univ _)
    (fun q hq => ((hU v q (hsub hq)).mono hsub).continuousWithinAt)
    (fun q hq => ((hU v q (hsub (mem_Icc_of_Ico hq))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hq))
    (fun _ _ => mem_univ _)
    (δ := dist u v) (by rw [hU0, hU0]) s hs
  change dist (U u s) (U v s) ≤ _ * dist u v
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm _ (dist u v)]
  refine hdist.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) dist_nonneg)
  change (‖η‖ * L) * (s - r) ≤ (‖η‖ * L) * (T - r)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) (mul_nonneg (norm_nonneg _) L.2)

/-- Differentiation in the initial characteristic direction gives the exponential Jacobian.
The scalar displacement is written in the affine coordinate through `x` along `d`. -/
theorem hasDerivAt_finiteConstraintOffset
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (x : E) :
    HasDerivAt (fun u : ℝ => u + finiteConstraintDisplacement h η r (x + u • d) s)
      (finiteConstraintJacobian h η r x s) 0 := by
  let U (u q : ℝ) := u + finiteConstraintDisplacement h η r (x + u • d) q
  have hU (u q : ℝ) (hq : q ∈ Icc a T) :
      HasDerivWithinAt (U u) (η * b (q, x + U u q • d)) (Icc a T) q := by
    rw [show x + U u q • d = x + u • d + finiteConstraintDisplacement h η r (x + u • d) q • d by
      simp only [U, add_smul, add_assoc]]
    exact (hasDerivWithinAt_finiteConstraintDisplacement h r (x + u • d) hq).const_add u
  have hU0 (u : ℝ) : U u r = u := by
    simp only [U, finite_constraint_displacement_self, add_zero]
  have hsub : Icc (r : ℝ) T ⊆ Icc a T := Icc_subset_Icc_left r.2.1
  let clamp (q : ℝ) := (projIcc (r : ℝ) T r.2.2 q : ℝ)
  have clamp_eq {q : ℝ} (hq : q ∈ Icc (r : ℝ) T) : clamp q = q := by
    simp only [clamp, projIcc_of_mem _ hq]
  have clamp_mem (q : ℝ) : clamp q ∈ Icc (r : ℝ) T := (projIcc _ _ _ q).2
  have clamp_cont : Continuous clamp := continuous_subtypeVal.comp continuous_projIcc
  have hUcont : Continuous (fun p : ℝ × ℝ => U p.1 (clamp p.2)) := by
    apply continuous_prod_of_continuous_lipschitzWith _
      (Real.toNNReal (Real.exp (‖η‖ * L * (T - r))))
    · intro u
      have hu : ContinuousOn (U u) (Icc (r : ℝ) T) :=
        fun q hq => ((hU u q (hsub hq)).mono hsub).continuousWithinAt
      exact hu.comp_continuous clamp_cont clamp_mem
    · exact fun q => finite_constraint_offset_lipschitz h r x (clamp_mem q)
  let A (p : ℝ × ℝ) (v : ℝ) := η * fderiv ℝ b
    (clamp p.2, x + (U 0 (clamp p.2) + v * (U p.1 (clamp p.2) - U 0 (clamp p.2))) • d) (0, d)
  have hA : Continuous (Function.uncurry A) := by
    have hbase : Continuous (fun p : (ℝ × ℝ) × ℝ => U 0 (clamp p.1.2)) :=
      hUcont.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))
    have hshift := hUcont.comp (continuous_fst : Continuous (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ))
    have hcl := clamp_cont.comp (continuous_snd.comp
      (continuous_fst : Continuous (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)))
    exact continuous_const.mul (hc.comp_continuous
      (hcl.prodMk (continuous_const.add ((hbase.add (continuous_snd.mul
        (hshift.sub hbase))).smul continuous_const))) (fun p => ⟨hsub (clamp_mem p.1.2), mem_univ _⟩))
  let C (u q : ℝ) := ∫ v in (0 : ℝ)..1, A (u, q) v
  have hC : Continuous (Function.uncurry C) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hA 0 1
  have hCzero (q : ℝ) (hq : q ∈ Icc (r : ℝ) T) :
      C 0 q = η * fderiv ℝ b (q, finiteConstraintFlow h η r q x) (0, d) := by
    simp only [C, A, sub_self, mul_zero, add_zero, clamp_eq hq, intervalIntegral.integral_const,
      sub_zero, one_smul, U, zero_smul, zero_add, finiteConstraintFlow]
  have hdiff (u q : ℝ) (hq : q ∈ Icc (r : ℝ) T) :
      η * b (q, x + U u q • d) - η * b (q, x + U 0 q • d) =
        C u q * (U u q - U 0 q) := by
    let F (v : ℝ) := η * b (q, x + (U 0 q + v * (U u q - U 0 q)) • d)
    have hd (v : ℝ) : HasDerivAt F ((U u q - U 0 q) * A (u, q) v) v := by
      have hsp := ((((hasDerivAt_id' v).mul_const (U u q - U 0 q)).const_add
        (U 0 q)).smul_const d).const_add x
      simp only [one_mul] at hsp
      have hline : HasDerivAt (fun w : ℝ => (q, x + (U 0 q + w * (U u q - U 0 q)) • d))
          (0, (U u q - U 0 q) • d) v := (hasDerivAt_const v q).prodMk hsp
      have hd := ((h.differentiable q (hsub hq) _).hasFDerivAt.comp_hasDerivAt v hline).const_mul η
      apply hd.congr_deriv
      simp only [A, clamp_eq hq]
      rw [show ((0, (U u q - U 0 q) • d) : ℝ × E) = (U u q - U 0 q) • (0, d) by simp]
      rw [map_smul, smul_eq_mul, mul_left_comm]
    have hA' : Continuous (A (u, q)) := hA.comp (continuous_const.prodMk continuous_id)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => hd v) ((continuous_const.mul hA').intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at he
    have htop : U 0 q + 1 * (U u q - U 0 q) = U u q := by ring
    have hbot : U 0 q + 0 * (U u q - U 0 q) = U 0 q := by ring
    change (U u q - U 0 q) * C u q = F 1 - F 0 at he
    rw [mul_comm (U u q - U 0 q)] at he
    simpa only [F, htop, hbot] using he.symm
  have he (u : ℝ) :
      U u s - U 0 s = u * Real.exp (∫ q in (r : ℝ)..(s : ℝ), C u q) := by
    let r' : Icc (r : ℝ) T := ⟨r, le_rfl, r.2.2⟩
    have hD (q : ℝ) (hq : q ∈ Icc (r : ℝ) T) :
        HasDerivWithinAt (fun t => U u t - U 0 t) (C u q * (U u q - U 0 q))
          (Icc (r : ℝ) T) q := by
      rw [← hdiff u q hq]
      exact ((hU u q (hsub hq)).sub (hU 0 q (hsub hq))).mono hsub
    have hG : Continuous (C u) := hC.comp (continuous_const.prodMk continuous_id)
    have heq := eq_mul_exp_of_hasDerivWithinAt_mul hG.continuousOn r' ⟨hrs, s.2.2⟩ hD
    simpa only [r', hU0, sub_zero] using heq
  have hcont : Continuous (fun u => Real.exp (∫ q in (r : ℝ)..(s : ℝ), C u q)) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hC r s)
  have hval : Real.exp (∫ q in (r : ℝ)..(s : ℝ), C 0 q) =
      finiteConstraintJacobian h η r x s := by
    unfold finiteConstraintJacobian
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hrs]
    exact fun q hq => hCzero q ⟨hq.1, hq.2.trans s.2.2⟩
  change HasDerivAt (fun u => U u s) (finiteConstraintJacobian h η r x s) 0
  rw [← hval, hasDerivAt_iff_tendsto_slope_zero]
  apply (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with u hu
  have hun : u ≠ 0 := hu
  simp only [zero_add, smul_eq_mul, he, ← mul_assoc, inv_mul_cancel₀ hun, one_mul]


/-- The Jacobian at every point of an affine characteristic line. -/
theorem hasDerivAt_finiteConstraintOffset_shift
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (x : E) (u : ℝ) :
    HasDerivAt (fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s)
      (finiteConstraintJacobian h η r (x + u • d) s) u := by
  have hd := hasDerivAt_finiteConstraintOffset (η := η) h hc r s hrs (x + u • d)
  have hinner : HasDerivAt (fun v : ℝ => v - u) 1 u := (hasDerivAt_id' u).sub_const u
  have hcomp := (hd.scomp_of_eq u hinner (sub_self u).symm).const_add u
  simp only [one_smul] at hcomp
  have he : (fun v => u + ((fun w : ℝ =>
      w + finiteConstraintDisplacement h η r (x + u • d + w • d) s) ∘ (fun w => w - u)) v) =
      (fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s) := by
    funext v
    simp only [Function.comp_apply]
    have hann : x + u • d + (v - u) • d = x + v • d := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [hann]
    linarith
  rw [he] at hcomp
  exact hcomp

open MeasureTheory in
/-- Change of variables on each real affine characteristic line for Bochner integrals. -/
theorem integral_finite_constraint_offset_image
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (x : E) {S : Set ℝ} (hS : MeasurableSet S)
    (g : ℝ → ℝ) :
    let U := fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s
    (∫ v in U '' S, g v) =
      ∫ u in S, finiteConstraintJacobian h η r (x + u • d) s * g (U u) := by
  dsimp only
  have hd := hasDerivAt_finiteConstraintOffset_shift (η := η) h hc r s hrs x
  have hp (u : ℝ) := finite_constraint_jacobian_pos (η := η) h r (x + u • d) s
  have hm := strictMono_of_hasDerivAt_pos hd hp
  simpa only [smul_eq_mul, abs_of_pos (hp _)] using
    (integral_image_eq_integral_abs_deriv_smul hS (fun u _ => (hd u).hasDerivWithinAt)
      hm.injective.injOn g)


private theorem finite_constraint_directional_add_of_period
    {s : ℝ} (hs : s ∈ Icc a T) (x p : E)
    (hp : ∀ y, b (s, y + p) = b (s, y)) :
    fderiv ℝ b (s, x + p) (0, d) = fderiv ℝ b (s, x) (0, d) := by
  have hd (y : E) : HasDerivAt (fun u : ℝ => b (s, y + u • d))
      (fderiv ℝ b (s, y) (0, d)) 0 := by
    have hline : HasDerivAt (fun u : ℝ => (s, y + u • d)) (0, d) 0 := by
      have hy := ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add y
      rw [one_smul] at hy
      exact (hasDerivAt_const (0 : ℝ) s).prodMk hy
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (h.differentiable s hs (y + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hline
  have he : (fun u : ℝ => b (s, x + p + u • d)) = (fun u : ℝ => b (s, x + u • d)) := by
    funext u
    rw [add_right_comm x p, hp]
  have ht := hd (x + p)
  rw [he] at ht
  exact ht.unique (hd x)

/-- The Jacobian factor is periodic under every translation symmetry of the coefficient. -/
theorem finite_constraint_jacobian_add_of_period (r s : Icc a T) (x p : E)
    (hp : ∀ q ∈ Icc a T, ∀ y, b (q, y + p) = b (q, y)) :
    finiteConstraintJacobian h η r (x + p) s = finiteConstraintJacobian h η r x s := by
  unfold finiteConstraintJacobian
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  have hq' := uIcc_subset_Icc r.2 s.2 hq
  dsimp only
  rw [finite_constraint_flow_add_of_period (η := η) h r ⟨q, hq'⟩ x p hp,
    finite_constraint_directional_add_of_period h hq' _ p (hp q hq')]

/-- Duhamel's expression is periodic under common translation symmetries of all data. -/
theorem finite_constraint_solution_add_of_period (r s : Icc a T)
    (g : E → ℝ) (f : ℝ × E → ℝ) (x p : E)
    (hb : ∀ q ∈ Icc a T, ∀ y, b (q, y + p) = b (q, y))
    (hg : ∀ y, g (y + p) = g y)
    (hf : ∀ q ∈ Icc a T, ∀ y, f (q, y + p) = f (q, y)) :
    finiteConstraintSolution h η r s g f (x + p) = finiteConstraintSolution h η r s g f x := by
  rw [finiteConstraintSolution, finiteConstraintSolution,
    finite_constraint_flow_add_of_period h s r x p hb]
  let y := finiteConstraintFlow h η s r x
  change finiteConstraintAlong h η r g f (y + p) s = finiteConstraintAlong h η r g f y s
  unfold finiteConstraintAlong
  rw [hg, finite_constraint_jacobian_add_of_period h r s y p hb]
  congr 2
  apply intervalIntegral.integral_congr
  intro q hq
  have hq' := uIcc_subset_Icc r.2 s.2 hq
  dsimp only
  rw [finite_constraint_jacobian_add_of_period (η := η) h r ⟨q, hq'⟩ y p hb,
    finite_constraint_flow_add_of_period (η := η) h r ⟨q, hq'⟩ y p hb, hf q hq']

section TorusSolution

omit [NormedAddCommGroup E] [NormedSpace ℝ E] h

/-- The Duhamel solution expression on the two-angle torus at a fixed passive coordinate. -/
noncomputable def finiteConstraintTorusSolution {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (η : ℝ) (r s : Icc a T) (g : AddCircle P × AddCircle P → ℝ)
    (f : ℝ × (AddCircle P × AddCircle P) → ℝ) (θ : AddCircle P × AddCircle P) : ℝ :=
  finiteConstraintSolution hc η r s (g ∘ finiteConstraintTorusQuotient P)
    (fun q => f (q.1, finiteConstraintTorusQuotient P q.2))
    ((finite_constraint_torus_quotient_surjective P θ).choose)

/-- The torus solution expression agrees with the lifted expression for every representative. -/
theorem finite_constraint_torus_solution_quotient {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (r s : Icc a T) (g : AddCircle P × AddCircle P → ℝ)
    (f : ℝ × (AddCircle P × AddCircle P) → ℝ) (x : ℝ × ℝ) :
    finiteConstraintTorusSolution β hc η r s g f (finiteConstraintTorusQuotient P x) =
      finiteConstraintSolution hc η r s (g ∘ finiteConstraintTorusQuotient P)
        (fun q => f (q.1, finiteConstraintTorusQuotient P q.2)) x := by
  let y := (finite_constraint_torus_quotient_surjective P (finiteConstraintTorusQuotient P x)).choose
  have hy : finiteConstraintTorusQuotient P y = finiteConstraintTorusQuotient P x :=
    (finite_constraint_torus_quotient_surjective P _).choose_spec
  have hadd (u w : ℝ × ℝ) :
      finiteConstraintTorusQuotient P (u + w) =
        finiteConstraintTorusQuotient P u + finiteConstraintTorusQuotient P w :=
    Prod.ext (AddCircle.coe_add P u.1 w.1) (AddCircle.coe_add P u.2 w.2)
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hp : finiteConstraintTorusQuotient P (y - x) = 0 := by
    have he := hadd x (y - x)
    rw [hxy, hy] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hper (w : ℝ × ℝ) : finiteConstraintTorusQuotient P (w + (y - x)) =
      finiteConstraintTorusQuotient P w := by rw [hadd, hp, add_zero]
  have he := finite_constraint_solution_add_of_period (η := η) hc r s
    (g ∘ finiteConstraintTorusQuotient P) (fun q => f (q.1, finiteConstraintTorusQuotient P q.2))
    x (y - x)
    (fun q _ w => congrArg (fun z => β (q, z)) (hper w))
    (fun w => congrArg g (hper w))
    (fun q _ w => congrArg (fun z => f (q, z)) (hper w))
  rw [hxy] at he
  exact he

/-- The torus expression attains its initial data. -/
@[simp] theorem finite_constraint_torus_solution_self {P : ℝ}
    (β : ℝ × (AddCircle P × AddCircle P) → ℝ) {v : ℝ × ℝ}
    (hc : FiniteConstraintCoefficient a T v (fun q => β (q.1, finiteConstraintTorusQuotient P q.2))
      B L)
    (r : Icc a T) (g : AddCircle P × AddCircle P → ℝ)
    (f : ℝ × (AddCircle P × AddCircle P) → ℝ) (θ : AddCircle P × AddCircle P) :
    finiteConstraintTorusSolution β hc η r r g f θ = g θ := by
  obtain ⟨x, rfl⟩ := finite_constraint_torus_quotient_surjective P θ
  rw [finite_constraint_torus_solution_quotient, finite_constraint_solution_self]
  rfl

end TorusSolution


open MeasureTheory in
/-- The homogeneous operator on a lifted line has the half-divergence growth exponent
in the square-root of the Lebesgue integral of its squared magnitude. -/
theorem finite_constraint_line_l2_homogeneous
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (x : E) {S : Set ℝ} (hS : MeasurableSet S)
    (g : E → ℝ) :
    let U := fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s
    (∫⁻ v in U '' S, ENNReal.ofReal ((finiteConstraintSolution h η r s g 0 (x + v • d)) ^ 2)) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.exp (‖η‖ * L / 2 * ((s : ℝ) - r))) *
        (∫⁻ u in S, ENNReal.ofReal (g (x + u • d) ^ 2)) ^ (1 / 2 : ℝ) := by
  let U := fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s
  let J := fun u : ℝ => finiteConstraintJacobian h η r (x + u • d) s
  let growth : ℝ := ‖η‖ * L / 2 * ((s : ℝ) - r)
  let G := fun v : ℝ => ENNReal.ofReal ((finiteConstraintSolution h η r s g 0 (x + v • d)) ^ 2)
  let H := fun u : ℝ => ENNReal.ofReal (g (x + u • d) ^ 2)
  change (∫⁻ v in U '' S, G v) ^ (1 / 2 : ℝ) ≤
    ENNReal.ofReal (Real.exp growth) * (∫⁻ u in S, H u) ^ (1 / 2 : ℝ)
  have hd (u : ℝ) : HasDerivAt U (J u) u :=
    hasDerivAt_finiteConstraintOffset_shift h hc r s hrs x u
  have hp (u : ℝ) : 0 < J u := finite_constraint_jacobian_pos h r (x + u • d) s
  have hm := strictMono_of_hasDerivAt_pos hd hp
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun u _ => (hd u).hasDerivWithinAt) hm.injective.injOn]
  have hmul (u : ℝ) : ENNReal.ofReal |J u| * G (U u) ≤ ENNReal.ofReal (Real.exp (2 * growth)) * H u := by
    have he : x + U u • d = finiteConstraintFlow h η r s (x + u • d) := by
      rw [finiteConstraintFlow]
      simp only [U, add_smul, add_assoc]
    have hf : finiteConstraintSolution h η r s g 0 (x + U u • d) =
        g (x + u • d) / J u := by
      rw [he, finite_constraint_solution_flow]
      simp only [finiteConstraintAlong, Pi.zero_apply, mul_zero, intervalIntegral.integral_zero,
        add_zero, J]
    have hsqrt : (Real.sqrt (J u))⁻¹ ≤ Real.exp growth :=
      finite_constraint_inv_sqrt_jacobian_le (η := η) h r s (x + u • d) hrs
    have hinv : (J u)⁻¹ ≤ Real.exp (2 * growth) := by
      have hsquare := mul_le_mul hsqrt hsqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.exp_nonneg _)
      rw [← pow_two, inv_pow, Real.sq_sqrt (hp u).le] at hsquare
      rw [← Real.exp_add] at hsquare
      rwa [two_mul]
    have hin : J u * (g (x + u • d) / J u) ^ 2 =
        (J u)⁻¹ * g (x + u • d) ^ 2 := by
      field_simp [(hp u).ne']
    dsimp only [G, H]
    rw [hf, abs_of_pos (hp u), ← ENNReal.ofReal_mul (hp u).le, hin,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (sq_nonneg _))
  have hbound : ∫⁻ u in S, ENNReal.ofReal |J u| * G (U u) ≤
      ENNReal.ofReal (Real.exp (2 * growth)) * ∫⁻ u in S, H u :=
    (lintegral_mono hmul).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine (ENNReal.rpow_le_rpow hbound hhalf).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hhalf]
  congr 2
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring


/-- A terminal test propagated backward by the transport field on the lift. -/
@[expose] noncomputable def finiteConstraintBackwardTest (η : ℝ) (s : Icc a T)
    (φ : E → ℝ) (r : Icc a T) (x : E) : ℝ :=
  φ (finiteConstraintFlow h η r s x)

/-- Backward transport attains the terminal test. -/
@[simp] theorem finite_constraint_backward_test_self (s : Icc a T) (φ : E → ℝ) (x : E) :
    finiteConstraintBackwardTest h η s φ s x = φ x := by
  rw [finiteConstraintBackwardTest, finite_constraint_flow_self]

/-- A backward transported terminal test is constant along every forward characteristic. -/
theorem finite_constraint_backward_test_flow (r q s : Icc a T) (φ : E → ℝ) (x : E) :
    finiteConstraintBackwardTest h η s φ q (finiteConstraintFlow h η r q x) =
      finiteConstraintBackwardTest h η s φ r x := by
  rw [finiteConstraintBackwardTest, finiteConstraintBackwardTest, finite_constraint_flow_comp]

/-- The (D_0) derivative of the backward transported terminal test follows from the
directional Jacobian of the forward flow. -/
theorem hasDerivAt_finiteConstraintBackwardTest
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (φ : E → ℝ) (x : E)
    (hφ : DifferentiableAt ℝ φ (finiteConstraintFlow h η r s x)) :
    HasDerivAt (fun u : ℝ => finiteConstraintBackwardTest h η s φ r (x + u • d))
      (finiteConstraintJacobian h η r x s * fderiv ℝ φ (finiteConstraintFlow h η r s x) d) 0 := by
  let U := fun v : ℝ => v + finiteConstraintDisplacement h η r (x + v • d) s
  have he (u : ℝ) : x + U u • d = finiteConstraintFlow h η r s (x + u • d) := by
    rw [finiteConstraintFlow]
    simp only [U, add_smul, add_assoc]
  have he0 : x + U 0 • d = finiteConstraintFlow h η r s x := by
    rw [he, zero_smul, add_zero]
  have hl := ((hasDerivAt_finiteConstraintOffset (η := η) h hc r s hrs x).smul_const d).const_add x
  change HasDerivAt (fun u : ℝ => x + U u • d) (finiteConstraintJacobian h η r x s • d) 0 at hl
  have hφ' : HasFDerivAt φ (fderiv ℝ φ (finiteConstraintFlow h η r s x)) (x + U 0 • d) :=
    he0.symm ▸ hφ.hasFDerivAt
  have hd := hφ'.comp_hasDerivAt 0 hl
  simpa only [Function.comp_def, he, map_smul, smul_eq_mul, finiteConstraintBackwardTest] using hd


/-- A differentiable solution of the forced divergence equation is given by the Duhamel operator. -/
theorem finite_constraint_eq_solution_of_transport
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s) (z f : ℝ × E → ℝ)
    (hf : ContinuousOn f ((Icc a T) ×ˢ (univ : Set E)))
    (hz : ∀ q ∈ Icc a T, ∀ y, DifferentiableAt ℝ z (q, y))
    (heq : ∀ q ∈ Icc a T, ∀ y,
      fderiv ℝ z (q, y) (1, 0) + η * fderiv ℝ (fun v => b v * z v) (q, y) (0, d) =
        f (q, y))
    (y : E) : z (s, y) =
      finiteConstraintSolution h η r s (fun x => z (r, x)) f y := by
  let x := finiteConstraintFlow h η s r y
  let X := fun q => finiteConstraintFlow h η r q x
  let A := fun q => finiteConstraintAlong h η r (fun w => z (r, w)) f x q
  let C := fun q => -(η * fderiv ℝ b (q, X q) (0, d))
  have hx : X s = y :=
    (finite_constraint_flow_comp h s r s y).trans (finite_constraint_flow_self h s y)
  have hpath : ContinuousOn X (Icc a T) := fun _ hq =>
    (hasDerivWithinAt_finiteConstraintFlow (η := η) h r x hq).continuousWithinAt
  have hmap : MapsTo (fun q => (q, X q)) (Icc a T) ((Icc a T) ×ˢ (univ : Set E)) :=
    fun _ hq => ⟨hq, mem_univ _⟩
  have hC : ContinuousOn C (Icc a T) :=
    (continuousOn_const.mul (hc.comp (continuousOn_id.prodMk hpath) hmap)).neg
  have hZ (q : ℝ) (hq : q ∈ Icc a T) : HasDerivWithinAt (fun t => z (t, X t))
      (f (q, X q) + C q * z (q, X q)) (Icc a T) q := by
    have hX : HasDerivWithinAt X ((η * b (q, X q)) • d) (Icc a T) q :=
      hasDerivWithinAt_finiteConstraintFlow h r x hq
    have hpair : HasDerivWithinAt (fun t => (t, X t)) (1, (η * b (q, X q)) • d) (Icc a T) q :=
      (hasDerivAt_id' q).hasDerivWithinAt.prodMk hX
    have hd := (hz q hq (X q)).hasFDerivAt.comp_hasDerivWithinAt q hpair
    apply hd.congr_deriv
    have hsplit : ((1, (η * b (q, X q)) • d) : ℝ × E) =
        (1, 0) + (η * b (q, X q)) • (0, d) := by simp
    have hproduct := ((h.differentiable q hq (X q)).hasFDerivAt.mul
      (hz q hq (X q)).hasFDerivAt).fderiv
    have hpde := heq q hq (X q)
    change fderiv ℝ (fun v => b v * z v) (q, X q) = _ at hproduct
    rw [hproduct] at hpde
    rw [hsplit, map_add, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul] at hpde ⊢
    dsimp only [C]
    linear_combination hpde
  let W := fun q => z (q, X q) - A q
  have hW (q : ℝ) (hq : q ∈ Icc a T) : HasDerivWithinAt W (C q * W q) (Icc a T) q := by
    have hA := hasDerivWithinAt_finiteConstraintAlong (η := η) h hc r (fun w => z (r, w)) f hf x hq
    apply ((hZ q hq).sub hA).congr_deriv
    change (f (q, X q) + C q * z (q, X q)) -
      (f (q, X q) - η * fderiv ℝ b (q, X q) (0, d) * A q) = C q * (z (q, X q) - A q)
    dsimp only [C]
    ring
  have hWr : W r = 0 := by
    simp only [W, X, A, finite_constraint_flow_self, finiteConstraintAlong,
      finite_constraint_jacobian_self, intervalIntegral.integral_same, add_zero, div_one, sub_self]
  have hw := eq_mul_exp_of_hasDerivWithinAt_mul hC r ⟨hrs, s.2.2⟩ hW
  rw [hWr, zero_mul] at hw
  exact (congrArg (fun w => z (s, w)) hx.symm).trans (sub_eq_zero.mp hw)


/-- The Jacobian of a reanchored characteristic factors as the product of the two Jacobians. -/
theorem finite_constraint_jacobian_comp
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s t : Icc a T) (x : E) :
    finiteConstraintJacobian h η r x t = finiteConstraintJacobian h η r x s *
      finiteConstraintJacobian h η s (finiteConstraintFlow h η r s x) t := by
  let C := fun q => η * fderiv ℝ b (q, finiteConstraintFlow h η r q x) (0, d)
  have hpath : ContinuousOn (fun q => finiteConstraintFlow h η r q x) (Icc a T) :=
    fun _ hq => (hasDerivWithinAt_finiteConstraintFlow (η := η) h r x hq).continuousWithinAt
  have hmap : MapsTo (fun q => (q, finiteConstraintFlow h η r q x))
      (Icc a T) ((Icc a T) ×ˢ (univ : Set E)) := fun _ hq => ⟨hq, mem_univ _⟩
  have hC : ContinuousOn C (Icc a T) :=
    continuousOn_const.mul (hc.comp (continuousOn_id.prodMk hpath) hmap)
  have he :
      (∫ q in (s : ℝ)..(t : ℝ), η * fderiv ℝ b
        (q, finiteConstraintFlow h η s q (finiteConstraintFlow h η r s x)) (0, d)) =
      ∫ q in (s : ℝ)..(t : ℝ), C q := by
    apply intervalIntegral.integral_congr
    intro q hq
    have hq' := uIcc_subset_Icc s.2 t.2 hq
    dsimp only [C]
    rw [finite_constraint_flow_comp h r s ⟨q, hq'⟩ x]
  unfold finiteConstraintJacobian
  rw [← Real.exp_add, he,
    intervalIntegral.integral_add_adjacent_intervals
      ((hC.mono (uIcc_subset_Icc r.2 s.2)).intervalIntegrable)
      ((hC.mono (uIcc_subset_Icc s.2 t.2)).intervalIntegrable)]

/-- The inhomogeneous solution is the homogeneous evolution plus the time integral of
the homogeneous evolution applied at each source time. -/
theorem finite_constraint_solution_duhamel
    (hc : ContinuousOn (fun q => fderiv ℝ b q (0, d)) ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (g : E → ℝ) (f : ℝ × E → ℝ) (x : E) :
    finiteConstraintSolution h η r s g f x =
      finiteConstraintSolution h η r s g 0 x +
        ∫ q in (r : ℝ)..(s : ℝ),
          finiteConstraintSolution h η (projIcc a T (r.2.1.trans r.2.2) q) s (fun y => f (q, y)) 0 x := by
  let y := finiteConstraintFlow h η s r x
  change finiteConstraintAlong h η r g f y s = finiteConstraintAlong h η r g 0 y s + _
  unfold finiteConstraintAlong
  simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, add_zero]
  rw [add_div, div_eq_mul_inv (∫ q in (r : ℝ)..(s : ℝ), _), ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  let q' : Icc a T := ⟨q, uIcc_subset_Icc r.2 s.2 hq⟩
  have hpr : projIcc a T (r.2.1.trans r.2.2) q = q' := projIcc_of_mem _ q'.2
  have hX : finiteConstraintFlow h η r q y = finiteConstraintFlow h η s q' x :=
    finite_constraint_flow_comp h s r q' x
  have hJ := finite_constraint_jacobian_comp (η := η) h hc r q' s y
  change finiteConstraintJacobian h η r y s = finiteConstraintJacobian h η r y q *
    finiteConstraintJacobian h η q' (finiteConstraintFlow h η r q y) s at hJ
  dsimp only
  rw [hpr, hX, finiteConstraintSolution, finiteConstraintAlong]
  simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, add_zero]
  rw [← hX, hJ]
  field_simp [(finite_constraint_jacobian_pos (η := η) h r y q).ne',
    (finite_constraint_jacobian_pos (η := η) h q' (finiteConstraintFlow h η r q y) s).ne']


omit h in
/-- The finite-graph curl is propagated by the homogeneous characteristic operator whenever
the evaluated curl and product have the indicated classical directional derivatives. -/
theorem finite_graph_constraint_eq_characteristic_solution
    {R : Type*} [CommRing R] [Algebra ℝ R] {ε : ℝ}
    (ev : ℝ × E → R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b₀ u : R) (p : Fin 4 → R) (i : Fin 4) (hε : ε ≠ 0)
    (htY : ∀ j, Function.Commute (Dₜ : R → R) (Y j : R → R))
    (hY : ∀ j, Function.Commute (Y j : R → R) (Y 0 : R → R))
    (hgradient :
      let v := u + η • p 0
      let q := fun j => finiteGraphWeight ε j • p j
      ∀ j, Dₜ (q j) + η • (b₀ * Y 0 (q j)) - b₀ * (finiteGraphWeight ε j • Y j v) =
        (finiteGraphWeight ε j • Y j b₀) * u)
    (hb : FiniteConstraintCoefficient a T d (fun q => ev q b₀) B L)
    (hc : ContinuousOn (fun q => fderiv ℝ (fun v => ev v b₀) q (0, d))
      ((Icc a T) ×ˢ (univ : Set E)))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s)
    (hdiff : ∀ q ∈ Icc a T, ∀ y,
      DifferentiableAt ℝ (fun v => ev v (Y 0 (p i) - Y i (p 0))) (q, y))
    (htime : ∀ q ∈ Icc a T, ∀ y,
      fderiv ℝ (fun v => ev v (Y 0 (p i) - Y i (p 0))) (q, y) (1, 0) =
        ev (q, y) (Dₜ (Y 0 (p i) - Y i (p 0))))
    (hangle : ∀ q ∈ Icc a T, ∀ y,
      fderiv ℝ (fun v => ev v (b₀ * (Y 0 (p i) - Y i (p 0)))) (q, y) (0, d) =
        ev (q, y) (Y 0 (b₀ * (Y 0 (p i) - Y i (p 0)))))
    (x : E) :
    ev (s, x) (Y 0 (p i) - Y i (p 0)) =
      finiteConstraintSolution hb η r s (fun y => ev (r, y) (Y 0 (p i) - Y i (p 0))) 0 x := by
  let z := Y 0 (p i) - Y i (p 0)
  have htransport : Dₜ z = -η • Y 0 (b₀ * z) :=
    finite_graph_constraint_transport_of_gradient_eq Dₜ Y b₀ u p hε htY hY hgradient i
  have hprod : (fun v => ev v b₀ * ev v z) = (fun v => ev v (b₀ * z)) :=
    funext fun v => (map_mul (ev v) b₀ z).symm
  apply finite_constraint_eq_solution_of_transport hb hc r s hrs (fun v => ev v z) 0
    continuousOn_const hdiff
  intro q hq y
  rw [htime q hq y, hprod, hangle q hq y, htransport, map_smul, smul_eq_mul, neg_mul, neg_add_cancel]
  rfl

end NLW
