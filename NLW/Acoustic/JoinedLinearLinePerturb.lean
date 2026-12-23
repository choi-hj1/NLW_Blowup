module

public import NLW.Acoustic.JoinedLinearLineCoefficient
public import NLW.Acoustic.JoinedLinearLineReadback
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Physical perturbations as small operators of the joined problem

Section 6.5: the additional changes of the coefficients are given in the physical representation,
and they remain small in the two representations, since the translation is in the direction of the
time. For a second order operator with smooth coefficients in the physical fields the file
constructs its two representations as a `JoinedSmallOperator`: on the ball it is the operator in
hyperboloid coordinates, on the outer interval it is conjugated with the amplitude, multiplied by
the factor of the sources and cut off for `κ ≤ 1/4`. The two representations are related by the
change of representation near the interface. The bounds of the coefficients are in a separate file.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace LineCoefficients

variable {I A B : Type*}

/-- The image of the coefficients under a map. -/
@[expose] def map (S : B → A) (e : LineCoefficients I B) : LineCoefficients I A :=
  ⟨fun i j => S (e.two i j), fun i => S (e.one i), S e.zero⟩

/-- An operator preserves the classes modulo an ideal which the fields preserve. -/
theorem apply_sub_mem [Fintype I] [CommRing A] [Algebra ℝ A] {X : I → Derivation ℝ A A}
    {N : Ideal A} (hN : ∀ i, ∀ a ∈ N, X i a ∈ N) (e : LineCoefficients I A) {u v : A}
    (h : u - v ∈ N) : e.apply X u - e.apply X v ∈ N := by
  have h₁ (i : I) : X i u - X i v ∈ N := by
    rw [← map_sub]
    exact hN i _ h
  have h₂ (i j : I) : X i (X j u) - X i (X j v) ∈ N := by
    rw [← map_sub]
    exact hN i _ (h₁ j)
  have h₀ : e.apply X u - e.apply X v = ∑ i, ∑ j, e.two i j * (X i (X j u) - X i (X j v)) +
      ∑ i, e.one i * (X i u - X i v) + e.zero * (u - v) := by
    simp only [apply, mul_sub, sum_sub_distrib]
    ring
  rw [h₀]
  exact add_mem (add_mem (sum_mem fun i _ => sum_mem fun j _ => N.mul_mem_left _ (h₂ i j))
    (sum_mem fun i _ => N.mul_mem_left _ (h₁ i))) (N.mul_mem_left _ h)

/-- The value of an operator at a point depends only on the germ. -/
theorem apply_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I]
    {X : I → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}
    (e : LineCoefficients I (joinedSmoothAlgebra E)) {f g : joinedSmoothAlgebra E} {z : E}
    (h : (f : E → ℝ) =ᶠ[𝓝 z] (g : E → ℝ)) :
    (e.apply X f : E → ℝ) z = (e.apply X g : E → ℝ) z := by
  have h₁ (i : I) := joinedLinearDerivation_congr (X i) h
  have h₂ (i j : I) := joinedLinearDerivation_congr (X i) (h₁ j)
  simp only [apply, AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    (sum_congr rfl fun i _ => ?_)) ?_
  · exact congrArg ((e.two i j : E → ℝ) z * ·) (h₂ i j).eq_of_nhds
  · exact congrArg ((e.one i : E → ℝ) z * ·) (h₁ i).eq_of_nhds
  · exact congrArg ((e.zero : E → ℝ) z * ·) h.eq_of_nhds

end LineCoefficients

/-- The coefficients on the ball of an operator given in the physical fields. -/
@[expose] noncomputable def linePerturbBall (q : JoinedParams) (D : LineCoefficients (Fin 4) Ball) :
    LineCoefficients (Option (Fin 3)) Ball :=
  (D.map lineBallPull).push lineBallUp q.ballField

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The inverse of the amplitude as a function on the outer interval. -/
@[expose] noncomputable def amplitudeInv : Smooth :=
  joinedSmoothRadialFunction (fun x => (c.amplitude x)⁻¹)
    (c.contDiff_amplitude.inv fun x => (c.amplitude_pos x).ne')

/-- The amplitude as a function on the outer interval. -/
@[expose] noncomputable def amplitudeFn : Smooth :=
  joinedSmoothRadialFunction c.amplitude c.contDiff_amplitude

/-- A cutoff in the outer variable: zero for `κ ≤ 1/4` and one for `κ ≥ 1/2`. -/
@[expose] noncomputable def _root_.NLW.JoinedParams.lineCut (q : JoinedParams) (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * (1 + q.ε * x) - 1)

theorem _root_.NLW.JoinedParams.contDiff_lineCut (q : JoinedParams) : ContDiff ℝ ∞ q.lineCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.add
    (contDiff_const.mul contDiff_id))).sub contDiff_const)

theorem _root_.NLW.JoinedParams.lineCut_eq_zero {q : JoinedParams} {x : ℝ}
    (hx : 1 + q.ε * x ≤ 1 / 4) : q.lineCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem _root_.NLW.JoinedParams.lineCut_eq_one {q : JoinedParams} {x : ℝ}
    (hx : 1 / 2 ≤ 1 + q.ε * x) : q.lineCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The factor of the sources, cut off for `κ ≤ 1/4`, as a function on the outer interval. -/
@[expose] noncomputable def sourceFn : Smooth :=
  joinedSmoothRadialFunction (fun x => q.lineCut x * c.sourceFactor x)
    (q.contDiff_lineCut.mul c.contDiff_sourceFactor)

/-- The coefficients on the outer interval of an operator given in the physical fields. -/
@[expose] noncomputable def perturbOuter (D : LineCoefficients (Fin 4) Ball) :
    LineCoefficients (Option (Option (Fin 3))) Smooth :=
  (((D.map c.outerPull).push c.outerUp q.outerField).conj q.outerField c.amplitudeInv).scale
    c.sourceFn

/-- The two representations of an operator given in the physical fields. -/
@[expose] noncomputable def perturb (D : LineCoefficients (Fin 4) Ball) : JoinedSmallOperator where
  outer₂ := (c.perturbOuter D).two
  outer₁ := (c.perturbOuter D).one
  outer₀ := (c.perturbOuter D).zero
  ball₂ := (linePerturbBall q D).two
  ball₁ := (linePerturbBall q D).one
  ball₀ := (linePerturbBall q D).zero

variable (D : LineCoefficients (Fin 4) Ball)

theorem smallBall_perturb (f : Ball) : q.smallBall (c.perturb D) f =
    (D.map lineBallPull).apply (LineCoefficients.field lineBallUp q.ballField) f := by
  rw [← JoinedSmallOperator.lineBall_apply, ← LineCoefficients.push_apply]
  rfl

/-- On the ball the operator acts on a pullback as the physical operator. -/
theorem smallBall_perturb_pull (g : Ball) : q.smallBall (c.perturb D) (lineBallPull g) =
    lineBallPull (D.apply q.linePhys g) := by
  have h := LineCoefficients.map_apply_sub_mem (S := lineBallPull) (X := q.ballField)
    (Y := q.linePhys) (N := ⊥) (m := lineBallUp) (fun i a ha => by
      rw [Ideal.mem_bot] at ha ⊢
      rw [ha, map_zero]) (fun k g => by
      rw [lineBallPull_phys, sub_self]
      exact zero_mem _) D g
  rw [Ideal.mem_bot, sub_eq_zero] at h
  rw [smallBall_perturb, h]
  rfl

theorem smallOuter_perturb (F : Smooth) : q.smallOuter (c.perturb D) F =
    c.sourceFn * (D.map c.outerPull).apply (LineCoefficients.field c.outerUp q.outerField)
      (c.amplitudeInv * F) := by
  rw [← JoinedSmallOperator.lineOuter_apply]
  change ((((D.map c.outerPull).push c.outerUp q.outerField).conj q.outerField
    c.amplitudeInv).scale c.sourceFn).apply q.outerField F = _
  rw [LineCoefficients.scale_apply, LineCoefficients.conj_apply, LineCoefficients.push_apply]

/-- On the unit sphere, over an open set where a function is the amplitude times the pullback of a
physical function, the operator acts as the physical operator multiplied by the cut off factor of
the sources. -/
theorem smallOuter_perturb_pull {U : Set ℝ} (hU : IsOpen U) (hU' : U ⊆ q.lineOuterRange) (g : Ball)
    {F : Smooth} (hF : ∀ w ∈ joinedLinearOrderLocus U, (F : Outer → ℝ) w =
      c.amplitude w.1 * (c.outerPull g : Outer → ℝ) w) {w : Outer}
    (hw : w ∈ joinedLinearOrderLocus U) : (q.smallOuter (c.perturb D) F : Outer → ℝ) w =
      q.lineCut w.1 * c.sourceFactor w.1 *
        (c.outerPull (D.apply q.linePhys g) : Outer → ℝ) w := by
  have hN (i) (a) (ha : a ∈ lineOuterIdeal U) := q.outerField_mem_lineOuterIdeal hU i ha
  have h₁ : c.amplitudeInv * F - c.outerPull g ∈ lineOuterIdeal U := fun z hz => by
    change (c.amplitude z.1)⁻¹ * (F : Outer → ℝ) z - (c.outerPull g : Outer → ℝ) z = 0
    rw [hF z hz, inv_mul_cancel_left₀ (c.amplitude_pos _).ne', sub_self]
  have h₂ := LineCoefficients.apply_sub_mem (fun k a ha => LineCoefficients.field_mem
    (m := c.outerUp) hN k ha) (D.map c.outerPull) h₁ w hw
  have h₃ := LineCoefficients.map_apply_sub_mem hN (c.outerPull_phys_sub_mem hU') D g w hw
  rw [smallOuter_perturb]
  refine congrArg (q.lineCut w.1 * c.sourceFactor w.1 * ·) ((sub_eq_zero.1 h₂).trans (sub_eq_zero.1 h₃).symm)

/-- The two representations of a physical operator respect the change of representation near the
interface. -/
theorem perturb_transition : (c.perturb D).LineTransition q := fun f z hz hy => by
  have hz' := q.innerOverlap_subset hz
  have hU' : q.innerOverlap ⊆ q.lineOuterRange := fun x hx => (q.innerOverlap_subset hx).2
  have hx₀ : (19 / 20 * q.K - 1) / q.ε ∈ q.overlap := by
    rw [q.mem_overlap, mul_div_cancel₀ _ q.eps_pos.ne']
    constructor <;> linarith [q.K_pos]
  obtain ⟨g, hg⟩ := exists_lineBallPull_eq (c.rad_mem hx₀).1 (c.rad_mem hx₀).2 f
  have hn {w : Outer} (hw : w ∈ joinedLinearOrderLocus q.innerOverlap) :
      ‖(lineBallPoint (q.outerPoint w)).2‖ = c.rad w.1 := by
    rw [c.lineBallPoint_outerPoint (q.innerOverlap_subset hw.1) hw.2]
    change ‖c.rad w.1 • w.2.2‖ = _
    rw [norm_smul, hw.2, mul_one,
      Real.norm_of_nonneg (c.rad_mem (q.innerOverlap_subset hw.1)).1.le]
  have hval {w : Outer} (hw : w ∈ joinedLinearOrderLocus q.innerOverlap) :
      (c.outerPull g : Outer → ℝ) w = (f : Cell → ℝ) (q.outerPoint w) := by
    rw [← hg (q.outerPoint w) (by
      rw [hn hw]
      exact (c.strictAnti_rad hw.1.1).le), lineBallPull_apply,
        c.lineBallPoint_outerPoint (q.innerOverlap_subset hw.1) hw.2]
    rfl
  have h₁ := c.smallOuter_perturb_pull D isOpen_Ioo hU' g (F := q.transition f) (fun w hw => by
    rw [hval hw, q.transition_eq, c.amplitude_eq _ (q.innerOverlap_subset hw.1)]) ⟨hz, hy⟩
  have h₂ : (c.outerPull (D.apply q.linePhys g) : Outer → ℝ) z =
      (q.smallBall (c.perturb D) f : Cell → ℝ) (q.outerPoint z) := by
    have h₃ : (c.outerPull (D.apply q.linePhys g) : Outer → ℝ) z =
        (lineBallPull (D.apply q.linePhys g) : Cell → ℝ) (q.outerPoint z) := by
      rw [lineBallPull_apply, c.lineBallPoint_outerPoint hz' hy]
      rfl
    rw [h₃, ← smallBall_perturb_pull, ← JoinedSmallOperator.lineBall_apply,
      ← JoinedSmallOperator.lineBall_apply]
    refine LineCoefficients.apply_congr_germ _ ?_
    have hc : Continuous fun y : Cell => ‖(lineBallPoint y).2‖ :=
      (continuous_norm.comp continuous_snd).comp contDiff_lineBallPoint.continuous
    have hlt : ‖(lineBallPoint (q.outerPoint z)).2‖ < c.rad ((19 / 20 * q.K - 1) / q.ε) := by
      rw [hn ⟨hz, hy⟩]
      exact c.strictAnti_rad hz.1
    exact (hc.continuousAt.eventually (gt_mem_nhds hlt)).mono fun y hy => hg y (le_of_lt hy)
  have hcut : q.lineCut z.1 = 1 := by
    refine JoinedParams.lineCut_eq_one ?_
    have h₃ := ((q.mem_overlap).1 hz').1
    linarith [q.one_le_K]
  rw [h₁, h₂, c.sourceFactor_eq _ hz', hcut, one_mul]
  rfl

end LineChart

end NLW
