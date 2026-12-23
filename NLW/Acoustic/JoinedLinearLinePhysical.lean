module

public import NLW.Acoustic.JoinedLinearLineClass
public import NLW.Acoustic.JoinedLinearLineField
public import NLW.Acoustic.JoinedLinearLinePerturb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The extended interior operator in the physical representation

Proposition 5.3(ii): the extended interior operator on the torus times a compact spatial ball. Its
coefficients at a physical point are computed from the operator on the ball for `κ ≥ K` and from the
operator on the outer interval for `κ < K`, divided by the factor of the sources. The file proves
that this operator, applied to the physical function of a joined field, is the physical value of the
joined operator, also with an additional perturbation given in the physical fields. No continuity of
the coefficients across the interface is asserted.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A second order operator in the physical fields with arbitrary coefficient functions, applied
to a smooth function at a point. -/
@[expose] noncomputable def lineEval (q : JoinedParams) (e : LineCoefficients (Fin 4) (Cell → ℝ))
    (g : Ball) (p : Cell) : ℝ :=
  ∑ k, ∑ l, e.two k l p * (q.linePhys k (q.linePhys l g) : Cell → ℝ) p +
    ∑ k, e.one k p * (q.linePhys k g : Cell → ℝ) p + e.zero p * (g : Cell → ℝ) p

theorem lineEval_coe (q : JoinedParams) (D : LineCoefficients (Fin 4) Ball) (g : Ball) (p : Cell) :
    lineEval q (LineCoefficients.map (fun (d : Ball) => (d : Cell → ℝ)) D) g p =
      (D.apply q.linePhys g : Cell → ℝ) p := by
  simp only [LineCoefficients.apply, AddMemClass.coe_add, Pi.add_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

/-- The value at a point of an operator with coefficients in the algebra of a representation. -/
private theorem applyTo_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : JoinedParams) (e : LineCoefficients (Fin 4) (joinedSmoothAlgebra E)) {φ : E → Cell}
    (hφ : ContDiff ℝ ∞ φ) (g : Ball) (z : E) :
    (e.applyTo (linePullback φ hφ).toLinearMap q.linePhys g : E → ℝ) z =
      ∑ k, ∑ l, (e.two k l : E → ℝ) z * (q.linePhys k (q.linePhys l g) : Cell → ℝ) (φ z) +
        ∑ k, (e.one k : E → ℝ) z * (q.linePhys k g : Cell → ℝ) (φ z) +
          (e.zero : E → ℝ) z * (g : Cell → ℝ) (φ z) := by
  simp only [LineCoefficients.applyTo, AddMemClass.coe_add, Pi.add_apply,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

/-- The coefficients in the physical fields of `L_b + E`, as functions on the ball. -/
@[expose] noncomputable def JoinedParams.linePhysBall (q : JoinedParams) (E : JoinedSmallOperator) :
    LineCoefficients (Fin 4) Ball :=
  (q.lineBallCoefficients E).pull lineBallDown q.ballField

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The coefficients in the physical fields of `L_x + ∂_x P₁ ∂_x + E`, conjugated with the amplitude,
as functions on the outer interval. -/
@[expose] noncomputable def physOuter (P₁ : Smooth) (E : JoinedSmallOperator) :
    LineCoefficients (Fin 4) Smooth :=
  ((q.lineOuterCoefficients P₁ E).conj q.outerField c.amplitudeFn).pull c.outerDown q.outerField

/-- The coefficients of the extended interior operator in the physical representation. -/
@[expose] noncomputable def physical (P₁ : Smooth) (E : JoinedSmallOperator) :
    LineCoefficients (Fin 4) (Cell → ℝ) where
  two k l p := if ‖p.2‖ ≤ c.rad q.right then
      ((q.linePhysBall E).two k l : Cell → ℝ) (lineBallInverse p)
    else (c.sourceFactor (c.inv ‖p.2‖))⁻¹ * ((c.physOuter P₁ E).two k l : Outer → ℝ)
      (c.outerInverse p)
  one k p := if ‖p.2‖ ≤ c.rad q.right then
      ((q.linePhysBall E).one k : Cell → ℝ) (lineBallInverse p)
    else (c.sourceFactor (c.inv ‖p.2‖))⁻¹ * ((c.physOuter P₁ E).one k : Outer → ℝ)
      (c.outerInverse p)
  zero p := if ‖p.2‖ ≤ c.rad q.right then
      ((q.linePhysBall E).zero : Cell → ℝ) (lineBallInverse p)
    else (c.sourceFactor (c.inv ‖p.2‖))⁻¹ * ((c.physOuter P₁ E).zero : Outer → ℝ)
      (c.outerInverse p)

/-- The physical value of a joined source. -/
@[expose] noncomputable def readSource (h : Ball × Smooth) (p : Cell) : ℝ :=
  if ‖p.2‖ ≤ c.rad q.right then (h.1 : Cell → ℝ) (lineBallInverse p)
  else (c.sourceFactor (c.inv ‖p.2‖))⁻¹ * (h.2 : Outer → ℝ) (c.outerInverse p)

theorem rad_right_lt_one : c.rad q.right < 1 := (c.rad_mem q.right_mem_overlap).2

/-- For physical points inside the interface the point of the ball has `κ ≥ K`. -/
theorem K_le_ballKappa_inverse {p : Cell} (hp : ‖p.2‖ ≤ c.rad q.right) :
    q.K ≤ q.ballKappa (lineBallInverse p).2 := by
  have hp₁ : ‖p.2‖ < 1 := hp.trans_lt c.rad_right_lt_one
  have h₁ : ‖p.2‖ = Real.tanh (Real.arsinh ‖(lineBallInverse p).2‖) := by
    rw [← norm_lineBallPoint, lineBallPoint_inverse hp₁]
  rw [h₁, c.rad_eq _ q.right_mem_overlap, line_strictMono_tanh.le_iff_le] at hp
  have h₂ : radialKappa q.α q.L (q.xi q.right) = q.K := by
    rw [JoinedParams.xi, radialKappa_radialXi q.alpha_pos q.L_pos (q.kappa_pos _),
      JoinedParams.kappa_eq_of_mem (q.overlap_subset_clampInterval q.right_mem_overlap),
      JoinedParams.right, mul_div_cancel₀ _ q.eps_pos.ne']
    ring
  rw [← h₂]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
    (mul_pos q.alpha_pos q.L_pos).le

private theorem smallOuter_lineAdd (E E' : JoinedSmallOperator) (F : Smooth) :
    q.smallOuter (E.lineAdd E') F = q.smallOuter E F + q.smallOuter E' F := by
  rw [← JoinedSmallOperator.lineOuter_apply, ← JoinedSmallOperator.lineOuter_apply,
    ← JoinedSmallOperator.lineOuter_apply, ← LineCoefficients.add_apply]
  rfl

private theorem smallBall_lineAdd (E E' : JoinedSmallOperator) (f : Ball) :
    q.smallBall (E.lineAdd E') f = q.smallBall E f + q.smallBall E' f := by
  rw [← JoinedSmallOperator.lineBall_apply, ← JoinedSmallOperator.lineBall_apply,
    ← JoinedSmallOperator.lineBall_apply, ← LineCoefficients.add_apply]
  rfl

/-- The sum of two operators which respect the change of representation. -/
theorem _root_.NLW.JoinedSmallOperator.LineTransition.lineAdd {E E' : JoinedSmallOperator}
    (h : E.LineTransition q) (h' : E'.LineTransition q) : (E.lineAdd E').LineTransition q :=
  fun f z hz hy => by
    rw [smallOuter_lineAdd, smallBall_lineAdd, map_add]
    exact congrArg₂ (· + ·) (h f z hz hy) (h' f z hz hy)

/-- An operator whose coefficients vanish at a point. -/
private theorem apply_eq_zero {D : LineCoefficients (Fin 4) Ball} {p : Cell}
    (hD : D.All fun d => (d : Cell → ℝ) p = 0) (g : Ball) :
    (D.apply q.linePhys g : Cell → ℝ) p = 0 := by
  rw [← lineEval_coe]
  have h₁ (k l : Fin 4) : (D.two k l : Cell → ℝ) p = 0 := hD.1 k l
  have h₂ (k : Fin 4) : (D.one k : Cell → ℝ) p = 0 := hD.2.1 k
  have h₃ : (D.zero : Cell → ℝ) p = 0 := hD.2.2
  simp only [lineEval, LineCoefficients.map, h₁, h₂, h₃, zero_mul, sum_const_zero, add_zero]

/-- The operator identity inside the interface. -/
private theorem lineEval_inner {E : JoinedSmallOperator} (hE : E.LineTransition q) (P₁ : Smooth)
    (D : LineCoefficients (Fin 4) Ball) (z : q.fieldSpace) {p : Cell}
    (hp : ‖p.2‖ ≤ c.rad q.right) :
    lineEval q (c.physical P₁ E) (c.readField z) p +
        (D.apply q.linePhys (c.readField z) : Cell → ℝ) p =
      ((q.smoothOperator P₁ (E.lineAdd (c.perturb D)) 0 0 z).1 : Cell → ℝ) (lineBallInverse p) := by
  have hκ := c.K_le_ballKappa_inverse hp
  have hpt := lineBallPoint_inverse (hp.trans_lt c.rad_right_lt_one)
  have hg : ((z : Ball × Smooth).1 : Cell → ℝ) =ᶠ[𝓝 (lineBallInverse p)]
      (lineBallPull (c.readField z) : Cell → ℝ) := by
    have h : 9 / 10 * q.K < q.ballKappa (lineBallInverse p).2 := by linarith [q.K_pos]
    exact ((q.continuous_ballKappa.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds h)).mono fun y hy => (c.lineBallPull_readField z hy).symm
  rw [q.lineOperator_ball (hE.lineAdd (c.perturb_transition D)) P₁ z hκ, smallBall_lineAdd,
    ← add_assoc, ← q.lineBallCoefficients_apply, ← JoinedSmallOperator.lineBall_apply]
  have h₁ := LineCoefficients.apply_congr_germ (X := q.ballField) (q.lineBallCoefficients E) hg
  have h₂ := LineCoefficients.apply_congr_germ (X := q.ballField) (c.perturb D).lineBall hg
  change _ = ((q.lineBallCoefficients E).apply q.ballField (z : Ball × Smooth).1 : Cell → ℝ) _ +
    ((c.perturb D).lineBall.apply q.ballField (z : Ball × Smooth).1 : Cell → ℝ) _
  rw [h₁, h₂, JoinedSmallOperator.lineBall_apply, c.smallBall_perturb_pull, lineBallPull_apply, hpt]
  refine congrArg (· + _) ?_
  have h₃ := LineCoefficients.pull_applyTo (S := lineBallPull.toLinearMap) (X := q.ballField)
    (Y := q.linePhys) (ballField_lineBallPull q) (q.lineBallCoefficients E) (c.readField z)
  have h₄ := applyTo_value q (q.linePhysBall E) contDiff_lineBallPoint (c.readField z)
    (lineBallInverse p)
  rw [hpt] at h₄
  refine Eq.trans ?_ (h₄.symm.trans (congrArg (fun u : Ball => (u : Cell → ℝ) _) h₃))
  simp only [lineEval, physical, ite_eq_left hp]

/-- The operator identity outside the interface. -/
private theorem lineEval_outer (E : JoinedSmallOperator) (P₁ : Smooth)
    {D : LineCoefficients (Fin 4) Ball} {ρ : ℝ} (hρ : ρ ≤ c.rad (-(1 / 2) / q.ε))
    (hD : D.All fun d => ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0) (z : q.fieldSpace) {p : Cell}
    (hp : ¬ ‖p.2‖ ≤ c.rad q.right) :
    lineEval q (c.physical P₁ E) (c.readField z) p +
        (D.apply q.linePhys (c.readField z) : Cell → ℝ) p =
      (c.sourceFactor (c.inv ‖p.2‖))⁻¹ *
        ((q.smoothOperator P₁ (E.lineAdd (c.perturb D)) 0 0 z).2 : Outer → ℝ)
          (c.outerInverse p) := by
  have hp' := not_le.1 hp
  have hp₀ : p.2 ≠ 0 := norm_pos_iff.1 ((c.rad_mem q.right_mem_overlap).1.trans hp')
  have hpt := c.outerPoint_inverse hp₀
  have hs := (c.sourceFactor_pos (c.inv ‖p.2‖)).ne'
  set w := c.outerInverse p with hw
  have hx : w.1 < q.right := by
    refine c.strictAnti_rad.lt_iff_gt.1 ?_
    change c.rad q.right < c.rad (c.inv ‖p.2‖)
    rwa [c.rad_inv]
  have hy : ‖w.2.2‖ = 1 := by
    change ‖‖p.2‖⁻¹ • p.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp₀)]
  have hxr : w.1 ∈ q.lineOuterRange := hx.trans
    (div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos)
  have hloc : w ∈ joinedLinearOrderLocus q.lineOuterRange := ⟨hxr, hy⟩
  have hF := fun v hv => (c.outerPull_readField z (w := v) hv).symm
  rw [q.lineOperator_outer _ P₁ z hx.le hy, smallOuter_lineAdd, ← add_assoc,
    ← q.lineOuterCoefficients_apply]
  change _ = _ * (((q.lineOuterCoefficients P₁ E).apply q.outerField (z : Ball × Smooth).2 :
    Outer → ℝ) w + (q.smallOuter (c.perturb D) (z : Ball × Smooth).2 : Outer → ℝ) w)
  rw [c.smallOuter_perturb_pull D isOpen_Iio subset_rfl (c.readField z) hF hloc, outerPull_apply,
    hpt]
  -- the perturbation
  have hcut : q.lineCut w.1 * (D.apply q.linePhys (c.readField z) : Cell → ℝ) p =
      (D.apply q.linePhys (c.readField z) : Cell → ℝ) p := by
    by_cases h : 1 / 2 ≤ 1 + q.ε * w.1
    · rw [JoinedParams.lineCut_eq_one h, one_mul]
    · have h₁ : w.1 < -(1 / 2) / q.ε := by
        rw [lt_div_iff₀ q.eps_pos]
        linarith
      have h₂ : ρ ≤ ‖p.2‖ := by
        have h₃ := c.strictAnti_rad h₁
        have h₄ : c.rad w.1 = ‖p.2‖ := c.rad_inv _
        linarith
      rw [apply_eq_zero ⟨fun k l => hD.1 k l p h₂, fun k => hD.2.1 k p h₂, hD.2.2 p h₂⟩, mul_zero]
  -- the extended operator
  have h₁ : (z : Ball × Smooth).2 - c.amplitudeFn * c.outerPull (c.readField z) ∈
      lineOuterIdeal q.lineOuterRange := fun v hv => sub_eq_zero.2 (hF v hv)
  have h₂ := sub_eq_zero.1 (LineCoefficients.apply_sub_mem
    (fun i a ha => q.outerField_mem_lineOuterIdeal isOpen_Iio i ha)
      (q.lineOuterCoefficients P₁ E) h₁ w hloc)
  have h₃ := LineCoefficients.pull_applyTo (S := c.outerPull.toLinearMap) (X := q.outerField)
    (Y := q.linePhys) c.outerField_outerPull ((q.lineOuterCoefficients P₁ E).conj q.outerField
      c.amplitudeFn) (c.readField z)
  rw [LineCoefficients.conj_apply] at h₃
  have h₄ := applyTo_value q (c.physOuter P₁ E) c.contDiff_outerPoint (c.readField z) w
  rw [show c.outerPoint w = p from hpt] at h₄
  have h₅ : ((q.lineOuterCoefficients P₁ E).apply q.outerField (z : Ball × Smooth).2 :
      Outer → ℝ) w = _ := h₂.trans ((congrArg (fun u : Smooth => (u : Outer → ℝ) w) h₃).symm.trans h₄)
  rw [h₅]
  have h₆ : lineEval q (c.physical P₁ E) (c.readField z) p = (c.sourceFactor (c.inv ‖p.2‖))⁻¹ *
      (∑ k, ∑ l, ((c.physOuter P₁ E).two k l : Outer → ℝ) w *
        (q.linePhys k (q.linePhys l (c.readField z)) : Cell → ℝ) p +
          ∑ k, ((c.physOuter P₁ E).one k : Outer → ℝ) w *
            (q.linePhys k (c.readField z) : Cell → ℝ) p +
              ((c.physOuter P₁ E).zero : Outer → ℝ) w * (c.readField z : Cell → ℝ) p) := by
    simp only [lineEval, physical, ite_eq_right hp, mul_add, mul_sum, mul_assoc]
    rfl
  have h₇ : c.sourceFactor w.1 = c.sourceFactor (c.inv ‖p.2‖) := rfl
  rw [h₆, h₇]
  conv_lhs => rw [← hcut]
  field_simp

/-- Proposition 5.3(ii): at every physical point the extended operator with the coefficients
`physical P₁ E`, plus a perturbation `D` with smooth physical coefficients which vanish for `ρ ≤
|y|`, applied to the physical function of a smooth joined field, is the physical value of the joined
operator with the small part `E + D`. The radius `ρ` lies in the region `κ ≥ 1/2`, and `E` respects
the change of representation. -/
theorem lineEval_readField {E : JoinedSmallOperator} (hE : E.LineTransition q) (P₁ : Smooth)
    {D : LineCoefficients (Fin 4) Ball} {ρ : ℝ} (hρ : ρ ≤ c.rad (-(1 / 2) / q.ε))
    (hD : D.All fun d => ∀ p : Cell, ρ ≤ ‖p.2‖ → (d : Cell → ℝ) p = 0) (z : q.fieldSpace)
    (p : Cell) :
    lineEval q (c.physical P₁ E) (c.readField z) p +
        (D.apply q.linePhys (c.readField z) : Cell → ℝ) p =
      c.readSource (q.smoothOperator P₁ (E.lineAdd (c.perturb D)) 0 0 z) p := by
  by_cases hp : ‖p.2‖ ≤ c.rad q.right
  · rw [readSource, ite_eq_left hp]
    exact c.lineEval_inner hE P₁ D z hp
  · rw [readSource, ite_eq_right hp]
    exact c.lineEval_outer E P₁ hρ hD z hp

end LineChart

end NLW
