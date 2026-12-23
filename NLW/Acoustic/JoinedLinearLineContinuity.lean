module

public import NLW.Acoustic.JoinedLinearLinePhysical
public import NLW.Acoustic.JoinedLinearLineTorus
import all NLW.Acoustic.JoinedLinearLinePhysical
import NLW.Radial.JoinedLinearDefsConjugate
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuity of the coefficients of the extended operator

Proposition 5.3(ii): the extended interior operator (`𝒫` in (5.8)) in a single physical
representation. The coefficients computed from the ball and from the outer interval agree near the
interface, because the operators `L_b + E` and `L_z + E^♯` represent each other there and `P₁`
vanishes, and an operator of second order determines its coefficients, the second order ones up to
symmetrization. Hence the symmetrized coefficients in the physical representation are continuous on
all of space.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The coefficients of an operator in the physical fields, with the second order part
symmetrized. -/
@[expose] noncomputable def lineSym (e : LineCoefficients (Fin 4) (Cell → ℝ)) : Q → Cell → ℝ
  | none => e.zero
  | some (.inl i) => e.one i
  | some (.inr (i, j)) => fun p => (e.two i j p + e.two j i p) / 2

section Extract

variable {q : JoinedParams}

/-- The coordinate functions dual to the four physical directions. -/
private noncomputable def dual (q : JoinedParams) : Fin 4 → Cell →L[ℝ] ℝ :=
  Fin.cases ((q.ε / q.Ω.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space))
    fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space)

private theorem dual_step (hΩ : q.Ω.1 ≠ 0) (a b : Fin 4) :
    dual q a (q.lineStep b) = if a = b then 1 else 0 := by
  have hε := q.eps_pos.ne'
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · change q.ε / q.Ω.1 * (1 * (q.ε⁻¹ * q.Ω.1)) = _
    rw [ite_eq_left rfl]
    field_simp
  · change q.ε / q.Ω.1 * (0 * (q.ε⁻¹ * q.Ω.1)) = _
    rw [zero_mul, mul_zero, ite_eq_right (Fin.succ_ne_zero j).symm]
  · change (0 : Space) i = _
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    rfl
  · change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i = _
    rw [Pi.single_apply]
    exact if_congr (Fin.succ_inj).symm rfl rfl

/-- The coordinate functions centered at a point. -/
private noncomputable def coord (q : JoinedParams) (p : Cell) (a : Fin 4) : Ball :=
  ⟨fun y => dual q a (y - p), mem_joinedSmoothAlgebra
    ((dual q a).contDiff.comp (contDiff_id.sub contDiff_const))⟩

private theorem phys_coord (hΩ : q.Ω.1 ≠ 0) (p : Cell) (a b : Fin 4) :
    q.linePhys b (coord q p a) = if a = b then 1 else 0 := by
  refine Subtype.ext (funext fun y => ?_)
  have h : HasFDerivAt (fun y => dual q a (y - p)) (dual q a) y := by
    have h₁ := (dual q a).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
    exact h₁
  rw [linePhys_eq_fderiv]
  change fderiv ℝ (fun y => dual q a (y - p)) y (q.lineStep b) = _
  rw [h.fderiv, dual_step hΩ]
  split <;> rfl

private theorem coord_self (p : Cell) (a : Fin 4) : (coord q p a : Cell → ℝ) p = 0 := by
  change dual q a (p - p) = 0
  rw [sub_self, map_zero]

/-- An operator of second order determines its symmetrized coefficients at a point. -/
theorem lineSym_eq_of_lineEval (hΩ : q.Ω.1 ≠ 0) {e e' : LineCoefficients (Fin 4) (Cell → ℝ)} {p : Cell}
    (h : ∀ g : Ball, lineEval q e g p = lineEval q e' g p) (a : Q) : lineSym e a p = lineSym e' a p := by
  have hone (e : LineCoefficients (Fin 4) (Cell → ℝ)) : lineEval q e 1 p = e.zero p := by
    have h₁ (k : Fin 4) : q.linePhys k (1 : Ball) = 0 := Derivation.map_one_eq_zero _
    simp only [lineEval, h₁, map_zero]
    change ∑ k, ∑ l, e.two k l p * (0 : ℝ) + ∑ k, e.one k p * (0 : ℝ) + e.zero p * 1 = _
    simp
  have hval (P : Prop) [Decidable P] : ((if P then 1 else 0 : Ball) : Cell → ℝ) p =
      if P then 1 else 0 := by split <;> rfl
  have hfirst (e : LineCoefficients (Fin 4) (Cell → ℝ)) (i : Fin 4) :
      lineEval q e (coord q p i) p = e.one i p := by
    have h₁ (k l : Fin 4) : (q.linePhys k (q.linePhys l (coord q p i)) : Cell → ℝ) p = 0 := by
      rw [phys_coord hΩ]
      split
      · rw [Derivation.map_one_eq_zero]
        rfl
      · rw [map_zero]
        rfl
    have h₂ (k : Fin 4) : (q.linePhys k (coord q p i) : Cell → ℝ) p = if i = k then 1 else 0 := by
      rw [phys_coord hΩ, hval]
    simp only [lineEval, h₁, h₂, coord_self]
    simp
  have hsecond (e : LineCoefficients (Fin 4) (Cell → ℝ)) (i j : Fin 4) :
      lineEval q e (coord q p i * coord q p j) p = e.two i j p + e.two j i p := by
    have h₁ (l : Fin 4) : q.linePhys l (coord q p i * coord q p j) =
        coord q p i * (if j = l then 1 else 0) + coord q p j * (if i = l then 1 else 0) := by
      rw [Derivation.leibniz, phys_coord hΩ, phys_coord hΩ]
      rfl
    have h₂ (k l : Fin 4) : (q.linePhys k (q.linePhys l (coord q p i * coord q p j)) : Cell → ℝ) p =
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if j = k then 1 else 0) * (if i = l then 1 else 0) := by
      have h₃ (P : Prop) [Decidable P] : q.linePhys k (if P then 1 else 0 : Ball) = 0 := by
        split
        · exact Derivation.map_one_eq_zero _
        · exact map_zero _
      rw [h₁, map_add, Derivation.leibniz, Derivation.leibniz, h₃, h₃, phys_coord hΩ, phys_coord hΩ,
        smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul]
      change ((if j = l then 1 else 0 : Ball) : Cell → ℝ) p * ((if i = k then 1 else 0 : Ball) :
        Cell → ℝ) p + ((if i = l then 1 else 0 : Ball) : Cell → ℝ) p *
          ((if j = k then 1 else 0 : Ball) : Cell → ℝ) p = _
      rw [hval, hval, hval, hval]
      ring
    have h₄ (l : Fin 4) : (q.linePhys l (coord q p i * coord q p j) : Cell → ℝ) p = 0 := by
      rw [h₁]
      change (coord q p i : Cell → ℝ) p * _ + (coord q p j : Cell → ℝ) p * _ = 0
      rw [coord_self, coord_self, zero_mul, zero_mul, add_zero]
    have h₅ : ((coord q p i * coord q p j : Ball) : Cell → ℝ) p = 0 := by
      change (coord q p i : Cell → ℝ) p * _ = 0
      rw [coord_self, zero_mul]
    simp only [lineEval, h₂, h₄, h₅, mul_zero, sum_const_zero, add_zero, mul_add, sum_add_distrib]
    simp
  rcases a with _ | i | ⟨i, j⟩
  · change e.zero p = e'.zero p
    rw [← hone, ← hone, h]
  · change e.one i p = e'.one i p
    rw [← hfirst, ← hfirst, h]
  · change (e.two i j p + e.two j i p) / 2 = (e'.two i j p + e'.two j i p) / 2
    rw [← hsecond, ← hsecond, h]

end Extract

section Interface

variable {q : JoinedParams} (c : LineChart q)

/-- The coefficients computed from the operator on the ball. -/
private noncomputable def fromBall (q : JoinedParams) (E : JoinedSmallOperator) :
    LineCoefficients (Fin 4) (Cell → ℝ) :=
  LineCoefficients.map (fun (d : Ball) p => (d : Cell → ℝ) (lineBallInverse p)) (q.linePhysBall E)

/-- The coefficients computed from the operator on the outer interval. -/
private noncomputable def fromOuter (P₁ : Smooth) (E : JoinedSmallOperator) :
    LineCoefficients (Fin 4) (Cell → ℝ) :=
  LineCoefficients.map (fun (d : Smooth) p => (c.sourceFactor (c.inv ‖p.2‖))⁻¹ *
    (d : Outer → ℝ) (c.outerInverse p)) (c.physOuter P₁ E)

/-- Near the interface the two computations of the operator agree on all smooth functions. -/
private theorem lineEval_agree {P₁ : Smooth}
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : JoinedSmallOperator} (hE : E.LineTransition q) {p : Cell} (hp₀ : p.2 ≠ 0)
    (hp : c.inv ‖p.2‖ ∈ q.innerOverlap) (g : Ball) :
    lineEval q (fromBall q E) g p = lineEval q (fromOuter c P₁ E) g p := by
  let w := c.outerInverse p
  have hpt : c.outerPoint w = p := c.outerPoint_inverse hp₀
  have hy : ‖w.2.2‖ = 1 := by
    change ‖‖p.2‖⁻¹ • p.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp₀)]
  have hx : w.1 ∈ q.innerOverlap := hp
  have hxo := q.innerOverlap_subset hx
  have hball : q.outerPoint w = lineBallInverse p := by
    rw [← hpt, ← c.lineBallPoint_outerPoint hxo hy, lineBallInverse_point]
  have hpb : lineBallPoint (lineBallInverse p) = p := by
    rw [← hball, c.lineBallPoint_outerPoint hxo hy, hpt]
  let f : Ball := lineBallPull g
  -- the operator on the ball
  have h₁ : lineEval q (fromBall q E) g p =
      ((q.lineBallCoefficients E).apply q.ballField f : Cell → ℝ) (lineBallInverse p) := by
    have h₃ := LineCoefficients.pull_applyTo (S := lineBallPull.toLinearMap) (X := q.ballField)
      (Y := q.linePhys) (ballField_lineBallPull q) (q.lineBallCoefficients E) g
    have h₄ := applyTo_value q (q.linePhysBall E) contDiff_lineBallPoint g (lineBallInverse p)
    rw [hpb] at h₄
    exact h₄.symm.trans (congrArg (fun u : Ball => (u : Cell → ℝ) _) h₃)
  -- the operator on the outer interval
  have h₂ : lineEval q (fromOuter c P₁ E) g p = (c.sourceFactor w.1)⁻¹ *
      ((q.lineOuterCoefficients P₁ E).apply q.outerField (c.amplitudeFn * c.outerPull g) :
        Outer → ℝ) w := by
    have h₃ := LineCoefficients.pull_applyTo (S := c.outerPull.toLinearMap) (X := q.outerField)
      (Y := q.linePhys) c.outerField_outerPull ((q.lineOuterCoefficients P₁ E).conj q.outerField
        c.amplitudeFn) g
    rw [LineCoefficients.conj_apply] at h₃
    have h₄ := applyTo_value q (c.physOuter P₁ E) c.contDiff_outerPoint g w
    rw [hpt] at h₄
    have h₅ := h₄.symm.trans (congrArg (fun u : Smooth => (u : Outer → ℝ) w) h₃)
    change _ = _ * ((q.lineOuterCoefficients P₁ E).apply q.outerField
      (c.amplitudeFn * c.outerPull.toLinearMap g) : Outer → ℝ) w
    rw [← h₅]
    simp only [lineEval, fromOuter, LineCoefficients.map, mul_add, mul_sum, mul_assoc]
    rfl
  have h₃ : c.amplitudeFn * c.outerPull g - q.transition f ∈ lineOuterIdeal q.innerOverlap :=
    fun v hv => by
      have hv' := q.innerOverlap_subset hv.1
      change c.amplitude v.1 * (g : Cell → ℝ) (c.outerPoint v) -
        q.amplitude v.1 * (g : Cell → ℝ) (lineBallPoint (q.outerPoint v)) = 0
      rw [c.lineBallPoint_outerPoint hv' hv.2, c.amplitude_eq _ hv', sub_self]
  have h₄ := sub_eq_zero.1 (LineCoefficients.apply_sub_mem
    (fun i a ha => q.outerField_mem_lineOuterIdeal isOpen_Ioo i ha)
      (q.lineOuterCoefficients P₁ E) h₃ w ⟨hx, hy⟩)
  have hP₁ : (joinedSmoothRadial (P₁ * joinedSmoothRadial (q.transition f)) : Outer → ℝ) w = 0 := by
    have hκ : 1 / 2 * q.K < 1 + q.ε * w.1 := by
      have h := (q.mem_overlap.1 hxo).1
      linarith [q.K_pos]
    have hc : Continuous fun v : Outer => 1 + q.ε * v.1 :=
      continuous_const.add (continuous_const.mul continuous_fst)
    have h₅ : ((P₁ * joinedSmoothRadial (q.transition f) : Smooth) : Outer → ℝ) =ᶠ[𝓝 w]
        ((0 : Smooth) : Outer → ℝ) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hκ)] with v hv
      change (P₁ : Outer → ℝ) v * _ = 0
      rw [hP' v hv, zero_mul]
    have h₆ := (joinedLinearDerivation_congr joinedSmoothRadial h₅).self_of_nhds
    rwa [map_zero] at h₆
  have hs : c.sourceFactor w.1 = q.sourceFactor w.1 := c.sourceFactor_eq _ hxo
  rw [h₁, h₂, h₄, q.lineOuterCoefficients_apply, q.lineBallCoefficients_apply, ← hball]
  change (q.ballOperator f : Cell → ℝ) (q.outerPoint w) + (q.smallBall E f : Cell → ℝ)
    (q.outerPoint w) = (c.sourceFactor w.1)⁻¹ * (((q.calculus P₁ 0).L (q.transition f) : Outer → ℝ) w +
      (joinedSmoothRadial (P₁ * joinedSmoothRadial (q.transition f)) : Outer → ℝ) w +
        (q.smallOuter E (q.transition f) : Outer → ℝ) w)
  rw [hP₁, q.outer_transition P₁ 0 f (q.overlap_subset_clampInterval hxo) hy, hE f w hx hy, add_zero, hs]
  change _ = (q.sourceFactor w.1)⁻¹ * (q.sourceFactor w.1 * (q.ballOperator f : Cell → ℝ)
    (q.outerPoint w) + q.sourceFactor w.1 * (q.smallBall E f : Cell → ℝ) (q.outerPoint w))
  rw [← mul_add, inv_mul_cancel_left₀ (q.sourceFactor_pos _).ne']

/-- Proposition 5.3(ii): the symmetrized coefficients of the extended operator in the physical
representation are continuous on all of space, also across the interface. The operator `E` respects
the change of representation, `P₁` vanishes for `κ > K / 2`, and `Ω.1 ≠ 0`. -/
theorem LineChart.continuous_physical (hΩ : q.Ω.1 ≠ 0) {P₁ : Smooth}
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : JoinedSmallOperator} (hE : E.LineTransition q) (a : Q) :
    Continuous (lineSym (c.physical P₁ E) a) := by
  have hnorm : Continuous fun p : Cell => ‖p.2‖ := continuous_norm.comp continuous_snd
  have hin (p : Cell) (hp : ‖p.2‖ ≤ c.rad q.right) :
      lineSym (c.physical P₁ E) a p = lineSym (fromBall q E) a p := by
    rcases a with _ | i | ⟨i, j⟩ <;>
      simp only [lineSym, LineChart.physical, ite_eq_left hp] <;> rfl
  have hout (p : Cell) (hp : ¬ ‖p.2‖ ≤ c.rad q.right) :
      lineSym (c.physical P₁ E) a p = lineSym (fromOuter c P₁ E) a p := by
    rcases a with _ | i | ⟨i, j⟩ <;>
      simp only [lineSym, LineChart.physical, ite_eq_right hp] <;> rfl
  have hballc (p : Cell) (hp : ‖p.2‖ < 1) : ContinuousAt (lineSym (fromBall q E) a) p := by
    have h (d : Ball) : ContinuousAt (fun p => (d : Cell → ℝ) (lineBallInverse p)) p :=
      ((joinedSmoothAlgebra_contDiff d).continuous.continuousAt).comp
        (contDiffAt_lineBallInverse hp).continuousAt
    rcases a with _ | i | ⟨i, j⟩
    · exact h (q.linePhysBall E).zero
    · exact h ((q.linePhysBall E).one i)
    · exact ((h ((q.linePhysBall E).two i j)).add (h ((q.linePhysBall E).two j i))).div_const 2
  have houtc (p : Cell) (hp : p.2 ≠ 0) : ContinuousAt (lineSym (fromOuter c P₁ E) a) p := by
    have h (d : Smooth) : ContinuousAt (fun p : Cell => (c.sourceFactor (c.inv ‖p.2‖))⁻¹ *
        (d : Outer → ℝ) (c.outerInverse p)) p :=
      (((c.contDiff_sourceFactor.continuous.comp (c.contDiff_inv.continuous.comp hnorm)).inv₀
        fun p => (c.sourceFactor_pos _).ne').continuousAt).mul
          (((joinedSmoothAlgebra_contDiff d).continuous.continuousAt).comp
            (c.contDiffAt_outerInverse hp).continuousAt)
    rcases a with _ | i | ⟨i, j⟩
    · exact h (c.physOuter P₁ E).zero
    · exact h ((c.physOuter P₁ E).one i)
    · exact ((h ((c.physOuter P₁ E).two i j)).add (h ((c.physOuter P₁ E).two j i))).div_const 2
  have hr₀ := (c.rad_mem q.right_mem_overlap).1
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases lt_trichotomy ‖p.2‖ (c.rad q.right) with hp | hp | hp
  · refine (hballc p (hp.trans c.rad_right_lt_one)).congr ?_
    exact (hnorm.continuousAt.eventually (gt_mem_nhds hp)).mono fun x hx => (hin x (le_of_lt hx)).symm
  · refine (hballc p (hp.trans_lt c.rad_right_lt_one)).congr ?_
    have hmem : c.inv ‖p.2‖ ∈ q.innerOverlap := by
      rw [hp, c.inv_rad]
      exact ⟨div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos,
        div_lt_div_of_pos_right (by linarith [q.K_pos]) q.eps_pos⟩
    have h₁ := (c.contDiff_inv.continuous.comp hnorm).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hmem)
    have h₂ := hnorm.continuousAt.eventually (lt_mem_nhds (hr₀.trans_eq hp.symm))
    filter_upwards [h₁, h₂] with x hx hx₀
    by_cases hx' : ‖x.2‖ ≤ c.rad q.right
    · exact (hin x hx').symm
    · rw [hout x hx']
      exact lineSym_eq_of_lineEval hΩ (lineEval_agree c hP' hE (norm_pos_iff.1 hx₀) hx) a
  · refine (houtc p (norm_pos_iff.1 (hr₀.trans hp))).congr ?_
    exact (hnorm.continuousAt.eventually (lt_mem_nhds hp)).mono fun x hx =>
      (hout x (not_le.2 hx)).symm

end Interface

end NLW
