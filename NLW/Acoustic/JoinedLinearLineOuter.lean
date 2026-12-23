module

public import NLW.Acoustic.JoinedLinearLineChart
public import NLW.Radial.JoinedLinearOrderTangent
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical derivatives on the outer interval

Proposition 5.3(ii). For a smooth function `g` of the physical variables the fields `∂_x`, `∂_Ω = Ω
· ∂_Θ` and the scaled rotations of its pullback to the outer interval are combinations of the
pullbacks of `∂_τ g` and `∂_y g` with smooth coefficients. On the unit sphere and for `κ < 1.5 K`
the converse holds. The identities on the unit sphere are identities modulo the ideal of the smooth
functions which vanish there, and the outer fields preserve this ideal.
-/

public section

open Finset Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- A coordinate of the direction on the outer interval. -/
@[expose] noncomputable def lineOuterCoordinate (i : Fin 3) : Smooth :=
  ⟨fun z => z.2.2 i, mem_joinedSmoothAlgebra
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd))⟩

private theorem contDiff_line_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

section Values

variable (q : JoinedParams)

private theorem outerField_none_apply (u : Smooth) (z : Outer) :
    (q.outerField none u : Outer → ℝ) z = fderiv ℝ (u : Outer → ℝ) z (1, 0, 0) := by
  change fderiv ℝ (u : Outer → ℝ) z ((1, 0, 0) + 0) = _
  rw [add_zero]

private theorem outerField_time_apply (u : Smooth) (z : Outer) :
    (q.outerField (some none) u : Outer → ℝ) z = fderiv ℝ (u : Outer → ℝ) z (0, q.Ω, 0) := by
  change q.Ω.1 * fderiv ℝ (u : Outer → ℝ) z ((0, (1, 0), 0) + 0) +
    q.Ω.2 * fderiv ℝ (u : Outer → ℝ) z ((0, (0, 1), 0) + 0) = _
  rw [add_zero, add_zero, ← smul_eq_mul, ← smul_eq_mul (a := q.Ω.2), ← map_smul, ← map_smul,
    ← map_add]
  refine congrArg _ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)) <;> simp

private theorem outerField_rotation_apply (i : Fin 3) (u : Smooth) (z : Outer) :
    (q.outerField (some (some i)) u : Outer → ℝ) z =
      fderiv ℝ (u : Outer → ℝ) z (0, 0, q.S⁻¹ • joinedRotation i z.2.2) := by
  change fderiv ℝ (u : Outer → ℝ) z (0 + joinedOuterRotation q.S i z) = _
  rw [zero_add, joinedOuterRotation_apply]

end Values

/-- A derivative in the variables of the ball in the directions of the time and of space. -/
private theorem line_expand_outer (q : JoinedParams) (g : Ball) (p : Cell) (t : ℝ) (w : Space) :
    fderiv ℝ (g : Cell → ℝ) p (t • q.Ω, w) = q.ε * t * (q.linePhys 0 g : Cell → ℝ) p +
      ∑ i : Fin 3, w i * (q.linePhys i.succ g : Cell → ℝ) p := by
  have h : ((t • q.Ω, w) : Cell) = (q.ε * t) • ((q.ε⁻¹ • q.Ω, 0) : Cell) +
      ∑ i, w i • ((0, ballFrame i) : Cell) := by
    have h₁ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    change ∑ i, w i • ballFrame i = w at h₁
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      simp only [Prod.smul_fst, smul_zero, sum_const_zero, add_zero, smul_smul]
      rw [mul_right_comm, mul_inv_cancel₀ q.eps_pos.ne', one_mul]
    · rw [Prod.snd_add, Prod.snd_sum]
      simp only [Prod.smul_snd, smul_zero, zero_add]
      exact h₁.symm
  rw [h, map_add, map_smul, map_sum, q.linePhys_zero_apply]
  simp only [map_smul, smul_eq_mul, q.linePhys_succ_apply]

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

private theorem fderiv_outerPoint (z w : Outer) : fderiv ℝ c.outerPoint z w =
    (w.2.1 + (w.1 * deriv c.phase z.1) • q.Ω, c.rad z.1 • w.2.2 +
      (w.1 * deriv c.rad z.1) • z.2.2) := by
  have h₁ : HasFDerivAt (fun z : Outer => c.phase z.1) _ z :=
    ((c.contDiff_phase.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h₂ : HasFDerivAt (fun z : Outer => c.rad z.1) _ z :=
    ((c.contDiff_rad.differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h₃ : HasFDerivAt (fun z : Outer => z.2.1) ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ Cell)) z :=
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ Cell)).hasFDerivAt
  have h₄ : HasFDerivAt (fun z : Outer => z.2.2) ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ Cell)) z :=
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ Cell)).hasFDerivAt
  have h : HasFDerivAt c.outerPoint _ z := (h₃.add (h₁.smul_const q.Ω)).prodMk (h₂.smul h₄)
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · change w.2.1 + (deriv c.phase z.1 * w.1) • q.Ω = _
    rw [mul_comm]
  · change c.rad z.1 • w.2.2 + (deriv c.rad z.1 * w.1) • z.2.2 = _
    rw [mul_comm]

/-- The coefficients of the outer fields in the physical fields. -/
@[expose] noncomputable def outerDown : Option (Option (Fin 3)) → Fin 4 → Smooth
  | none => Fin.cases (joinedSmoothRadialFunction (fun x => q.ε * deriv c.phase x)
        (contDiff_const.mul (contDiff_infty_iff_deriv.mp c.contDiff_phase).2))
      fun k => joinedSmoothRadialFunction (deriv c.rad)
        (contDiff_infty_iff_deriv.mp c.contDiff_rad).2 * lineOuterCoordinate k
  | some none => Fin.cases (algebraMap ℝ Smooth q.ε) fun _ => 0
  | some (some i) => Fin.cases 0 fun k =>
      joinedSmoothRadialFunction (fun x => q.S⁻¹ * c.rad x) (contDiff_const.mul c.contDiff_rad) *
        ((if k = i + 1 then lineOuterCoordinate i else 0) -
          if k = i then lineOuterCoordinate (i + 1) else 0)

/-- The outer fields of the pullback of a physical function. -/
theorem outerField_outerPull (i : Option (Option (Fin 3))) (g : Ball) :
    q.outerField i (c.outerPull g) = ∑ k, c.outerDown i k * c.outerPull (q.linePhys k g) := by
  refine Subtype.ext <| funext fun z => ?_
  rw [Fin.sum_univ_succ]
  simp only [AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rcases i with _ | _ | i
  · rw [outerField_none_apply, outerPull, fderiv_linePullback c.contDiff_outerPoint g
      (w' := ((deriv c.phase z.1) • q.Ω, deriv c.rad z.1 • z.2.2))
      (by rw [fderiv_outerPoint]; simp), line_expand_outer]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => ?_)
    rfl
  · rw [outerField_time_apply, outerPull, fderiv_linePullback c.contDiff_outerPoint g
      (w' := ((1 : ℝ) • q.Ω, 0)) (by rw [fderiv_outerPoint]; simp), line_expand_outer]
    refine congrArg₂ (· + ·) (by rw [mul_one]; rfl) (sum_congr rfl fun k _ => ?_)
    exact (zero_mul _).trans (zero_mul _).symm
  · rw [outerField_rotation_apply, outerPull, fderiv_linePullback c.contDiff_outerPoint g
      (w' := ((0 : ℝ) • q.Ω, c.rad z.1 • q.S⁻¹ • joinedRotation i z.2.2))
      (by rw [fderiv_outerPoint]; simp), line_expand_outer]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun k _ => ?_)
    · rw [mul_zero, zero_mul]
      exact (zero_mul _).symm
    · have h : (joinedRotation i z.2.2) k = (if k = i + 1 then z.2.2 i else 0) -
          if k = i then z.2.2 (i + 1) else 0 := by
        simp [joinedRotation]
      change c.rad z.1 * (q.S⁻¹ * (joinedRotation i z.2.2) k) *
          (q.linePhys k.succ g : Cell → ℝ) (c.outerPoint z) =
        q.S⁻¹ * c.rad z.1 * ((((if k = i + 1 then lineOuterCoordinate i else 0) -
          if k = i then lineOuterCoordinate (i + 1) else 0 : Smooth) : Outer → ℝ) z) *
            (q.linePhys k.succ g : Cell → ℝ) (c.outerPoint z)
      have h' : (((if k = i + 1 then lineOuterCoordinate i else 0) -
          if k = i then lineOuterCoordinate (i + 1) else 0 : Smooth) : Outer → ℝ) z =
            (joinedRotation i z.2.2) k := by
        rw [h]
        change ((if k = i + 1 then lineOuterCoordinate i else 0 : Smooth) : Outer → ℝ) z -
          ((if k = i then lineOuterCoordinate (i + 1) else 0 : Smooth) : Outer → ℝ) z = _
        split_ifs <;> rfl
      rw [h']
      ring

/-- The outer interval `κ < 1.5 K`. -/
@[expose] noncomputable def _root_.NLW.JoinedParams.lineOuterRange (q : JoinedParams) : Set ℝ :=
  Iio ((3 / 2 * q.K - 1) / q.ε)

/-- The coefficients of the physical fields in the outer fields. -/
@[expose] noncomputable def outerUp : Fin 4 → Option (Option (Fin 3)) → Smooth :=
  Fin.cases (fun i => i.elim 0 fun i => i.elim (algebraMap ℝ Smooth q.ε⁻¹) fun _ => 0) fun k i =>
    i.elim (joinedSmoothRadialFunction (fun x => deriv c.inv (c.rad x))
        ((contDiff_infty_iff_deriv.mp c.contDiff_inv).2.comp c.contDiff_rad) *
          lineOuterCoordinate k) fun i => i.elim
      (joinedSmoothRadialFunction (fun x => -(deriv c.inv (c.rad x) * deriv c.phase x))
        (((contDiff_infty_iff_deriv.mp c.contDiff_inv).2.comp c.contDiff_rad).mul
          (contDiff_infty_iff_deriv.mp c.contDiff_phase).2).neg * lineOuterCoordinate k) fun j =>
      joinedSmoothRadialFunction (fun x => q.S * c.radInv x) (contDiff_const.mul c.contDiff_radInv) *
        ((if j = k + 2 then lineOuterCoordinate (k + 2) else 0) -
          if j = k then lineOuterCoordinate (k + 1) else 0)

private theorem ite_apply (P : Prop) [Decidable P] (u : Smooth) (z : Outer) :
    ((if P then u else 0 : Smooth) : Outer → ℝ) z = if P then (u : Outer → ℝ) z else 0 := by
  split_ifs <;> rfl

/-- The values of the outer fields of a pullback. -/
private theorem outerField_values (g : Ball) (z : Outer) :
    let a (k : Fin 3) := (q.linePhys k.succ g : Cell → ℝ) (c.outerPoint z)
    let a₀ := (q.linePhys 0 g : Cell → ℝ) (c.outerPoint z)
    (q.outerField none (c.outerPull g) : Outer → ℝ) z =
        q.ε * deriv c.phase z.1 * a₀ + deriv c.rad z.1 * ∑ k, z.2.2 k * a k ∧
      (q.outerField (some none) (c.outerPull g) : Outer → ℝ) z = q.ε * a₀ ∧
      ∀ i, (q.outerField (some (some i)) (c.outerPull g) : Outer → ℝ) z =
        q.S⁻¹ * c.rad z.1 * (z.2.2 i * a (i + 1) - z.2.2 (i + 1) * a i) := by
  intro a a₀
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [outerField_outerPull, Fin.sum_univ_succ, mul_sum]
    simp only [AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum,
      Finset.sum_apply]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => mul_assoc _ _ _)
  · rw [outerField_outerPull, Fin.sum_univ_succ]
    have h : ∑ k : Fin 3, c.outerDown (some none) k.succ * c.outerPull (q.linePhys k.succ g) = 0 :=
      sum_eq_zero fun k _ => zero_mul _
    rw [h, add_zero]
    rfl
  · rw [outerField_outerPull, Fin.sum_univ_succ]
    have h : c.outerDown (some (some i)) 0 * c.outerPull (q.linePhys 0 g) = 0 := zero_mul _
    rw [h, zero_add]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have h₁ (k : Fin 3) : ((c.outerDown (some (some i)) k.succ * c.outerPull (q.linePhys k.succ g) :
        Smooth) : Outer → ℝ) z = q.S⁻¹ * c.rad z.1 * ((if k = i + 1 then z.2.2 i * a k else 0) -
          if k = i then z.2.2 (i + 1) * a k else 0) := by
      change q.S⁻¹ * c.rad z.1 * (((if k = i + 1 then lineOuterCoordinate i else 0 : Smooth) :
        Outer → ℝ) z - ((if k = i then lineOuterCoordinate (i + 1) else 0 : Smooth) :
          Outer → ℝ) z) * a k = _
      rw [ite_apply, ite_apply, mul_assoc, sub_mul, ite_mul, ite_mul, zero_mul]
      rfl
    simp only [h₁, ← mul_sum, sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true]

/-- On the unit sphere and for `κ < 1.5 K` the physical fields are combinations of the outer
fields. -/
theorem outerPull_phys_apply (k : Fin 4) (g : Ball) {z : Outer}
    (hz : z ∈ joinedLinearOrderLocus q.lineOuterRange) :
    (c.outerPull (q.linePhys k g) : Outer → ℝ) z =
      (LineCoefficients.field c.outerUp q.outerField k (c.outerPull g) : Outer → ℝ) z := by
  obtain ⟨hx, hy⟩ := hz
  have hr := c.radInv_mul z.1 hx
  have hd := c.deriv_inv_mul z.1
  have hS := q.S_pos.ne'
  have hn : z.2.2 0 ^ 2 + z.2.2 1 ^ 2 + z.2.2 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq z.2.2
    rw [hy, Fin.sum_univ_three, one_pow] at h
    exact h.symm
  obtain ⟨h₁, h₂, h₃⟩ := c.outerField_values g z
  rw [LineCoefficients.field_apply, Fintype.sum_option, Fintype.sum_option]
  simp only [AddMemClass.coe_add, Pi.add_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Fin.cases ?_ (fun k => ?_) k
  · have h₄ : ((c.outerUp 0 none * q.outerField none (c.outerPull g) : Smooth) : Outer → ℝ) z = 0 :=
      zero_mul _
    have h₅ (i : Fin 3) : ((c.outerUp 0 (some (some i)) *
        q.outerField (some (some i)) (c.outerPull g) : Smooth) : Outer → ℝ) z = 0 := zero_mul _
    have h₆ : ((c.outerUp 0 (some none) * q.outerField (some none) (c.outerPull g) : Smooth) :
        Outer → ℝ) z = q.ε⁻¹ * (q.outerField (some none) (c.outerPull g) : Outer → ℝ) z := rfl
    rw [h₄, h₆, h₂]
    simp only [h₅, sum_const_zero, add_zero, zero_add]
    rw [inv_mul_cancel_left₀ q.eps_pos.ne']
    rfl
  · set a : Fin 3 → ℝ := fun k => (q.linePhys k.succ g : Cell → ℝ) (c.outerPoint z) with ha
    set a₀ := (q.linePhys 0 g : Cell → ℝ) (c.outerPoint z)
    set ρ := deriv c.inv (c.rad z.1)
    have h₄ : ((c.outerUp k.succ none * q.outerField none (c.outerPull g) : Smooth) : Outer → ℝ) z =
        ρ * z.2.2 k * (q.ε * deriv c.phase z.1 * a₀ + deriv c.rad z.1 * ∑ k, z.2.2 k * a k) := by
      rw [← h₁]
      rfl
    have h₅ : ((c.outerUp k.succ (some none) * q.outerField (some none) (c.outerPull g) : Smooth) :
        Outer → ℝ) z = -(ρ * deriv c.phase z.1) * z.2.2 k * (q.ε * a₀) := by
      rw [← h₂]
      rfl
    have h₆ (j : Fin 3) : ((c.outerUp k.succ (some (some j)) *
        q.outerField (some (some j)) (c.outerPull g) : Smooth) : Outer → ℝ) z =
          q.S * c.radInv z.1 * ((if j = k + 2 then z.2.2 (k + 2) else 0) -
            if j = k then z.2.2 (k + 1) else 0) *
              (q.S⁻¹ * c.rad z.1 * (z.2.2 j * a (j + 1) - z.2.2 (j + 1) * a j)) := by
      rw [← h₃]
      change q.S * c.radInv z.1 * (((if j = k + 2 then lineOuterCoordinate (k + 2) else 0 :
        Smooth) : Outer → ℝ) z - ((if j = k then lineOuterCoordinate (k + 1) else 0 : Smooth) :
          Outer → ℝ) z) * _ = _
      rw [ite_apply, ite_apply]
      rfl
    have h₇ : (c.outerPull (q.linePhys k.succ g) : Outer → ℝ) z = a k := rfl
    have h₈ : q.S * c.radInv z.1 * (q.S⁻¹ * c.rad z.1) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hS, one_mul, hr]
    rw [h₄, h₅, h₇]
    simp only [h₆, Fin.sum_univ_three]
    clear h₁ h₂ h₃ h₄ h₅ h₆ h₇
    generalize deriv c.phase z.1 = φ
    fin_cases k
    · simp
      linear_combination -a 0 * hn -
        z.2.2 0 * (z.2.2 0 * a 0 + z.2.2 1 * a 1 + z.2.2 2 * a 2) * hd -
        (z.2.2 2 * (z.2.2 2 * a 0 - z.2.2 0 * a 2) - z.2.2 1 * (z.2.2 0 * a 1 - z.2.2 1 * a 0)) * h₈
    · simp
      linear_combination -a 1 * hn -
        z.2.2 1 * (z.2.2 0 * a 0 + z.2.2 1 * a 1 + z.2.2 2 * a 2) * hd -
        (z.2.2 0 * (z.2.2 0 * a 1 - z.2.2 1 * a 0) - z.2.2 2 * (z.2.2 1 * a 2 - z.2.2 2 * a 1)) * h₈
    · simp
      linear_combination -a 2 * hn -
        z.2.2 2 * (z.2.2 0 * a 0 + z.2.2 1 * a 1 + z.2.2 2 * a 2) * hd -
        (z.2.2 1 * (z.2.2 1 * a 2 - z.2.2 2 * a 1) - z.2.2 0 * (z.2.2 2 * a 0 - z.2.2 0 * a 2)) * h₈

end LineChart

section Ideal

variable (q : JoinedParams)

/-- The smooth functions on the outer interval which vanish on the unit sphere over a set `U` of
the outer variable. -/
@[expose] noncomputable def lineOuterIdeal (U : Set ℝ) : Ideal Smooth where
  carrier := {u | ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0}
  add_mem' {u v} hu hv z hz := by
    change (u : Outer → ℝ) z + (v : Outer → ℝ) z = 0
    rw [hu z hz, hv z hz, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a u hu z hz := by
    change (a : Outer → ℝ) z * (u : Outer → ℝ) z = 0
    rw [hu z hz, mul_zero]

theorem mem_lineOuterIdeal {U : Set ℝ} {u : Smooth} : u ∈ lineOuterIdeal U ↔
    ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0 := Iff.rfl

/-- The outer fields preserve the functions which vanish on the unit sphere over an open set. -/
theorem JoinedParams.outerField_mem_lineOuterIdeal {U : Set ℝ} (hU : IsOpen U)
    (i : Option (Option (Fin 3))) {u : Smooth} (hu : u ∈ lineOuterIdeal U) :
    q.outerField i u ∈ lineOuterIdeal U := by
  have h (j : Option (Fin 2 ⊕ Fin 3)) := joinedLinearOrder_letter_eq_zero (S := q.S) hU hu j
  intro z hz
  rcases i with _ | _ | i
  · exact h none z hz
  · change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) u : Outer → ℝ) z +
      q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) u : Outer → ℝ) z = 0
    have h₀ : (joinedSmoothLetter q.S (Sum.inl 0) u : Outer → ℝ) z = 0 := h (some (Sum.inl 0)) z hz
    have h₁ : (joinedSmoothLetter q.S (Sum.inl 1) u : Outer → ℝ) z = 0 := h (some (Sum.inl 1)) z hz
    rw [h₀, h₁, mul_zero, mul_zero, add_zero]
  · exact h (some (Sum.inr i)) z hz

/-- The physical fields are combinations of the outer fields, modulo the functions vanishing on
the unit sphere over a set contained in `κ < 1.5 K`. -/
theorem LineChart.outerPull_phys_sub_mem {q : JoinedParams} (c : LineChart q) {U : Set ℝ}
    (hU : U ⊆ q.lineOuterRange) (k : Fin 4) (g : Ball) : c.outerPull (q.linePhys k g) -
      LineCoefficients.field c.outerUp q.outerField k (c.outerPull g) ∈ lineOuterIdeal U :=
  fun _ hz => sub_eq_zero.2 (c.outerPull_phys_apply k g ⟨hU hz.1, hz.2⟩)

end Ideal

end NLW
