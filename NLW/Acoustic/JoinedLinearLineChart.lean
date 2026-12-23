module

public import NLW.Acoustic.JoinedLinearLineDefs
public import NLW.Acoustic.JoinedLinearLineFrame
public import NLW.Radial.JoinedLinearDefsRates
import all NLW.Radial.JoinedHighOrderCloseModel
import all NLW.Radial.JoinedRegularizationCompact
import NLW.Radial.JoinedLinearDefsBallField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The physical representation of the extended interior

Proposition 5.3(ii): the extended interior problem, which has two representations related by (5.2),
is expressed here in a single physical representation on a compact spatial ball. The physical
variables are the two angles, with period one, and a point `y` of the unit ball. On the hyperboloid
coordinates `Y` of the ball of Section 5.1 the physical point is `Y / √(1 + |Y|²)`. On the outer
interval the physical point is `rad(x) ω`, where `x` is the outer variable (`z` in the paper). The
radius `rad` is a smooth strictly decreasing bijection of the line with a smooth inverse, hence with
a nonvanishing derivative, and takes the value one at the artificial endpoint `x₋` (`z₋` in the
paper). Near the interface it is the actual radius `tanh ξ(x)`, and a smooth function `radInv`
equals `1 / rad` for `κ < 1.5 K`; otherwise `rad` is arbitrary. The translation in the direction `Ω`
of the time and the two positive factors are smooth functions which are arbitrary away from the
interface. All these data form a structure `LineChart`.

The file defines the two pullbacks of smooth functions of the physical variables. For the pullback
to the ball it computes the directional derivatives of Section 5.1 through the derivatives `∂_τ` in
the slow time and `∂_y` in space.
-/

public section

open Finset Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The composition of smooth functions with a smooth map. -/
@[expose] def linePullback (φ : E → F) (hφ : ContDiff ℝ ∞ φ) :
    joinedSmoothAlgebra F →ₐ[ℝ] joinedSmoothAlgebra E where
  toFun g := ⟨fun z => (g : F → ℝ) (φ z),
    mem_joinedSmoothAlgebra ((joinedSmoothAlgebra_contDiff g).comp hφ)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem linePullback_apply (φ : E → F) (hφ : ContDiff ℝ ∞ φ) (g : joinedSmoothAlgebra F) (z : E) :
    (linePullback φ hφ g : E → ℝ) z = (g : F → ℝ) (φ z) := rfl

theorem fderiv_linePullback {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (g : joinedSmoothAlgebra F) {z w : E}
    {w' : F} (h : fderiv ℝ φ z w = w') : fderiv ℝ (linePullback φ hφ g : E → ℝ) z w =
      fderiv ℝ (g : F → ℝ) (φ z) w' := by
  have h₁ := (((joinedSmoothAlgebra_contDiff g).differentiable (by simp) (φ z)).hasFDerivAt.comp z
    ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  change fderiv ℝ ((g : F → ℝ) ∘ φ) z w = _
  rw [h₁, ContinuousLinearMap.comp_apply, h]

end Pullback

namespace JoinedParams

variable (q : JoinedParams)

/-- The physical fields: `∂_τ = ε⁻¹ Ω · ∂_Θ` for the index `0` and `∂_{y_i}` for `i + 1`. -/
@[expose] noncomputable def linePhys : Fin 4 → Derivation ℝ Ball Ball :=
  Fin.cases (ballTimeField q.ε q.Ω) fun i => ballConstantField (ballFrame i)

theorem linePhys_zero_apply (g : Ball) (p : Cell) : (q.linePhys 0 g : Cell → ℝ) p =
    fderiv ℝ (g : Cell → ℝ) p (q.ε⁻¹ • q.Ω, 0) := by
  change fderiv ℝ (g : Cell → ℝ) p ((q.ε⁻¹ • q.Ω, 0) + 0) = _
  rw [add_zero]

theorem linePhys_succ_apply (i : Fin 3) (g : Ball) (p : Cell) :
    (q.linePhys i.succ g : Cell → ℝ) p = fderiv ℝ (g : Cell → ℝ) p (0, ballFrame i) := by
  change fderiv ℝ (g : Cell → ℝ) p ((0, ballFrame i) + 0) = _
  rw [add_zero]

end JoinedParams

/-- A spatial derivative in the coordinate directions. -/
private theorem line_expand (L : Cell →L[ℝ] ℝ) (w : Space) :
    L (0, w) = ∑ i, w i * L (0, ballFrame i) := by
  have h : ((0, w) : Cell) = ∑ i, w i • ((0, ballFrame i) : Cell) := by
    have h₁ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    change ∑ i, w i • ballFrame i = w at h₁
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact (Finset.sum_eq_zero fun i _ => smul_zero _).symm
    · rw [Prod.snd_sum]
      exact h₁.symm
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

section BallPull

/-- The physical point of a point of the ball in hyperboloid coordinates. -/
@[expose] noncomputable def lineBallPoint (y : Cell) : Cell :=
  (y.1, (joinedHyperboloidTime y.2)⁻¹ • y.2)

theorem contDiff_lineBallPoint : ContDiff ℝ ∞ lineBallPoint :=
  contDiff_fst.prodMk (((contDiff_joinedHyperboloidTime.comp contDiff_snd).inv fun y =>
    (joinedHyperboloidTime_pos y.2).ne').smul contDiff_snd)

/-- The pullback of physical functions to the hyperboloid coordinates. -/
@[expose] noncomputable def lineBallPull : Ball →ₐ[ℝ] Ball :=
  linePullback lineBallPoint contDiff_lineBallPoint

theorem lineBallPull_apply (g : Ball) (y : Cell) :
    (lineBallPull g : Cell → ℝ) y = (g : Cell → ℝ) (lineBallPoint y) := rfl

private theorem hasFDerivAt_time (y : Space) :
    HasFDerivAt joinedHyperboloidTime ((joinedHyperboloidTime y)⁻¹ • innerSL ℝ y) y := by
  have hT := joinedHyperboloidTime_pos y
  have h := (((hasFDerivAt_id y).norm_sq).const_add 1).sqrt (by positivity)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  change 1 / (2 * joinedHyperboloidTime y) * ((2 : ℕ) • ⟪y, w⟫_ℝ) =
    (joinedHyperboloidTime y)⁻¹ * ⟪y, w⟫_ℝ
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private theorem fderiv_lineBallPoint_space (y : Cell) (w : Space) :
    fderiv ℝ lineBallPoint y (0, w) = (0, (joinedHyperboloidTime y.2)⁻¹ • w -
      ((joinedHyperboloidTime y.2)⁻¹ ^ 3 * ⟪y.2, w⟫_ℝ) • y.2) := by
  have hT := (joinedHyperboloidTime_pos y.2).ne'
  have h₁ : HasFDerivAt (fun y : Cell => joinedHyperboloidTime y.2) _ y :=
    (hasFDerivAt_time y.2).comp y hasFDerivAt_snd
  have h₂ := (hasDerivAt_inv hT).comp_hasFDerivAt y h₁
  have h₃ := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk (h₂.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))
  have h₄ : HasFDerivAt lineBallPoint _ y := h₃
  rw [h₄.fderiv]
  refine Prod.ext rfl ?_
  change (joinedHyperboloidTime y.2)⁻¹ • w + (-(joinedHyperboloidTime y.2 ^ 2)⁻¹ *
    ((joinedHyperboloidTime y.2)⁻¹ * ⟪y.2, w⟫_ℝ)) • y.2 = _
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

private theorem fderiv_lineBallPoint_torus (y : Cell) (v : ℝ × ℝ) :
    fderiv ℝ lineBallPoint y (v, 0) = (v, 0) := by
  have hT := (joinedHyperboloidTime_pos y.2).ne'
  have h₁ : HasFDerivAt (fun y : Cell => joinedHyperboloidTime y.2) _ y :=
    (hasFDerivAt_time y.2).comp y hasFDerivAt_snd
  have h₂ := (hasDerivAt_inv hT).comp_hasFDerivAt y h₁
  have h₃ := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk (h₂.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := y)))
  have h₄ : HasFDerivAt lineBallPoint _ y := h₃
  rw [h₄.fderiv]
  refine Prod.ext rfl ?_
  change (joinedHyperboloidTime y.2)⁻¹ • (0 : Space) + (-(joinedHyperboloidTime y.2 ^ 2)⁻¹ *
    ((joinedHyperboloidTime y.2)⁻¹ * ⟪y.2, (0 : Space)⟫_ℝ)) • y.2 = 0
  rw [inner_zero_right, mul_zero, mul_zero, zero_smul, smul_zero, add_zero]

/-- The coefficients of the frame of the ball in the physical fields. -/
@[expose] noncomputable def lineBallDown : Option (Fin 3) → Fin 4 → Ball
  | none => Fin.cases 1 fun _ => 0
  | some i => Fin.cases 0 fun k => ⟨fun y => (if i = k then (joinedHyperboloidTime y.2)⁻¹ else 0) -
      y.2 i * y.2 k * ((joinedHyperboloidTime y.2)⁻¹ ^ 2 * (1 + joinedHyperboloidTime y.2)⁻¹),
        mem_joinedSmoothAlgebra <| by
          have hT := contDiff_joinedHyperboloidTime.comp (contDiff_snd (𝕜 := ℝ) (n := ∞)
            (E := ℝ × ℝ) (F := Space))
          have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Cell => y.2 i :=
            (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
          have h₁ := hT.inv fun y => (joinedHyperboloidTime_pos y.2).ne'
          have h₂ := (contDiff_const (c := (1 : ℝ))).add hT |>.inv fun y => by
            have := joinedHyperboloidTime_pos y.2
            change 1 + joinedHyperboloidTime y.2 ≠ 0
            positivity
          refine ContDiff.sub ?_ (((hc i).mul (hc k)).mul ((h₁.pow 2).mul h₂))
          split
          · exact h₁
          · exact contDiff_const⟩

/-- The coefficients of the physical fields in the frame of the ball. -/
@[expose] noncomputable def lineBallUp : Fin 4 → Option (Fin 3) → Ball :=
  Fin.cases (fun i => i.elim 1 fun _ => 0) fun k i => i.elim 0 fun j =>
    ⟨fun y => (if k = j then joinedHyperboloidTime y.2 else 0) +
      y.2 k * y.2 j * (joinedHyperboloidTime y.2 * (1 + joinedHyperboloidTime y.2)⁻¹),
        mem_joinedSmoothAlgebra <| by
          have hT := contDiff_joinedHyperboloidTime.comp (contDiff_snd (𝕜 := ℝ) (n := ∞)
            (E := ℝ × ℝ) (F := Space))
          have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Cell => y.2 i :=
            (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
          have h₂ := (contDiff_const (c := (1 : ℝ))).add hT |>.inv fun y => by
            have := joinedHyperboloidTime_pos y.2
            change 1 + joinedHyperboloidTime y.2 ≠ 0
            positivity
          refine ContDiff.add ?_ (((hc k).mul (hc j)).mul (hT.mul h₂))
          split
          · exact hT
          · exact contDiff_const⟩

variable (q : JoinedParams)

/-- The spatial derivatives of the pullback at a point in the derivatives of the function at the
physical point. -/
private theorem fderiv_lineBallPull (g : Ball) (y : Cell) (w : Space) :
    fderiv ℝ (lineBallPull g : Cell → ℝ) y (0, w) =
      (joinedHyperboloidTime y.2)⁻¹ * fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, w) -
        (joinedHyperboloidTime y.2)⁻¹ ^ 3 * ⟪y.2, w⟫_ℝ *
          fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, y.2) := by
  rw [lineBallPull, fderiv_linePullback contDiff_lineBallPoint g (fderiv_lineBallPoint_space y w)]
  have h : ((0, (joinedHyperboloidTime y.2)⁻¹ • w -
      ((joinedHyperboloidTime y.2)⁻¹ ^ 3 * ⟪y.2, w⟫_ℝ) • y.2) : Cell) =
        (joinedHyperboloidTime y.2)⁻¹ • ((0, w) : Cell) -
          ((joinedHyperboloidTime y.2)⁻¹ ^ 3 * ⟪y.2, w⟫_ℝ) • ((0, y.2) : Cell) :=
    Prod.ext (by simp) rfl
  rw [h, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem time_sq_sum (y : Space) :
    joinedHyperboloidTime y ^ 2 = 1 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  rw [joinedHyperboloidTime, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]

/-- The values of the frame fields of a pullback. -/
private theorem frame_lineBallPull_apply (i : Fin 3) (g : Ball) (y : Cell) :
    (q.ballField (some i) (lineBallPull g) : Cell → ℝ) y =
      (joinedHyperboloidTime y.2)⁻¹ * fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, ballFrame i) -
        y.2 i * ((joinedHyperboloidTime y.2)⁻¹ ^ 2 * (1 + joinedHyperboloidTime y.2)⁻¹) *
          ∑ k, y.2 k * fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, ballFrame k) := by
  have hT := joinedHyperboloidTime_pos y.2
  have hsq := time_sq_sum y.2
  have hin : ⟪y.2, ballFrame i⟫_ℝ = y.2 i := by
    simp [ballFrame, EuclideanSpace.inner_single_right]
  have hnn : ⟪y.2, y.2⟫_ℝ = joinedHyperboloidTime y.2 ^ 2 - 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hsq]
    ring
  have hL : (q.ballField (some i) (lineBallPull g) : Cell → ℝ) y =
      fderiv ℝ (lineBallPull g : Cell → ℝ) y (0, ballFrame i) +
        y.2 i / (1 + joinedHyperboloidTime y.2) *
          fderiv ℝ (lineBallPull g : Cell → ℝ) y (0, y.2) := by
    change fderiv ℝ (lineBallPull g : Cell → ℝ) y ((0, ballFrame i) + 0) +
      y.2 i / (1 + joinedHyperboloidTime y.2) *
        fderiv ℝ (lineBallPull g : Cell → ℝ) y (0 + (0, y.2)) = _
    rw [add_zero, zero_add]
  rw [hL, fderiv_lineBallPull, fderiv_lineBallPull, line_expand _ y.2, hin, hnn]
  have hT' : 1 + joinedHyperboloidTime y.2 ≠ 0 := by positivity
  field_simp
  ring

/-- The frame of the ball applied to the pullback of a physical function. -/
theorem ballField_lineBallPull (i : Option (Fin 3)) (g : Ball) :
    q.ballField i (lineBallPull g) =
      ∑ k, lineBallDown i k * lineBallPull (q.linePhys k g) := by
  refine Subtype.ext <| funext fun y => ?_
  rw [Fin.sum_univ_succ]
  rcases i with _ | i
  · have h₀ : ∑ k : Fin 3, lineBallDown none k.succ * lineBallPull (q.linePhys k.succ g) = 0 :=
      sum_eq_zero fun k _ => zero_mul _
    rw [h₀, add_zero]
    change fderiv ℝ (lineBallPull g : Cell → ℝ) y ((q.ε⁻¹ • q.Ω, 0) + 0) =
      1 * (q.linePhys 0 g : Cell → ℝ) (lineBallPoint y)
    rw [add_zero, one_mul, q.linePhys_zero_apply, lineBallPull,
      fderiv_linePullback contDiff_lineBallPoint g (fderiv_lineBallPoint_torus y _)]
  · let a (k : Fin 3) : ℝ := fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, ballFrame k)
    have h₀ : lineBallDown (some i) 0 * lineBallPull (q.linePhys 0 g) = 0 := zero_mul _
    rw [h₀, zero_add, frame_lineBallPull_apply]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have h₁ : (joinedHyperboloidTime y.2)⁻¹ * a i =
        ∑ k, (if i = k then (joinedHyperboloidTime y.2)⁻¹ else 0) * a k := by
      simp only [ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ, ite_true]
    change (joinedHyperboloidTime y.2)⁻¹ * a i - _ * ∑ k, y.2 k * a k = _
    rw [h₁, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    change _ = ((if i = k then (joinedHyperboloidTime y.2)⁻¹ else 0) -
      y.2 i * y.2 k * ((joinedHyperboloidTime y.2)⁻¹ ^ 2 * (1 + joinedHyperboloidTime y.2)⁻¹)) *
        (q.linePhys k.succ g : Cell → ℝ) (lineBallPoint y)
    rw [q.linePhys_succ_apply]
    ring

/-- The physical fields in the frame of the ball. -/
theorem lineBallPull_phys (k : Fin 4) (g : Ball) : lineBallPull (q.linePhys k g) =
    LineCoefficients.field lineBallUp q.ballField k (lineBallPull g) := by
  rw [LineCoefficients.field_apply, Fintype.sum_option]
  refine Fin.cases ?_ (fun k => ?_) k
  · have h₀ : ∑ i : Fin 3, lineBallUp 0 (some i) * q.ballField (some i) (lineBallPull g) = 0 :=
      sum_eq_zero fun i _ => zero_mul _
    have h₁ : lineBallUp 0 none * q.ballField none (lineBallPull g) =
      q.ballField none (lineBallPull g) := one_mul _
    have h₂ : ∑ k : Fin 3, lineBallDown none k.succ * lineBallPull (q.linePhys k.succ g) = 0 :=
      sum_eq_zero fun k _ => zero_mul _
    rw [h₀, h₁, add_zero, ballField_lineBallPull, Fin.sum_univ_succ, h₂, add_zero]
    exact (one_mul _).symm
  · refine Subtype.ext <| funext fun y => ?_
    have hT := joinedHyperboloidTime_pos y.2
    have hsq := time_sq_sum y.2
    let a (k : Fin 3) : ℝ := fderiv ℝ (g : Cell → ℝ) (lineBallPoint y) (0, ballFrame k)
    have h₀ : lineBallUp k.succ none * q.ballField none (lineBallPull g) = 0 := zero_mul _
    rw [h₀, zero_add]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have h₁ (j : Fin 3) : ((lineBallUp k.succ (some j) * q.ballField (some j) (lineBallPull g) :
        Ball) : Cell → ℝ) y = ((if k = j then joinedHyperboloidTime y.2 else 0) +
          y.2 k * y.2 j * (joinedHyperboloidTime y.2 * (1 + joinedHyperboloidTime y.2)⁻¹)) *
            ((joinedHyperboloidTime y.2)⁻¹ * a j - y.2 j * ((joinedHyperboloidTime y.2)⁻¹ ^ 2 *
              (1 + joinedHyperboloidTime y.2)⁻¹) * ∑ k, y.2 k * a k) := by
      rw [← frame_lineBallPull_apply q j g y]
      rfl
    have h₂ : (lineBallPull (q.linePhys k.succ g) : Cell → ℝ) y = a k := q.linePhys_succ_apply k g _
    simp only [h₁, h₂, Fin.sum_univ_three]
    have hT' : 1 + joinedHyperboloidTime y.2 ≠ 0 := by positivity
    set T := joinedHyperboloidTime y.2
    fin_cases k
    · simp
      field_simp
      linear_combination (-(y.2 0) * (y.2 0 * a 0 + y.2 1 * a 1 + y.2 2 * a 2)) * hsq
    · simp
      field_simp
      linear_combination (-(y.2 1) * (y.2 0 * a 0 + y.2 1 * a 1 + y.2 2 * a 2)) * hsq
    · simp
      field_simp
      linear_combination (-(y.2 2) * (y.2 0 * a 0 + y.2 1 * a 1 + y.2 2 * a 2)) * hsq

end BallPull

/-- The data of the physical representation on the outer interval. The radius `rad` is a smooth
strictly decreasing function with a smooth inverse `inv`; it is one at `x₋` and equals `tanh ξ` on
the overlap of the two representations. The translation `phase` in the direction of the time and the
positive factors `amplitude`, `sourceFactor` of fields and sources are smooth functions which on the
overlap are those of Section 5.1. The function `radInv` is a smooth extension of `1 / rad` from `κ <
1.5 K`. Beyond the overlap towards the light cone the three functions are arbitrary: in the region
of use they are the actual ones, and past it they may be continued to constants. -/
structure LineChart (q : JoinedParams) where
  /-- The radius of the physical point. -/
  rad : ℝ → ℝ
  /-- The outer variable as a function of the radius. -/
  inv : ℝ → ℝ
  /-- A smooth extension of `1 / rad`. -/
  radInv : ℝ → ℝ
  /-- The translation in the direction of the time. -/
  phase : ℝ → ℝ
  /-- The factor of the fields. -/
  amplitude : ℝ → ℝ
  /-- The factor of the sources. -/
  sourceFactor : ℝ → ℝ
  contDiff_rad : ContDiff ℝ ∞ rad
  contDiff_inv : ContDiff ℝ ∞ inv
  contDiff_radInv : ContDiff ℝ ∞ radInv
  contDiff_phase : ContDiff ℝ ∞ phase
  contDiff_amplitude : ContDiff ℝ ∞ amplitude
  contDiff_sourceFactor : ContDiff ℝ ∞ sourceFactor
  inv_rad : ∀ x, inv (rad x) = x
  rad_inv : ∀ r, rad (inv r) = r
  strictAnti_rad : StrictAnti rad
  rad_left : rad q.left = 1
  radInv_mul : ∀ x < (3 / 2 * q.K - 1) / q.ε, radInv x * rad x = 1
  rad_eq : ∀ x ∈ q.overlap, rad x = Real.tanh (q.xi x)
  phase_eq : ∀ x ∈ q.overlap, phase x = q.phase x
  amplitude_eq : ∀ x ∈ q.overlap, amplitude x = q.amplitude x
  sourceFactor_eq : ∀ x ∈ q.overlap, sourceFactor x = q.sourceFactor x
  amplitude_pos : ∀ x, 0 < amplitude x
  sourceFactor_pos : ∀ x, 0 < sourceFactor x

namespace LineChart

variable {q : JoinedParams} (c : LineChart q)

/-- The derivatives of the radius and of its inverse are reciprocal. -/
theorem deriv_inv_mul (x : ℝ) : deriv c.inv (c.rad x) * deriv c.rad x = 1 := by
  have h₁ := (c.contDiff_inv.differentiable (by simp) (c.rad x)).hasDerivAt
  have h₂ := (c.contDiff_rad.differentiable (by simp) x).hasDerivAt
  have h₃ := h₁.comp x h₂
  exact h₃.unique ((hasDerivAt_id x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => c.inv_rad x))

theorem deriv_rad_ne (x : ℝ) : deriv c.rad x ≠ 0 := right_ne_zero_of_mul_eq_one (c.deriv_inv_mul x)

/-- The physical point of a point of the outer interval. -/
@[expose] noncomputable def outerPoint (z : Outer) : Cell :=
  (z.2.1 + c.phase z.1 • q.Ω, c.rad z.1 • z.2.2)

theorem contDiff_outerPoint : ContDiff ℝ ∞ c.outerPoint :=
  ((contDiff_fst.comp contDiff_snd).add ((c.contDiff_phase.comp contDiff_fst).smul
    contDiff_const)).prodMk ((c.contDiff_rad.comp contDiff_fst).smul
      (contDiff_snd.comp contDiff_snd))

/-- The pullback of physical functions to the outer interval, without the amplitude. -/
@[expose] noncomputable def outerPull : Ball →ₐ[ℝ] Smooth :=
  linePullback c.outerPoint c.contDiff_outerPoint

theorem outerPull_apply (g : Ball) (z : Outer) :
    (c.outerPull g : Outer → ℝ) z = (g : Cell → ℝ) (c.outerPoint z) := rfl

end LineChart

end NLW
