module

public import NLW.Radial.SmallProductTransferOrder
public import NLW.Radial.SmallProductTransferAmplitude
public import NLW.Radial.SmallProductTransferSum
public import NLW.Radial.SmallProductEstimate

import NLW.Radial.SmallProductBallAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm of order `m` across the interface

Proposition 5.8, step 2 of the proof (the two representations on the overlap). Let `F` be an outer
field which near the interface is the outer representation of a field `g` on the ball, of period one
in the torus variables. On an outer interval `[x_c, b]` near the interface the norm of order `m` of
`F` is at most `C ε ^ (-c)` times the square root of the energy of order `m` of `g` in the ball `κ ≥
K`. This controls the part of the outer interval which is used by the averages and the coefficients
of the outer half of the small operator and lies inside the ball.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Periodic

variable {T : Type*} [Fintype T] (t : T → ℝ × ℝ)

private theorem smallJet_periodic (n : ℕ) {u : Ball} (hu : u ∈ smallBallPeriodic) (i : Fin 2)
    (z : Cell) : smallJet (smallPoint (z + (smallCoordinates i, 0))) (smallBallField t) n u =
      smallJet (smallPoint z) (smallBallField t) n u := by
  induction n generalizing u with
  | zero => exact congrArg abs (hu i z)
  | succ n ih =>
    refine congrArg₂ (· + ·) (congrArg abs (hu i z)) (sum_congr rfl fun j _ => ?_)
    exact ih (smallBallField_mem_smallBallPeriodic t j hu)

/-- The derivatives at the centers of a field of period one have period one. -/
theorem smallCenterFrameJet_periodic (Ω : ℝ × ℝ) (n : ℕ) {g : Ball} (hg : g ∈ smallBallPeriodic)
    (k : Fin 2) (Θ : ℝ × ℝ) (Y : Space) :
    smallCenterFrameJet t Ω n g (Θ + smallCoordinates k, Y) = smallCenterFrameJet t Ω n g (Θ, Y) := by
  unfold smallCenterFrameJet smallFrameJet
  refine sum_congr rfl fun l _ => ?_
  have h₁ : smallBallFrame Ω l (smallChart Y g) ∈ smallBallPeriodic := by
    have h := smallChart_mem_smallBallPeriodic Y hg
    rcases l with - | - | l
    · exact h
    · exact constant_mem_smallBallPeriodic h _
    · exact constant_mem_smallBallPeriodic h _
  have h₂ := smallJet_periodic t n h₁ k (Θ, 0)
  have h₃ : ((Θ, 0) : Cell) + (smallCoordinates k, 0) = (Θ + smallCoordinates k, 0) :=
    Prod.ext rfl (add_zero _)
  rwa [h₃] at h₂

theorem measurable_smallCenterFrameJet_sq (Ω : ℝ × ℝ) (n : ℕ) (g : Ball) :
    Measurable fun y : Cell => ENNReal.ofReal (smallCenterFrameJet t Ω n g y ^ 2) :=
  ((continuous_smallFrameJet_center t Ω n g).pow 2).measurable.ennreal_ofReal

end Periodic

theorem enorm_rpow_two_le {x B : ℝ} (h : |x| ≤ B) : ‖x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h 2)

/-- A field on an outer interval near the interface which is bounded at each point of the unit
sphere by `B` times the derivatives of `g` at the corresponding point of the ball has weighted
norm at most `2 ε ^ (-c) B X`, where `X` bounds the square root of the energy of `g`. -/
theorem exists_smallSeminorm_window_le : ∃ c : ℕ, ∀ {T : Type*} [Fintype T] {m : ℕ}
    {q : JoinedParams}, SmallTransferRange m q → ∀ (t : T → ℝ × ℝ) {b : ℝ}, q.right ≤ b →
      Icc q.right b ⊆ q.clampInterval → ∀ (i : Option UnitSphere) {g : Ball}, g ∈ smallBallPeriodic →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
      ∀ {f : Smooth} {B : ℝ}, 0 ≤ B → (∀ z : Outer, z.1 ∈ Icc q.right b → ‖z.2.2‖ = 1 →
        |(f : Outer → ℝ) z| ≤ B * smallCenterFrameJet t q.Ω m g (q.outerPoint z)) →
      smallSeminorm q.S q.right b (q.continuous_outerWeight i) f ≤ 2 * q.ε⁻¹ ^ c * (B * X) := by
  obtain ⟨c, hc⟩ := exists_lintegral_window_le
  refine ⟨c, fun {T _ m q} hq t {b} hb hsub i {g} hg {X} hX hE {f B} hB hf => ?_⟩
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hp : 1 ≤ 2 * q.ε⁻¹ ^ c := by linarith [one_le_pow₀ ht (n := c)]
  let H : Cell → ℝ≥0∞ := fun y => ENNReal.ofReal (smallCenterFrameJet t q.Ω m g y ^ 2)
  have hH : Measurable H := measurable_smallCenterFrameJet_sq t q.Ω m g
  have hper (k : Fin 2) (Θ : ℝ × ℝ) (Y : Space) : H (Θ + smallCoordinates k, Y) = H (Θ, Y) :=
    congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) (smallCenterFrameJet_periodic t q.Ω m hg k Θ Y)
  have h₁ (r s : ℝ) (Y : Space) : H ((r + 1, s), Y) = H ((r, s), Y) := by
    have h := hper 0 (r, s) Y
    rwa [show ((r, s) : ℝ × ℝ) + smallCoordinates 0 = (r + 1, s) from
      Prod.ext rfl (add_zero _)] at h
  have h₂ (r s : ℝ) (Y : Space) : H ((r, s + 1), Y) = H ((r, s), Y) := by
    have h := hper 1 (r, s) Y
    rwa [show ((r, s) : ℝ × ℝ) + smallCoordinates 1 = (r, s + 1) from
      Prod.ext (add_zero _) rfl] at h
  have hae : ∀ᵐ z : Outer ∂(volume : Measure ℝ).prod (smallCellMeasure q.S), z.2 ∈ smallCellSet :=
    Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure q.S)
  refine (smallSeminorm_le_iff _ (by positivity) f).2 ?_
  calc
    _ ≤ ∫⁻ z in Icc q.right b ×ˢ univ, ENNReal.ofReal (B ^ 2) *
        (ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z))
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ),
        ae_restrict_of_ae hae] with z hz hz'
      have h₃ := enorm_rpow_two_le (hf z hz.1 (mem_sphere_zero_iff_norm.1 hz'.2))
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)] at h₃
      refine (mul_le_mul_right h₃ _).trans (le_of_eq ?_)
      exact mul_left_comm _ _ _
    _ = ENNReal.ofReal (B ^ 2) * ∫⁻ z in Icc q.right b ×ˢ univ,
        ENNReal.ofReal (q.outerWeight i z.2) * H (q.outerPoint z)
          ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B ^ 2) * (ENNReal.ofReal (2 * q.ε⁻¹ ^ c) * ENNReal.ofReal (X ^ 2)) :=
      mul_le_mul_right ((hc hq hb hsub i hH h₁ h₂).trans (mul_le_mul_right hE _)) _
    _ = ENNReal.ofReal (B ^ 2 * (2 * q.ε⁻¹ ^ c * X ^ 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * q.ε⁻¹ ^ c * (B * X)) ^ 2) := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        _ = (2 * q.ε⁻¹ ^ c) * (B * X) ^ 2 := by ring
        _ ≤ (2 * q.ε⁻¹ ^ c) * (2 * q.ε⁻¹ ^ c) * (B * X) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hp) (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]

/-- Proposition 5.8, step 2 of the proof (the two representations on the overlap). The norm of order
`m` on an outer interval `[x_c, b]` near the interface, of a field `F` which there is the outer
representation of a field `g` on the ball of period one in the torus variables, is at most `C ε ^
(-c)` times the square root of the energy of order `m` of `g` in the ball `κ ≥ K`. The letters are
the derivatives in the directions `t` and the rotations. -/
theorem exists_orderNorm_window_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤ Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      ∀ {t : T → ℝ × ℝ}, SmallDirections t q.Ω Ω₀ →
      ∀ {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}, SmallJoinedLetters q t d →
      ∀ {U : Set ℝ}, IsOpen U → U ⊆ q.clampInterval → ∀ {b : ℝ}, q.right ≤ b → Icc q.right b ⊆ U →
      ∀ (i : Option UnitSphere) {g : Ball}, g ∈ smallBallPeriodic → ∀ {F : Smooth},
        (∀ z ∈ joinedLinearOrderLocus U, (F : Outer → ℝ) z = (q.transition g : Outer → ℝ) z) →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
        d.orderNorm (smallSeminorm q.S q.right b (q.continuous_outerWeight i)) m F ≤
          C * q.ε⁻¹ ^ c * X := by
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := exists_orderPoint_transition_le T m hΩ₀
  obtain ⟨c₂, h₂⟩ := exists_smallSeminorm_window_le
  refine ⟨c₂ + c₁, JoinedOuterCalculus.smallCount (T ⊕ Fin 3) m *
    (Fintype.card (Option (Option (Option (T ⊕ Fin 3)))) * (2 * C₁)),
    mul_nonneg (JoinedOuterCalculus.smallCount_nonneg _ _) (by positivity),
    fun {q} hq {t} hΩ {d} hd {U} hU hUc {b} hb hbU i {g} hg {F} hF {X} hX hE => ?_⟩
  have ht₀ : 0 ≤ q.ε⁻¹ := inv_nonneg.2 q.eps_pos.le
  have hsub : Icc q.right b ⊆ q.clampInterval := hbU.trans hUc
  have hr := hsub (left_mem_Icc.2 hb)
  have hterm (n : ℕ) (w : List (T ⊕ Fin 3)) (hnw : n + w.length ≤ m)
      (k : Option (Option (Option (T ⊕ Fin 3)))) :
      smallSeminorm q.S q.right b (q.continuous_outerWeight i) (smallOrderPoint d F n w k) ≤
        2 * q.ε⁻¹ ^ c₂ * (C₁ * q.ε⁻¹ ^ c₁ * X) := by
    refine h₂ hq t hb hsub i hg hX hE (by positivity) fun z hz hy => ?_
    rw [hd.orderPoint_congr hU hF n w k z ⟨hbU hz, hy⟩]
    refine (h₁ q z ⟨hq.good z.1 (hsub hz), hy⟩ hΩ hd n w hnw g k).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left (smallCenterFrameJet_nonneg _ _ _ _ _)
      (JoinedParams.amplitude_mem hq (hsub hz) hz.1 hr).2
  have hV : 0 ≤ 2 * q.ε⁻¹ ^ c₂ * (C₁ * q.ε⁻¹ ^ c₁ * X) := by positivity
  refine (d.orderNorm_le_of_terms (V := Fintype.card (Option (Option (Option (T ⊕ Fin 3)))) *
    (2 * q.ε⁻¹ ^ c₂ * (C₁ * q.ε⁻¹ ^ c₁ * X))) (by positivity) fun n w hnw => ?_).trans
      (le_of_eq ?_)
  · rw [orderTerm_eq_sum]
    refine (sum_le_card_nsmul univ _ _ fun k _ => hterm n w hnw k).trans (le_of_eq ?_)
    rw [card_univ, nsmul_eq_mul]
  · ring

end NLW
