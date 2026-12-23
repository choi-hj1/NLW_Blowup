module

public import NLW.Acoustic.SeedTrialOpPullTame
public import NLW.Radial.SmallProductLocal
import NLW.Angular.RoundSlowDataCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From pointwise bounds to the uniformly local norm on the outer interval

Section 5.1. If all derivatives through order `m` along `∂_x`, the torus and the scaled rotations
are at most `η` on the unit sphere, the uniformly local norm of order `m` is at most `3 η`. For a
function which vanishes outside `0.8 K < κ < 1.7 K` it is enough to bound the derivatives inside
this interval.
-/

public section

open Finset Set MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

section Words

/-- A word in the letters is a derivative of its length. -/
theorem seedTrialOp_word_le (S : ℝ) (z : Outer) (e : Smooth) (n : ℕ) (b : List Letters) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
        (derivationWord (joinedSmoothLetter S) b e) ≤
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + b.length) e := by
  induction b generalizing n with
  | nil => exact le_rfl
  | cons j b ih =>
    refine (smallJet_field_le _ (joinedLinearOrderLetter S) n (some j) _).trans ((ih (n + 1)).trans ?_)
    rw [List.length_cons, show n + 1 + b.length = n + (b.length + 1) by omega]

theorem seedTrialOp_power_le (S : ℝ) (z : Outer) (e : Smooth) (n i : ℕ) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n
        (derivationPower joinedSmoothRadial i e) ≤
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) (n + i) e := by
  induction i generalizing n with
  | zero => exact le_rfl
  | succ i ih =>
    refine (smallJet_field_le _ (joinedLinearOrderLetter S) n none _).trans ((ih (n + 1)).trans ?_)
    rw [show n + 1 + i = n + (i + 1) by omega]

end Words

section Measure

private theorem arcBall_measure_le {S : ℝ} (hS : 2 ≤ S) {y : Space} (hy : ‖y‖ = 1) :
    smallSphereMeasure S (smallArcBall S y) ≤ ENNReal.ofReal 8 := by
  let p : UnitSphere := ⟨y, mem_sphere_zero_iff_norm.2 hy⟩
  have h := setLIntegral_smallSphereMeasure S p (φ := fun _ => 1) measurable_const
  rw [setLIntegral_const, setLIntegral_const, one_mul, one_mul] at h
  change smallSphereMeasure S (smallArcBall S (p : Space)) ≤ _
  rw [h]
  refine (physicalSphereArea_arcBall_le (by linarith) zero_le_one (by linarith) p).trans ?_
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem box_measure_le {S : ℝ} (hS : 2 ≤ S) (a : ℝ) {y : Space} (hy : ‖y‖ = 1) :
    (volume : Measure ℝ).prod (smallCellMeasure S) (smallBox S a y) ≤ ENNReal.ofReal 8 := by
  have hset : smallBox S a y = Icc a (a + 1) ×ˢ ((univ : Set (ℝ × ℝ)) ×ˢ smallArcBall S y) := by
    ext z
    simp [smallBox]
  have h₁ : ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) univ = 1 := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  rw [hset, Measure.prod_prod, smallCellMeasure, Measure.prod_prod, h₁, Real.volume_Icc, one_mul,
    add_sub_cancel_left, ENNReal.ofReal_one, one_mul]
  exact arcBall_measure_le hS hy

/-- Section 5.1: pointwise bounds of the derivatives on the unit sphere give the bound in the
uniformly local norm. -/
theorem smallLocalBound_of_orderJet {S η : ℝ} {m : ℕ} {e : Smooth} (hS : 2 ≤ S) (hη : 0 ≤ η)
    (h : ∀ z : Outer, ‖z.2.2‖ = 1 →
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m e ≤ η) :
    SmallLocalBound S m (3 * η) e := by
  intro i b hib a y hy
  have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hae : ∀ᵐ z ∂((volume : Measure ℝ).prod (smallCellMeasure S)).restrict (smallBox S a y),
      ‖(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
        Outer → ℝ) z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal η ^ (2 : ℝ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_smallCellMeasure S)] with z hz
    have hz' : ‖z.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := seedTrialOp_power_le S z (derivationWord (joinedSmoothLetter S) b e) 0 i
    have h₂ := seedTrialOp_word_le S z e (0 + i) b
    exact (h₁.trans h₂).trans ((smallJet_mono _ _ (by omega) _).trans (h z hz'))
  refine (lintegral_mono_ae hae).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (box_measure_le hS a hy') _).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hη (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_two, Real.rpow_two]
  nlinarith [sq_nonneg η]

end Measure

section Extension

private theorem continuous_jet (S : ℝ) (n : ℕ) (u : Smooth) :
    Continuous fun z : Outer => smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u := by
  have h₀ (u : Smooth) : Continuous fun z : Outer => joinedLinearPoint z u :=
    (joinedSmoothAlgebra_contDiff u).continuous.abs
  induction n generalizing u with
  | zero => exact h₀ u
  | succ n ih => exact (h₀ u).add (continuous_finsetSum _ fun j _ => ih _)

private theorem jet_eq_zero {S : ℝ} {n : ℕ} {u : Smooth} {U : Set ℝ} (hU : IsOpen U)
    (hu : ∀ z : Outer, z.1 ∈ U → (u : Outer → ℝ) z = 0) {z : Outer} (hz : z.1 ∈ U)
    (hy : ‖z.2.2‖ = 1) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u = 0 := by
  rw [joinedLinearOrder_jet_congr hU ⟨hz, hy⟩ n (u' := 0) fun w hw => hu w hw.1]
  exact smallJet_zero _ _ _

/-- A bound of the derivatives inside an interval holds everywhere if the function vanishes outside
the interval. -/
theorem seedTrialOp_jet_le_of_Ioo {S A a b : ℝ} {n : ℕ} {u : Smooth} (hA : 0 ≤ A)
    (hu : ∀ z : Outer, z.1 ∉ Ioo a b → (u : Outer → ℝ) z = 0)
    (h : ∀ z : Outer, z.1 ∈ Ioo a b → ‖z.2.2‖ = 1 →
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u ≤ A) (z : Outer)
    (hy : ‖z.2.2‖ = 1) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u ≤ A := by
  have hc : IsClosed {x : ℝ |
      smallJet (joinedLinearPoint (x, z.2)) (joinedLinearOrderLetter S) n u ≤ A} :=
    isClosed_le ((continuous_jet S n u).comp (continuous_id.prodMk continuous_const)) continuous_const
  have h₁ : Iic a ⊆ {x : ℝ |
      smallJet (joinedLinearPoint (x, z.2)) (joinedLinearOrderLetter S) n u ≤ A} := by
    rw [← closure_Iio]
    exact closure_minimal (fun x hx => (jet_eq_zero isOpen_Iio
      (fun w hw => hu w fun h => lt_asymm h.1 hw) (z := (x, z.2)) hx hy).trans_le hA) hc
  have h₂ : Ici b ⊆ {x : ℝ |
      smallJet (joinedLinearPoint (x, z.2)) (joinedLinearOrderLetter S) n u ≤ A} := by
    rw [← closure_Ioi]
    exact closure_minimal (fun x hx => (jet_eq_zero isOpen_Ioi
      (fun w hw => hu w fun h => lt_asymm h.2 hw) (z := (x, z.2)) hx hy).trans_le hA) hc
  by_cases hz : z.1 ∈ Ioo a b
  · exact h z hz hy
  · rcases le_or_gt z.1 a with h₃ | h₃
    · exact h₁ h₃
    · exact h₂ (not_lt.1 fun h₄ => hz ⟨h₃, h₄⟩)

end Extension

end NLW
