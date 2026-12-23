module

public import NLW.Acoustic.SeedTrialOpBackground
import all NLW.Acoustic.OddExponentParameter
import NLW.Scalar.RoundedExponentPowerBounds
import NLW.Angular.InwardSelectedCollarTrace
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The base bounds for the actual radial background

Lemma 3.5, (2.5) and the proof of Lemma 6.2 in the ball. For all small `ε` and every admissible
exponent the regular radial background satisfies the base bounds of the trial operator in every
recentered chart of the ball of hyperbolic radius `ρ ≤ ρ_+ + 1`. The exponent of the polynomial
bounds is chosen before the scale `ℓ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The spacelike gap of a regular radial background is at least `α`. -/
theorem seedTrialOp_radial_gap {α : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) (t : ℝ) :
    α ≤ 1 - deriv g t ^ 2 := by
  have hodd (t : ℝ) : deriv g (-t) = -deriv g t := by
    have h' := deriv_comp_neg g t
    rw [show (fun x => g (-x)) = g from funext hge] at h'
    rw [h', neg_neg]
  have hv0 : deriv g 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  have hcomp := radial_comparison_of_smooth_axis_solution hα hα₁
    (contDiff_infty_iff_deriv.mp hg).2 hv0 hode
  have hpos {s : ℝ} (hs : 0 < s) : α ≤ 1 - deriv g s ^ 2 := by
    obtain ⟨⟨-, h1, h2, -⟩, -⟩ := hcomp s hs
    nlinarith
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 := hpos (neg_pos.mpr h)
    rwa [hodd, neg_sq] at h1
  · rw [hv0]
    linarith
  · exact hpos h

/-- Proof of Lemma 6.2 in the ball: for all small `ε` and every admissible odd exponent the regular
radial background has the base bounds of the trial operator through order `m`, with one exponent `k`
which depends only on `m`, in the chart recentered at every point with `ρ ≤ ρ_+ + 1`. -/
theorem eventually_seedTrialOpBase_actual (m : ℕ) : ∃ k : ℕ, ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      0 < α ∧ α ≤ ε ^ 2 ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        (∀ t, α ≤ 1 - deriv g t ^ 2) ∧
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (θ : Angles) (x : Space),
          Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
          SeedTrialOpBase m k ε⁻¹ α
            (fun w : Slow => acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2))
            (fun w : Slow => acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, w.2))
            (θ, 0) := by
  obtain ⟨N, hN⟩ := eventually_seedTrialOpRadialBounds (2 * (m + 2))
  obtain ⟨k, hk⟩ := exists_seedTrialOpBase_background m N
  refine ⟨k, fun ℓ hℓ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hN ℓ hℓ, hk, eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 2,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with ε hε hrad hbase hlarge hpow hε₁
  intro p hp hround α L
  have hε' : 0 < ε := hε
  have hε₁' : ε < 1 := hε₁
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hα : 0 < α := div_pos two_pos (by linarith only [hp5])
  have hαsq : α ≤ ε ^ 2 := (hpow p hp hround).trans (div_le_self (sq_nonneg ε) (by norm_num))
  have hα₁ : α < 1 := hαsq.trans_lt (pow_lt_one₀ hε'.le hε₁' two_ne_zero)
  refine ⟨hα, hαsq, fun g hg hge hode => ?_⟩
  have hgap := seedTrialOp_radial_gap hα hα₁ hg hge hode
  obtain ⟨hX, -, hB⟩ := hrad p hp hround g hg hge hode
  exact ⟨hgap, fun b θ x hx => hbase hg hge (fun t => by linarith [hgap t]) hX hB b θ x hx⟩

end NLW
