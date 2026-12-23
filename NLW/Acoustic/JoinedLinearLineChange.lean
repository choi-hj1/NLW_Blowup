module

public import NLW.Acoustic.JoinedLinearLineAverage
public import NLW.Acoustic.JoinedLinearLineSmall
import all NLW.Acoustic.TimeLineOutwardExtTorusJet
import NLW.Radial.JoinedLinearOrderNorm
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximations of the changes of the coefficients

Section 6.5: the additional changes of the coefficients have `44` derivatives along `∂_τ` and in
space, small in supremum; they are only continuous in the transverse direction. The second order
part is symmetrized before the approximation: the changes with symmetrized second order part are
uniform limits of smooth changes with the same bounds, up to a numerical factor, and with slightly
larger support.
-/

public section

open Finset Filter Function MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance joinedLinearLineChange_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem lineTorusPoint_add (y w : Cell) :
    lineTorusPoint (y + w) = lineTorusPoint y + lineTorusPoint w := by
  have h (r s : ℝ) : ((2 * Real.pi * (r + s) : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi)) + ((2 * Real.pi * s : ℝ) :
        AddCircle (2 * Real.pi)) := by
    rw [mul_add, AddCircle.coe_add]
  exact Prod.ext (Prod.ext (h _ _) (h _ _)) rfl

/-- The covering map is uniformly continuous. -/
theorem uniformContinuous_lineTorusPoint : UniformContinuous lineTorusPoint :=
  uniformContinuous_addMonoidHom_of_continuous
    (f := AddMonoidHom.mk' lineTorusPoint lineTorusPoint_add) continuous_lineTorusPoint

/-- The restriction of a function on the torus to an orbit of the time direction. -/
theorem lineTorusPoint_orbit (q : JoinedParams) (e : ℝ × ℝ) (Θ : ℝ × ℝ) (y : Space) (a : ℝ) :
    lineTorusPoint (Θ + a • q.ε⁻¹ • q.Ω, y) =
      ((lineTorusPoint (Θ, y)).1 + torusTube q.lineDirection e (a, 0), y) := by
  have h : torusTube q.lineDirection e (a, 0) = (lineTorusPoint (a • q.ε⁻¹ • q.Ω, (0 : Space))).1 := by
    refine Prod.ext ?_ ?_
    · refine congrArg (fun r : ℝ => (r : AddCircle (2 * Real.pi))) ?_
      change (a • (2 * Real.pi) • q.ε⁻¹ • q.Ω + (0 : ℝ) • e).1 = 2 * Real.pi * (a • q.ε⁻¹ • q.Ω).1
      rw [zero_smul, add_zero, smul_comm]
      rfl
    · refine congrArg (fun r : ℝ => (r : AddCircle (2 * Real.pi))) ?_
      change (a • (2 * Real.pi) • q.ε⁻¹ • q.Ω + (0 : ℝ) • e).2 = 2 * Real.pi * (a • q.ε⁻¹ • q.Ω).2
      rw [zero_smul, add_zero, smul_comm]
      rfl
  have h₁ : ((Θ + a • q.ε⁻¹ • q.Ω, y) : Cell) = (Θ, y) + (a • q.ε⁻¹ • q.Ω, 0) :=
    Prod.ext rfl (add_zero y).symm
  rw [h₁, lineTorusPoint_add, h]
  exact Prod.ext rfl (add_zero y)

/-- The points of the cover which differ by a period. -/
theorem lineTorusPoint_add_unit (n : Fin 2) (y : Cell) :
    lineTorusPoint (y + joinedLinearTorusUnit n) = lineTorusPoint y := by
  have h (r : ℝ) : ((2 * Real.pi * (r + 1) : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [mul_add, mul_one, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have h₀ (r : ℝ) : ((2 * Real.pi * (r + 0) : ℝ) : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi * r : ℝ) : AddCircle (2 * Real.pi)) := by rw [add_zero]
  fin_cases n
  · exact Prod.ext (Prod.ext (h y.1.1) (h₀ y.1.2)) (add_zero y.2)
  · exact Prod.ext (Prod.ext (h₀ y.1.1) (h y.1.2)) (add_zero y.2)

/-- One coefficient: a continuous function on the torus times space, supported in `|y| < r₂`, with
derivatives of order at most `m` along the orbits and in space bounded by `η`, is a uniform limit
of smooth periodic functions whose words of length at most `m` are bounded by `N η`, where `N` is
the number of these words, and which vanish for `|y| ≥ ρ`. -/
theorem exists_smooth_coefficient (q : JoinedParams) (e : ℝ × ℝ) {r₂ ρ η : ℝ} (hρ : r₂ < ρ) (m : ℕ)
    {f : Circle₂ × Space → ℝ} (hf : Continuous f)
    (hfm : ∀ θ, ContDiff ℝ m fun w : ST => f (θ + torusTube q.lineDirection e (w.1, 0), w.2))
    (hf0 : ∀ p : Circle₂ × Space, r₂ ≤ ‖p.2‖ → f p = 0)
    (hη : ∀ j ≤ m, ∀ θ y, ‖iteratedFDeriv ℝ j
      (fun w : ST => f (θ + torusTube q.lineDirection e (w.1, 0), w.2)) (0, y)‖ ≤ η)
    {δ : ℝ} (hδ : 0 < δ) : ∃ g : Ball, g ∈ joinedLinearBallPeriodic ∧
      (∀ y : Cell, ρ ≤ ‖y.2‖ → (g : Cell → ℝ) y = 0) ∧
      (∀ y : Cell, smallJet (joinedLinearPoint y) q.linePhys m g ≤
        Fintype.card (JoinedLinearWord (Fin 4) m) * η) ∧
      ∀ y : Cell, |(g : Cell → ℝ) y - f (lineTorusPoint y)| ≤ δ := by
  let F : Cell → ℝ := f ∘ lineTorusPoint
  have hF : Continuous F := hf.comp continuous_lineTorusPoint
  have hsupp : HasCompactSupport f := HasCompactSupport.intro
    ((isCompact_univ (X := Circle₂)).prod (isCompact_closedBall (0 : Space) r₂)) fun p hp =>
      hf0 p (not_le.1 fun h => hp ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 h⟩).le
  have hFu : UniformContinuous F :=
    (hsupp.uniformContinuous_of_continuous hf).comp uniformContinuous_lineTorusPoint
  obtain ⟨r₀, hr₀, hr⟩ := Metric.uniformContinuous_iff.1 hFu δ hδ
  let r : ℝ := min (r₀ / 2) (ρ - r₂)
  have hr' : 0 < r := lt_min (half_pos hr₀) (sub_pos.2 hρ)
  obtain ⟨K, hK⟩ := exists_lineKernel hr'
  let g : Ball := ⟨lineAverage K F, mem_joinedSmoothAlgebra (hK.contDiff_average
    hF.locallyIntegrable)⟩
  refine ⟨g, fun n y => ?_, fun y hy => ?_, fun y => ?_, fun y => ?_⟩
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change K w * f (lineTorusPoint (y + joinedLinearTorusUnit n - w)) =
      K w * f (lineTorusPoint (y - w))
    rw [add_sub_right_comm, lineTorusPoint_add_unit]
  · refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
    change K w * f (lineTorusPoint (y - w)) = 0
    rcases le_or_gt r ‖w‖ with hw | hw
    · rw [hK.support w hw, zero_mul]
    · rw [hf0 _ ?_, mul_zero]
      have h₁ : ‖w.2‖ < ρ - r₂ := (norm_snd_le w).trans_lt (hw.trans_le (min_le_right _ _))
      have h₂ : ‖y.2‖ - ‖w.2‖ ≤ ‖y.2 - w.2‖ := norm_sub_norm_le _ _
      change r₂ ≤ ‖y.2 - w.2‖
      linarith
  · have hquot (n : ℕ) (hn : n ≤ m) : LineQuotients q η n F := by
      have h₁ (Θ : ℝ × ℝ) : (fun w : ST => F (Θ + w.1 • q.ε⁻¹ • q.Ω, w.2)) =
          fun w : ST => f ((lineTorusPoint (Θ, (0 : Space))).1 +
            torusTube q.lineDirection e (w.1, 0), w.2) := by
        funext w
        exact congrArg f (lineTorusPoint_orbit q e Θ w.2 w.1)
      refine lineQuotients_of_contDiff (fun Θ => ?_) fun Θ w => ?_
      · rw [h₁]
        exact (hfm _).of_le (by exact_mod_cast hn)
      · have h₂ : (fun w' : ST => F (Θ + w'.1 • q.ε⁻¹ • q.Ω, w'.2)) = fun w' : ST =>
            (fun u : ST => f ((lineTorusPoint (Θ + w.1 • q.ε⁻¹ • q.Ω, (0 : Space))).1 +
              torusTube q.lineDirection e (u.1, 0), u.2)) (w' + (-w.1, 0)) := by
          funext w'
          rw [← h₁]
          refine congrArg F (Prod.ext ?_ (add_zero _).symm)
          change Θ + w'.1 • q.ε⁻¹ • q.Ω = Θ + w.1 • q.ε⁻¹ • q.Ω + (w'.1 + -w.1) • q.ε⁻¹ • q.Ω
          rw [add_smul, neg_smul]
          abel
        rw [h₂]
        have h₄ := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun u : ST =>
          f ((lineTorusPoint (Θ + w.1 • q.ε⁻¹ • q.Ω, (0 : Space))).1 +
            torusTube q.lineDirection e (u.1, 0), u.2)) n ((-w.1, 0) : ST) w
        refine (congrArg norm h₄).trans_le ?_
        have h₃ : w + ((-w.1, 0) : ST) = (0, w.2) := Prod.ext (add_neg_cancel _) (add_zero _)
        rw [h₃]
        exact hη n hn _ _
    rw [smallJet_eq_sum_words]
    refine (sum_le_card_nsmul _ _ η fun w _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
    have hlen : (List.ofFn w.2).length ≤ m := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.1 w.1.2
    exact LineQuotients.word_le (G := g) (List.ofFn w.2) ((hquot _ hlen).average hK hF) y
  · refine hK.abs_average_sub_le hF fun w hw => ?_
    have h₁ : dist (y - w) y < r₀ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have h₂ := hr h₁
    rw [Real.dist_eq] at h₂
    exact h₂.le

/-- The coefficients of a physical operator approximate a family of coefficients on the torus, with
the second order part symmetrized. -/
@[expose] def LineApprox (D : LineCoefficients (Fin 4) Ball) (A : Q → Circle₂ × Space → ℝ) (δ : ℝ) :
    Prop :=
  (∀ i j y, |(D.two i j : Cell → ℝ) y - (A (some (.inr (i, j))) (lineTorusPoint y) +
      A (some (.inr (j, i))) (lineTorusPoint y)) / 2| ≤ δ) ∧
    (∀ i y, |(D.one i : Cell → ℝ) y - A (some (.inl i)) (lineTorusPoint y)| ≤ δ) ∧
      ∀ y, |(D.zero : Cell → ℝ) y - A none (lineTorusPoint y)| ≤ δ

/-- Section 6.5: a change of the coefficients which is continuous on the torus times space, vanishes
for `|y| ≥ r₂` and has derivatives of order at most `m` along the orbits and in space bounded by `η`
is a uniform limit of smooth changes with the bounds `N η`, where `N` is the number of words of
length at most `m`, supported in `|y| < ρ`. The second order part is symmetrized before the
approximation (`LineApprox`). Nothing is used on the regularity in the transverse direction besides
continuity. -/
theorem exists_smooth_change (q : JoinedParams) (e : ℝ × ℝ) {r₂ ρ η : ℝ} (hρ : r₂ < ρ) (m : ℕ)
    {D : Q → Circle₂ × Space → ℝ} (hD : ∀ a, Continuous (D a))
    (hDm : ∀ a θ, ContDiff ℝ m fun w : ST => D a (θ + torusTube q.lineDirection e (w.1, 0), w.2))
    (hD0 : ∀ a, ∀ p : Circle₂ × Space, r₂ ≤ ‖p.2‖ → D a p = 0)
    (hη : ∀ a, ∀ j ≤ m, ∀ θ y, ‖iteratedFDeriv ℝ j
      (fun w : ST => D a (θ + torusTube q.lineDirection e (w.1, 0), w.2)) (0, y)‖ ≤ η)
    {δ : ℝ} (hδ : 0 < δ) : ∃ D' : LineCoefficients (Fin 4) Ball,
      LinePhysSmall q D' ρ m (Fintype.card (JoinedLinearWord (Fin 4) m) * η) ∧
        LineApprox D' D δ := by
  choose g hg hg0 hgη hgD using fun a => exists_smooth_coefficient q e hρ m (hD a) (hDm a) (hD0 a)
    (hη a) hδ
  let D' : LineCoefficients (Fin 4) Ball :=
    ⟨fun i j => (2 : ℝ)⁻¹ • (g (some (.inr (i, j))) + g (some (.inr (j, i)))),
      fun i => g (some (.inl i)), g none⟩
  refine ⟨D', ⟨fun i j => ?_, ⟨fun i j => ?_, fun i => hg _, hg _⟩, ⟨fun i j y hy => ?_,
    fun i => hg0 _, hg0 _⟩, ⟨fun i j y => ?_, fun i => hgη _, hgη _⟩⟩, fun i j y => ?_,
      fun i y => hgD _ y, fun y => hgD _ y⟩
  · exact congrArg ((2 : ℝ)⁻¹ • ·) (add_comm _ _)
  · exact joinedLinearBallPeriodic.smul_mem (add_mem (hg _) (hg _)) _
  · change (2 : ℝ)⁻¹ * ((g _ : Cell → ℝ) y + (g _ : Cell → ℝ) y) = 0
    rw [hg0 _ y hy, hg0 _ y hy, add_zero, mul_zero]
  · change smallJet (joinedLinearPoint y) q.linePhys m ((2 : ℝ)⁻¹ • (g _ + g _)) ≤ _
    rw [smallJet_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h := (smallJet_add_le (joinedLinearPoint y) q.linePhys m (g (some (.inr (i, j))))
      (g (some (.inr (j, i))))).trans (add_le_add (hgη _ y) (hgη _ y))
    linarith
  · change |(2 : ℝ)⁻¹ * ((g _ : Cell → ℝ) y + (g _ : Cell → ℝ) y) - _| ≤ δ
    have h₁ := abs_le.1 (hgD (some (.inr (i, j))) y)
    have h₂ := abs_le.1 (hgD (some (.inr (j, i))) y)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end NLW
