module

public import NLW.Acoustic.TimeLineOutwardExtTorus
public import NLW.Acoustic.TimeLineOutwardExtTransport

/-! # The extended interior operator for the actual coefficients

Theorem 3(ii), with the extended interior operator (5.8) of Section 5.1. On the ball of radius `r₁`
the operator is the unshifted linearization at the undamped base phase. Beyond it the coefficients
are joined by a spatial cutoff to artificial ones, for which the Dirichlet problem on the ball of
radius `b` is posed.

The torus coefficients of the linearization are constructed from the base family, whose undamped
member is controlled along the time line only. What remains is the directional estimate (5.13) for
the joined operator on the torus, `TimeLineOutwardExtArtificialEstimate`.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- Theorem 3(ii) and (5.13): there are artificial coefficients `E` on the torus and a spatial
cutoff `χ`, equal to one on the ball of radius `r₁`, such that the operator with coefficients `χ L +
(1 - χ) E` satisfies the directional estimate on the ball of radius `b ≤ R`. Here `L` is the
linearization at the reference graph `φ`; the torus function `B` standing for `χ L` is determined by
its values along the dense time line. -/
@[expose] def TimeLineOutwardExtArtificialEstimate (v e : ℝ × ℝ) (α r₁ R : ℝ) (φ : ST → ℝ) :
    Prop :=
  ∃ r₂ b ρ : ℝ, r₁ < r₂ ∧ r₂ < b ∧ b ≤ R ∧ ρ < R ∧ ∃ χ : Space → ℝ, Continuous χ ∧
    (∀ y, |χ y| ≤ 1) ∧ (∀ y, ‖y‖ < r₁ → χ y = 1) ∧ (∀ y, ρ ≤ ‖y‖ → χ y = 0) ∧
    ∃ E : Q → Circle₂ × Space → ℝ, (∀ q, Continuous (E q)) ∧
      ∀ B : Q → Circle₂ × Space → ℝ, (∀ q, Continuous (B q)) →
        (∀ q (a : ℝ) (y : Space), B q (torusTube v e (a, 0), y) =
          χ y * graphTrialTimeLineCoefficient α 0 0 φ q (a, y)) →
        TimeLineOutwardExtDirectionalEstimate v e b r₂
          fun q p ↦ B q p + (1 - χ p.2) * E q p

/-- Theorem 3(ii): the extended interior operator for the undamped reference profile of the base
family, with its solves on all tube charts, from the directional estimate on the torus. The
conclusion is the statement `TimeLineOutwardInteriorExtension` of
`NLW.Acoustic.TimeLineOutwardInteriorSolve`, written out. -/
theorem exists_timeLineOutwardExt_operator_baseZero (α : ℝ) {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε M r₁ : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R) (hr₁ : 0 < r₁)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hM : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[conditionalBlowupRadius R],
      ‖iteratedFDeriv ℝ j (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z‖ ≤ M)
    (hv : (timeLineOutwardExtDirection rate L₁ L₂).1 ≠ 0)
    (hirr : Irrational ((timeLineOutwardExtDirection rate L₁ L₂).2 /
      (timeLineOutwardExtDirection rate L₁ L₂).1)) {e : ℝ × ℝ}
    (he : planarDet (timeLineOutwardExtDirection rate L₁ L₂) e ≠ 0)
    (hest : TimeLineOutwardExtArtificialEstimate (timeLineOutwardExtDirection rate L₁ L₂) e α r₁
      (conditionalBlowupRadius R) (fun z : ST ↦ base 0 (z.1 • rate, z.2))) :
    ∃ r₂ b : ℝ, r₁ < r₂ ∧ r₂ < b ∧ b ≤ conditionalBlowupRadius R ∧
      ∃ A : Q → Circle₂ × Space → ℝ, (∀ q, Continuous (A q)) ∧
        (∀ q, ∀ z ∈ Ω[r₁],
          A q (torusTube (timeLineOutwardExtDirection rate L₁ L₂) e (z.1, 0), z.2) =
            graphTrialTimeLineCoefficient α 0 0 (fun z : ST ↦ base 0 (z.1 • rate, z.2)) q z) ∧
        TimeLineOutwardExtChartEstimate (timeLineOutwardExtDirection rate L₁ L₂) e b r₂ A := by
  obtain ⟨r₂, b, ρ, h12, h2b, hbR, hρ, χ, hχ, hχ1, hχin, hχout, E, hE, hdir⟩ := hest
  obtain ⟨B, hB, hBχ⟩ := exists_timeLineOutwardExt_torusCoefficient α hR hlim hbase hM hv hirr e
    hχ hχ1 hρ hχout
  refine ⟨r₂, b, h12, h2b, hbR, fun q p ↦ B q p + (1 - χ p.2) * E q p,
    fun q ↦ (hB q).add ((continuous_const.sub (hχ.comp continuous_snd)).mul (hE q)),
    fun q z hz ↦ ?_, (hdir B hB hBχ).chartEstimate he ((hr₁.trans h12).trans h2b)⟩
  have hχz : χ z.2 = 1 := hχin z.2 (mem_ball_zero_iff.mp hz.2)
  change B q (torusTube _ e (z.1, 0), z.2) + (1 - χ z.2) * E q (torusTube _ e (z.1, 0), z.2) = _
  rw [hBχ q z.1 z.2, hχz, sub_self, zero_mul, add_zero, one_mul]

end NLW
