module

public import NLW.Radial.JoinedLinearBasicCut

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large term of the joined operator in `L²` of the extended outer interval

Section 5.4, (5.37) and (5.39). For the large coefficient `P₁`, supported in `1/2 ≤ κ ≤ K/2`, the
term `∂ₓ Π_τ P₁ Π_τ F_x + j₀ Π_τ (∂ₓ P₁) Π_τ F_x` depends only on the cut-off derivative `χ F_x`,
vanishes off the region where the cutoff is one, and is represented by the abstract large term with
the averages conjugated by `√ρ`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams}

/-- The radial support `1/2 ≤ κ ≤ K/2` of the large coefficient. -/
@[expose] noncomputable def largeSupport (q : JoinedParams) : Set ℝ :=
  Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)

/-- The cutoff between `-2 K` and `0.9 K`. -/
noncomputable abbrev cut (q : JoinedParams) : Smooth := q.basicCut (-2) (9 / 10)

/-- The cutoff is one at distance at most two from the support of the large coefficient. -/
theorem cut_eq_one (hq : JoinedLinearOrderRange q) {z : Outer}
    (hz : z.1 ∈ Icc (-(1 / 2) / q.ε - 2) ((q.K / 2 - 1) / q.ε + 2)) :
    (q.cut : Outer → ℝ) z = 1 := by
  have hε := q.eps_pos
  have hε₄ := hq.eps_le
  have hK := hq.four_le_K
  have h₁ := mul_le_mul_of_nonneg_left hz.1 hε.le
  have h₂ := mul_le_mul_of_nonneg_left hz.2 hε.le
  have h₃ : q.ε * (-(1 / 2) / q.ε - 2) = -(1 / 2) - 2 * q.ε := by field_simp
  have h₄ : q.ε * ((q.K / 2 - 1) / q.ε + 2) = q.K / 2 - 1 + 2 * q.ε := by field_simp
  rw [h₃] at h₁
  rw [h₄] at h₂
  exact q.basicProfile_eq_one (by linarith) (by linarith)

/-- The large term for a function `G` in place of `F_x`. -/
@[expose] noncomputable def largeTerm (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (j : ℕ) (G : Smooth) :
    Smooth :=
  joinedSmoothRadial (joinedLinearOuterAverage q.S τ (P₁ * joinedLinearOuterAverage q.S τ G)) +
    j • joinedLinearOuterAverage q.S τ (joinedSmoothRadial P₁ * joinedLinearOuterAverage q.S τ G)

theorem calculus_T_eq (P₁ : Smooth) (τ : ℝ) (j : ℕ) (F : Smooth) :
    (q.calculus P₁ τ).T j F = q.largeTerm P₁ τ j (joinedSmoothRadial F) := rfl

variable {P₁ : Smooth} {τ : ℝ}

theorem radialSupport_radial (hs : JoinedRadialSupport q.largeSupport P₁) :
    JoinedRadialSupport q.largeSupport (joinedSmoothRadial P₁) :=
  hs.affineDerivation isClosed_Icc _ _

private theorem mul_average_cut (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1) {c : Smooth}
    (hs : JoinedRadialSupport q.largeSupport c) (G : Smooth) :
    c * joinedLinearOuterAverage q.S τ G = c * joinedLinearOuterAverage q.S τ (q.cut * G) := by
  refine Subtype.ext <| funext fun z => ?_
  change (c : Outer → ℝ) z * _ = (c : Outer → ℝ) z * _
  by_cases hz : z.1 ∈ q.largeSupport
  · refine congrArg _ (smallOuterAverage_congr (hq.tangentialAverage none τ) hτ (fun w hw => ?_) hz)
    change _ = (q.cut : Outer → ℝ) w * _
    rw [cut_eq_one hq ⟨by linarith [hw.1], by linarith [hw.2]⟩, one_mul]
  · rw [hs z hz, zero_mul, zero_mul]

/-- The large term depends only on the cut-off derivative. -/
theorem largeTerm_cut (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    q.largeTerm P₁ τ j G = q.largeTerm P₁ τ j (q.cut * G) := by
  rw [largeTerm, largeTerm, mul_average_cut hq hτ hs, mul_average_cut hq hτ (radialSupport_radial hs)]

/-- The large term vanishes off the region where the cutoff is one. -/
theorem largeTerm_support (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    JoinedRadialSupport (Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1)) (q.largeTerm P₁ τ j G) := by
  have h {c : Smooth} (hc : JoinedRadialSupport q.largeSupport c) := smallOuterAverage_support
    (hq.tangentialAverage none τ) hτ (joinedLinearOrder_support_mul hc
      (joinedLinearOuterAverage q.S τ G))
  have h₁ := (h hs).affineDerivation isClosed_Icc joinedRadialUnit 0
  intro z hz
  change (joinedSmoothRadial _ : Outer → ℝ) z + ((j • joinedLinearOuterAverage q.S τ _ : Smooth) :
    Outer → ℝ) z = 0
  rw [AddSubmonoidClass.coe_nsmul]
  have h₂ := h (radialSupport_radial hs) z hz
  change _ + j • (joinedLinearOuterAverage q.S τ _ : Outer → ℝ) z = 0
  exact (congrArg₂ (· + ·) (h₁ z hz) ((congrArg (j • ·) h₂).trans (smul_zero _))).trans
    (add_zero (0 : ℝ))

/-- The large term times the cutoff is the large term. -/
theorem cut_mul_largeTerm (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    q.cut * q.largeTerm P₁ τ j G = q.largeTerm P₁ τ j G := by
  refine Subtype.ext <| funext fun z => ?_
  change (q.cut : Outer → ℝ) z * _ = _
  by_cases hz : z.1 ∈ Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1)
  · rw [cut_eq_one hq ⟨by linarith [hz.1], by linarith [hz.2]⟩, one_mul]
  · rw [largeTerm_support hq hτ hs j G z hz, mul_zero]

/-- The large term is a periodic function supported in the outer interval. -/
theorem largeTerm_outerInside (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (hper : P₁ ∈ smallPeriodic) (j : ℕ) {G : Smooth}
    (hG : SmallInside G) : q.OuterInside (q.largeTerm P₁ τ j G) := by
  have hA := hG.outerAverage q.S τ
  have h₁ := (hA.mul_left hper).outerAverage q.S τ
  have h₂ := (hA.mul_left (radial_mem_smallPeriodic hper)).outerAverage q.S τ
  have h : q.largeTerm P₁ τ j G ∈ smallPeriodic :=
    add_mem (radial_mem_smallPeriodic h₁.1) (nsmul_mem h₂.1 j)
  rw [← cut_mul_largeTerm hq hτ hs j G]
  exact basicCut_mul_outerInside q h

section Vector

variable {i : Option UnitSphere} {p : ℝ}

/-- Section 5.4, (5.37) and (5.39): the element of the large term is the abstract large term with
the averages conjugated by `√ρ`. -/
theorem lineVec_largeTerm (hτ : |τ| ≤ 1) (hper : P₁ ∈ smallPeriodic) (j : ℕ) {G : Smooth}
    (hG : SmallInside G) (hb : SmallBounded (smallLineFun P₁) p)
    (hb' : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p)
    (hT : SmallInside (q.largeTerm P₁ τ j G)) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    q.lineVec i hT = joinedBasicLarge (smallUnitWeighted smallShellProfile q.S τ
      (smallCayleyLaw q.S_pos τ) (q.contDiff_basicRho i).continuous (q.basicRho_pos i))
        (smallMul (smallLineMeasure q.S) hb) (smallMul (smallLineMeasure q.S) hb') (j : ℝ)
          (q.lineVec i hG) (q.lineVec i (q.small_outerField_inside hG none)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hG' : SmallInside (joinedSmoothRadial G) := q.small_outerField_inside hG none
  have hA := hG.outerAverage q.S τ
  have hA' := hG'.outerAverage q.S τ
  have hper' := radial_mem_smallPeriodic hper
  have h₁ := (hA'.mul_left hper).add (hA.mul_left hper')
  have h₂ := hA.mul_left hper'
  have e : q.largeTerm P₁ τ j G = joinedLinearOuterAverage q.S τ
      (P₁ * joinedLinearOuterAverage q.S τ (joinedSmoothRadial G) +
        joinedSmoothRadial P₁ * joinedLinearOuterAverage q.S τ G) +
      (j : ℝ) • joinedLinearOuterAverage q.S τ
        (joinedSmoothRadial P₁ * joinedLinearOuterAverage q.S τ G) := by
    rw [largeTerm, joinedLinearOuterAverage_radial q.S_pos, Derivation.leibniz,
      joinedLinearOuterAverage_radial q.S_pos, Nat.cast_smul_eq_nsmul]
    refine congrArg (fun u => joinedLinearOuterAverage q.S τ u + _) ?_
    rw [smul_eq_mul, smul_eq_mul, mul_comm (joinedLinearOuterAverage q.S τ G)]
  rw [lineVec_congr hT ((h₁.outerAverage q.S τ).add (smallInside_smul (j : ℝ)
    (h₂.outerAverage q.S τ))) e,
    lineVec_add (h₁.outerAverage q.S τ) (smallInside_smul (j : ℝ) (h₂.outerAverage q.S τ)),
    lineVec_smul (j : ℝ) (h₂.outerAverage q.S τ), ← smallUnitWeighted_lineVec hτ h₁,
    ← smallUnitWeighted_lineVec hτ h₂,
    lineVec_add (hA'.mul_left hper) (hA.mul_left hper'), ← smallMul_lineVec hb hper hA',
    ← smallMul_lineVec hb' hper' hA, ← smallUnitWeighted_lineVec hτ hG,
    ← smallUnitWeighted_lineVec hτ hG']
  rfl

end Vector

end JoinedParams

end NLW
