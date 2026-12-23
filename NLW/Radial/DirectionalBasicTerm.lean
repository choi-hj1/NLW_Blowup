module

public import NLW.Radial.DirectionalBasicRepresent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large term with the directional averages in `L²` of the extended outer interval

Section 5.4, (5.37) and (5.39). For the large coefficient `P₁`, supported in `1/2 ≤ κ ≤ K/2`, the
term `∂ₓ Π_τ P₁ Π_τ F_x + j₀ Π_τ (∂ₓ P₁) Π_τ F_x` with the directional averages `Π_τ` depends only
on the cut-off derivative `χ F_x`, vanishes off the region where the cutoff is one, and is
represented by the abstract large term with the averages conjugated by `√ρ`. These statements are
for `|τ| ≤ 1`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams}

/-- The large term for a function `G` in place of `F_x`. -/
@[expose] noncomputable def directionalBasicLargeTerm (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (j :
    ℕ) (G : Smooth) :
    Smooth :=
  joinedSmoothRadial (directionalOuterAverage q.S q.Ω τ (P₁ * directionalOuterAverage q.S q.Ω τ G))
      +
    j • directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial P₁ * directionalOuterAverage q.S q.Ω
        τ G)

theorem directionalBasic_T_eq (P₁ : Smooth) (τ : ℝ) (j : ℕ) (F : Smooth) :
    (q.directionalCalculus P₁ τ).T j F = q.directionalBasicLargeTerm P₁ τ j (joinedSmoothRadial F)
        := rfl

variable {P₁ : Smooth} {τ : ℝ}

private theorem mul_average_cut (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1) {c : Smooth}
    (hs : JoinedRadialSupport q.largeSupport c) (G : Smooth) :
    c * directionalOuterAverage q.S q.Ω τ G = c * directionalOuterAverage q.S q.Ω τ (q.cut * G) :=
        by
  refine Subtype.ext <| funext fun z => ?_
  change (c : Outer → ℝ) z * _ = (c : Outer → ℝ) z * _
  by_cases hz : z.1 ∈ q.largeSupport
  · refine congrArg _ (smallOuterAverage_congr (hq.directionalAverage none τ) hτ (fun w hw => ?_)
      hz)
    change _ = (q.cut : Outer → ℝ) w * _
    rw [cut_eq_one hq ⟨by linarith [hw.1], by linarith [hw.2]⟩, one_mul]
  · rw [hs z hz, zero_mul, zero_mul]

/-- The large term depends only on the cut-off derivative. -/
theorem directionalBasicLargeTerm_cut (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    q.directionalBasicLargeTerm P₁ τ j G = q.directionalBasicLargeTerm P₁ τ j (q.cut * G) := by
  rw [directionalBasicLargeTerm, directionalBasicLargeTerm, mul_average_cut hq hτ hs,
      mul_average_cut hq hτ (radialSupport_radial hs)]

/-- The large term vanishes off the region where the cutoff is one. -/
theorem directionalBasicLargeTerm_support (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    JoinedRadialSupport (Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1))
        (q.directionalBasicLargeTerm P₁ τ j G) := by
  have h {c : Smooth} (hc : JoinedRadialSupport q.largeSupport c) := smallOuterAverage_support
    (hq.directionalAverage none τ) hτ (joinedLinearOrder_support_mul hc
      (directionalOuterAverage q.S q.Ω τ G))
  have h₁ := (h hs).affineDerivation isClosed_Icc joinedRadialUnit 0
  intro z hz
  change (joinedSmoothRadial _ : Outer → ℝ) z + ((j • directionalOuterAverage q.S q.Ω τ _ : Smooth)
      :
    Outer → ℝ) z = 0
  rw [AddSubmonoidClass.coe_nsmul]
  have h₂ := h (radialSupport_radial hs) z hz
  change _ + j • (directionalOuterAverage q.S q.Ω τ _ : Outer → ℝ) z = 0
  exact (congrArg₂ (· + ·) (h₁ z hz) ((congrArg (j • ·) h₂).trans (smul_zero _))).trans
    (add_zero (0 : ℝ))

/-- The large term times the cutoff is the large term. -/
theorem cut_mul_directionalBasicLargeTerm (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (j : ℕ) (G : Smooth) :
    q.cut * q.directionalBasicLargeTerm P₁ τ j G = q.directionalBasicLargeTerm P₁ τ j G := by
  refine Subtype.ext <| funext fun z => ?_
  change (q.cut : Outer → ℝ) z * _ = _
  by_cases hz : z.1 ∈ Icc (-(1 / 2) / q.ε - 1) ((q.K / 2 - 1) / q.ε + 1)
  · rw [cut_eq_one hq ⟨by linarith [hz.1], by linarith [hz.2]⟩, one_mul]
  · rw [directionalBasicLargeTerm_support hq hτ hs j G z hz, mul_zero]

/-- The large term is a periodic function supported in the outer interval. -/
theorem directionalBasicLargeTerm_outerInside (hq : JoinedLinearOrderRange q) (hτ : |τ| ≤ 1)
    (hs : JoinedRadialSupport q.largeSupport P₁) (hper : P₁ ∈ smallPeriodic) (j : ℕ) {G : Smooth}
    (hG : SmallInside G) : q.OuterInside (q.directionalBasicLargeTerm P₁ τ j G) := by
  have hA := hG.directionalBasic q.S q.Ω τ
  have h₁ := (hA.mul_left hper).directionalBasic q.S q.Ω τ
  have h₂ := (hA.mul_left (radial_mem_smallPeriodic hper)).directionalBasic q.S q.Ω τ
  have h : q.directionalBasicLargeTerm P₁ τ j G ∈ smallPeriodic :=
    add_mem (radial_mem_smallPeriodic h₁.1) (nsmul_mem h₂.1 j)
  rw [← cut_mul_directionalBasicLargeTerm hq hτ hs j G]
  exact basicCut_mul_outerInside q h

section Vector

variable {i : Option UnitSphere} {p : ℝ}

/-- Section 5.4, (5.37) and (5.39): the element of the large term is the abstract large term with
the averages conjugated by `√ρ`. -/
theorem lineVec_directionalBasicLargeTerm (hτ : |τ| ≤ 1) (hper : P₁ ∈ smallPeriodic) (j : ℕ) {G :
    Smooth}
    (hG : SmallInside G) (hb : SmallBounded (smallLineFun P₁) p)
    (hb' : SmallBounded (smallLineFun (joinedSmoothRadial P₁)) p)
    (hT : SmallInside (q.directionalBasicLargeTerm P₁ τ j G)) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    q.lineVec i hT = joinedBasicLarge (directionalLineWeighted smallShellProfile q.S q.Ω τ
      (smallCayleyLaw q.S_pos τ) (q.contDiff_basicRho i).continuous (q.basicRho_pos i))
        (smallMul (smallLineMeasure q.S) hb) (smallMul (smallLineMeasure q.S) hb') (j : ℝ)
          (q.lineVec i hG) (q.lineVec i (q.small_outerField_inside hG none)) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have hG' : SmallInside (joinedSmoothRadial G) := q.small_outerField_inside hG none
  have hA := hG.directionalBasic q.S q.Ω τ
  have hA' := hG'.directionalBasic q.S q.Ω τ
  have hper' := radial_mem_smallPeriodic hper
  have h₁ := (hA'.mul_left hper).add (hA.mul_left hper')
  have h₂ := hA.mul_left hper'
  have e : q.directionalBasicLargeTerm P₁ τ j G = directionalOuterAverage q.S q.Ω τ
      (P₁ * directionalOuterAverage q.S q.Ω τ (joinedSmoothRadial G) +
        joinedSmoothRadial P₁ * directionalOuterAverage q.S q.Ω τ G) +
      (j : ℝ) • directionalOuterAverage q.S q.Ω τ
        (joinedSmoothRadial P₁ * directionalOuterAverage q.S q.Ω τ G) := by
    rw [directionalBasicLargeTerm, directionalOuterAverage_radial q.S_pos q.Ω, Derivation.leibniz,
      directionalOuterAverage_radial q.S_pos q.Ω, Nat.cast_smul_eq_nsmul]
    refine congrArg (fun u => directionalOuterAverage q.S q.Ω τ u + _) ?_
    rw [smul_eq_mul, smul_eq_mul, mul_comm (directionalOuterAverage q.S q.Ω τ G)]
  rw [lineVec_congr hT ((h₁.directionalBasic q.S q.Ω τ).add (smallInside_smul (j : ℝ)
    (h₂.directionalBasic q.S q.Ω τ))) e,
    lineVec_add (h₁.directionalBasic q.S q.Ω τ) (smallInside_smul (j : ℝ) (h₂.directionalBasic q.S
        q.Ω τ)),
    lineVec_smul (j : ℝ) (h₂.directionalBasic q.S q.Ω τ), ← directionalLineWeighted_lineVec hτ h₁,
    ← directionalLineWeighted_lineVec hτ h₂,
    lineVec_add (hA'.mul_left hper) (hA.mul_left hper'), ← smallMul_lineVec hb hper hA',
    ← smallMul_lineVec hb' hper' hA, ← directionalLineWeighted_lineVec hτ hG,
    ← directionalLineWeighted_lineVec hτ hG']
  rfl

end Vector

end JoinedParams

end NLW
