module

public import NLW.Radial.DirectionalBasicLine
public import NLW.Radial.DirectionalBasicTangential
public import NLW.Radial.JoinedLinearBasicForm

import all NLW.Radial.PrincipalSmallRepresent
import NLW.Radial.PrincipalSmallActual
import Mathlib.Tactic.Linarith

/-! # The directional average on smooth functions and on `L²`

Section 5.4. On smooth periodic functions which vanish for large `|x|` the directional average of
the joined operator is the product of the averages on `L²` along `∂ₓ`, along `∂_Ω = Ω · ∂_Θ` and
over the rotations, for `|τ| ≤ 1`. The same holds for the average conjugated by `√ρ`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

section Values

variable {S : ℝ} {g : Smooth}

theorem SmallInside.directionalBasic (hg : SmallInside g) (S : ℝ) (Ω : ℝ × ℝ) (τ : ℝ) :
    SmallInside (directionalOuterAverage S Ω τ g) :=
  ((hg.rotationAverage S τ).average _ τ).average _ τ

private theorem directional_radial (Ω : ℝ × ℝ) (hg : SmallInside g) (τ : ℝ) :
    (smallOuterFlow S Ω none).lpFlow.average smallShellProfile τ ((hg.memLp_one S).toLp _) =
      ((hg.average joinedRadialUnit τ).memLp_one S).toLp _ :=
  (smallOuterFlow S Ω none).average_toLp _ τ (continuous_smallLineFun hg.1) _ _ fun z => by
    rw [smallLineFun_apply, smallAverage_eq_interval]
    refine intervalIntegral.integral_congr fun r _ => congrArg _ (congrArg (g : Outer → ℝ) ?_)
    simp [joinedRadialUnit, smallOuterFlow_radial]

private theorem directional_phase (Ω : ℝ × ℝ) (hg : SmallInside g) (τ : ℝ) :
    (smallOuterFlow S Ω (some none)).lpFlow.average smallShellProfile τ ((hg.memLp_one S).toLp _) =
      ((hg.average (directionalOuterUnit Ω) τ).memLp_one S).toLp _ :=
  (smallOuterFlow S Ω (some none)).average_toLp _ τ (continuous_smallLineFun hg.1) _ _ fun z => by
    rw [smallLineFun_apply, smallAverage_eq_interval]
    refine intervalIntegral.integral_congr fun r _ => congrArg _ ?_
    refine Eq.trans (congrArg (g : Outer → ℝ) ?_)
      (joinedLinearDescent_shift hg.1 Ω z.1 (τ * r) z.2.1 z.2.2).symm
    simp [directionalOuterUnit]

/-- The product of the averages on `L²` along `∂ₓ`, `∂_Ω` and the rotations is the directional
average of the joined operator, on smooth functions. -/
theorem directionalLineAverage_toLp (Ω : ℝ × ℝ) (hS : 0 < S) {τ : ℝ} (hτ : |τ| ≤ 1)
    (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley hS τ).mass
    directionalLineAverage smallShellProfile S Ω τ (smallCayleyLaw hS τ)
      ((hg.memLp_one S).toLp _) = ((hg.directionalBasic S Ω τ).memLp_one S).toLp _ := by
  have := (smallRotationLaw_cayley hS τ).mass
  have h₀ := hg.rotationAverage S τ
  change (smallOuterFlow S Ω none).lpFlow.average smallShellProfile τ
    ((smallOuterFlow S Ω (some none)).lpFlow.average smallShellProfile τ
      (smallRotationMean S 0 τ (smallCayleyLaw hS τ) ((hg.memLp_one S).toLp _))) = _
  rw [average_rotation hS hτ hg, directional_phase Ω h₀ τ,
    directional_radial Ω (h₀.average (directionalOuterUnit Ω) τ) τ]
  rfl

variable {ρ : Space → ℝ} (hρ : Continuous ρ) (hpos : ∀ y, 0 < ρ y)

/-- On fields multiplied by `√ρ` the directional average of the joined operator is the weighted
average. -/
theorem directionalLineWeighted_toLp (Ω : ℝ × ℝ) (hS : 0 < S) {τ : ℝ} (hτ : |τ| ≤ 1)
    (hg : SmallInside g)
    {h : MemLp (fun z : SmallLine => Real.sqrt (ρ z.2.2) * smallLineFun g z) 2 (smallLineMeasure S)}
    {h' : MemLp (fun z : SmallLine => Real.sqrt (ρ z.2.2) *
      smallLineFun (directionalOuterAverage S Ω τ g) z) 2 (smallLineMeasure S)} :
    haveI := (smallRotationLaw_cayley hS τ).mass
    directionalLineWeighted smallShellProfile S Ω τ (smallCayleyLaw hS τ) hρ hpos (h.toLp _) =
      h'.toLp _ := by
  have := (smallRotationLaw_cayley hS τ).mass
  have h₁ : smallWeightInv S hρ hpos (h.toLp _) = (hg.memLp_one S).toLp _ := by
    apply Lp.ext
    filter_upwards [smallWeightInv_ae hρ hpos (h.toLp _), h.coeFn_toLp,
      (hg.memLp_one S).coeFn_toLp] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃, inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hpos _)).ne']
  change smallWeightMul S hρ hpos (directionalLineAverage smallShellProfile S Ω τ
    (smallCayleyLaw hS τ) (smallWeightInv S hρ hpos (h.toLp _))) = _
  rw [h₁, directionalLineAverage_toLp Ω hS hτ hg]
  apply Lp.ext
  filter_upwards [smallWeightMul_ae hρ hpos (((hg.directionalBasic S Ω τ).memLp_one S).toLp _),
    h'.coeFn_toLp, ((hg.directionalBasic S Ω τ).memLp_one S).coeFn_toLp] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

end Values

namespace JoinedParams

variable {q : JoinedParams} {i : Option UnitSphere} {g : Smooth} {τ : ℝ}

theorem directionalLineWeighted_lineVec (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    directionalLineWeighted smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ)
      (q.contDiff_basicRho i).continuous (q.basicRho_pos i) (q.lineVec i hg) =
        q.lineVec i (hg.directionalBasic q.S q.Ω τ) :=
  directionalLineWeighted_toLp _ _ q.Ω q.S_pos hτ hg

/-- The directional average on `L²` of the element `√ρ g`, as a smooth function. -/
theorem directionalLineAverage_lineVec (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    directionalLineAverage smallShellProfile q.S q.Ω τ (smallCayleyLaw q.S_pos τ) (q.lineVec i hg) =
      q.lineVec none ((hg.mul_left (q.basicRoot_periodic i)).directionalBasic q.S q.Ω τ) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have h₀ {g : Smooth} (hg : SmallInside g) : q.lineVec none hg = (hg.memLp_one q.S).toLp _ := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
    change Real.sqrt 1 * _ = _
    rw [Real.sqrt_one, one_mul]
  rw [lineVec_eq_root, h₀,
    directionalLineAverage_toLp q.Ω q.S_pos hτ (hg.mul_left (q.basicRoot_periodic i)), h₀]

/-- For `|τ| ≤ 1` the directional average vanishes at a point if the function vanishes at distance
at most one in `x`. -/
theorem directionalBasic_average_eq_zero (hτ : |τ| ≤ 1) {x₁ x₂ : ℝ}
    (h : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (g : Outer → ℝ) z = 0) {z : Outer}
    (hz : z.1 ∈ Icc x₁ x₂) : (directionalOuterAverage q.S q.Ω τ g : Outer → ℝ) z = 0 := by
  have h₁ : (directionalOuterAverage q.S q.Ω τ g : Outer → ℝ) z =
      (directionalOuterAverage q.S q.Ω τ 0 : Outer → ℝ) z := by
    refine directionalBasic_average_congr fun w hw => h w ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hw.trans hτ)
    constructor <;> linarith [hz.1, hz.2]
  rw [h₁, map_zero]
  rfl

/-- A coefficient supported in `[x₁, x₂]` times the directional average of a function which
vanishes on `[x₁ - 1, x₂ + 1]` is zero in `L²`. -/
theorem smallMul_directionalAverage_eq_zero (hτ : |τ| ≤ 1) {x₁ x₂ : ℝ}
    {c : Smooth} {C : ℝ} (hc : SmallBounded (smallLineFun c) C) (hc' : c ∈ smallPeriodic)
    (hcs : JoinedRadialSupport (Icc x₁ x₂) c) (hg : SmallInside g)
    (h : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (g : Outer → ℝ) z = 0) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    smallMul (smallLineMeasure q.S) hc (directionalLineAverage smallShellProfile q.S q.Ω τ
      (smallCayleyLaw q.S_pos τ) (q.lineVec i hg)) = 0 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [directionalLineAverage_lineVec hτ hg, smallMul_lineVec hc hc']
  apply Lp.ext
  refine (lineVec_ae _).trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (smallLineMeasure q.S)] with z hz
  rw [hz]
  change _ * ((c : Outer → ℝ) _ * (directionalOuterAverage q.S q.Ω τ _ : Outer → ℝ) _) = (0 : ℝ)
  by_cases hx : z.1 ∈ Icc x₁ x₂
  · rw [directionalBasic_average_eq_zero hτ (fun w hw => ?_) hx, mul_zero, mul_zero]
    change _ * (g : Outer → ℝ) w = 0
    rw [h w hw, mul_zero]
  · rw [hcs _ hx, zero_mul, mul_zero]

/-- The directional average commutes with the fields of the joined norms. -/
theorem directionalBasic_average_outerField (l : SmallDirection) (g : Smooth) :
    q.outerField l (directionalOuterAverage q.S q.Ω τ g) =
      directionalOuterAverage q.S q.Ω τ (q.outerField l g) := by
  rcases l with _ | _ | k
  · exact directionalOuterAverage_radial q.S_pos q.Ω τ g
  · change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) _ + q.Ω.2 • joinedSmoothLetter q.S (Sum.inl
      1) _ =
      directionalOuterAverage q.S q.Ω τ (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) g +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) g)
    rw [directionalOuterAverage_letter q.S_pos, directionalOuterAverage_letter q.S_pos, map_add,
      map_smul, map_smul]
  · exact directionalOuterAverage_letter q.S_pos q.Ω τ (Sum.inr k) g

end JoinedParams

end NLW
