module

public import NLW.Radial.JoinedLinearBasicAverage
public import NLW.Radial.JoinedLinearBasicLine
public import NLW.Radial.JoinedLinearOrderLarge

import NLW.Radial.PrincipalSmallMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut-off outer field in the representation multiplied by `√ρ`

Proposition 5.7, step 2 of the proof. The large term sees the outer field only for `κ` between `1/2`
and `K/2`, up to the width of the averages. Under `JoinedLinearOrderRange q` and `|τ| ≤ 1`, a radial
cutoff which is one for `-1.9 K ≤ κ ≤ 0.8 K` and zero off `(-2 K, 0.9 K)` therefore does not change
it (`largeTerm_cut`, in `JoinedLinearBasicTerm`). The cut-off fields times `√ρ` are elements of `L²`
of the extended outer interval, bounded by the weighted norms of the fields. Under the same two
conditions, the average of a function vanishes at the points whose distance to its support in `x` is
more than one.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

/-- The profile in `x` of a cutoff in `κ / K` which is one on `[a + 1/10, b - 1/10]`. -/
@[expose] noncomputable def basicProfile (a b x : ℝ) : ℝ := joinedLinearBand a b ((1 + q.ε * x) / q.K)

theorem contDiff_basicProfile (a b : ℝ) : ContDiff ℝ ∞ (q.basicProfile a b) :=
  (contDiff_joinedLinearBand a b).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _)

/-- The radial cutoff with this profile. -/
@[expose] noncomputable def basicCut (a b : ℝ) : Smooth :=
  joinedSmoothRadialFunction (q.basicProfile a b) (q.contDiff_basicProfile a b)

theorem basicCut_apply (a b : ℝ) (z : Outer) :
    (q.basicCut a b : Outer → ℝ) z = q.basicProfile a b z.1 := rfl

theorem basicCut_periodic (a b : ℝ) : q.basicCut a b ∈ smallPeriodic :=
  radialFunction_mem_smallPeriodic _

theorem basicProfile_eq_one {a b x : ℝ} (h₁ : (a + 1 / 10) * q.K ≤ 1 + q.ε * x)
    (h₂ : 1 + q.ε * x ≤ (b - 1 / 10) * q.K) : q.basicProfile a b x = 1 :=
  joinedLinearBand_eq_one ((le_div_iff₀ q.K_pos).2 h₁) ((div_le_iff₀ q.K_pos).2 h₂)

theorem basicProfile_eq_zero {a b x : ℝ} (h : 1 + q.ε * x ≤ a * q.K ∨ b * q.K ≤ 1 + q.ε * x) :
    q.basicProfile a b x = 0 :=
  joinedLinearBand_eq_zero (h.imp (div_le_iff₀ q.K_pos).2 (le_div_iff₀ q.K_pos).2)

theorem basicProfile_mem_Icc (a b x : ℝ) : q.basicProfile a b x ∈ Icc (0 : ℝ) 1 :=
  joinedLinearBand_mem_Icc _ _ _

/-- A product with the cutoff between `-2 K` and `0.9 K` is supported in the outer interval. -/
theorem basicCut_mul_outerInside {g : Smooth} (hg : g ∈ smallPeriodic) :
    q.OuterInside (q.basicCut (-2) (9 / 10) * g) := by
  refine ⟨mul_mem (q.basicCut_periodic _ _) hg, fun z hz => ?_⟩
  change q.basicProfile _ _ z.1 * _ = 0
  have hK := q.one_le_K
  rw [q.basicProfile_eq_zero ?_, zero_mul]
  by_contra! h
  refine hz ⟨?_, ?_⟩
  · rw [left, div_lt_iff₀ q.eps_pos]
    linarith [h.1]
  · rw [right, lt_div_iff₀ q.eps_pos]
    linarith [h.2]

/-- The square root of the weight of a center as a smooth function of the outer variables. -/
@[expose] noncomputable def basicRoot (i : Option UnitSphere) : Smooth :=
  ⟨fun z => Real.sqrt (q.basicRho i z.2.2), mem_joinedSmoothAlgebra <|
    ((q.contDiff_basicRho i).comp (contDiff_snd.comp contDiff_snd)).sqrt fun _ =>
      (q.basicRho_pos i _).ne'⟩

theorem basicRoot_periodic (i : Option UnitSphere) : q.basicRoot i ∈ smallPeriodic := fun j z => by
  change Real.sqrt (q.basicRho i (z.2.2 + 0)) = _
  rw [add_zero]
  rfl

variable {q} {i : Option UnitSphere} {g : Smooth}

/-- The element `√ρ g` is the element with weight one of the smooth function `√ρ g`. -/
theorem lineVec_eq_root (hg : SmallInside g) :
    q.lineVec i hg = q.lineVec none (hg.mul_left (q.basicRoot_periodic i)) := by
  apply Lp.ext
  filter_upwards [lineVec_ae (q := q) (i := i) hg,
    lineVec_ae (q := q) (i := none) (hg.mul_left (q.basicRoot_periodic i))] with z h₁ h₂
  rw [h₁, h₂]
  change _ = Real.sqrt 1 * (Real.sqrt (q.basicRho i z.2.2) * smallLineFun g z)
  rw [Real.sqrt_one, one_mul]

/-- The average on `L²` of the element `√ρ g`, as a smooth function. -/
theorem smallUnitAverage_lineVec {τ : ℝ} (hτ : |τ| ≤ 1) (hg : SmallInside g) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) (q.lineVec i hg) =
      q.lineVec none ((hg.mul_left (q.basicRoot_periodic i)).outerAverage q.S τ) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  have h₀ {g : Smooth} (hg : SmallInside g) : q.lineVec none hg = (hg.memLp_one q.S).toLp _ := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
    change Real.sqrt 1 * _ = _
    rw [Real.sqrt_one, one_mul]
  rw [lineVec_eq_root, h₀, smallUnitAverage_toLp q.S_pos hτ (hg.mul_left (q.basicRoot_periodic i)), h₀]

/-- The average vanishes at a point if the function vanishes at distance at most one in `x`. -/
theorem outerAverage_eq_zero (hq : JoinedLinearOrderRange q) {τ : ℝ} (hτ : |τ| ≤ 1) {x₁ x₂ : ℝ}
    (h : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (g : Outer → ℝ) z = 0) {z : Outer}
    (hz : z.1 ∈ Icc x₁ x₂) : (joinedLinearOuterAverage q.S τ g : Outer → ℝ) z = 0 := by
  have h₁ := smallOuterAverage_congr (hq.tangentialAverage none τ) hτ (u := g) (u' := 0)
    (fun z hz => h z hz) hz
  refine h₁.trans ?_
  change (joinedLinearOuterAverage q.S τ 0 : Outer → ℝ) z = 0
  rw [map_zero]
  rfl

/-- A coefficient supported in `[x₁, x₂]` times the average of a function which vanishes on
`[x₁ - 1, x₂ + 1]` is zero in `L²`. -/
theorem smallMul_average_eq_zero (hq : JoinedLinearOrderRange q) {τ : ℝ} (hτ : |τ| ≤ 1) {x₁ x₂ : ℝ}
    {c : Smooth} {C : ℝ} (hc : SmallBounded (smallLineFun c) C) (hc' : c ∈ smallPeriodic)
    (hcs : JoinedRadialSupport (Icc x₁ x₂) c) (hg : SmallInside g)
    (h : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (g : Outer → ℝ) z = 0) :
    haveI := (smallRotationLaw_cayley q.S_pos τ).mass
    smallMul (smallLineMeasure q.S) hc (smallUnitAverage smallShellProfile q.S τ
      (smallCayleyLaw q.S_pos τ) (q.lineVec i hg)) = 0 := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  rw [smallUnitAverage_lineVec hτ hg, smallMul_lineVec hc hc']
  apply Lp.ext
  refine (lineVec_ae _).trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (smallLineMeasure q.S)] with z hz
  rw [hz]
  change _ * ((c : Outer → ℝ) _ * (joinedLinearOuterAverage q.S τ _ : Outer → ℝ) _) = (0 : ℝ)
  by_cases hx : z.1 ∈ Icc x₁ x₂
  · rw [outerAverage_eq_zero hq hτ (fun w hw => ?_) hx, mul_zero, mul_zero]
    change _ * (g : Outer → ℝ) w = 0
    rw [h w hw, mul_zero]
  · rw [hcs _ hx, zero_mul, mul_zero]

/-- The cut-off field times `√ρ` is bounded by the weighted norm of the field. -/
theorem norm_lineVec_cut_le (hg : g ∈ smallPeriodic) :
    ‖q.lineVec i (basicCut_mul_outerInside q hg).small‖ ≤
      joinedWeightedSeminorm (q.outerMeasure_memLp i) g := by
  rw [norm_lineVec (basicCut_mul_outerInside q hg)]
  refine (joinedWeightedSeminorm_mul_le _ _ _ (c := 1) (Eventually.of_forall fun z => ?_)).trans_eq
    (one_mul _)
  have h := q.basicProfile_mem_Icc (-2) (9 / 10) z.1
  change |q.basicProfile _ _ z.1| ≤ 1
  rw [abs_of_nonneg h.1]
  exact h.2

end JoinedParams

end NLW
