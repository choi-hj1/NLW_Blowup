module

public import NLW.Radial.DirectionalLinearAverage
public import NLW.Radial.DirectionalLinearEstimate
public import NLW.Radial.DirectionalLinearInterface
public import NLW.Radial.DirectionalLinearLanding
public import NLW.Radial.JoinedLinearBaseDense
public import NLW.Radial.JoinedLinearDefsScale

import all NLW.Radial.JoinedLinearDefsScale
import NLW.Radial.DirectionalBasicBall
import NLW.Radial.JoinedLinearDefsBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The perturbation of the joined operator with the directional averages at fixed parameters

Section 5.6. The regularized joined operator with the directional averages, for `j₀ = 0`, is the
unperturbed operator plus a part which is multiplied by `s` when the pair `(P₁, E)` is. At fixed
parameters, for a fixed width `0 < τ ≤ 1/200`, this part is bounded from the fields with `m + 1` to
the sources with `m` directional derivatives, without loss. For `0 ≤ τ ≤ 1/200` it differs from the
part of width zero by `O(τ)` in `L²`, on the fields with at least three directional derivatives.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable (q : JoinedParams)

section Linear

/-- The difference of the regularized operator with the directional averages, for `j₀ = 0`, and the
unperturbed operator. -/
@[expose] noncomputable def directionalPart (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) :
    Ball × Smooth →ₗ[ℝ] Ball × Smooth := q.directionalOperator P₁ E τ 0 - q.baseOperator

theorem directionalPart_fst (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (z : Ball × Smooth) :
    (q.directionalPart P₁ E τ z).1 =
      q.directionalBallPart E τ z.1 + q.sourceToBall (q.directionalOuterPart E τ z.2) := by
  change (q.directionalOperator P₁ E τ 0 z).1 - (q.baseOperator z).1 = _
  rw [directionalOperator_fst, baseOperator_apply]
  abel

theorem directionalPart_snd (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ) (z : Ball × Smooth) :
    (q.directionalPart P₁ E τ z).2 = (q.directionalCalculus P₁ τ).T 0 z.2 +
      q.directionalOuterPart E τ z.2 + q.sourceTransition (q.directionalBallPart E τ z.1) := by
  change (q.directionalOperator P₁ E τ 0 z).2 - (q.baseOperator z).2 = _
  rw [directionalOperator_snd, baseOperator_apply, q.directionalCalculus_L P₁ τ 0 0]
  abel

private theorem outerPart_smul (s : ℝ) (E : JoinedSmallOperator) (τ : ℝ) (F : Smooth) :
    q.directionalOuterPart (s • E) τ F = s • q.directionalOuterPart E τ F := by
  change directionalOuterAverage q.S q.Ω τ (q.innerCutoff * q.smallOuter (s • E) _) = _
  rw [smallOuter_smul, LinearMap.smul_apply, mul_smul_comm, map_smul]
  rfl

private theorem ballPart_smul (s : ℝ) (E : JoinedSmallOperator) (τ : ℝ) (f : Ball) :
    q.directionalBallPart (s • E) τ f = s • q.directionalBallPart E τ f := by
  change directionalBallAverage q.Ω τ (q.ballOuterCutoff * q.smallBall (s • E) _) = _
  rw [smallBall_smul, LinearMap.smul_apply, mul_smul_comm, map_smul]
  rfl

private theorem large_smul (s : ℝ) (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    (q.directionalCalculus (s • P₁) τ).T 0 F = s • (q.directionalCalculus P₁ τ).T 0 F := by
  rw [directionalCalculus_T, directionalCalculus_T, zero_smul, zero_smul, add_zero, add_zero,
    smul_mul_assoc, map_smul, Derivation.map_smul]

/-- The regularized operator with both coefficients multiplied by `s`. -/
theorem directionalOperator_smul (s : ℝ) (P₁ : Smooth) (E : JoinedSmallOperator) (τ : ℝ)
    (z : Ball × Smooth) : q.directionalOperator (s • P₁) (s • E) τ 0 z =
      q.baseOperator z + s • q.directionalPart P₁ E τ z := by
  have h : q.directionalPart (s • P₁) (s • E) τ z = s • q.directionalPart P₁ E τ z := by
    refine Prod.ext ?_ ?_
    · rw [directionalPart_fst, ballPart_smul, outerPart_smul, map_smul, ← smul_add, ← directionalPart_fst]
      rfl
    · rw [directionalPart_snd, large_smul, outerPart_smul, ballPart_smul, map_smul, ← smul_add,
        ← smul_add, ← directionalPart_snd]
      rfl
  rw [← h]
  change _ = q.baseOperator z + (q.directionalOperator (s • P₁) (s • E) τ 0 z - q.baseOperator z)
  rw [add_sub_cancel]

end Linear

variable {q} {m : ℕ} (hq : JoinedLinearOrderRange q)

section Geometry

include hq in
/-- The interval which contains the support of the averaged perturbation. -/
private theorem core_interval : q.left ≤ q.lineCoreLeft - 1 / 200 ∧ q.right ≤ q.lineCoreRight + 1 ∧
    Icc q.right (q.lineCoreRight + 1) ⊆ q.overlap ∧ q.left ≤ q.right := by
  have hε := q.eps_pos
  have hK := hq.four_le_K
  have h₁ : q.ε * q.left = -3 * q.K := mul_div_cancel₀ _ hε.ne'
  have h₂ : q.ε * q.lineCoreLeft = 1 / 4 - 1 := mul_div_cancel₀ _ hε.ne'
  have h₃ : q.ε * q.right = q.K - 1 := mul_div_cancel₀ _ hε.ne'
  have h₄ : q.ε * q.lineCoreRight = 13 / 10 * q.K - 1 := mul_div_cancel₀ _ hε.ne'
  have hle {x y : ℝ} (h : q.ε * x ≤ q.ε * y) : x ≤ y := le_of_mul_le_mul_left h hε
  refine ⟨hle ?_, hle ?_, fun x hx => ?_, hle ?_⟩
  · linarith only [h₁, h₂, hK, hq.eps_le]
  · linarith only [h₃, h₄, hK, hε]
  · have h₅ := mul_le_mul_of_nonneg_left hx.1 hε.le
    have h₆ := mul_le_mul_of_nonneg_left hx.2 hε.le
    rw [q.mem_overlap]
    constructor <;> linarith only [h₃, h₄, h₅, h₆, hK, hq.eps_le]
  · linarith only [h₁, h₃, hK]

private theorem smallJet_le_add {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]
    {p p₁ p₂ : Seminorm ℝ A} (D : I → Derivation ℝ A A) (h : ∀ u, p u ≤ p₁ u + p₂ u) (k : ℕ) (u : A) :
    smallJet p D k u ≤ smallJet p₁ D k u + smallJet p₂ D k u := by
  induction k generalizing u with
  | zero => exact h u
  | succ k ih =>
    have h₁ := add_le_add (h u) (sum_le_sum (s := (Finset.univ : Finset I)) fun j _ => ih (D j u))
    rw [sum_add_distrib] at h₁
    refine h₁.trans (le_of_eq ?_)
    change _ = (p₁ u + ∑ j, smallJet p₁ D k (D j u)) + (p₂ u + ∑ j, smallJet p₂ D k (D j u))
    ring

private theorem smallJet_seminorm_mono {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]
    {p p' : Seminorm ℝ A} (D : I → Derivation ℝ A A) (h : ∀ u, p u ≤ p' u) (k : ℕ) (u : A) :
    smallJet p D k u ≤ smallJet p' D k u := by
  induction k generalizing u with
  | zero => exact h u
  | succ k ih => exact add_le_add (h u) (sum_le_sum fun j _ => ih (D j u))

include hq in
/-- The directional norms of the outer component of a smooth joined field, over the interval on which
the averaged perturbation depends on it, are bounded by the norms of the field. -/
private theorem exists_field_window_le (ht : SmallTransferRange m q) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ q.fieldSpace, smallJet (q.lineWindowNorm (q.lineCoreLeft - 1 / 200) (q.lineCoreRight + 1 / 200))
      q.outerField k z.2 ≤ C * q.lineNorm k z := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := core_interval hq
  obtain ⟨C, hC, h⟩ := exists_transition_window_le ht h₂ (h₃.trans q.overlap_subset_clampInterval) k
  refine ⟨1 + C, add_nonneg zero_le_one hC, fun z hz => ?_⟩
  have hB := q.lineBallNorm_nonneg k z.1
  have hO := q.lineOuterNorm_nonneg k z.2
  have h₅ : smallJet (q.lineWindowNorm (q.lineCoreLeft - 1 / 200) (q.lineCoreRight + 1 / 200))
      q.outerField k z.2 ≤ smallJet (q.lineWindowNorm q.left (q.lineCoreRight + 1)) q.outerField k z.2 :=
    smallJet_seminorm_mono _ (fun u => q.lineWindowNorm_mono h₁ (by linarith) u) k z.2
  have h₆ : smallJet (q.lineWindowNorm q.left (q.lineCoreRight + 1)) q.outerField k z.2 ≤
      q.lineOuterNorm k z.2 + smallJet (q.lineWindowNorm q.right (q.lineCoreRight + 1)) q.outerField k z.2 :=
    smallJet_le_add _ (fun u => q.lineWindowNorm_le_add h₄ h₂ u) k z.2
  have h₇ : smallJet (q.lineWindowNorm q.right (q.lineCoreRight + 1)) q.outerField k z.2 ≤
      C * q.lineBallNorm k z.1 := by
    have hF : ∀ y ∈ joinedLinearOrderLocus q.overlap, (z.2 : Outer → ℝ) y =
        (q.transition z.1 : Outer → ℝ) y := fun y hy =>
      sub_eq_zero.1 (hz.2.2.2 y fun h => h hy.1)
    rw [q.lineWindowJet_congr isOpen_Ioo h₃ k hF]
    exact h z.1 hz.1
  refine (h₅.trans (h₆.trans (add_le_add le_rfl h₇))).trans ?_
  rw [lineNorm, add_mul, one_mul, mul_add]
  linarith only [hB, mul_nonneg hC hO]

/-- The outer representation of the part averaged on the ball vanishes on the outer interval. -/
private theorem lineOuterNorm_ballPart (E : JoinedSmallOperator) {τ : ℝ} (hτ : |τ| ≤ 1 / 100) (f : Ball)
    (k : ℕ) : q.lineOuterNorm k (q.sourceTransition (q.directionalBallPart E τ f)) = 0 := by
  have hU : IsOpen {x | q.xiCut - 1 / 100 < q.xi x} :=
    isOpen_lt continuous_const q.contDiff_xi.continuous
  have hsub : Icc q.left q.right ⊆ {x | q.xiCut - 1 / 100 < q.xi x} := fun x hx => by
    have h₁ : q.xiCut ≤ q.xi x := JoinedLinearOrderRange.radialXi_le (q.kappa_pos _) (q.kappa_le_K hx.2)
    change q.xiCut - 1 / 100 < q.xi x
    linarith only [h₁]
  have h₀ : ∀ z ∈ joinedLinearOrderLocus {x | q.xiCut - 1 / 100 < q.xi x},
      (q.sourceTransition (q.directionalBallPart E τ f) : Outer → ℝ) z = ((0 : Smooth) : Outer → ℝ) z := by
    intro z hz
    have h₁ : q.xiCut - 1 / 100 < q.xi z.1 := hz.1
    have h₂ : hyperbolicChartDist (q.outerPoint z).2 0 = q.xi z.1 := by
      change hyperbolicChartDist (q.radius z.1 • z.2.2) 0 = _
      rw [hyperbolicChartDist_zero, norm_smul, hz.2, mul_one, Real.norm_of_nonneg
        (q.radius_pos z.1).le, JoinedParams.radius, Real.arsinh_sinh]
    rw [q.sourceTransition_apply]
    change _ * (q.directionalBallPart E τ f : Cell → ℝ) (q.outerPoint z) = 0
    rw [q.directionalBasic_ballPart_eq_zero E hτ f _ (by rw [h₂]; exact h₁.le), mul_zero]
  have h := q.lineWindowJet_congr hU hsub k h₀
  have h₁ := smallJet_smul (q.lineWindowNorm q.left q.right) q.outerField k (0 : ℝ) (0 : Smooth)
  rw [zero_smul, abs_zero, zero_mul] at h₁
  exact h.trans h₁

include hq in
/-- The averaged core vanishes for `x > x₂ + 1`. -/
private theorem average_core_eq_zero {V : Smooth →ₗ[ℝ] Smooth} (hV : q.IsLineCore V) {τ : ℝ}
    (hτ : |τ| ≤ 1) (u : Smooth) (z : Outer) (hz : q.lineCoreRight + 1 < z.1) :
    (directionalOuterAverage q.S q.Ω τ (V u) : Outer → ℝ) z = 0 :=
  smallOuterAverage_support (hq.directionalAverage none τ) hτ (hV.support u) z fun h =>
    absurd h.2 (not_le.2 hz)

private theorem radius_le : q.lineBallRadius + 2 * (1 / 200) ≤ q.xiCut := by
  have h := q.radialXi_add_lt_xiCut
  rw [lineBallRadius]
  linarith only [h]

end Geometry

section Bound

variable (ht : SmallTransferRange m q) (hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1) {P₁ : Smooth}
  (hP₁ : P₁ ∈ smallPeriodic)
  (hP : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁) {E : JoinedSmallOperator}
  (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
  (hE₀ : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)

include hq ht hΩ hP₁ hP hE hE' hE₀

/-- Section 5.6, step 2 of the proof of Proposition 5.3, for the directional averages at fixed
parameters: for a fixed width `0 < τ ≤ 1/200` the perturbation is bounded from the smooth joined
fields with `m + 1` directional derivatives to the directional norm of order `m`, without loss of
derivatives. The parameters satisfy `JoinedLinearOrderRange`, `SmallTransferRange m` and `|Ω₁| +
|Ω₂| ≤ 1`. The large coefficient is periodic and supported in `1/2 ≤ κ ≤ K/2`; the small operator
has periodic coefficients, which on the outer interval vanish for `κ < 1/4`. -/
theorem exists_directionalPart_le {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 200)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ q.fieldSpace, q.lineNorm m (q.directionalPart P₁ E τ z) ≤ C * q.lineNorm (m + 1) z := by
  have hs₀ : (1 / 200 : ℝ) ≤ 1 := by norm_num
  have hτ₁ : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2.trans hs₀
  have hτ₂ : |τ| ≤ 1 / 100 := by rw [abs_of_pos hτ.1]; exact hτ.2.trans (by norm_num)
  obtain ⟨-, h₂, h₃, -⟩ := core_interval hq
  have hcoreE := q.isLineCore_small hE hE₀
  have hcoreP := q.isLineCore_large hP₁ hP
  obtain ⟨A, hA, hwin⟩ := exists_field_window_le hq ht 0
  obtain ⟨C₁, hC₁, h₁₁⟩ := q.exists_directionalBallPart_smooth_le hE' hτ q.xiCut m
  obtain ⟨C₂, hC₂, h₂₂⟩ := hcoreE.exists_smooth_le hs₀ hτ q.right (q.lineCoreRight + 1) m
  obtain ⟨C₃, hC₃, h₃₃⟩ := hcoreE.exists_smooth_le hs₀ hτ q.left q.right m
  obtain ⟨C₄, hC₄, h₄₄⟩ := hcoreP.exists_smooth_le hs₀ hτ q.left q.right m
  obtain ⟨C₅, hC₅, h₅₅⟩ := exists_sourceToBall_window_le ht hΩ h₂ h₃
  refine ⟨C₁ + (C₅ * C₂ + C₄ + C₃) * A, by positivity, fun z hz => ?_⟩
  set N := q.lineNorm (m + 1) z with hN
  have hBN : lineBallRadiusNorm (q.lineBallRadius + 2 * (1 / 200)) z.1 ≤ N := by
    refine (lineBallRadiusNorm_mono radius_le z.1).trans ?_
    rw [← q.orderBall_eq_radiusNorm]
    exact (le_smallJet (q.orderBall none) q.ballField (m + 1) z.1).trans
      (le_add_of_nonneg_right (q.lineOuterNorm_nonneg _ _))
  have hFN : q.lineWindowNorm (q.lineCoreLeft - 1 / 200) (q.lineCoreRight + 1 / 200) z.2 ≤ A * N := by
    refine (hwin z hz).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact add_le_add (q.lineBallNorm_mono (Nat.zero_le _) _) (q.lineOuterNorm_mono (Nat.zero_le _) _)
  have hF : z.2 ∈ smallPeriodic := hz.2.1
  have k₁ : q.lineBallNorm m (q.directionalBallPart E τ z.1) ≤ C₁ * N := by
    rw [lineBallNorm, q.orderBall_eq_radiusNorm]
    exact (h₁₁ z.1 hz.1).trans (mul_le_mul_of_nonneg_left hBN hC₁)
  have k₂ : q.lineBallNorm m (q.sourceToBall (q.directionalOuterPart E τ z.2)) ≤ C₅ * C₂ * (A * N) := by
    refine (h₅₅ _ (q.directionalOuterPart_periodic hE τ hF) (fun y hy =>
      average_core_eq_zero hq hcoreE hτ₁ _ y hy)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h₂₂ z.2 hF).trans (mul_le_mul_of_nonneg_left hFN hC₂)) hC₅
  have k₃ : q.lineOuterNorm m (q.directionalOuterPart E τ z.2) ≤ C₃ * (A * N) :=
    (h₃₃ z.2 hF).trans (mul_le_mul_of_nonneg_left hFN hC₃)
  have k₄ : q.lineOuterNorm m ((q.directionalCalculus P₁ τ).T 0 z.2) ≤ C₄ * (A * N) := by
    rw [directionalCalculus_T_eq_core]
    exact (h₄₄ z.2 hF).trans (mul_le_mul_of_nonneg_left hFN hC₄)
  have k₅ := lineOuterNorm_ballPart (q := q) E hτ₂ z.1 m
  rw [lineNorm, directionalPart_fst, directionalPart_snd]
  have e₁ := smallJet_add_le (q.orderBall none) q.ballField m (q.directionalBallPart E τ z.1)
    (q.sourceToBall (q.directionalOuterPart E τ z.2))
  have e₂ := smallJet_add_le (q.orderOuter none) q.outerField m ((q.directionalCalculus P₁ τ).T 0 z.2 +
    q.directionalOuterPart E τ z.2) (q.sourceTransition (q.directionalBallPart E τ z.1))
  have e₃ := smallJet_add_le (q.orderOuter none) q.outerField m ((q.directionalCalculus P₁ τ).T 0 z.2)
    (q.directionalOuterPart E τ z.2)
  refine (add_le_add (e₁.trans (add_le_add k₁ k₂)) (e₂.trans (add_le_add (e₃.trans (add_le_add k₄ k₃))
    k₅.le))).trans (le_of_eq ?_)
  ring

/-- Section 5.6, `τ → 0`, for the directional averages at fixed parameters: for the widths `0 ≤ τ ≤
1/200` the perturbation differs from the one of width zero by `O(τ)` in `L²`, on the smooth joined
fields with three directional derivatives. The hypotheses on the parameters and on the coefficients
are those of `exists_directionalPart_le`. -/
theorem exists_directionalPart_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (0 : ℝ) (1 / 200), ∀ z ∈ q.fieldSpace,
    q.lineNorm 0 (q.directionalPart P₁ E τ z - q.directionalPart P₁ E 0 z) ≤ C * τ * q.lineNorm 3 z := by
  have hs₀ : (1 / 200 : ℝ) ≤ 1 := by norm_num
  obtain ⟨-, h₂, h₃, -⟩ := core_interval hq
  have hcoreE := q.isLineCore_small hE hE₀
  have hcoreP := q.isLineCore_large hP₁ hP
  have ht₀ : SmallTransferRange 0 q :=
    { ht with good := fun x hx =>
        { ht.good x hx with P_le := fun i hi => (ht.good x hx).P_le i (by omega) } }
  obtain ⟨A, hA, hwin⟩ := exists_field_window_le hq ht 3
  obtain ⟨C₁, hC₁, h₁₁⟩ := q.exists_directionalBallPart_sub_le hE' (s₀ := 1 / 200) q.xiCut
  obtain ⟨C₂, hC₂, h₂₂⟩ := hcoreE.exists_sub_le hs₀ q.right (q.lineCoreRight + 1)
  obtain ⟨C₃, hC₃, h₃₃⟩ := hcoreE.exists_sub_le hs₀ q.left q.right
  obtain ⟨C₄, hC₄, h₄₄⟩ := hcoreP.exists_sub_le hs₀ q.left q.right
  obtain ⟨C₅, hC₅, h₅₅⟩ := exists_sourceToBall_window_le ht₀ hΩ h₂ h₃
  refine ⟨C₁ + (C₅ * C₂ + C₄ + C₃) * A, by positivity, fun τ hτ z hz => ?_⟩
  have hτ₀ := hτ.1
  have hτ₁ : |τ| ≤ 1 := by rw [abs_of_nonneg hτ₀]; exact hτ.2.trans hs₀
  have hτ₂ : |τ| ≤ 1 / 100 := by rw [abs_of_nonneg hτ₀]; exact hτ.2.trans (by norm_num)
  set N := q.lineNorm 3 z with hN
  have hF : z.2 ∈ smallPeriodic := hz.2.1
  have hBN : smallJet (lineBallRadiusNorm (q.lineBallRadius + 2 * (1 / 200))) q.ballField 3 z.1 ≤ N := by
    refine (smallJet_seminorm_mono _ (fun u => lineBallRadiusNorm_mono radius_le u) 3 z.1).trans ?_
    rw [← q.orderBall_eq_radiusNorm]
    exact le_add_of_nonneg_right (q.lineOuterNorm_nonneg _ _)
  have hFN := hwin z hz
  -- the operators of width zero are the cores
  have hav (u : Smooth) : directionalOuterAverage q.S q.Ω 0 u = u := by
    rw [directionalOuterAverage_zero]
    rfl
  have zE : q.directionalOuterPart E 0 z.2 = q.lineSmallCore E z.2 := by
    rw [directionalOuterPart_eq_core, hav, hav]
  have zP : (q.directionalCalculus P₁ 0).T 0 z.2 = lineLargeCore P₁ z.2 := by
    rw [directionalCalculus_T_eq_core, hav, hav]
  set G := q.directionalOuterPart E τ z.2 - q.directionalOuterPart E 0 z.2 with hG
  have k₁ : q.orderBall none (q.directionalBallPart E τ z.1 - q.directionalBallPart E 0 z.1) ≤
      C₁ * τ * N := by
    rw [q.orderBall_eq_radiusNorm]
    exact (h₁₁ τ hτ z.1 hz.1).trans (mul_le_mul_of_nonneg_left hBN (mul_nonneg hC₁ hτ₀))
  have kG (a b : ℝ) {C : ℝ} (hC : 0 ≤ C) (h : q.lineWindowNorm a b G ≤ C * τ * smallJet
      (q.lineWindowNorm (q.lineCoreLeft - 1 / 200) (q.lineCoreRight + 1 / 200)) q.outerField 3 z.2) :
      q.lineWindowNorm a b G ≤ C * τ * (A * N) :=
    h.trans (mul_le_mul_of_nonneg_left hFN (mul_nonneg hC hτ₀))
  have k₂ : q.orderBall none (q.sourceToBall G) ≤ C₅ * (C₂ * τ * (A * N)) := by
    refine (h₅₅ G (sub_mem (q.directionalOuterPart_periodic hE τ hF)
      (q.directionalOuterPart_periodic hE 0 hF)) fun y hy => ?_).trans
        (mul_le_mul_of_nonneg_left (kG _ _ hC₂ (by
          rw [hG, zE]
          exact h₂₂ τ hτ z.2 hF)) hC₅)
    change (q.directionalOuterPart E τ z.2 : Outer → ℝ) y -
      (q.directionalOuterPart E 0 z.2 : Outer → ℝ) y = 0
    rw [directionalOuterPart_eq_core, directionalOuterPart_eq_core,
      average_core_eq_zero hq hcoreE hτ₁ _ y hy, average_core_eq_zero hq hcoreE (by simp) _ y hy, sub_zero]
  have k₃ : q.orderOuter none G ≤ C₃ * τ * (A * N) := kG q.left q.right hC₃ (by
    rw [hG, zE]
    exact h₃₃ τ hτ z.2 hF)
  have k₄ : q.orderOuter none ((q.directionalCalculus P₁ τ).T 0 z.2 -
      (q.directionalCalculus P₁ 0).T 0 z.2) ≤ C₄ * τ * (A * N) := by
    rw [zP, directionalCalculus_T_eq_core]
    exact (h₄₄ τ hτ z.2 hF).trans (mul_le_mul_of_nonneg_left hFN (mul_nonneg hC₄ hτ₀))
  have k₅ : q.orderOuter none (q.sourceTransition (q.directionalBallPart E τ z.1)) = 0 :=
    lineOuterNorm_ballPart E hτ₂ z.1 0
  have k₆ : q.orderOuter none (q.sourceTransition (q.directionalBallPart E 0 z.1)) = 0 :=
    lineOuterNorm_ballPart E (by simp) z.1 0
  have e₁ : (q.directionalPart P₁ E τ z - q.directionalPart P₁ E 0 z).1 =
      (q.directionalBallPart E τ z.1 - q.directionalBallPart E 0 z.1) + q.sourceToBall G := by
    rw [Prod.fst_sub, directionalPart_fst, directionalPart_fst, hG, map_sub]
    abel
  have e₂ : (q.directionalPart P₁ E τ z - q.directionalPart P₁ E 0 z).2 =
      ((q.directionalCalculus P₁ τ).T 0 z.2 - (q.directionalCalculus P₁ 0).T 0 z.2) + G +
        (q.sourceTransition (q.directionalBallPart E τ z.1) -
          q.sourceTransition (q.directionalBallPart E 0 z.1)) := by
    rw [Prod.snd_sub, directionalPart_snd, directionalPart_snd, hG]
    abel
  change q.orderBall none _ + q.orderOuter none _ ≤ _
  rw [e₁, e₂]
  have j₁ := map_add_le_add (q.orderBall none)
    (q.directionalBallPart E τ z.1 - q.directionalBallPart E 0 z.1) (q.sourceToBall G)
  have j₂ := map_add_le_add (q.orderOuter none) (((q.directionalCalculus P₁ τ).T 0 z.2 -
    (q.directionalCalculus P₁ 0).T 0 z.2) + G) (q.sourceTransition (q.directionalBallPart E τ z.1) -
      q.sourceTransition (q.directionalBallPart E 0 z.1))
  have j₃ := map_add_le_add (q.orderOuter none) ((q.directionalCalculus P₁ τ).T 0 z.2 -
    (q.directionalCalculus P₁ 0).T 0 z.2) G
  have j₄ : q.orderOuter none (q.sourceTransition (q.directionalBallPart E τ z.1) -
      q.sourceTransition (q.directionalBallPart E 0 z.1)) ≤ 0 :=
    (map_sub_le_add (q.orderOuter none) _ _).trans (by rw [k₅, k₆, add_zero])
  refine (add_le_add (j₁.trans (add_le_add k₁ k₂)) (j₂.trans (add_le_add (j₃.trans (add_le_add k₄ k₃))
    j₄))).trans (le_of_eq ?_)
  ring

end Bound

end JoinedParams

end NLW
