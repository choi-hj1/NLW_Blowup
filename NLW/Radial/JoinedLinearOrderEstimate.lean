module

public import NLW.Radial.JoinedLinearOrderCommuted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of order `m` on the smooth joined fields

Proposition 5.8, as an implication. For the smooth joined fields and the regularized joined operator
with the full averages, the basic estimate (5.40) with the terms `j₀ ≤ m` and the bounds of the
small perturbation by `ε ^ B 𝒳_m` imply `𝒳_m ≤ ε ^ (-c) 𝒴_m`, for `m ≥ 1`, all small `ε`, `|τ| ≤ 1`
and a periodic large coefficient with the bound `JoinedLargeCoefficient`. The coefficient bounds,
the recovery of the derivatives on the outer interval, the elliptic estimate on the ball and the
comparison of the two representations near the interface are proved in the imported modules. The
basic estimate and the bounds of the perturbation are hypotheses. -/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The bound of the large coefficient does not depend on the center of the weight. -/
theorem JoinedLargeCoefficient.of_center {m : ℕ} {C₁ : ℝ} {q : JoinedParams} {P₁ : Smooth}
    {i₀ : Option UnitSphere} (h : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i₀) P₁)
    (i : Option UnitSphere) : JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure i) P₁ :=
  ⟨h.support, fun a n hn => (Measure.absolutelyContinuous_of_le_smul (q.outerMeasure_le i i₀)).ae_le
    (h.bound a n hn)⟩

/-- The energy of one commuted field with `l = 0` is a term of the sum of the energies. -/
private theorem energy_le_energySum {J A V : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module ℝ V] (p : JoinedCommutedProblem J A V) {𝓑 : V × A → ℝ}
    (h𝓑 : ∀ z, 0 ≤ 𝓑 z) {m : ℕ} (z : V × A) (b : List J) (hb : b.length ≤ m) :
    𝓑 (p.pair z 0 b) ≤ p.energySum 𝓑 m z := by
  have hS : ∀ l k, 0 ≤ joinedWordSum (fun l b => 𝓑 (p.pair z l b)) l k :=
    joinedWordSum_nonneg fun _ _ => h𝓑 _
  have h₁ := Finset.single_le_sum (f := fun w : Fin b.length → J => 𝓑 (p.pair z 0 (List.ofFn w)))
    (fun _ _ => h𝓑 _) (Finset.mem_univ b.get)
  rw [List.ofFn_get] at h₁
  refine h₁.trans ((le_joinedOrderSum hS 0 b.length).trans ?_)
  exact Finset.single_le_sum (f := fun k => joinedOrderSum
    (joinedWordSum fun l b => 𝓑 (p.pair z l b)) k) (fun _ _ => joinedOrderSum_nonneg hS _)
      (Finset.mem_range.2 (by omega))

private theorem calculus_dx (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).dx = joinedSmoothRadial := rfl

private theorem calculus_Y (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).Y = joinedSmoothLetter q.S := rfl

private theorem calculus_time (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) : (q.calculus P₁ τ).time =
    Sum.elim (fun i => if i = 0 then q.Ω.1 else q.Ω.2) fun _ => 0 := rfl

private theorem calculus_rot (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) :
    (q.calculus P₁ τ).rot = Sum.elim (fun _ => 0) fun _ => 1 := rfl

/-- The ordered norm depends only on the derivatives of a calculus. -/
private theorem orderNorm_congr {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
    {d d' : JoinedOuterCalculus J A} (hdx : d.dx = d'.dx) (hY : d.Y = d'.Y) (ht : d.time = d'.time)
    (hr : d.rot = d'.rot) (N : Seminorm ℝ A) (m : ℕ) (F : A) :
    d.orderNorm N m F = d'.orderNorm N m F := by
  have h₀ : d.D₀ = d'.D₀ := by rw [JoinedOuterCalculus.D₀, JoinedOuterCalculus.D₀, hY, ht]
  have h : d.orderTerm N F = d'.orderTerm N F := by
    funext i b
    rw [JoinedOuterCalculus.orderTerm, JoinedOuterCalculus.orderTerm, JoinedOuterCalculus.D,
      JoinedOuterCalculus.D, JoinedOuterCalculus.W, h₀, hdx, hY, hr]
  rw [JoinedOuterCalculus.orderNorm, JoinedOuterCalculus.orderNorm, h]

/-- The ordered norm of the outer calculus does not depend on the large coefficient and the width. -/
private theorem calculus_orderNorm (q : JoinedParams) (P₁ : Smooth) (τ : ℝ) (P₁' : Smooth) (τ' : ℝ)
    (N : Seminorm ℝ Smooth) (m : ℕ) (F : Smooth) :
    (q.calculus P₁ τ).orderNorm N m F = (q.calculus P₁' τ').orderNorm N m F :=
  orderNorm_congr ((calculus_dx q P₁ τ).trans (calculus_dx q P₁' τ').symm)
    ((calculus_Y q P₁ τ).trans (calculus_Y q P₁' τ').symm)
    ((calculus_time q P₁ τ).trans (calculus_time q P₁' τ').symm)
    ((calculus_rot q P₁ τ).trans (calculus_rot q P₁' τ').symm) N m F

/-- The outer norm of the commuted problem is the ordered norm of the unperturbed calculus. -/
private theorem orderProblem_orderNorm {q : JoinedParams} (hq : JoinedLinearOrderRange q) {P₁ : Smooth}
    (hP₁ : P₁ ∈ smallPeriodic) (τ : ℝ) {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic)) (i : Option UnitSphere) (m : ℕ)
    (u : smallPeriodic) : (q.orderProblem hq hP₁ τ hE hE').orderNorm (q.orderNormOuter i) m u =
      (q.calculus 0 0).orderNorm (q.orderOuter i) m (u : Smooth) := by
  have h : (q.orderProblem hq hP₁ τ hE hE').orderNorm (q.orderNormOuter i) m u =
      (q.calculus P₁ τ).orderNorm (q.orderOuter i) m (u : Smooth) :=
    (q.calculus P₁ τ).restrict_orderNorm (q.calculus_stable hq hP₁ τ) (q.orderOuter i) m u
  rw [h, calculus_orderNorm q P₁ τ 0 0]

/-- Proposition 5.8, on the smooth joined fields. Let `1 ≤ m`, and let `c₀, c₁` be the exponents in
the basic estimate. There are exponents `c` and `B`, depending only on `m, c₀, c₁`, such that the
following holds for all `ℓ > 0` and all nonnegative `C₀, C₁, Ω₀`, for all small `ε`, every odd
exponent rounding the exponent parameter, all parameters `q` with these data and `|Ω₁| + |Ω₂| ≤ Ω₀`,
every center `i`, every width `|τ| ≤ 1`, every periodic `P₁` with `JoinedLargeCoefficient m C₁` in
the measure without weight and every operator `E` which preserves periodicity. Assume the basic
estimate `JoinedLinearOrderBasic` for the terms `j₀ ≤ m` with the constant `C₀` for the outer source
and `ε ^ (-c₀)` for the source on the ball. Then every smooth joined field `z` whose small
perturbation is bounded by `ε ^ B 𝒳_m(z)`, in the sense of `JoinedLinearOrderPerturbation`,
satisfies `𝒳_m(z) ≤ ε ^ (-c) 𝒴_m`, where `𝒴_m` is the norm of the regularized operator with `j₀ = 0`
applied to `z`. The threshold for `ε` does not depend on `N₀`, on the center or on the width. -/
theorem exists_eventually_joinedLinearOrder_estimate {m : ℕ} (hm : 1 ≤ m) (c₀ c₁ : ℕ) :
    ∃ c B : ℕ, ∀ {ℓ C₀ C₁ Ω₀ : ℝ}, 0 < ℓ → 0 ≤ C₀ → 0 ≤ C₁ → 0 ≤ Ω₀ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams,
      q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
      ∀ (i₀ i : Option UnitSphere) {P₁ : Smooth}, P₁ ∈ smallPeriodic →
        JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure none) P₁ →
      ∀ {E : JoinedSmallOperator}, E.OuterForall (· ∈ smallPeriodic) →
        E.BallForall (· ∈ joinedLinearBallPeriodic) → ∀ {τ : ℝ}, |τ| ≤ 1 →
        JoinedLinearOrderBasic q P₁ E τ m c₁ i C₀ (q.ε⁻¹ ^ c₀) → ∀ z : q.fieldSpace,
        JoinedLinearOrderPerturbation q E τ m i z
          (q.ε ^ B * q.fieldNorm i (q.fieldJet m i₀ z)) →
        q.fieldNorm i (q.fieldJet m i₀ z) ≤
          q.ε⁻¹ ^ c * q.sourceNorm i (q.sourceJet m i₀ (q.smoothOperator P₁ E τ 0 z)) := by
  obtain ⟨c₂, hdir⟩ := exists_eventually_ball_directions hm
  obtain ⟨Cf, hCf, hfield⟩ := exists_fieldNorm_le m
  obtain ⟨Cs, hCs, htang⟩ := exists_tangential_le_sourceNorm m
  set a := 3 + c₀ + c₁ + c₂ with ha
  obtain ⟨D, -, hbounds⟩ := exists_eventually_joinedLinearOrder_bounds m (a := a) (by omega)
  set e₀ := JoinedCommutedProblem.orderExponent m a with he₀
  refine ⟨e₀ + 2, e₀ + c₂ + 1, fun {ℓ C₀ C₁ Ω₀} hℓ hC₀ hC₁ hΩ₀ => ?_⟩
  obtain ⟨s, hs, ε₀, hε₀, hest⟩ := JoinedCommutedProblem.exists_order_estimate Letters m a (C₀ := C₀)
    (C₁ := (smallKernelConstant * 3) ^ 2 * C₁) (M₀ := Ω₀ + 4) hC₀ (mul_nonneg (sq_nonneg _) hC₁)
      (by linarith only [hΩ₀])
  filter_upwards [Ioo_mem_nhdsGT hε₀.1, eventually_joinedLinearOrderRange hℓ, hdir hℓ Ω₀,
    hbounds hℓ hs.1 hC₁ hΩ₀, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop (max Cf Cs)]
    with ε hεI hrange hdirε hboundsε hCε
  rintro pexp hodd hp q rfl hqℓ hα hΩ i₀ i P₁ hP₁ hL E hE hE' τ hτ hbasic z hpert
  have hq := hrange pexp hodd hp q rfl hqℓ hα
  have hε := q.eps_pos
  have ht₁ := hq.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  obtain ⟨hB₁, hB₂⟩ := hboundsε pexp hodd hp q rfl hqℓ hα hΩ hq i hP₁ (hL.of_center i) τ hτ
  rw [← mul_assoc] at hB₁
  set p := q.orderProblem hq hP₁ τ hE hE' with hp'
  let w : joinedLinearBallPeriodic × smallPeriodic :=
    (⟨(z : Ball × Smooth).1, z.2.1⟩, ⟨(z : Ball × Smooth).2, z.2.2.1⟩)
  have hw : w ∈ q.orderAdmissible := z.2
  let h : joinedLinearBallPeriodic × smallPeriodic :=
    (p.Lb w.1 + p.Eb w, p.L w.2 + p.T 0 w.2 + p.Ex w)
  have hh : ((h.1 : Ball), (h.2 : Smooth)) = q.smoothOperator P₁ E τ 0 z := by
    obtain ⟨h₁, h₂⟩ := q.orderProblem_apply hq hP₁ τ hE hE' 0 w
    exact Prod.ext h₂ h₁
  set W₀ := q.fieldNorm i (q.fieldJet m i₀ z) with hW₀
  set H₀ := q.sourceNorm i (q.sourceJet m i₀ (q.smoothOperator P₁ E τ 0 z)) with hH₀
  have hH₀₀ : 0 ≤ H₀ := q.sourceNorm_nonneg m i₀ i _
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  have hCf₀ : 0 ≤ Cf := zero_le_one.trans hCf
  -- the outer norm and the ball norm
  set X := p.orderNorm (q.orderNormOuter i) m w.2 with hX
  have hXeq : X = (q.calculus 0 0).orderNorm (q.orderOuter i) m (z : Ball × Smooth).2 :=
    orderProblem_orderNorm hq hP₁ τ hE hE' i m w.2
  have hX₀ : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  set Y := q.orderBallNorm i m (z : Ball × Smooth).1 with hY
  have hY₀ : 0 ≤ Y := q.orderBallNorm_nonneg i m _
  have hNle : W₀ ≤ Cf * (X + Y) := by
    rw [hXeq]
    exact hfield q hq.one_le_S i₀ i z
  -- the size of the perturbation
  set R := q.ε ^ (e₀ + c₂ + 1) * W₀ with hR
  have hN₀ : 0 ≤ W₀ := by
    rw [hW₀, q.fieldNorm_eq]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (Finset.sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _)
  have hR₀ : 0 ≤ R := mul_nonneg (pow_nonneg hε.le _) hN₀
  have hloss : q.ε⁻¹ ^ c₂ * R ≤ q.ε ^ e₀ * (X + Y) := by
    have h₁ : q.ε⁻¹ ^ c₂ * q.ε ^ (e₀ + c₂ + 1) = q.ε ^ e₀ * q.ε := by
      rw [pow_succ, pow_add, ← mul_assoc, mul_comm (q.ε ^ e₀), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hε.ne', one_pow, one_mul]
    have h₂ : q.ε * Cf ≤ 1 := by
      have h₃ := mul_le_mul_of_nonneg_left ((le_max_left Cf Cs).trans hCε) hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at h₃
    calc
      _ = q.ε ^ e₀ * (q.ε * W₀) := by rw [hR, ← mul_assoc, h₁, mul_assoc]
      _ ≤ q.ε ^ e₀ * (q.ε * (Cf * (X + Y))) := by gcongr
      _ = q.ε ^ e₀ * (q.ε * Cf * (X + Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (add_nonneg hX₀ hY₀) h₂)
        (pow_nonneg hε.le _)
  have hRe : R ≤ q.ε ^ e₀ * (X + Y) :=
    (le_mul_of_one_le_left hR₀ (one_le_pow₀ ht₁)).trans hloss
  have hsmall := q.orderProblem_small hq hP₁ τ hE hE' (z := w) hpert
  have hsmall' : p.SmallBound (q.orderNormOuter i) (q.orderNormBall i) m w (q.ε ^ e₀ * (X + Y)) :=
    ⟨fun n b hb => (hsmall.outer n b hb).trans hRe, fun l b hb => (hsmall.outer_comm l b hb).trans hRe,
      fun l b hb => (hsmall.ball_comm l b hb).trans hRe⟩
  -- the sources
  have hsource := q.orderProblem_source hq hP₁ τ hE hE' i₀ i hCs
    (fun h b hb => htang q hq i₀ i h b hb) h
  rw [hh] at hsource
  have hregion (u : smallPeriodic) :
      q.orderNormOn i (joinedThetaRegion q.ε)ᶜ u ≤ q.orderNormOuter i u := hB₂.le u
  -- the ball part
  set S := p.energySum (q.orderEnergyPair c₁ i) m w with hS
  have hEnn (y : joinedLinearBallPeriodic × smallPeriodic) : 0 ≤ q.orderEnergyPair c₁ i y :=
    q.orderEnergy_nonneg c₁ i _
  have hS₀ : 0 ≤ S := joinedLowSum_nonneg (joinedWordSum_nonneg fun _ _ => hEnn _) _
  have hball : Y ≤ q.ε⁻¹ ^ a * (S + X + Cs * H₀) + q.ε ^ e₀ * (X + Y) := by
    have hvanish : ∀ y : Outer, 1 / 2 * q.K < 1 + q.ε * y.1 → (P₁ : Outer → ℝ) y = 0 := by
      refine fun y hy => hL.support y fun hmem => ?_
      have h₁ := (le_div_iff₀ hε).1 hmem.2
      change y.1 * q.ε ≤ q.K / 2 - 1 at h₁
      linarith only [h₁, hy, mul_comm y.1 q.ε]
    have hcomp (b : List Letters) (hb : b.length ≤ m) (k : Option (Option (Fin 3))) :
        q.orderBall i (q.ballComponent k (ballFieldWord (joinedBallLetter q.S) b
          (z : Ball × Smooth).1)) ≤ q.ε⁻¹ ^ c₁ * S := by
      have h₁ := q.orderBall_component_le c₁ i (((p.pair w 0 b).1 : Ball), ((p.pair w 0 b).2 : Smooth)) k
      have h₂ : ((p.pair w 0 b).1 : Ball) = ballFieldWord (joinedBallLetter q.S) b
          (z : Ball × Smooth).1 := q.coe_orderProblem_word hq hP₁ τ hE hE' b w.1
      dsimp only at h₁
      rw [h₂] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht₀ _))
      have h₃ := energy_le_energySum p hEnn w b hb
      rw [← h₂]
      exact h₃
    have h₁ := hdirε pexp hodd hp q rfl hqℓ hα hΩ i₀ i hP₁ hvanish hE hE' hτ z
      (mul_nonneg (pow_nonneg ht₀ c₁) hS₀) hR₀ hcomp hpert.outer hpert.ball
    rw [← hXeq, mul_add] at h₁
    refine h₁.trans (add_le_add ?_ hloss)
    have h₂ : q.ε⁻¹ ^ c₁ * S + X + H₀ ≤ q.ε⁻¹ ^ c₁ * (S + X + Cs * H₀) := by
      have h₃ : (1 : ℝ) ≤ q.ε⁻¹ ^ c₁ := one_le_pow₀ ht₁
      have h₄ : X ≤ q.ε⁻¹ ^ c₁ * X := le_mul_of_one_le_left hX₀ h₃
      have h₅ : H₀ ≤ q.ε⁻¹ ^ c₁ * (Cs * H₀) :=
        (le_mul_of_one_le_left hH₀₀ hCs).trans (le_mul_of_one_le_left (mul_nonneg hCs₀ hH₀₀) h₃)
      linarith only [h₄, h₅, show q.ε⁻¹ ^ c₁ * (S + X + Cs * H₀) =
        q.ε⁻¹ ^ c₁ * S + q.ε⁻¹ ^ c₁ * X + q.ε⁻¹ ^ c₁ * (Cs * H₀) by ring]
    have h₆ : 0 ≤ S + X + Cs * H₀ := add_nonneg (add_nonneg hS₀ hX₀) (mul_nonneg hCs₀ hH₀₀)
    calc
      _ ≤ q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ c₁ * (S + X + Cs * H₀)) :=
        mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht₀ _)
      _ = q.ε⁻¹ ^ (c₂ + c₁) * (S + X + Cs * H₀) := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht₁ (by omega)) h₆
  -- the abstract estimate of order `m`
  have hν : q.ε ^ (-(3 / 128) : ℝ) ≤ q.ε⁻¹ ^ a := by
    refine le_trans ?_ (le_self_pow₀ ht₁ (by omega : a ≠ 0))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε q.eps_lt_one.le (by norm_num)
  have hmain := hest q.ε hεI s ⟨hs.1.le, le_rfl⟩ p hν (pow_nonneg ht₀ c₀)
    (pow_le_pow_right₀ ht₁ (by omega : c₀ ≤ a)) hB₁ hB₂
    (JoinedParams.orderEnergy_control hq hP₁ τ hE hE' c₁ i (by omega))
    (JoinedParams.orderEnergy_time hq hP₁ τ c₁ i (by omega))
    (q.orderProblem_basic hq hP₁ τ hE hE' hbasic) (z := w) (h := h) (H := Cs * H₀) (Nball := Y)
    (e := q.ε ^ e₀) hw rfl rfl hsource
    (fun n b hb => (hregion _).trans (le_trans (le_of_eq (congrArg (q.orderOuter i)
      (q.coe_orderProblem_ordered hq hP₁ τ n b h.2))) (by
        have h₂ : (h.2 : Smooth) = (q.smoothOperator P₁ E τ 0 z).2 := congrArg Prod.snd hh
        rw [h₂]
        exact (q.ordered_le_sourceNorm i (by omega : n + b.length ≤ m) i₀ _).trans
          (le_mul_of_one_le_left hH₀₀ hCs))))
    hY₀ (pow_nonneg hε.le _) le_rfl hsmall'
    (fun n b hb => (hregion _).trans (le_trans (le_of_eq (congrArg (q.orderOuter i)
      (q.coe_orderProblem_ordered hq hP₁ τ n b (p.Ex w)))) ((hpert.outer n b hb).trans hRe)))
    hball
  calc
    W₀ ≤ Cf * (X + Y) := hNle
    _ ≤ q.ε⁻¹ * (q.ε⁻¹ ^ e₀ * (q.ε⁻¹ * H₀)) := by
      refine mul_le_mul ((le_max_left Cf Cs).trans hCε) (hmain.trans ?_) (add_nonneg hX₀ hY₀) ht₀
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((le_max_right Cf Cs).trans hCε) hH₀₀) (pow_nonneg ht₀ _)
    _ = _ := by ring

end NLW
