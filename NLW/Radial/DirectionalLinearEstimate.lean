module

public import NLW.Radial.DirectionalLinearInterior
public import NLW.Radial.DirectionalLinearLanding
public import NLW.Radial.DirectionalLinearSource

import all NLW.Radial.JoinedLinearOrderEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of order `m` with directional derivatives

(5.13) for the regularized operator with the directional averages on the smooth joined fields, as an
implication. The basic estimate with weight one for the terms `j₀ ≤ m`, and the bounds of the small
perturbation by `ε ^ B` times the directional norm of order `m + 1` of the field, imply the bound of
this norm by `ε ^ (-c)` times the directional norm of order `m` of the regularized operator applied
to the field. Only derivatives in the direction of the time and in space occur. The two hypotheses
are `DirectionalLinearBasic` and `DirectionalLinearPerturbation`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

/-- The sum over the words of the directional norm of order `k` of a pair of functions. -/
@[expose] noncomputable def JoinedParams.lineNorm (q : JoinedParams) (k : ℕ) (z : Ball × Smooth) : ℝ :=
  q.lineBallNorm k z.1 + q.lineOuterNorm k z.2

theorem JoinedParams.lineNorm_nonneg (q : JoinedParams) (k : ℕ) (z : Ball × Smooth) :
    0 ≤ q.lineNorm k z := add_nonneg (q.lineBallNorm_nonneg k z.1) (q.lineOuterNorm_nonneg k z.2)

/-- (5.13) for the regularized operator with the directional averages, on the smooth joined fields.
Let `1 ≤ m`, and let `c₀` be the exponent in the basic estimate. There are exponents `c` and `B`,
depending only on `m` and `c₀`, such that the following holds for all `ℓ > 0` and `C₀, C₁ ≥ 0`, for
all small `ε`, every odd exponent rounding the exponent parameter, all parameters `q` with these
data and `|Ω₁| + |Ω₂| ≤ 1`, every width `|τ| ≤ 1`, every periodic `P₁` with `JoinedLargeCoefficient
m C₁` in the measure without weight and every small operator `E` with periodic coefficients. Assume
the basic estimate `DirectionalLinearBasic` for the terms `j₀ ≤ m` with the constant `C₀` for the
outer source and `ε ^ (-c₀)` for the source on the ball. Then every smooth joined field `z` whose
small perturbation is bounded by `ε ^ B` times the directional norm of order `m + 1` of `z`, in the
sense of `DirectionalLinearPerturbation`, satisfies: the directional norm of order `m + 1` of `z` is
at most `ε ^ (-c)` times the directional norm of order `m` of the regularized operator with `j₀ = 0`
applied to `z`. The norms are sums over the words, with weight one. -/
theorem exists_eventually_line_estimate {m : ℕ} (hm : 1 ≤ m) (c₀ : ℕ) :
    ∃ c B : ℕ, ∀ {ℓ C₀ C₁ : ℝ}, 0 < ℓ → 0 ≤ C₀ → 0 ≤ C₁ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams,
      q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((pexp : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ 1 →
      ∀ {P₁ : Smooth}, P₁ ∈ smallPeriodic →
        JoinedLargeCoefficient m C₁ q.ε q.S (q.outerMeasure none) P₁ →
      ∀ {E : JoinedSmallOperator}, E.OuterForall (· ∈ smallPeriodic) →
        E.BallForall (· ∈ joinedLinearBallPeriodic) → ∀ {τ : ℝ}, |τ| ≤ 1 →
        DirectionalLinearBasic q P₁ E τ m C₀ (q.ε⁻¹ ^ c₀) → ∀ z : q.fieldSpace,
        DirectionalLinearPerturbation q E τ m z (q.ε ^ B * q.lineNorm (m + 1) z) →
        q.lineNorm (m + 1) z ≤ q.ε⁻¹ ^ c * q.lineNorm m (q.directionalOperator P₁ E τ 0 z) := by
  obtain ⟨c₂, hdir⟩ := exists_eventually_line_elliptic m
  obtain ⟨Cs, hCs, htang⟩ := exists_lineBallLetter_word_le m
  obtain ⟨Cb, hCb, hframe⟩ := exists_ballFrameIntegral_le_lineBallNorm (m - 1)
  set Co : ℝ := 1 + Fintype.card (LineOuterWord (m + 1)) with hCo
  have hCo₁ : 1 ≤ Co := le_add_of_nonneg_right (Nat.cast_nonneg _)
  set Cw : ℝ := 1 + Fintype.card (LineOuterWord (m - 1)) with hCw
  have hCw₁ : 1 ≤ Cw := le_add_of_nonneg_right (Nat.cast_nonneg _)
  set a := 3 + c₀ + 49 + c₂ with ha
  obtain ⟨D, -, hbounds⟩ := exists_eventually_line_bounds m (a := a) (by omega)
  set e₀ := JoinedCommutedProblem.orderExponent m a with he₀
  refine ⟨e₀ + 2, e₀ + c₂ + 2, fun {ℓ C₀ C₁} hℓ hC₀ hC₁ => ?_⟩
  obtain ⟨s, hs, ε₀, hε₀, hest⟩ := JoinedCommutedProblem.exists_order_estimate (Unit ⊕ Fin 3) m a
    (C₀ := C₀) (C₁ := (smallKernelConstant * 3) ^ 2 * C₁) (M₀ := 1 + 4) hC₀
      (mul_nonneg (sq_nonneg _) hC₁) (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hε₀.1, eventually_joinedLinearOrderRange hℓ, hdir hℓ,
    hbounds hℓ hs.1 hC₁, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop
      (max (max Co (Cs + Cb)) Cw)] with ε hεI hrange hdirε hboundsε hCε
  rintro pexp hodd hp q rfl hqℓ hα hΩ P₁ hP₁ hL E hE hE' τ hτ hbasic z hpert
  have hq := hrange pexp hodd hp q rfl hqℓ hα
  have hε := q.eps_pos
  have ht₁ := hq.one_le_inv
  have ht₀ : 0 ≤ q.ε⁻¹ := zero_le_one.trans ht₁
  have hCoε : Co ≤ q.ε⁻¹ := ((le_max_left _ _).trans (le_max_left _ _)).trans hCε
  have hCsε : Cs + Cb ≤ q.ε⁻¹ := ((le_max_right _ _).trans (le_max_left _ _)).trans hCε
  have hCwε : Cw ≤ q.ε⁻¹ := (le_max_right _ _).trans hCε
  have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
  have hCb₀ : 0 ≤ Cb := zero_le_one.trans hCb
  obtain ⟨hB₁, hB₂⟩ := hboundsε pexp hodd hp q rfl hqℓ hα hΩ hq none hP₁ hL τ hτ
  rw [← mul_assoc] at hB₁
  set p := q.lineProblem hq hP₁ τ hE hE' with hp'
  let w : joinedLinearBallPeriodic × smallPeriodic :=
    (⟨(z : Ball × Smooth).1, z.2.1⟩, ⟨(z : Ball × Smooth).2, z.2.2.1⟩)
  have hw : w ∈ (q.lineAdmissible : Set (joinedLinearBallPeriodic × smallPeriodic)) := z.2
  let h : joinedLinearBallPeriodic × smallPeriodic :=
    (p.Lb w.1 + p.Eb w, p.L w.2 + p.T 0 w.2 + p.Ex w)
  have hh : ((h.1 : Ball), (h.2 : Smooth)) = q.directionalOperator P₁ E τ 0 z := by
    obtain ⟨h₁, h₂⟩ := q.lineProblem_apply hq hP₁ τ hE hE' 0 w
    exact Prod.ext h₂ h₁
  have hh₁ : (h.1 : Ball) = (q.directionalOperator P₁ E τ 0 z).1 := congrArg Prod.fst hh
  have hh₂ : (h.2 : Smooth) = (q.directionalOperator P₁ E τ 0 z).2 := congrArg Prod.snd hh
  set W := q.lineNorm (m + 1) (z : Ball × Smooth) with hW
  set H₀ := q.lineNorm m (q.directionalOperator P₁ E τ 0 z) with hH₀
  have hH₀₀ : 0 ≤ H₀ := q.lineNorm_nonneg m _
  -- the outer norm and the ball norm
  set X := p.orderNorm (q.orderNormOuter none) m w.2 with hX
  have hX₀ : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  set Y := q.lineBallNorm (m + 1) (z : Ball × Smooth).1 with hY
  have hY₀ : 0 ≤ Y := q.lineBallNorm_nonneg _ _
  have hNle : W ≤ Co * (X + Y) := by
    have h₁ : q.lineOuterNorm (m + 1) (z : Ball × Smooth).2 ≤
        Fintype.card (LineOuterWord (m + 1)) * X := q.lineOuterNorm_succ_le m w.2
    have h₂ := mul_nonneg (zero_le_one.trans hCo₁) hY₀
    have h₃ : Y ≤ Co * Y := le_mul_of_one_le_left hY₀ hCo₁
    change Y + q.lineOuterNorm (m + 1) (z : Ball × Smooth).2 ≤ _
    rw [mul_add, hCo, add_mul 1]
    linarith only [h₁, h₃, hX₀, hCo, show Co * Y = (1 + Fintype.card (LineOuterWord (m + 1)) : ℝ) * Y by
      rw [hCo]]
  -- the size of the perturbation
  set R := q.ε ^ (e₀ + c₂ + 2) * W with hR
  have hN₀ : 0 ≤ W := q.lineNorm_nonneg _ _
  have hR₀ : 0 ≤ R := mul_nonneg (pow_nonneg hε.le _) hN₀
  have hloss : q.ε⁻¹ ^ c₂ * (q.ε⁻¹ * R) ≤ q.ε ^ e₀ * (X + Y) := by
    have h₁ : q.ε⁻¹ ^ c₂ * (q.ε⁻¹ * q.ε ^ (e₀ + c₂ + 2)) = q.ε ^ e₀ * q.ε := by
      have h₂ : q.ε ^ (e₀ + c₂ + 2) = q.ε ^ e₀ * q.ε ^ c₂ * q.ε * q.ε := by ring
      rw [h₂, inv_pow]
      field_simp
    have h₂ : q.ε * Co ≤ 1 := by
      have h₃ := mul_le_mul_of_nonneg_left hCoε hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at h₃
    calc
      _ = q.ε⁻¹ ^ c₂ * (q.ε⁻¹ * q.ε ^ (e₀ + c₂ + 2)) * W := by rw [hR]; ring
      _ = q.ε ^ e₀ * (q.ε * W) := by rw [h₁, mul_assoc]
      _ ≤ q.ε ^ e₀ * (q.ε * (Co * (X + Y))) := by gcongr
      _ = q.ε ^ e₀ * (q.ε * Co * (X + Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (add_nonneg hX₀ hY₀) h₂)
        (pow_nonneg hε.le _)
  have hRe : R ≤ q.ε ^ e₀ * (X + Y) := by
    refine le_trans ?_ hloss
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hR₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht₁) ht₁)
  have hsmall := q.lineProblem_small hq hP₁ τ hE hE' (z := w) hpert
  have hsmall' : p.SmallBound (q.orderNormOuter none) (q.orderNormBall none) m w
      (q.ε ^ e₀ * (X + Y)) :=
    ⟨fun n b hb => (hsmall.outer n b hb).trans hRe, fun l b hb => (hsmall.outer_comm l b hb).trans hRe,
      fun l b hb => (hsmall.ball_comm l b hb).trans hRe⟩
  -- the sources
  have hsource := q.lineProblem_source hq hP₁ τ hE hE' hCs (fun h b hb => htang q hq h b hb) h
  rw [hh₁, hh₂] at hsource
  have hregion (u : smallPeriodic) :
      q.orderNormOn none (joinedThetaRegion q.ε)ᶜ u ≤ q.orderNormOuter none u := hB₂.le u
  -- the ball part
  set S := p.energySum (q.orderEnergyPair 49 none) m w with hS
  have hEnn (y : joinedLinearBallPeriodic × smallPeriodic) : 0 ≤ q.orderEnergyPair 49 none y :=
    q.orderEnergy_nonneg 49 none _
  have hS₀ : 0 ≤ S := joinedLowSum_nonneg (joinedWordSum_nonneg fun _ _ => hEnn _) _
  have hball : Y ≤ q.ε⁻¹ ^ a * (S + X + (Cs + Cb) * H₀) + q.ε ^ e₀ * (X + Y) := by
    have hcomp (b : List (Unit ⊕ Fin 3)) (hb : b.length ≤ m) (k : Option (Option (Fin 3))) :
        q.orderBall none (q.ballComponent k (derivationWord q.lineBallLetter b
          (z : Ball × Smooth).1)) ≤ q.ε⁻¹ ^ 49 * S := by
      have h₁ := q.orderBall_component_le 49 none (((p.pair w 0 b).1 : Ball),
        ((p.pair w 0 b).2 : Smooth)) k
      have h₂ : ((p.pair w 0 b).1 : Ball) = derivationWord q.lineBallLetter b (z : Ball × Smooth).1 :=
        q.coe_lineProblem_ballWord hq hP₁ τ hE hE' b w.1
      dsimp only at h₁
      rw [h₂] at h₁
      refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht₀ _))
      have h₃ := energy_le_energySum p hEnn w b hb
      rw [← h₂]
      exact h₃
    have hsrc := JoinedParams.directionalOperator_mem_sourceSpace hq hP₁ hL.support hE hE' hτ 0 z
    have hfF : ∀ y ∈ joinedLinearOrderLocus q.overlap, ((z : Ball × Smooth).2 : Outer → ℝ) y =
        (q.transition (z : Ball × Smooth).1 : Outer → ℝ) y := fun y hy =>
      sub_eq_zero.1 (z.2.2.2.2 y fun h => h hy.1)
    have hpertper : q.lineBallPerturbation E τ z ∈ joinedLinearBallPeriodic :=
      add_mem (q.directionalBallPart_periodic hE' τ z.2.1)
        (q.sourceToBall_periodic (q.directionalOuterPart_periodic hE τ z.2.2.1))
    have heq : q.ballOperator (z : Ball × Smooth).1 = (q.directionalOperator P₁ E τ 0 z).1 -
        q.lineBallPerturbation E τ z := by
      rw [q.directionalOperator_fst, JoinedParams.lineBallPerturbation, add_assoc, add_sub_cancel_right]
    have hBH : q.lineBallNorm (m - 1) (q.directionalOperator P₁ E τ 0 z).1 ≤ H₀ :=
      (q.lineBallNorm_mono (Nat.sub_le m 1) _).trans
        (le_add_of_nonneg_right (q.lineOuterNorm_nonneg _ _))
    have hOH : q.lineOuterNorm (m - 1) (q.directionalOperator P₁ E τ 0 z).2 ≤ H₀ :=
      (q.lineOuterNorm_mono (Nat.sub_le m 1) _).trans
        (le_add_of_nonneg_left (q.lineBallNorm_nonneg _ _))
    have hG : q.lineOuterNorm (m - 1) (q.lineOuterPerturbation E τ z) ≤ q.ε⁻¹ * R := by
      refine (q.smallJet_le_of_lineOrdered (q.orderOuter none) (m - 1) _ fun n b hb =>
        hpert.outer n b (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hR₀)
      exact (le_add_of_nonneg_left zero_le_one).trans hCwε
    have h₁ := hdirε pexp hodd hp q rfl hqℓ hα hΩ z.2.1 hsrc.1 hpertper hfF
      (fun y hy => hsrc.2.2 y hy.1 hy.2) (q.lineBallPerturbation_transition E τ z) heq
      (A := q.ε⁻¹ ^ 49 * S + X) (X := Cb * H₀) (Y := q.ε⁻¹ * R)
      (add_nonneg (mul_nonneg (pow_nonneg ht₀ _) hS₀) hX₀) (mul_nonneg hCb₀ hH₀₀)
      (mul_nonneg ht₀ hR₀) (fun b hb k => (hcomp b hb k).trans (le_add_of_nonneg_right hX₀))
      (fun b hb => (q.sum_component_lineWord_le w.2 b hb).trans
        (le_add_of_nonneg_left (mul_nonneg (pow_nonneg ht₀ _) hS₀)))
      ((hframe q _).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hCb₀
        (q.lineBallNorm_nonneg _ _)) (mul_le_mul_of_nonneg_left hBH hCb₀) 2)))
      (hOH.trans (le_mul_of_one_le_left hH₀₀ hCb))
      (hpert.ball.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR₀
        (le_mul_of_one_le_left hR₀ ht₁) 2))) hG
    rw [mul_add] at h₁
    refine h₁.trans (add_le_add ?_ hloss)
    have h₂ : q.ε⁻¹ ^ 49 * S + X + Cb * H₀ ≤ q.ε⁻¹ ^ 49 * (S + X + (Cs + Cb) * H₀) := by
      have h₃ : (1 : ℝ) ≤ q.ε⁻¹ ^ 49 := one_le_pow₀ ht₁
      have h₄ : X ≤ q.ε⁻¹ ^ 49 * X := le_mul_of_one_le_left hX₀ h₃
      have h₅ : Cb * H₀ ≤ q.ε⁻¹ ^ 49 * ((Cs + Cb) * H₀) :=
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs₀) hH₀₀).trans
          (le_mul_of_one_le_left (mul_nonneg (add_nonneg hCs₀ hCb₀) hH₀₀) h₃)
      linarith only [h₄, h₅, show q.ε⁻¹ ^ 49 * (S + X + (Cs + Cb) * H₀) =
        q.ε⁻¹ ^ 49 * S + q.ε⁻¹ ^ 49 * X + q.ε⁻¹ ^ 49 * ((Cs + Cb) * H₀) by ring]
    have h₆ : 0 ≤ S + X + (Cs + Cb) * H₀ :=
      add_nonneg (add_nonneg hS₀ hX₀) (mul_nonneg (add_nonneg hCs₀ hCb₀) hH₀₀)
    calc
      _ ≤ q.ε⁻¹ ^ c₂ * (q.ε⁻¹ ^ 49 * (S + X + (Cs + Cb) * H₀)) :=
        mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht₀ _)
      _ = q.ε⁻¹ ^ (c₂ + 49) * (S + X + (Cs + Cb) * H₀) := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht₁ (by omega)) h₆
  -- the abstract estimate of order `m`
  have hν : q.ε ^ (-(3 / 128) : ℝ) ≤ q.ε⁻¹ ^ a := by
    refine le_trans ?_ (le_self_pow₀ ht₁ (by omega : a ≠ 0))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hε q.eps_lt_one.le (by norm_num)
  have hCsb : Cs ≤ Cs + Cb := le_add_of_nonneg_right hCb₀
  have hsource' : p.SourceBound (q.orderNormOuter none) (q.orderNormBall none) m h
      ((Cs + Cb) * H₀) :=
    ⟨fun n b hb => (hsource.outer n b hb).trans (mul_le_mul_of_nonneg_right hCsb hH₀₀),
      fun l b hb => (hsource.ball l b hb).trans (mul_le_mul_of_nonneg_right hCsb hH₀₀)⟩
  have hmain := hest q.ε hεI s ⟨hs.1.le, le_rfl⟩ p hν (pow_nonneg ht₀ c₀)
    (pow_le_pow_right₀ ht₁ (by omega : c₀ ≤ a)) hB₁ hB₂
    (q.lineProblem_energy hq hP₁ τ hE hE' (by omega))
    (q.lineProblem_time hq hP₁ τ hE hE' (by omega))
    (q.lineProblem_basic hq hP₁ τ hE hE' hbasic) (z := w) (h := h) (H := (Cs + Cb) * H₀) (Nball := Y)
    (e := q.ε ^ e₀) hw rfl rfl hsource'
    (fun n b hb => (hregion _).trans (le_trans (le_of_eq (congrArg (q.orderOuter none)
      (q.coe_lineProblem_ordered hq hP₁ τ hE hE' n b h.2))) (by
        rw [hh₂]
        refine (q.lineOrdered_le (q.orderOuter none) (by omega : n + b.length ≤ m) _).trans ?_
        exact (le_add_of_nonneg_left (q.lineBallNorm_nonneg _ _)).trans
          (le_mul_of_one_le_left hH₀₀ (hCs.trans hCsb)))))
    hY₀ (pow_nonneg hε.le _) le_rfl hsmall'
    (fun n b hb => (hregion _).trans (le_trans (le_of_eq (congrArg (q.orderOuter none)
      (q.coe_lineProblem_ordered hq hP₁ τ hE hE' n b (p.Ex w)))) ((hpert.outer n b hb).trans hRe)))
    hball
  calc
    W ≤ Co * (X + Y) := hNle
    _ ≤ q.ε⁻¹ * (q.ε⁻¹ ^ e₀ * (q.ε⁻¹ * H₀)) := by
      refine mul_le_mul hCoε (hmain.trans ?_) (add_nonneg hX₀ hY₀) ht₀
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCsε hH₀₀) (pow_nonneg ht₀ _)
    _ = _ := by ring

end NLW
