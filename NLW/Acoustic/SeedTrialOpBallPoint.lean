module

public import NLW.Acoustic.SeedTrialOpBallOperator
public import NLW.Acoustic.SeedTrialOpJoinedPoint
import NLW.Acoustic.SeedTrialOpBallTame
import NLW.Acoustic.SeedTrialOpLocalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds of the part of the operator of a trial field which comes from the ball

Proof of Lemma 6.2 in the ball. For smooth joined fields `z, w` with small localized norms of order
`m` the coefficients of `seedTrialOpBallPart` and of the damping term are bounded by `ε ^ (-c)`
through every order `k ≤ m - 5`, and their differences are bounded pointwise by the derivatives of
order `k` of `z - w` and of its first derivatives, in both representations.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

private theorem jet_zero {m : ℕ} {η : ℝ} (hη : 0 ≤ η) (θ : Angles) (x : Space) :
    SeedTrialOpJet m (seedBoostField x ((0 : Ball) : Slow → ℝ)) (θ, 0) η :=
  (SeedTrialOpJet.const (c := 0) (A := 0) abs_zero.le).mono hη

private theorem jet_sub {k : ℕ} {a b : Ball} {θ : Angles} {x : Space} {A : ℝ} (h : SeedTrialOpJet k (fun y =>
    seedBoostField x (a : Slow → ℝ) y - seedBoostField x (b : Slow → ℝ) y) (θ, 0) A) :
    SeedTrialOpJet k (seedBoostField x ((a + (-1 : ℝ) • b : Ball) : Slow → ℝ)) (θ, 0) A := by
  refine h.congr (Eventually.of_forall fun y => ?_)
  change (a : Slow → ℝ) _ + (-1 : ℝ) * (b : Slow → ℝ) _ = _
  rw [neg_one_mul, ← sub_eq_add_neg]
  rfl

private theorem value_sub {a b : Ball} {y : Slow} (ha : (a : Slow → ℝ) y = 0) (hb : (b : Slow → ℝ) y = 0) :
    ((a + (-1 : ℝ) • b : Ball) : Slow → ℝ) y = 0 := by
  change (a : Slow → ℝ) y + (-1 : ℝ) * (b : Slow → ℝ) y = 0
  rw [ha, hb, mul_zero, add_zero]

/-- Proof of Lemma 6.2 in the ball: the coefficients of the part of the ball and of its damping term
are bounded through the order `k ≤ m - 5` on the trial ball. -/
theorem exists_seedTrialOpBallPart_sup {k m : ℕ} (hkm : k + 5 ≤ m) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (i₀ : Option UnitSphere) (z : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpCoeffSup q k (seedTrialOpBallPart q g (z : Ball × Smooth).1) (ε⁻¹ ^ c) ∧
            SeedTrialOpCoeffSup q k (seedTrialOpDampingPart q g (z : Ball × Smooth).1) (ε⁻¹ ^ c) := by
  obtain ⟨n, hlow⟩ := exists_seedTrialOpBall_low hkm
  obtain ⟨N, htame⟩ := exists_seedTrialOpBallE_tame (le_refl k) (by omega : k ≤ 2 * k + 1)
  obtain ⟨c, hc⟩ := exists_seedTrialOpJoined_sup k
  refine ⟨n + (c + N + 1), fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hlow ℓ Ω₀ hℓ, htame ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall (k + 2) (2 * Ω₀) hℓ,
    self_mem_nhdsWithin] with ε hlow htame hsm hε₀ p hp hpε q hε hq hα hΩ g hg i₀ z r hr hrε
  have hε₀ : 0 < ε := hε₀
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hsmall := hsm p hp hpε q hε hq hα hΩ'
  have h4 : 4 ≤ ε⁻¹ := hε ▸ hsmall.trialOp_four_le
  have hinv : 1 ≤ ε⁻¹ := by linarith
  have h0 : 0 ≤ ε⁻¹ := by linarith
  obtain ⟨hadm, hsup⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ z hr
    (hrε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by omega)))
  have ht := htame p hp hpε q hε hq hα hΩ g hg (z : Ball × Smooth).1 hadm
  have hzero := seedTrialOpBall_coefficients_eq_zero hg (joinedSmoothAlgebra_contDiff (z : Ball × Smooth).1) hadm
  have hN : 0 ≤ ε⁻¹ ^ N := pow_nonneg h0 N
  have hB : 0 ≤ ε⁻¹ ^ N * 2 := by positivity
  have hsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε₀.le hε₁
  have hbound : ε⁻¹ ^ c * (ε⁻¹ ^ N * 2) ≤ ε⁻¹ ^ (n + (c + N + 1)) := by
    calc ε⁻¹ ^ c * (ε⁻¹ ^ N * 2) ≤ ε⁻¹ ^ c * (ε⁻¹ ^ N * ε⁻¹) := by gcongr; linarith
      _ = ε⁻¹ ^ (c + N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hinv (by omega)
  have hup {E : JoinedSmallOperator} (h : SeedTrialOpCoeffSup q k E (ε⁻¹ ^ c * (ε⁻¹ ^ N * 2))) :
      SeedTrialOpCoeffSup q k E (ε⁻¹ ^ (n + (c + N + 1))) := by
    have h₁ : ε⁻¹ ^ c * (ε⁻¹ ^ N * 2) * 1 ≤ ε⁻¹ ^ (n + (c + N + 1)) * 1 :=
      mul_le_mul_of_nonneg_right hbound zero_le_one
    refine ⟨fun w hw₀ hw₁ hw => ?_, fun y hy => ?_⟩
    · obtain ⟨a, b, d⟩ := h.outer w hw₀ hw₁ hw
      exact ⟨fun i l => (a i l).trans h₁, fun i => (b i).trans h₁, d.trans h₁⟩
    · obtain ⟨a, b, d⟩ := h.ball y hy
      exact ⟨fun i l => (a i l).trans h₁, fun i => (b i).trans h₁, d.trans h₁⟩
  have hout {e : Ball} (he : ∀ y : Slow, q.ballKappa y.2 ≤ 91 / 100 * q.K → (e : Slow → ℝ) y = 0) {A : ℝ}
      {θ : Angles} {x : Space} (h : SeedTrialOpJet k (seedBoostField x (e : Slow → ℝ)) (θ, 0) A)
      (hA : 9 / 10 * q.K < q.ballKappa x → A ≤ ε⁻¹ ^ N * 2) :
      SeedTrialOpJet k (seedBoostField x (e : Slow → ℝ)) (θ, 0) (ε⁻¹ ^ N * 2) := by
    rcases lt_or_ge (9 / 10 * q.K) (q.ballKappa x) with hx | hx
    · exact h.mono (hA hx)
    · exact (seedTrialOpJet_eq_zero (fun y hy => he y hy.le) k θ (by linarith [q.K_pos])).mono hB
  have hJ (θ : Angles) (x : Space) (hx : 9 / 10 * q.K < q.ballKappa x) :
      smallCenterFrameJet smallCoordinates q.Ω k (z : Ball × Smooth).1 (θ, x) ≤ 1 := (hsup (θ, x) hx).trans hsq
  subst hε
  constructor
  · refine hup (hc hsmall le_rfl ⟨fun y hy => ⟨(hzero y hy).1, (hzero y hy).2.1, rfl⟩, fun θ x => ?_⟩)
    obtain ⟨h₂, h₁, -⟩ := ht θ x fun hx => hsup (θ, x) hx
    have hA (hx : 9 / 10 * q.K < q.ballKappa x) : q.ε⁻¹ ^ N *
        smallCenterFrameJet smallCoordinates q.Ω k (z : Ball × Smooth).1 (θ, x) ≤ q.ε⁻¹ ^ N * 2 :=
      mul_le_mul_of_nonneg_left ((hJ θ x hx).trans one_le_two) hN
    exact ⟨fun i l => hout (fun y hy => (hzero y hy).1 i l) (h₂ i l) hA,
      fun i => hout (fun y hy => (hzero y hy).2.1 i) (h₁ i) hA, jet_zero hB θ x⟩
  · refine hup (hc hsmall le_rfl ⟨fun y hy => ⟨fun _ _ => rfl, (hzero y hy).2.2, rfl⟩, fun θ x => ?_⟩)
    obtain ⟨-, -, h₁⟩ := ht θ x fun hx => hsup (θ, x) hx
    have hA (hx : 9 / 10 * q.K < q.ballKappa x) : q.ε⁻¹ ^ N *
        (1 + smallCenterFrameJet smallCoordinates q.Ω k (z : Ball × Smooth).1 (θ, x)) ≤ q.ε⁻¹ ^ N * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hJ θ x hx]) hN
    exact ⟨fun _ _ => jet_zero hB θ x, fun i => hout (fun y hy => (hzero y hy).2.2 i) (h₁ i) hA,
      jet_zero hB θ x⟩

/-- Proof of Lemma 6.2 in the ball: the change of the coefficients of the part of the ball and of
its damping term is bounded pointwise by the derivatives of the change of the field, in both
representations. -/
theorem exists_seedTrialOpBallPart_sub_field {k m : ℕ} (hkm : k + 5 ≤ m) : ∃ c : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (i₀ : Option UnitSphere) (z w : q.fieldSpace) {r : ℝ},
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ z) ≤ r) →
          (∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ w) ≤ r) → r ≤ ε ^ c →
            SeedTrialOpCoeffField q k (seedTrialOpBallPart q g (z : Ball × Smooth).1 +
              (-1 : ℝ) • seedTrialOpBallPart q g (w : Ball × Smooth).1) (ε⁻¹ ^ c)
                ((z - w : q.fieldSpace) : Ball × Smooth) ∧
            SeedTrialOpCoeffField q k (seedTrialOpDampingPart q g (z : Ball × Smooth).1 +
              (-1 : ℝ) • seedTrialOpDampingPart q g (w : Ball × Smooth).1) (ε⁻¹ ^ c)
                ((z - w : q.fieldSpace) : Ball × Smooth) := by
  obtain ⟨n, hlow⟩ := exists_seedTrialOpBall_low hkm
  obtain ⟨N, hsub⟩ := exists_seedTrialOpBallE_sub k
  obtain ⟨c, hc⟩ := exists_seedTrialOpJoined_field k
  refine ⟨n + (c + N), fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [hlow ℓ Ω₀ hℓ, hsub ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall (k + 2) (2 * Ω₀) hℓ,
    self_mem_nhdsWithin] with ε hlow hsub hsm hε₀ p hp hpε q hε hq hα hΩ g hg i₀ z w r hrz hrw hrε
  have hε₀ : 0 < ε := hε₀
  have hε₁ : ε ≤ 1 := hε ▸ q.eps_lt_one.le
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hsmall := hsm p hp hpε q hε hq hα hΩ'
  have h4 : 4 ≤ ε⁻¹ := hε ▸ hsmall.trialOp_four_le
  have hinv : 1 ≤ ε⁻¹ := by linarith
  have h0 : 0 ≤ ε⁻¹ := by linarith
  have hrn : r ≤ ε ^ n := hrε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by omega))
  obtain ⟨haz, hsz⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ z hrz hrn
  obtain ⟨haw, hsw⟩ := hlow p hp hpε q hε hq hα hΩ g hg i₀ w hrw hrn
  have ht := hsub p hp hpε q hε hq hα hΩ g hg (z : Ball × Smooth).1 (w : Ball × Smooth).1 haz haw
  have hzero₁ := seedTrialOpBall_coefficients_eq_zero hg (joinedSmoothAlgebra_contDiff (z : Ball × Smooth).1) haz
  have hzero₂ := seedTrialOpBall_coefficients_eq_zero hg (joinedSmoothAlgebra_contDiff (w : Ball × Smooth).1) haw
  have hN : 0 ≤ ε⁻¹ ^ N := pow_nonneg h0 N
  have hJ (y : Slow) : 0 ≤ ε⁻¹ ^ N * smallCenterFrameJet smallCoordinates q.Ω k ((z : Ball × Smooth).1 -
      (w : Ball × Smooth).1) y := mul_nonneg hN (smallCenterFrameJet_nonneg _ _ _ _ _)
  have hzw : ((z - w : q.fieldSpace) : Ball × Smooth).1 = (z : Ball × Smooth).1 - (w : Ball × Smooth).1 := rfl
  have hbound : ε⁻¹ ^ c * ε⁻¹ ^ N ≤ ε⁻¹ ^ (n + (c + N)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hinv (by omega)
  have hzero : (0 : Ball) + (-1 : ℝ) • (0 : Ball) = 0 := by rw [smul_zero, add_zero]
  have hup {E : JoinedSmallOperator} (h : SeedTrialOpCoeffField q k E (ε⁻¹ ^ c * ε⁻¹ ^ N)
      ((z - w : q.fieldSpace) : Ball × Smooth)) :
      SeedTrialOpCoeffField q k E (ε⁻¹ ^ (n + (c + N))) ((z - w : q.fieldSpace) : Ball × Smooth) := by
    refine ⟨fun v hv₀ hv₁ hv => ?_, fun y hy => ?_⟩
    · have h₁ := mul_le_mul_of_nonneg_right hbound
        (seedTrialOpFieldJet_nonneg q k ((z - w : q.fieldSpace) : Ball × Smooth).2 v)
      obtain ⟨a, b, d⟩ := h.outer v hv₀ hv₁ hv
      exact ⟨fun i l => (a i l).trans h₁, fun i => (b i).trans h₁, d.trans h₁⟩
    · have h₁ := mul_le_mul_of_nonneg_right hbound
        (smallCenterFrameJet_nonneg smallCoordinates q.Ω k ((z - w : q.fieldSpace) : Ball × Smooth).1 y)
      obtain ⟨a, b, d⟩ := h.ball y hy
      exact ⟨fun i l => (a i l).trans h₁, fun i => (b i).trans h₁, d.trans h₁⟩
  subst hε
  constructor
  · rw [seedTrialOpBallPart, seedTrialOpBallPart, seedTrialOpJoined_add_smul, hzero]
    refine hup (hc hsmall le_rfl (z - w) hN ⟨fun y hy => ⟨fun i l => ?_, fun i => ?_, rfl⟩, fun θ x => ?_⟩)
    · exact value_sub ((hzero₁ y hy).1 i l) ((hzero₂ y hy).1 i l)
    · exact value_sub ((hzero₁ y hy).2.1 i) ((hzero₂ y hy).2.1 i)
    · obtain ⟨h₂, h₁, -⟩ := ht θ x fun hx => ⟨hsz (θ, x) hx, hsw (θ, x) hx⟩
      rw [hzw]
      exact ⟨fun i l => jet_sub (h₂ i l), fun i => jet_sub (h₁ i), jet_zero (hJ (θ, x)) θ x⟩
  · rw [seedTrialOpDampingPart, seedTrialOpDampingPart, seedTrialOpJoined_add_smul, hzero]
    refine hup (hc hsmall le_rfl (z - w) hN ⟨fun y hy => ⟨fun i l => ?_, fun i => ?_, rfl⟩, fun θ x => ?_⟩)
    · exact value_sub (a := 0) (b := 0) rfl rfl
    · exact value_sub ((hzero₁ y hy).2.2 i) ((hzero₂ y hy).2.2 i)
    · obtain ⟨-, -, h₁⟩ := ht θ x fun hx => ⟨hsz (θ, x) hx, hsw (θ, x) hx⟩
      rw [hzw]
      refine ⟨fun i l => ?_, fun i => jet_sub (h₁ i), jet_zero (hJ (θ, x)) θ x⟩
      change SeedTrialOpJet _ (seedBoostField x (((0 : Ball) + (-1 : ℝ) • (0 : Ball) : Ball) : Slow → ℝ)) _ _
      rw [hzero]
      exact jet_zero (hJ (θ, x)) θ x

end NLW
