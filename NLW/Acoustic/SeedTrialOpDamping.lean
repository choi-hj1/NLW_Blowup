module

public import NLW.Acoustic.SeedTrialOpGlobalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping term of the ball operator with coefficients

Proof of Lemma 6.2, the terms with `δ`. The damping adds `δ` times the averaged first variation of
`k W / w` along the trial segment, where `k = 1 + 2 α` and `w` is the slope (`ℓ` and `t̂_τ` in the
paper). This file proves a polynomial bound of the coefficient and a Lipschitz bound of a pair of
such coefficients, for abstract jets at a point. The first-order operator in the global frame of the
ball and the bounds in the recentered charts are in `SeedTrialOpBallDamping`
(`seedEstBallDamping_eq_sum`, `exists_seedTrialOpBallDamping_pair`).
-/

public section

set_option linter.concreteInstances false

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff Matrix RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

section Pair

variable {n : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The first variation of `k W / w` on the trial segment, for one value of the parameter
of the segment. -/
theorem exists_seedTrialOp_chirp_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ} {τ : D → ℝ}
    {p v w : D → SeedFirstJet n} {H : D → SeedHessianJet n} {x : D},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpJet m τ x 1 → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    SeedTrialOpGap α (α * ε / 2) (p x) (v x) (τ x) →
    SeedTrialOpGap α (α * ε / 2) (p x) (w x) (τ x) →
    ∀ {q : D → SeedFirstJet n} {K : D → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    let F := fun (u : D → SeedFirstJet n) (y : D) =>
      let X := seedJetSegment (p y) (u y) (α * ε / 2) (τ y)
      (1 + 2 * α) * ((seedSpacelikeVariation X (q y) * seedSlope X - seedSpacelike X * (q y).1) /
        seedSlope X ^ 2)
    SeedTrialOpPair m Λ (ε * η) N (F v) (F w) x := by
  apply Exists.intro
  intro _ Λ η α ε τ p v w H x hs hτ hb hv hgv hgw q K hK
  have h0 := hs.nonneg
  have hη := hs.eps_eta
  obtain ⟨hA, hX⟩ := seedTrialOp_segment_pair hs hτ hb hv
  have h4 {c : ℝ} (hc : |c| ≤ 4) : |c| ≤ Λ ^ 2 := by
    have h := mul_le_mul hs.two_le hs.two_le zero_le_two hs.nonneg
    nlinarith [h]
  have hone : |(1 : ℝ)| ≤ Λ ^ 2 := h4 (by norm_num [abs_of_pos])
  have h2 : |(2 : ℝ)| ≤ Λ ^ 2 := h4 (by norm_num [abs_of_pos])
  have hk : |(1 + 2 * α : ℝ)| ≤ Λ ^ 2 := h4 (by
    rw [abs_of_nonneg (by linarith [hs.alpha])]
    linarith [hs.alpha_le])
  have cst {c : ℝ} {r : ℕ} (hc : |c| ≤ Λ ^ r) :=
    SeedTrialOpPair.const (x := x) (m := m) hc h0 hη
  have hwp := (cst hone).add hA hs.two_le hη
  have hw := hwp.inv hs.threshold hη hgv.time hgw.time
  have hqs := fun i => SeedTrialOpPair.same (hK.space i) h0 hη
  have hdot := ((cst h2).mul (SeedTrialOpPair.sum (fun i => (hX i).mul (hqs i)
    hs.threshold hη) (by simpa using hs.card) h0 hη) hs.threshold hη).neg
  have hW := (cst hone).sub (SeedTrialOpPair.sum (fun i => (hX i).mul (hX i) hs.threshold hη)
      (by simpa using hs.card) h0 hη) hs.two_le hη
  have h := (cst hk).mul (((hdot.mul hwp hs.threshold hη).sub
    (hW.mul (SeedTrialOpPair.same hK.time h0 hη) hs.threshold hη) hs.two_le hη).mul
      (hw.mul hw hs.threshold hη) hs.threshold hη) hs.threshold hη
  refine h.congr (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  all_goals
    simp only [seedSpacelikeVariation, seedSpacelike, seedSlope, div_eq_mul_inv, pow_two, mul_inv,
      Finset.mul_sum, mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The denominators stay nonzero on the whole segment near the point. -/
theorem eventually_seedTrialOp_segment_ne [SeedTrialOpWeight] {m k : ℕ} {Λ η α ε : ℝ} {p v w : E → SeedFirstJet n}
    {H : E → SeedHessianJet n} {x : E} (hs : SeedTrialOpScale m n Λ η α ε)
    (hb : SeedTrialOpBase m k Λ α p H x) (hv : SeedTrialOpFirst m Λ η k v w x)
    (hgv : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment (p y) (v y) (α * ε / 2) t) ≠ 0 ∧
      seedSpacelike (seedJetSegment (p y) (v y) (α * ε / 2) t) ≠ 0 := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hτ : SeedTrialOpJet m (fun z : E × ℝ => z.2) (x, t) 1 :=
    SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  obtain ⟨hA, hX⟩ := seedTrialOp_segment_pair hs hτ (hb.fst t) (hv.fst t)
  have h₁ := (hgv t ht).time
  have h₂ := (hgv t ht).space
  have hslope : ContinuousAt (fun z : E × ℝ =>
      seedSlope (seedJetSegment (p z.1) (v z.1) (α * ε / 2) z.2)) (x, t) :=
    continuousAt_const.add hA.left.smooth.continuousAt
  have hspace : ContinuousAt (fun z : E × ℝ =>
      seedSpacelike (seedJetSegment (p z.1) (v z.1) (α * ε / 2) z.2)) (x, t) := by
    unfold seedSpacelike
    exact continuousAt_const.sub (tendsto_finsetSum _ fun i _ =>
      ((hX i).left.smooth.continuousAt.pow 2))
  refine (hslope.eventually_ne fun h => ?_).and (hspace.eventually_ne fun h => ?_)
  · rw [h, abs_zero] at h₁
    norm_num at h₁
  · rw [h, zero_div, abs_zero] at h₂
    norm_num at h₂

/-- Proof of Lemma 6.2, the terms with `δ`: the damping term of a trial field, that is the averaged
first variation of `k W / w`, applied to a first jet with derivatives through order `m` at most `Λ ^
k`. It is at most `Λ ^ N` in these derivatives, and its change with the trial field is at most `Λ ^
N * (ε * η)`. The assumptions are those of `exists_seedTrialOperator_pair`. -/
theorem exists_interiorSeedChirpCoefficient_pair (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε : ℝ}
    {p v w : E → SeedFirstJet n} {H : E → SeedHessianJet n} {x : E},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (w x) t) →
    ∀ {q : E → SeedFirstJet n} {K : E → SeedHessianJet n}, SeedTrialOpTest m k Λ q K x →
    SeedTrialOpPair m Λ (ε * η) N
      (fun y => seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 (p y) (v y) (q y))
      (fun y => seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 (p y) (w y) (q y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_chirp_pair (n := n) (D := E × ℝ) m k
  refine ⟨N, ?_⟩
  intro _ Λ η α ε p v w H x hs hb hv hgv hgw q K hK
  have hτ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      SeedTrialOpJet m (fun z : E × ℝ => z.2) (x, t) 1 :=
    SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  refine (SeedTrialOpPair.average fun t ht =>
    hN hs (hτ ht) (hb.fst t) (hv.fst t) (hgv t ht) (hgw t ht) (hK.fst t)).congr ?_ ?_
  · filter_upwards [eventually_seedTrialOp_segment_ne hs hb hv hgv] with y hy
    rw [interiorSeedChirpCoefficient_apply (q y) (fun t ht => (hy t ht).1) fun t ht => (hy t ht).2]
    rw [mul_one, one_mul]
  · filter_upwards [eventually_seedTrialOp_segment_ne hs hb ⟨hv.time.symm, fun i => (hv.space i).symm⟩ hgw]
      with y hy
    rw [interiorSeedChirpCoefficient_apply (q y) (fun t ht => (hy t ht).1) fun t ht => (hy t ht).2]
    rw [mul_one, one_mul]

end Pair

end NLW
