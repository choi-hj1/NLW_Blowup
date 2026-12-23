module

public import NLW.Acoustic.SeedTrialOpFarDamp
public import NLW.Acoustic.SeedTrialOpFarTame
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Acoustic.SeedTrialOpStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damping operator of a trial field on the outer interval

Proof of Lemma 6.2, the terms with `δ` on the outer interval. The averaged variation of `k ℋ / (2
w)`, in the same normalization and with the same cutoff as the small operator of the outer
prescription, is a first-order operator in the fields `∂_x`, `∂_Ω = Ω · ∂_Θ` and the scaled
rotations. The factor `δ` is not included. At a point its coefficients are bounded by a power of
`ε⁻¹` times one plus the trial field at the same order, and they depend on the trial field in a
Lipschitz way, under the hypotheses of `exists_seedTrialOpFarDamping_point` and
`exists_seedTrialOpFarDamping_sub_point`.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

open SeedTrialOpWeight (weight)

section Defs

variable (q : JoinedParams)

/-- The coefficients of the damping term in the fields `ε ∂_κ, ε ∂_τ, ε J⁻¹ X_i`, with the cutoff.
-/
@[expose] noncomputable def seedTrialOpHatDamp (A V : Smooth) (k : Frame) : Smooth :=
  seedTrialOpSpread (seedTrialOpFarWeight q) fun z => q.ε / 2 * seedTrialOpFarDamp₁ q q.α A V k z

/-- The damping operator of a trial field on the outer interval, without the factor `δ`. -/
@[expose] noncomputable def seedTrialOpFarDamping (A V : Smooth) : JoinedSmallOperator where
  outer₂ _ _ := 0
  outer₁ p := ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatFrame q k p
  outer₀ := ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatRate q k
  ball₂ _ _ := 0
  ball₁ _ := 0
  ball₀ := 0

/-- The damping operator applied to a function. -/
theorem smallOuter_seedTrialOpFarDamping (A V F : Smooth) : q.smallOuter (seedTrialOpFarDamping q A V) F =
    ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatApply q k F := by
  have h := seedTrialOpLift_apply q (fun _ _ => 0) (seedTrialOpHatDamp q A V) F
  simp only [zero_mul, sum_const_zero, zero_add] at h
  rw [smallOuter_eq_seedTrialOpApply, ← h]
  change seedTrialOpApply q.outerField (fun _ _ => 0)
    (fun p => ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatFrame q k p)
      (∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatRate q k) F = _
  simp only [seedTrialOpApply, seedTrialOpLift₂, seedTrialOpLift₁, seedTrialOpLift₀, zero_mul, sum_const_zero,
    zero_add]

end Defs

private theorem alpha_mem (q : JoinedParams) : 0 ≤ q.α ∧ q.α ≤ q.α := ⟨q.alpha_pos.le, le_rfl⟩

private theorem zero_mem_alpha (q : JoinedParams) : (0 : ℝ) ≤ 0 ∧ 0 ≤ q.α := ⟨le_rfl, q.alpha_pos.le⟩

private theorem abs_half_eps (q : JoinedParams) : |q.ε / 2| ≤ 1 := by
  rw [abs_of_pos (half_pos q.eps_pos)]
  linarith only [q.eps_lt_one]

/-- The coefficients of the damping term are smooth over the interval where the cutoff is not zero. -/
private theorem exists_contDiffAt (m h a : ℕ) : ∃ M : ℕ, ∀ q A V, SeedTrialOpFarGood m h a M q A V →
    ∀ z : Outer, z.1 ∈ seedTrialOpFarSet q → ‖z.2.2‖ = 1 →
      ∀ k, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarDamp₁ q q.α A V k (seedTrialOpProj z)) z := by
  obtain ⟨N, M, hN⟩ := exists_seedTrialOpFarDamp_pair m a
  refine ⟨M, fun q A V H z hz hy => ?_⟩
  obtain ⟨W, hW⟩ := H.exists_two (.of_mem hz hy) (alpha_mem q)
  exact (@hN W q A V V q.α q.α 1 z hW).2

/-- The coefficients of the damping term define, with the cutoff, smooth functions on the outer interval. -/
theorem exists_seedTrialOpHatDamp_spreadable (m h a : ℕ) : ∃ M : ℕ, ∀ q A V, SeedTrialOpFarGood m h a M q A V →
    ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      fun z => q.ε / 2 * seedTrialOpFarDamp₁ q q.α A V k z := by
  obtain ⟨M, hM⟩ := exists_contDiffAt m h a
  exact ⟨M, fun q A V H k => ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.edge,
    fun z hz hy => contDiffAt_const.mul (hM q A V H z hz hy k)⟩⟩

/-- At a point of the region the coefficients of the damping term are bounded by one plus the trial field, at the
same order `m`. Only the derivatives of order at most `h`, `m ≤ 2 h + 1`, of the trial field are small. -/
private theorem exists_damp_jet {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) : ∃ N M : ℕ, ∀ q A V z,
    SeedTrialOpFarGood m h a M q A V → SeedTrialOpFarRegion q z → ∀ k, SeedTrialOpJet m (fun w =>
      seedTrialOpFarDamp₁ q q.α A V k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
        (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ N * (1 + seedTrialOpFarJet m q V z)) := by
  obtain ⟨N, M, hN⟩ := exists_seedTrialOpFarDamp_pair m a
  refine ⟨N + 1, M + 1, fun q A V z H hz k => ?_⟩
  have hs := (H.place z hz).spot
  let B (i : ℕ) : ℝ := q.α + seedTrialOpFarJet i q V z
  have hB : Monotone B := fun i j hij => add_le_add le_rfl (seedTrialOpFarJet_mono q V z hij)
  have hB₀ (i : ℕ) : 0 ≤ B i := add_nonneg q.alpha_pos.le (seedTrialOpFarJet_nonneg i q V z)
  have hs₀ : 0 < q.ε ^ (M + 1) := pow_pos q.eps_pos _
  have hK : 0 ≤ q.ε⁻¹ ^ N := pow_nonneg hs.inv_nonneg N
  have h₁ := SeedTrialOpJet.of_step (f := fun w =>
    seedTrialOpFarDamp₁ q q.α A V k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) -
      seedTrialOpFarDamp₁ q 0 A 0 k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
    (x := seedTrialOpZoomPoint z) hB (hB₀ 0) hhm hm hK hs₀ fun η hη hη' hi =>
      ((hN q A V 0 q.α 0 η z (H.two_zero hz hη hη' hi)).1 k).diff
  have h₂ := ((hN q A 0 0 0 0 1 z ⟨H.place z hz, zero_mem_alpha q, zero_mem_alpha q,
    (H.of_le (M' := M) (by omega)).alpha_le, by simp, fun n i _ => by
      rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, zero_mul]
      exact zero_le_one, fun n i _ => by
      rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, zero_mul]
      exact zero_le_one, fun n i _ => by
      rw [sub_zero, seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, one_mul]
      exact zero_le_one⟩).1 k).left
  refine ((h₁.add h₂).congr (Eventually.of_forall fun w => ?_)).mono ?_
  · exact (sub_add_cancel _ _).symm
  · have hJ := seedTrialOpFarJet_nonneg m q V z
    have h₃ : 2 * B m + 1 ≤ q.ε⁻¹ * (1 + seedTrialOpFarJet m q V z) := by
      have h₄ : 2 * B m + 1 ≤ 4 * (1 + seedTrialOpFarJet m q V z) := by
        change 2 * (q.α + seedTrialOpFarJet m q V z) + 1 ≤ _
        linarith only [q.alpha_lt, hJ]
      exact h₄.trans (mul_le_mul_of_nonneg_right hs.four_le (by linarith only [hJ]))
    calc q.ε⁻¹ ^ N * (2 * B m) + q.ε⁻¹ ^ N = q.ε⁻¹ ^ N * (2 * B m + 1) := by ring
      _ ≤ q.ε⁻¹ ^ N * (q.ε⁻¹ * (1 + seedTrialOpFarJet m q V z)) := mul_le_mul_of_nonneg_left h₃ hK
      _ = _ := by ring

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the coefficients of the damping
term in the fields of the scaled equation are bounded, with a polynomial loss, by one plus the trial
field, at the same order `m`. -/
theorem exists_seedTrialOpHatDamp_mild {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) : ∃ M : ℕ, ∀ k,
    SeedTrialOpMild (SeedTrialOpFarPoint m h a M) m (fun q x z => 1 + seedTrialOpFarJet m q x.2.1 z)
      fun q x => seedTrialOpHatDamp q x.1 x.2.1 k := by
  obtain ⟨N, M₁, hN⟩ := exists_damp_jet (a := a) hhm hm
  obtain ⟨M₂, hM₂⟩ := exists_seedTrialOpHatDamp_spreadable m h a
  refine ⟨M₁ + M₂, fun k => .spread (k := m + 2) (fun q x z H => H.spot) (fun q x z H => H.far)
    (fun q x z H => hM₂ q x.1 x.2.1 (H.left.of_le (by omega)) k) ⟨N, fun q x z H => ?_⟩⟩
  have h₁ := hN q x.1 x.2.1 z (H.left.of_le (by omega)) H.region k
  exact (h₁.const_mul (q.ε / 2)).mono (mul_le_of_le_one_left h₁.nonneg (abs_half_eps q))

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the change of the coefficients of
the damping term with the trial field is bounded, with a polynomial loss, by the difference of the
trial fields. -/
theorem exists_seedTrialOpHatDamp_step (m a : ℕ) : ∃ M : ℕ, ∀ k,
    SeedTrialOpMild (SeedTrialOpFarPoint m m a M) m (seedTrialOpFarStep m)
      fun q x => seedTrialOpHatDamp q x.1 x.2.1 k - seedTrialOpHatDamp q x.1 x.2.2 k := by
  obtain ⟨N, M₁, hN⟩ := exists_seedTrialOpFarDamp_pair m a
  obtain ⟨M₂, hM₂⟩ := exists_seedTrialOpHatDamp_spreadable m m a
  obtain ⟨M₃, hM₃⟩ := exists_contDiffAt m m a
  let P := SeedTrialOpFarPoint m m a (M₁ + M₂ + M₃)
  have hstep (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) :
      0 ≤ seedTrialOpFarStep m q x z := seedTrialOpFarJet_nonneg _ _ _ _
  refine ⟨M₁ + M₂ + M₃, fun k => ?_⟩
  have hs (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) fun z =>
        q.ε / 2 * (seedTrialOpFarDamp₁ q q.α x.1 x.2.1 k z - seedTrialOpFarDamp₁ q q.α x.1 x.2.2 k z) :=
    ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.left.edge, fun y hy hy' =>
      contDiffAt_const.mul ((hM₃ q x.1 x.2.1 (H.left.of_le (by omega)) y hy hy' k).sub
        (hM₃ q x.1 x.2.2 (H.right.of_le (by omega)) y hy hy' k))⟩
  refine (SeedTrialOpMild.spread (P := P) (k := m + 2) (fun q x z H => H.spot) (fun q x z H => H.far) hs
    ⟨N, fun q x z H => ?_⟩).congr_of fun q x z H =>
      (hM₂ q x.1 x.2.1 (H.left.of_le (by omega)) k).sub_eq (hM₂ q x.1 x.2.2 (H.right.of_le (by omega)) k)
        (hs q x z H) fun z => by ring
  have e := (hN q x.1 x.2.1 x.2.2 q.α q.α (seedTrialOpFarStep m q x z) z
    ((H.left.of_le (M' := M₁) (by omega)).two (H.right.of_le (by omega)) H.region (alpha_mem q)
      (alpha_mem q) (by
        rw [sub_self, abs_zero]
        exact hstep q x z) le_rfl)).1 k
  exact (e.diff.const_mul (q.ε / 2)).mono (mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg H.spot.inv_nonneg _) (hstep q x z)) (abs_half_eps q))

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the coefficients of the damping
operator on the outer interval at a point of the region are bounded by `ε ^ (-c)` times one plus the
trial field at the same order `m`. -/
theorem exists_seedTrialOpFarDamping_point {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) :
    ∃ c M : ℕ, ∀ (q : JoinedParams) (A V : Smooth), SeedTrialOpFarGood m h a M q A V →
      ∀ z : Outer, SeedTrialOpFarRegion q z → (seedTrialOpFarDamping q A V).OuterForall fun e =>
        q.orderJet z m e ≤ q.ε⁻¹ ^ c * (1 + seedTrialOpFieldJet q m V z) := by
  obtain ⟨M, hA₁⟩ := exists_seedTrialOpHatDamp_mild (a := a) hhm hm
  obtain ⟨c₃, hc₃⟩ := exists_seedTrialOpFarJet_le m
  let P := SeedTrialOpFarPoint m h a M
  let s (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) : ℝ := 1 + seedTrialOpFarJet m q x.2.1 z
  have hP (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpSpot q z := H.spot
  have hF (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpFarIn (m + 1 + 1) q z.1 := (H.left.place z H.region).far
  have hs (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (_ : P q x z) : 0 ≤ s q x z :=
    add_nonneg zero_le_one (seedTrialOpFarJet_nonneg _ _ _ _)
  have hlift := seedTrialOpMild_lift hP hF hs (a₂ := fun _ _ _ _ => 0) (fun _ _ => .zero hs) hA₁
  obtain ⟨c, hc⟩ := seedTrialOpMild_outerForall (E := fun q x => seedTrialOpFarDamping q x.1 x.2.1) hP hs
    (fun _ _ => .zero hs)
    (fun p => (hlift.2.1 p).congr fun q x => by
      simp only [seedTrialOpFarDamping, seedTrialOpLift₁, zero_mul, sum_const_zero, zero_add])
    (hlift.2.2.congr fun q x => by
      simp only [seedTrialOpFarDamping, seedTrialOpLift₀, zero_mul, sum_const_zero, zero_add])
  refine ⟨c + c₃, M, fun q A V H z hz => ?_⟩
  have hx : P q (A, V, V) z := ⟨H, H, hz⟩
  have h₃ : q.ε⁻¹ ^ c * s q (A, V, V) z ≤ q.ε⁻¹ ^ (c + c₃) * (1 + seedTrialOpFieldJet q m V z) := by
    rw [pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx.spot.inv_nonneg _)
    rw [mul_add, mul_one]
    exact add_le_add (one_le_pow₀ hx.spot.one_le) (hc₃ q V z hx.spot (H.place z hz).far)
  obtain ⟨e₂, e₁, e₀⟩ := hc q (A, V, V) z hx
  exact ⟨fun n p => (e₂ n p).trans h₃, fun p => (e₁ p).trans h₃, e₀.trans h₃⟩

private theorem damping_sub (q : JoinedParams) (A V V' : Smooth) :
    (∀ p, (seedTrialOpFarDamping q A V + (-1 : ℝ) • seedTrialOpFarDamping q A V').outer₁ p =
      seedTrialOpLift₁ q (fun _ _ => 0) (fun k => seedTrialOpHatDamp q A V k - seedTrialOpHatDamp q A V' k) p) ∧
    (seedTrialOpFarDamping q A V + (-1 : ℝ) • seedTrialOpFarDamping q A V').outer₀ =
      seedTrialOpLift₀ q (fun _ _ => 0) fun k => seedTrialOpHatDamp q A V k - seedTrialOpHatDamp q A V' k := by
  refine ⟨fun p => ?_, ?_⟩
  · change ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatFrame q k p +
      (-1 : ℝ) • ∑ k, seedTrialOpHatDamp q A V' k * seedTrialOpHatFrame q k p = _
    simp only [seedTrialOpLift₁, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib, neg_smul, one_smul]
    abel
  · change ∑ k, seedTrialOpHatDamp q A V k * seedTrialOpHatRate q k +
      (-1 : ℝ) • ∑ k, seedTrialOpHatDamp q A V' k * seedTrialOpHatRate q k = _
    simp only [seedTrialOpLift₀, zero_mul, sum_const_zero, zero_add, sub_mul, sum_sub_distrib, neg_smul, one_smul]
    abel

/-- Proof of Lemma 6.2, the terms with `δ` on the outer interval: the change of the damping operator
on the outer interval with the trial field, at a point of the region, is bounded by `ε ^ (-c)` times
the difference of the trial fields. -/
theorem exists_seedTrialOpFarDamping_sub_point (m a : ℕ) : ∃ c M : ℕ,
    ∀ (q : JoinedParams) (A V V' : Smooth), SeedTrialOpFarGood m m a M q A V →
      SeedTrialOpFarGood m m a M q A V' → ∀ z : Outer, SeedTrialOpFarRegion q z →
        (seedTrialOpFarDamping q A V + (-1 : ℝ) • seedTrialOpFarDamping q A V').OuterForall fun e =>
          q.orderJet z m e ≤ q.ε⁻¹ ^ c * seedTrialOpFieldJet q m (V - V') z := by
  obtain ⟨M, hA₁⟩ := exists_seedTrialOpHatDamp_step m a
  obtain ⟨c₃, hc₃⟩ := exists_seedTrialOpFarJet_le m
  let P := SeedTrialOpFarPoint m m a M
  let s := seedTrialOpFarStep m
  have hP (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpSpot q z := H.spot
  have hF (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpFarIn (m + 1 + 1) q z.1 := (H.left.place z H.region).far
  have hs (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (_ : P q x z) : 0 ≤ s q x z :=
    seedTrialOpFarJet_nonneg _ _ _ _
  have hlift := seedTrialOpMild_lift hP hF hs (a₂ := fun _ _ _ _ => 0) (fun _ _ => .zero hs) hA₁
  obtain ⟨c, hc⟩ := seedTrialOpMild_outerForall
    (E := fun q x => seedTrialOpFarDamping q x.1 x.2.1 + (-1 : ℝ) • seedTrialOpFarDamping q x.1 x.2.2) hP hs
    (fun _ _ => (SeedTrialOpMild.zero hs).congr fun q x =>
      (congrArg (0 + ·) (smul_zero (-1 : ℝ))).trans (add_zero (0 : Smooth)))
    (fun p => (hlift.2.1 p).congr fun q x => (damping_sub q x.1 x.2.1 x.2.2).1 p)
    (hlift.2.2.congr fun q x => (damping_sub q x.1 x.2.1 x.2.2).2)
  refine ⟨c + c₃, M, fun q A V V' H H' z hz => ?_⟩
  have hx : P q (A, V, V') z := ⟨H, H', hz⟩
  have h₃ : q.ε⁻¹ ^ c * s q (A, V, V') z ≤ q.ε⁻¹ ^ (c + c₃) * seedTrialOpFieldJet q m (V - V') z := by
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc₃ q (V - V') z hx.spot (H.place z hz).far)
      (pow_nonneg hx.spot.inv_nonneg _)
  obtain ⟨e₂, e₁, e₀⟩ := hc q (A, V, V') z hx
  exact ⟨fun n p => (e₂ n p).trans h₃, fun p => (e₁ p).trans h₃, e₀.trans h₃⟩

end NLW
