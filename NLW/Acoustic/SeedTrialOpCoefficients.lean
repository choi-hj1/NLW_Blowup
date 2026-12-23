module

public import NLW.Acoustic.SeedTrialOpArgument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of the operator as a second-order operator with coefficients

Proof of Lemma 6.2. The operator of a trial field minus the operator of the trial field zero is a
second-order operator. Its second-order coefficients are the change of the inverse tensor, and its
first-order coefficients are the change of the averaged first variation contracted with the fixed
Hessian. Both are small in fixed derivatives at the center of a chart, under the hypotheses of
`exists_seedTrialOpDelta_le`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace NLW

section Algebra

variable {n : ℕ}

/-- The second-order coefficients of the change: the tensor at the end of the trial
segment minus the tensor at the base. -/
@[expose] noncomputable def seedTrialOpDeltaSecond (α c : ℝ) (p v : SeedFirstJet n) :
    SeedHessianJet n :=
  seedTensor α (seedJetSegment p v c 1) - seedTensor α (seedJetSegment p 0 c 1)

/-- The first-order coefficients of the operator of a trial field: the averaged
first variation along each frame vector, contracted with the fixed Hessian. -/
@[expose] noncomputable def seedTrialOpAveraged (α c : ℝ) (p v : SeedFirstJet n)
    (H : SeedHessianJet n) (q : SeedFirstJet n) : ℝ :=
  ∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p v c t) q)

/-- The first-order coefficients of the change. -/
@[expose] noncomputable def seedTrialOpDeltaFirst (α c : ℝ) (p v : SeedFirstJet n)
    (H : SeedHessianJet n) : SeedFirstJet n :=
  (seedTrialOpAveraged α c p v H (1, 0) - seedTrialOpAveraged α c p 0 H (1, 0),
    fun i => seedTrialOpAveraged α c p v H (0, Pi.single i 1) -
      seedTrialOpAveraged α c p 0 H (0, Pi.single i 1))

theorem seedTensorVariation_add (α : ℝ) (p q q' : SeedFirstJet n) :
    seedTensorVariation α p (q + q') = seedTensorVariation α p q + seedTensorVariation α p q' := by
  have h : seedSpacelikeVariation p (q + q') =
      seedSpacelikeVariation p q + seedSpacelikeVariation p q' := by
    simp only [seedSpacelikeVariation, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      neg_add]
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_) <;>
  · simp only [seedTensorVariation, h, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring

private theorem intervalIntegrable_variation {α c : ℝ} {p v : SeedFirstJet n}
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t) (H : SeedHessianJet n)
    (q : SeedFirstJet n) :
    IntervalIntegrable (fun t => seedContract H (seedTensorVariation α (seedJetSegment p v c t) q))
      volume 0 1 := by
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v c t) ≠ 0 := fun t ht h => by
    have h1 := (hgap t ht).space
    rw [h, zero_div, abs_zero] at h1
    linarith
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v c t) ≠ 0 := fun t ht h => by
    have h1 := (hgap t ht).time
    rw [h, abs_zero] at h1
    linarith
  have hs : ContinuousOn (fun t => seedJetSegment p v c t) (Icc (0 : ℝ) 1) := by
    unfold seedJetSegment
    fun_prop
  have hsW : ContinuousOn (fun t => seedSpacelike (seedJetSegment p v c t)) (Icc (0 : ℝ) 1) := by
    unfold seedSpacelike seedJetSegment
    fun_prop
  have hsw : ContinuousOn (fun t => seedSlope (seedJetSegment p v c t)) (Icc (0 : ℝ) 1) := by
    unfold seedSlope seedJetSegment
    fun_prop
  have hdW : ContinuousOn (fun t => seedSpacelikeVariation (seedJetSegment p v c t) q)
      (Icc (0 : ℝ) 1) := by
    unfold seedSpacelikeVariation seedJetSegment
    fun_prop
  have hcomp (i : Fin n) : ContinuousOn (fun t => (seedJetSegment p v c t).2 i) (Icc (0 : ℝ) 1) :=
    ((continuous_apply i).comp continuous_snd).comp_continuousOn hs
  have hc : ContinuousOn (fun t => seedTensorVariation α (seedJetSegment p v c t) q)
      (Icc (0 : ℝ) 1) := by
    unfold seedTensorVariation
    refine ContinuousOn.prodMk (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_)
      (ContinuousOn.prodMk (continuousOn_pi.mpr fun i => ?_) ?_)
    · exact (continuousOn_const.mul ((((continuousOn_const.mul (hcomp j)).add
        ((hcomp i).mul continuousOn_const)).mul hsW).sub
          (((hcomp i).mul (hcomp j)).mul hdW))).div (hsW.pow 2) fun t ht => pow_ne_zero 2 (hW t ht)
    · exact (continuousOn_const.mul ((continuousOn_const.mul hsw).sub
        ((hcomp i).mul continuousOn_const))).div (hsw.pow 2) fun t ht => pow_ne_zero 2 (hw t ht)
    · exact (continuousOn_const.mul ((hdW.mul (hsw.pow 2)).sub (hsW.mul
        ((continuousOn_const.mul hsw).mul continuousOn_const)))).div ((hsw.pow 2).pow 2)
          fun t ht => pow_ne_zero 2 (pow_ne_zero 2 (hw t ht))
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact (seedContract H).continuous.comp_continuousOn hc

/-- The averaged variation is linear in the first jet. -/
theorem seedTrialOpAveraged_eq_sum {α c : ℝ} {p v : SeedFirstJet n}
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t) (H : SeedHessianJet n)
    (q : SeedFirstJet n) :
    seedTrialOpAveraged α c p v H q = q.1 * seedTrialOpAveraged α c p v H (1, 0) +
      ∑ i, q.2 i * seedTrialOpAveraged α c p v H (0, Pi.single i 1) := by
  let Φ : SeedFirstJet n →ₗ[ℝ] ℝ :=
    { toFun := seedTrialOpAveraged α c p v H
      map_add' := fun q q' => by
        simp only [seedTrialOpAveraged, seedTensorVariation_add, map_add]
        exact intervalIntegral.integral_add (intervalIntegrable_variation hgap H q)
          (intervalIntegrable_variation hgap H q')
      map_smul' := fun s q => by
        simp only [seedTrialOpAveraged, seedTensorVariation_smul, map_smul, smul_eq_mul,
          intervalIntegral.integral_const_mul, RingHom.id_apply] }
  have hq : q = q.1 • ((1, 0) : SeedFirstJet n) +
      ∑ i, q.2 i • ((0, Pi.single i 1) : SeedFirstJet n) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  change Φ q = q.1 * Φ (1, 0) + ∑ i, q.2 i * Φ (0, Pi.single i 1)
  conv_lhs => rw [hq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- Proof of Lemma 6.2: the operator of a trial field minus the operator of the field zero, as a
second-order operator with coefficients. -/
theorem seedTrialOperator_sub_zero {α c : ℝ} {p v : SeedFirstJet n}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p v t)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α c p 0 t)
    (q : SeedFirstJet n) (H K : SeedHessianJet n) :
    seedTrialOperator α c p v q H K - seedTrialOperator α c p 0 q H K =
      seedContract K (seedTrialOpDeltaSecond α c p v) +
        (q.1 * (seedTrialOpDeltaFirst α c p v H).1 +
          ∑ i, q.2 i * (seedTrialOpDeltaFirst α c p v H).2 i) := by
  have h1 := seedTrialOpAveraged_eq_sum hv H q
  have h2 := seedTrialOpAveraged_eq_sum h0 H q
  simp only [seedTrialOpAveraged] at h1 h2
  simp only [seedTrialOperator, seedTrialOpDeltaSecond, seedTrialOpDeltaFirst, map_sub, h1, h2,
    seedTrialOpAveraged, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The unit second jets give the entries of the change of the tensor. -/
private theorem deltaSecond_entries (α c : ℝ) (p v : SeedFirstJet n) (H : SeedHessianJet n) :
    (∀ i j, (seedTrialOpDeltaSecond α c p v).1 i j =
      seedTrialOperator α c p v 0 H (fun a b => if a = i then (if b = j then 1 else 0) else 0, 0, 0) -
        seedTrialOperator α c p 0 0 H (fun a b => if a = i then (if b = j then 1 else 0) else 0, 0, 0)) ∧
    (∀ i, (seedTrialOpDeltaSecond α c p v).2.1 i =
      seedTrialOperator α c p v 0 H (0, Pi.single i (1 / 2), 0) -
        seedTrialOperator α c p 0 0 H (0, Pi.single i (1 / 2), 0)) ∧
    (seedTrialOpDeltaSecond α c p v).2.2 =
      seedTrialOperator α c p v 0 H (0, 0, 1) - seedTrialOperator α c p 0 0 H (0, 0, 1) := by
  have h0 (X : SeedFirstJet n) : seedTensorVariation α X 0 = 0 := by
    have h := seedTensorVariation_smul α 0 X 0
    rwa [zero_smul, zero_smul] at h
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩ <;>
  · simp [seedTrialOperator, h0, seedContract_apply, seedTrialOpDeltaSecond, Pi.single_apply,
      ite_mul]

private theorem deltaFirst_entries (α c : ℝ) (p v : SeedFirstJet n) (H : SeedHessianJet n) :
    (seedTrialOpDeltaFirst α c p v H).1 =
      seedTrialOperator α c p v (1, 0) H 0 - seedTrialOperator α c p 0 (1, 0) H 0 ∧
    ∀ i, (seedTrialOpDeltaFirst α c p v H).2 i =
      seedTrialOperator α c p v (0, Pi.single i 1) H 0 -
        seedTrialOperator α c p 0 (0, Pi.single i 1) H 0 := by
  have h0 (T : SeedHessianJet n) : seedContract (0 : SeedHessianJet n) T = 0 := by
    simp [seedContract_apply]
  constructor
  · simp only [seedTrialOperator, h0, zero_add, seedTrialOpDeltaFirst, seedTrialOpAveraged]
  · intro i
    simp only [seedTrialOperator, h0, zero_add, seedTrialOpDeltaFirst, seedTrialOpAveraged]

end Algebra

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A second-order operator in the frame whose coefficients have derivatives
through order `m` at most `A` at `x`. -/
structure SeedTrialOpCoeffJet (m : ℕ) (A : ℝ) (T : E → SeedHessianJet n) (b : E → SeedFirstJet n)
    (x : E) : Prop where
  hess : ∀ i j, SeedTrialOpJet m (fun y => (T y).1 i j) x A
  mixed : ∀ i, SeedTrialOpJet m (fun y => (T y).2.1 i) x A
  second : SeedTrialOpJet m (fun y => (T y).2.2) x A
  time : SeedTrialOpJet m (fun y => (b y).1) x A
  space : ∀ i, SeedTrialOpJet m (fun y => (b y).2 i) x A

/-- Proof of Lemma 6.2: the coefficients of the change of the operator have derivatives through
order `m` at most `Λ ^ N * (ε * η)`, where `η` bounds the first jet of the trial field in the same
derivatives. The assumptions are those of `exists_seedTrialOperator_pair` for the pair of trial
fields `v, 0`. -/
theorem exists_seedTrialOpDelta_le (m k : ℕ) : ∃ N : ℕ, ∀ {Λ η α ε : ℝ}
    {p v : E → SeedFirstJet n} {H : E → SeedHessianJet n} {x : E},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v (fun _ => 0) x →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) 0 t) →
    SeedTrialOpCoeffJet m (Λ ^ N * (ε * η))
      (fun y => seedTrialOpDeltaSecond α (α * ε / 2) (p y) (v y))
      (fun y => seedTrialOpDeltaFirst α (α * ε / 2) (p y) (v y) (H y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOperator_lipschitz (n := n) (E := E) m k
  refine ⟨N, ?_⟩
  intro Λ η α ε p v H x hs hb hv hgv hg0
  have hk : (1 : ℝ) ≤ Λ ^ k * 1 := by
    rw [mul_one]
    exact one_le_pow₀ hs.one_le
  have cst {c : ℝ} (hc : |c| ≤ 1) : SeedTrialOpJet m (fun _ : E => c) x (Λ ^ k * 1) :=
    SeedTrialOpJet.const (hc.trans hk)
  have h0 : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have h1 : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have h2 : |(1 / 2 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hif (P : Prop) [Decidable P] {a : ℝ} (ha : |a| ≤ 1) : |if P then a else 0| ≤ 1 := by
    split_ifs
    exacts [ha, h0]
  have key {q : SeedFirstJet n} {K : SeedHessianJet n}
      (hq : SeedTrialOpArg m (Λ ^ k * 1) (fun _ : E => q) (fun _ => K) x) {f : E → ℝ}
      (hf : ∀ y, f y = seedTrialOperator α (α * ε / 2) (p y) (v y) q (H y) K -
        seedTrialOperator α (α * ε / 2) (p y) 0 q (H y) K) :
      SeedTrialOpJet m f x (Λ ^ N * (ε * η)) :=
    ((hN hs hb hv hgv hg0 one_pos hq).2.mono (mul_one _).le).congr (Eventually.of_forall hf)
  refine ⟨fun i j => key ⟨cst h0, fun _ => cst h0, fun a b => cst (hif _ (hif _ h1)),
      fun _ => cst h0, cst h0⟩ fun y => (deltaSecond_entries _ _ _ _ (H y)).1 i j,
    fun i => key ⟨cst h0, fun _ => cst h0, fun _ _ => cst h0, fun a => ?_, cst h0⟩
      fun y => (deltaSecond_entries _ _ _ _ (H y)).2.1 i,
    key ⟨cst h0, fun _ => cst h0, fun _ _ => cst h0, fun _ => cst h0, cst h1⟩
      fun y => (deltaSecond_entries _ _ _ _ (H y)).2.2,
    key ⟨cst h1, fun _ => cst h0, fun _ _ => cst h0, fun _ => cst h0, cst h0⟩
      fun y => (deltaFirst_entries _ _ _ _ (H y)).1,
    fun i => key ⟨cst h0, fun a => ?_, fun _ _ => cst h0, fun _ => cst h0, cst h0⟩
      fun y => (deltaFirst_entries _ _ _ _ (H y)).2 i⟩
  · simp only [Pi.single_apply]
    exact cst (hif _ h2)
  · simp only [Pi.single_apply]
    exact cst (hif _ h1)

end NLW
