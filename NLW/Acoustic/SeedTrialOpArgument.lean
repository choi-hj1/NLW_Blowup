module

public import NLW.Acoustic.SeedTrialOpBall
public import NLW.Acoustic.BaseFamilySeedInputsPointwise
import NLW.Acoustic.SeedTrialOpChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trial operator on an argument of any size

Proof of Lemma 6.2. The operator (6.1) of a trial field is linear in the first and the second jet of
its argument. Hence the bounds for normalized arguments give the bounds for every argument, and the
change of the operator with the trial field is a product of the two sizes. The jets of a field in a
chart satisfy the hypotheses with powers of the rescaled clock.
-/

public section

set_option linter.concreteInstances false

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Linear

variable {n : ℕ}

theorem seedTensorVariation_smul (α s : ℝ) (p q : SeedFirstJet n) :
    seedTensorVariation α p (s • q) = s • seedTensorVariation α p q := by
  have h : seedSpacelikeVariation p (s • q) = s * seedSpacelikeVariation p q := by
    simp only [seedSpacelikeVariation, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_neg,
      Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by ring)
  refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext (funext fun i => ?_) ?_)
  · simp only [seedTensorVariation, h, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [seedTensorVariation, h, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [seedTensorVariation, h, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private theorem seedContract_smul_left (s : ℝ) (K T : SeedHessianJet n) :
    seedContract (s • K) T = s * seedContract K T := by
  simp only [seedContract_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum]
  refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)) ?_ <;> ring

/-- The operator is linear in the argument. -/
theorem seedTrialOperator_smul (α c s : ℝ) (p v q : SeedFirstJet n) (H K : SeedHessianJet n) :
    seedTrialOperator α c p v (s • q) H (s • K) = s * seedTrialOperator α c p v q H K := by
  simp only [seedTrialOperator, seedTensorVariation_smul, map_smul, smul_eq_mul,
    seedContract_smul_left, intervalIntegral.integral_const_mul, mul_add]

end Linear

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first and the second jet of an argument with derivatives through order `m`
at most `A`. -/
structure SeedTrialOpArg [SeedTrialOpWeight] (m : ℕ) (A : ℝ) (q : E → SeedFirstJet n) (K : E → SeedHessianJet n)
    (x : E) : Prop where
  time : SeedTrialOpJet m (fun y => (q y).1) x A
  space : ∀ i, SeedTrialOpJet m (fun y => (q y).2 i) x A
  hess : ∀ i j, SeedTrialOpJet m (fun y => (K y).1 i j) x A
  mixed : ∀ i, SeedTrialOpJet m (fun y => (K y).2.1 i) x A
  second : SeedTrialOpJet m (fun y => (K y).2.2) x A

/-- Bounds for the weight one are bounds for every weight. -/
theorem SeedTrialOpArg.weighted [SeedTrialOpWeight] {m : ℕ} {A : ℝ} {q : E → SeedFirstJet n}
    {K : E → SeedHessianJet n} {x : E} (h : @SeedTrialOpArg n E _ _ SeedTrialOpJet.weightOne m A q K x) :
    SeedTrialOpArg m A q K x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨.weighted h₁, fun i => .weighted (h₂ i), fun i j => .weighted (h₃ i j), fun i => .weighted (h₄ i),
    .weighted h₅⟩

/-- Bounds for the weight one are bounds for every weight. -/
theorem SeedTrialOpBase.weighted [SeedTrialOpWeight] {m k : ℕ} {Λ α : ℝ} {p : E → SeedFirstJet n}
    {H : E → SeedHessianJet n} {x : E}
    (h : @SeedTrialOpBase n E _ _ SeedTrialOpJet.weightOne m k Λ α p H x) : SeedTrialOpBase m k Λ α p H x := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨.weighted h₁, fun i => .weighted (h₂ i), fun i j => .weighted (h₃ i j), fun i => .weighted (h₄ i),
    .weighted h₅, .weighted h₆, .weighted h₇, h₈⟩

theorem SeedTrialOpBase.mono [SeedTrialOpWeight] {m k l : ℕ} {Λ α : ℝ} {p : E → SeedFirstJet n}
    {H : E → SeedHessianJet n} {x : E} (h : SeedTrialOpBase m k Λ α p H x) (hΛ : 1 ≤ Λ)
    (hkl : k ≤ l) : SeedTrialOpBase m l Λ α p H x :=
  have hp : Λ ^ k ≤ Λ ^ l := pow_le_pow_right₀ hΛ hkl
  ⟨h.slope.mono hp, fun i => (h.space i).mono hp, fun i j => (h.hess i j).mono hp,
    fun i => (h.mixed i).mono hp, h.time.mono hp, h.gap.mono hp, h.contraction.mono hp, h.ne⟩

theorem SeedTrialOpFirst.mono [SeedTrialOpWeight] {m k l : ℕ} {Λ η : ℝ} {v w : E → SeedFirstJet n} {x : E}
    (h : SeedTrialOpFirst m Λ η k v w x) (hΛ : 1 ≤ Λ) (hη : 0 ≤ η) (hkl : k ≤ l) :
    SeedTrialOpFirst m Λ η l v w x :=
  ⟨h.time.mono hΛ hη hkl, fun i => (h.space i).mono hΛ hη hkl⟩

/-- Proof of Lemma 6.2, at one point of a chart: for an argument whose jets have derivatives through
order `m` at most `Λ ^ k * S`, the operator of `v` has derivatives at most `Λ ^ N * S`, and it
differs from the operator of `w` by at most `Λ ^ N * (ε * η) * S`. The assumptions on the base and
on the trial fields are those of `exists_seedTrialOperator_pair`. -/
theorem exists_seedTrialOperator_lipschitz (m k : ℕ) : ∃ N : ℕ, ∀ [SeedTrialOpWeight] {Λ η α ε S : ℝ}
    {p v w q : E → SeedFirstJet n} {H K : E → SeedHessianJet n} {x : E},
    SeedTrialOpScale m n Λ η α ε → SeedTrialOpBase m k Λ α p H x →
    SeedTrialOpFirst m Λ η k v w x →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (w x) t) →
    0 < S → SeedTrialOpArg m (Λ ^ k * S) q K x →
    SeedTrialOpJet m (fun y => seedTrialOperator α (α * ε / 2) (p y) (v y) (q y) (H y) (K y)) x
        (Λ ^ N * S) ∧
      SeedTrialOpJet m (fun y =>
        seedTrialOperator α (α * ε / 2) (p y) (v y) (q y) (H y) (K y) -
          seedTrialOperator α (α * ε / 2) (p y) (w y) (q y) (H y) (K y)) x
        (Λ ^ N * (ε * η) * S) := by
  obtain ⟨N, hN⟩ := exists_seedTrialOperator_pair (n := n) (E := E) m k
  refine ⟨N, ?_⟩
  intro _ Λ η α ε S p v w q H K x hs hb hv hgv hgw hS hq
  have hS' : S ≠ 0 := hS.ne'
  have norm {f : E → ℝ} (hf : SeedTrialOpJet m f x (Λ ^ k * S)) :
      SeedTrialOpJet m (fun y => S⁻¹ * f y) x (Λ ^ k) := by
    refine (hf.const_mul S⁻¹).mono (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.mpr hS)]
    field_simp
  have h := hN hs hb hv hgv hgw (q := fun y => S⁻¹ • q y) (K := fun y => S⁻¹ • K y)
    ⟨norm hq.time, fun i => norm (hq.space i), fun i j => norm (hq.hess i j),
      fun i => norm (hq.mixed i), norm hq.second⟩
  simp only [seedTrialOperator_smul] at h
  constructor
  · refine ((h.left.const_mul S).mono (le_of_eq ?_)).congr (Eventually.of_forall fun y => ?_)
    · rw [abs_of_pos hS, mul_comm]
    · exact (mul_inv_cancel_left₀ hS' _).symm
  · refine ((h.diff.const_mul S).mono (le_of_eq ?_)).congr (Eventually.of_forall fun y => ?_)
    · rw [abs_of_pos hS, mul_comm]
    · dsimp only
      rw [← mul_sub, mul_inv_cancel_left₀ hS']

/-- The first jets of two trial fields along the clock orbits, from their
derivatives at the center of a chart. -/
theorem exists_seedTrialOpFirst_orbit (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (ε : ℝ) (Ω : Angles) {V W : Slow → ℝ} (θ : Angles)
      {Λ η : ℝ} (r : ℕ), C ≤ Λ → ‖ε⁻¹ • Ω‖ ≤ Λ ^ r → ContDiff ℝ (m + 1 : ℕ) V →
      ContDiff ℝ (m + 1 : ℕ) W → (∀ i ≤ m + 1, ‖iteratedFDeriv ℝ i V (θ, 0)‖ ≤ 1) →
      (∀ i ≤ m + 1, ‖iteratedFDeriv ℝ i W (θ, 0)‖ ≤ 1) →
      (∀ i ≤ m + 1, ‖iteratedFDeriv ℝ i (V - W) (θ, 0)‖ ≤ η) →
      SeedTrialOpFirst m Λ η (r + 1)
        (fun w : Slow => acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω V w.1) (0, w.2))
        (fun w : Slow => acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω W w.1) (0, w.2))
        (θ, 0) := by
  obtain ⟨C, hC, h⟩ := exists_iteratedFDeriv_orbitFirst_le m
  refine ⟨C, hC, ?_⟩
  intro b ε Ω V W θ Λ η r hΛ hΩ hV hW hV1 hW1 hη
  have h1 : 1 ≤ Λ := hC.trans hΛ
  have h0 : 0 ≤ Λ := zero_le_one.trans h1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 (Nat.zero_le _))
  have hr : 1 ≤ Λ ^ r := one_le_pow₀ h1
  have hle {S : ℝ} (hS : 0 ≤ S) : C * Λ ^ r * S ≤ Λ ^ (r + 1) * S := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ (pow_nonneg h0 r)) hS
  have h1V : ContDiff ℝ 1 V := hV.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have h1W : ContDiff ℝ 1 W := hW.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  obtain ⟨⟨hVt, hVs⟩, hVb⟩ := h b ε Ω θ hV hr hΩ hV1
  obtain ⟨⟨hWt, hWs⟩, hWb⟩ := h b ε Ω θ hW hr hΩ hW1
  obtain ⟨⟨hDt, hDs⟩, hDb⟩ := h b ε Ω (V := V - W) θ (hV.sub hW) hr hΩ hη
  have hVW : ContDiff ℝ 1 (V - W) := h1V.sub h1W
  have hsub (w : Slow) : acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (V - W) w.1) (0, w.2) =
      acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω V w.1) (0, w.2) -
        acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω W w.1) (0, w.2) := by
    rw [acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω hVW,
      acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω h1V,
      acousticInteriorCartesianFirst_seedInputsOrbit b ε Ω h1W,
      fderiv_sub (h1V.differentiable one_ne_zero w) (h1W.differentiable one_ne_zero w)]
    rfl
  have one {f : Slow → ℝ} (hf : ContDiff ℝ m f)
      (hb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (θ, 0)‖ ≤ C * Λ ^ r * 1) :
      SeedTrialOpJet m f (θ, 0) (Λ ^ (r + 1)) :=
    .of_forall_le hf.contDiffAt fun i hi => (hb i hi).trans ((hle zero_le_one).trans (mul_one _).le)
  have two {f f₁ f₂ : Slow → ℝ} (hf : ContDiff ℝ m f) (he : ∀ w, f₁ w - f₂ w = f w)
      (hb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (θ, 0)‖ ≤ C * Λ ^ r * η) :
      SeedTrialOpJet m (fun w => f₁ w - f₂ w) (θ, 0) (Λ ^ (r + 1) * η) := by
    rw [show (fun w => f₁ w - f₂ w) = f from funext he]
    exact .of_forall_le hf.contDiffAt fun i hi => (hb i hi).trans (hle hη0)
  exact ⟨⟨one hVt fun i hi => (hVb i hi).1, one hWt fun i hi => (hWb i hi).1,
      two hDt (fun w => (congrArg Prod.fst (hsub w)).symm) fun i hi => (hDb i hi).1⟩,
    fun j => ⟨one (hVs j) fun i hi => (hVb i hi).2 j, one (hWs j) fun i hi => (hWb i hi).2 j,
      two (hDs j) (fun w => (congrArg (fun P => P.2 j) (hsub w)).symm) fun i hi => (hDb i hi).2 j⟩⟩

/-- The first and the second jet of an argument along the clock orbits. -/
theorem exists_seedTrialOpArg_orbit (m : ℕ) : ∃ C ≥ (1 : ℝ),
    ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (ε : ℝ) (Ω : Angles) {V : Slow → ℝ} (θ : Angles)
      {Λ S : ℝ} (r : ℕ), C ≤ Λ → ‖ε⁻¹ • Ω‖ ≤ Λ ^ r → ContDiff ℝ (m + 2 : ℕ) V →
      (∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i V (θ, 0)‖ ≤ S) →
      SeedTrialOpArg m (Λ ^ (2 * r + 1) * S)
        (fun w : Slow => acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω V w.1) (0, w.2))
        (fun w : Slow => acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω V w.1) (0, w.2))
        (θ, 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_iteratedFDeriv_orbitFirst_le m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_iteratedFDeriv_orbitSecond_le m
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro b ε Ω V θ Λ S r hΛ hΩ hV hS
  have h1 : 1 ≤ Λ := by linarith
  have h0 : 0 ≤ Λ := zero_le_one.trans h1
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _))
  have hr : 1 ≤ Λ ^ r := one_le_pow₀ h1
  have hle₁ : C₁ * Λ ^ r * S ≤ Λ ^ (2 * r + 1) * S := by
    refine mul_le_mul_of_nonneg_right ?_ hS0
    rw [pow_succ']
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg h0 r) h0
  have hle₂ : C₂ * (Λ ^ r) ^ 2 * S ≤ Λ ^ (2 * r + 1) * S := by
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have h3 : (Λ ^ r) ^ 2 = Λ ^ (2 * r) := by rw [← pow_mul, mul_comm]
    rw [h3, pow_succ' Λ (2 * r)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)
  obtain ⟨⟨ht, hs⟩, hb⟩ := h₁ b ε Ω θ (hV.of_le (by exact_mod_cast Nat.le_succ (m + 1))) hr hΩ
    fun i hi => hS i (by omega)
  obtain ⟨⟨hh, hm, hz⟩, hb'⟩ := h₂ b ε Ω θ hV hr hΩ hS
  exact ⟨.of_forall_le ht.contDiffAt fun i hi => (hb i hi).1.trans hle₁,
    fun j => .of_forall_le (hs j).contDiffAt fun i hi => ((hb i hi).2 j).trans hle₁,
    fun j l => .of_forall_le (hh j l).contDiffAt fun i hi => ((hb' i hi).1 j l).trans hle₂,
    fun j => .of_forall_le (hm j).contDiffAt fun i hi => ((hb' i hi).2.1 j).trans hle₂,
    .of_forall_le hz.contDiffAt fun i hi => (hb' i hi).2.2.trans hle₂⟩

end NLW
