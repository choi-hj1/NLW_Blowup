module

public import NLW.Acoustic.SeedTrialOpMild
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of variables on the outer interval as smooth functions

(5.2) and (5.4), for Lemma 6.2. The derivative of the phase, the logarithmic derivative of the
amplitude and the reciprocal of the amplitude, cut off to `0.8 < κ < 1.2 K`, are smooth functions of
`x`. The first two are of size `α`, up to a power of `ε⁻¹`, and the last is bounded by one for `κ ≤
K`, with polynomially bounded derivatives. These statements use `SeedTrialOpFarAll`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The conditions hold on the whole interval `3 / 4 < κ < 1.5 K`. -/
@[expose] def SeedTrialOpFarAll (M : ℕ) (q : JoinedParams) : Prop :=
  ∀ x : ℝ, 3 / 4 < 1 + q.ε * x → 1 + q.ε * x < 3 / 2 * q.K → SeedTrialOpFar M q x

/-- A point with `3 / 4 < κ ≤ K`, under the conditions on the whole interval. -/
structure SeedTrialOpFarIn (M : ℕ) (q : JoinedParams) (x : ℝ) : Prop where
  all : SeedTrialOpFarAll M q
  lower : 3 / 4 < 1 + q.ε * x
  upper : 1 + q.ε * x ≤ q.K

theorem SeedTrialOpFarIn.far {M : ℕ} {q : JoinedParams} {x : ℝ} (h : SeedTrialOpFarIn M q x) :
    SeedTrialOpFar M q x :=
  h.all x h.lower (h.upper.trans_lt (by linarith only [q.K_pos]))

/-- The cutoff to `0.8 < κ < 1.2 K`. -/
@[expose] noncomputable def seedTrialOpFarCut (q : JoinedParams) (x : ℝ) : ℝ :=
  Real.smoothTransition (20 * (1 + q.ε * x) - 16) *
    Real.smoothTransition (6 - 5 * ((1 + q.ε * x) / q.K))

theorem contDiff_seedTrialOpFarCut (q : JoinedParams) : ContDiff ℝ ∞ (seedTrialOpFarCut q) := by
  unfold seedTrialOpFarCut
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem seedTrialOpFarCut_mem (q : JoinedParams) (x : ℝ) : seedTrialOpFarCut q x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem seedTrialOpFarCut_eq_one {q : JoinedParams} {x : ℝ} (h₁ : 17 / 20 ≤ 1 + q.ε * x)
    (h₂ : 1 + q.ε * x ≤ q.K) : seedTrialOpFarCut q x = 1 := by
  have h₃ : (1 + q.ε * x) / q.K ≤ 1 := (div_le_one q.K_pos).2 h₂
  rw [seedTrialOpFarCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem cut_eq_zero {q : JoinedParams} {x : ℝ}
    (h : 1 + q.ε * x ≤ 4 / 5 ∨ 6 / 5 * q.K ≤ 1 + q.ε * x) : seedTrialOpFarCut q x = 0 := by
  rcases h with h | h
  · rw [seedTrialOpFarCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have h₃ : 6 / 5 ≤ (1 + q.ε * x) / q.K := (le_div_iff₀ q.K_pos).2 h
    rw [seedTrialOpFarCut, Real.smoothTransition.zero_of_nonpos (x := 6 - 5 * _) (by linarith),
      mul_zero]

/-- The product of the cutoff with a function which is smooth on the interval. -/
theorem contDiff_seedTrialOpFarCut_mul {M n : ℕ} {f : JoinedParams → ℝ → ℝ}
    (hf : JoinedLinearOrderPoly n (SeedTrialOpFar M) f) {q : JoinedParams}
    (hq : SeedTrialOpFarAll M q) : ContDiff ℝ ∞ fun x => seedTrialOpFarCut q x * f q x := by
  obtain ⟨c, hc⟩ := hf
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have hcont : ContinuousAt (fun x : ℝ => 1 + q.ε * x) x := by fun_prop
  have hK := q.K_pos
  by_cases h₁ : 1 + q.ε * x < 4 / 5
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (gt_mem_nhds h₁)] with y hy
    rw [cut_eq_zero (Or.inl hy.le), zero_mul]
  by_cases h₂ : 6 / 5 * q.K < 1 + q.ε * x
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (lt_mem_nhds h₂)] with y hy
    rw [cut_eq_zero (Or.inr (le_of_lt hy)), zero_mul]
  · exact (contDiff_seedTrialOpFarCut q).contDiffAt.mul
      (hc q x (hq x (by linarith) (by linarith))).smooth

private theorem two_le {k : ℕ} : ∀ q x, SeedTrialOpFar k q x → 2 ≤ q.ε⁻¹ :=
  fun _ _ h => h.two_le_inv

/-- The cutoff has polynomially bounded derivatives. -/
theorem seedTrialOpFarPoly_cut (n k : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFar k) seedTrialOpFarCut := by
  obtain ⟨D, -, hD⟩ := exists_smoothTransition_affine_jetLe n
  obtain ⟨N, hN⟩ := exists_nat_ge (20 ^ n * D)
  have hle (q : JoinedParams) (x : ℝ) (h : SeedTrialOpFar k q x) : 20 ^ n * D ≤ q.ε⁻¹ ^ N := by
    have h₁ : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    exact hN.trans (h₁.trans (pow_le_pow_left₀ zero_le_two h.two_le_inv N))
  have h₁ : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      Real.smoothTransition (20 * q.ε * x + 4) := ⟨N, fun q x h => (hD _ _ x 20 (by
    rw [abs_of_pos (mul_pos (by norm_num) q.eps_pos)]
    linarith only [q.eps_lt_one]) (by norm_num)).mono (hle q x h)⟩
  have h₂ : JoinedLinearOrderPoly n (SeedTrialOpFar k) fun q x =>
      Real.smoothTransition (-(5 * (q.ε / q.K)) * x + (6 - 5 / q.K)) :=
    ⟨N, fun q x h => (hD _ _ x 20 (by
      have h₃ := h.range.four_le_K
      rw [abs_neg, abs_of_pos (mul_pos (by norm_num) (div_pos q.eps_pos q.K_pos)), ← mul_div_assoc,
        div_le_iff₀ q.K_pos]
      linarith only [h₃, q.eps_lt_one]) (by norm_num)).mono (hle q x h)⟩
  refine (h₁.mul two_le h₂).congr fun q x _ => Eventually.of_forall fun y => ?_
  change Real.smoothTransition _ * Real.smoothTransition _ = _
  congr 2 <;> ring

/-- The derivative of the phase in the units of `∂_Ω`, cut off. -/
@[expose] noncomputable def seedTrialOpTurnField (q : JoinedParams) : Smooth :=
  q.α • seedTrialOpRadialOf fun x => seedTrialOpFarCut q x * seedTrialOpFarTurn q x

/-- The logarithmic derivative of the amplitude, cut off. -/
@[expose] noncomputable def seedTrialOpGrowthField (q : JoinedParams) : Smooth :=
  -(q.α • seedTrialOpRadialOf fun x => seedTrialOpFarCut q x * seedTrialOpFarGrowth q x)

/-- The reciprocal of the amplitude, one at the interface. -/
@[expose] noncomputable def seedTrialOpFarDamp (q : JoinedParams) (x : ℝ) : ℝ :=
  Real.exp (∫ s in q.right..x, q.α * (seedTrialOpFarCut q s * seedTrialOpFarGrowth q s))

/-- The reciprocal of the amplitude as a function of the outer variables. -/
@[expose] noncomputable def seedTrialOpDampField (q : JoinedParams) : Smooth :=
  seedTrialOpRadialOf (seedTrialOpFarDamp q)

section Damp

variable {M : ℕ} {q : JoinedParams} (hq : SeedTrialOpFarAll (M + 1) q)

include hq

theorem contDiff_seedTrialOpFarTurn :
    ContDiff ℝ ∞ fun x => seedTrialOpFarCut q x * seedTrialOpFarTurn q x :=
  contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_turn M) hq

theorem contDiff_seedTrialOpFarGrowth :
    ContDiff ℝ ∞ fun x => seedTrialOpFarCut q x * seedTrialOpFarGrowth q x :=
  contDiff_seedTrialOpFarCut_mul (seedTrialOpFarPoly_growth M) hq

theorem hasDerivAt_seedTrialOpFarDamp (x : ℝ) : HasDerivAt (seedTrialOpFarDamp q)
    (q.α * (seedTrialOpFarCut q x * seedTrialOpFarGrowth q x) * seedTrialOpFarDamp q x) x := by
  have hc : Continuous fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarGrowth q x) :=
    continuous_const.mul (contDiff_seedTrialOpFarGrowth hq).continuous
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable q.right x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp
  exact h.congr_deriv (mul_comm _ _)

theorem contDiff_seedTrialOpFarDamp : ContDiff ℝ ∞ (seedTrialOpFarDamp q) := by
  refine Real.contDiff_exp.comp (contDiff_infty_iff_deriv.2 ?_)
  have hc : Continuous fun x => q.α * (seedTrialOpFarCut q x * seedTrialOpFarGrowth q x) :=
    continuous_const.mul (contDiff_seedTrialOpFarGrowth hq).continuous
  have h (x : ℝ) := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable q.right x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rw [show deriv (fun x => ∫ s in q.right..x, q.α * (seedTrialOpFarCut q s *
    seedTrialOpFarGrowth q s)) = _ from funext fun x => (h x).deriv]
  exact contDiff_const.mul (contDiff_seedTrialOpFarGrowth hq)

theorem seedTrialOpFarDamp_mem {x : ℝ} (hx : 1 + q.ε * x ≤ q.K) :
    0 < seedTrialOpFarDamp q x ∧ seedTrialOpFarDamp q x ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
  have hx' : x ≤ q.right := by
    rw [JoinedParams.right, le_div_iff₀ q.eps_pos]
    linarith only [hx]
  rw [intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg hx' fun s _ => mul_nonneg q.alpha_pos.le ?_
  by_cases h₁ : 1 + q.ε * s ≤ 4 / 5
  · rw [cut_eq_zero (Or.inl h₁), zero_mul]
  by_cases h₂ : 6 / 5 * q.K ≤ 1 + q.ε * s
  · rw [cut_eq_zero (Or.inr h₂), zero_mul]
  · have hK := q.K_pos
    exact mul_nonneg (seedTrialOpFarCut_mem q s).1
      (hq s (by linarith) (by linarith)).growth_nonneg

end Damp

/-- The reciprocal of the amplitude has polynomially bounded derivatives for `κ ≤ K`. -/
theorem seedTrialOpFarPoly_damp (n : ℕ) :
    JoinedLinearOrderPoly n (SeedTrialOpFarIn (n + 1)) seedTrialOpFarDamp := by
  have h₂ : ∀ q x, SeedTrialOpFarIn (n + 1) q x → 2 ≤ q.ε⁻¹ := fun _ _ h => h.far.two_le_inv
  have h : JoinedLinearOrderPoly n (SeedTrialOpFarIn (n + 1)) fun q x =>
      q.α * (seedTrialOpFarCut q x * seedTrialOpFarGrowth q x) :=
    ((JoinedLinearOrderPoly.const (c := fun q => q.α) (a := 0) fun q x _ => by
      rw [pow_zero, abs_of_pos q.alpha_pos]
      linarith only [q.alpha_lt]).mul two_le ((seedTrialOpFarPoly_cut n (n + 1)).mul two_le
        (seedTrialOpFarPoly_growth n))).mono fun _ _ h => h.far
  refine h.of_deriv_eq_mul h₂ (b := 0) (fun q x hx => (contDiff_seedTrialOpFarDamp hx.all).contDiffAt)
    (fun q x hx => Eventually.of_forall fun y => (hasDerivAt_seedTrialOpFarDamp hx.all y).deriv)
      fun q x hx => ?_
  have h₁ := seedTrialOpFarDamp_mem hx.all hx.upper
  rw [abs_of_pos h₁.1, pow_zero]
  exact h₁.2

section Mild

variable {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
  (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z)
  (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1) q z.1)

include hP hF

private theorem mild_of_poly {f : JoinedParams → ℝ → ℝ}
    (hf : JoinedLinearOrderPoly N (SeedTrialOpFar (N + 1)) f) :
    SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ =>
      seedTrialOpRadialOf fun x => seedTrialOpFarCut q x * f q x :=
  .radial hP (fun q x z hz => contDiff_seedTrialOpFarCut_mul hf (hF q x z hz).all) hF
    (((seedTrialOpFarPoly_cut N (N + 1)).mul two_le hf).mono fun _ _ h => h.far)

/-- The derivative of the phase is of size `α`, with a polynomial loss. -/
theorem seedTrialOpMild_turn : SeedTrialOpMild P N (fun q _ _ => q.α) fun q _ =>
    seedTrialOpTurnField q :=
  (mild_of_poly hP hF (seedTrialOpFarPoly_turn N)).alpha_smul

/-- The logarithmic derivative of the amplitude is of size `α`, with a polynomial loss. -/
theorem seedTrialOpMild_growth : SeedTrialOpMild P N (fun q _ _ => q.α) fun q _ =>
    seedTrialOpGrowthField q :=
  .neg hP (mild_of_poly hP hF (seedTrialOpFarPoly_growth N)).alpha_smul

/-- The reciprocal of the amplitude is polynomially bounded. -/
theorem seedTrialOpMild_damp : SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ =>
    seedTrialOpDampField q :=
  .radial hP (fun q x z hz => contDiff_seedTrialOpFarDamp (hF q x z hz).all) hF
    (seedTrialOpFarPoly_damp N)

end Mild

end NLW
