module

public import NLW.Acoustic.SeedTaperDeriv
public import NLW.Angular.OutgoingTrace
import NLW.Angular.Potential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow trace of the outgoing waves in the class

Functions of the chart position with uniform bounds of the derivatives, and trigonometric functions
of the integral phases, belong to the class of the layer. So does the slow part of the radial
derivative of the outgoing velocity at `κ = 1` (Section 4.1).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K}

private def planarCLM : Lift →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))

private theorem norm_planarCLM_le : ‖planarCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  exact (norm_snd_le q.1).trans (norm_fst_le q)

/-- Functions of the chart position with uniform bounds of all derivatives. -/
theorem seedTaperClass_planar {h : K → ℝ × ℝ → ℝ} (hs : ∀ k, ContDiff ℝ ∞ (h k)) {B : ℕ → ℝ}
    (hB : ∀ k j y, ‖iteratedFDeriv ℝ j (h k) y‖ ≤ B j) (hB0 : ∀ j, 0 ≤ B j) :
    SeedTaperClass W (fun k q ↦ h k q.1.2) := by
  refine fun n ↦ ⟨⟨fun k ↦ ((hs k).comp planarCLM.contDiff).contDiffOn, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ ↦ rfl⟩, ∑ j ∈ Finset.range (n + 1), B j, Finset.sum_nonneg fun j _ ↦ hB0 j, 0,
      fun k q _ j hj ↦ ?_⟩
  rw [pow_zero, mul_one]
  have h1 : iteratedFDeriv ℝ j (h k ∘ planarCLM) q =
      (iteratedFDeriv ℝ j (h k) (planarCLM q)).compContinuousLinearMap fun _ ↦ planarCLM :=
    planarCLM.iteratedFDeriv_comp_right (hs k) q (by simp)
  change ‖iteratedFDeriv ℝ j (h k ∘ planarCLM) q‖ ≤ _
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) norm_planarCLM_le)).trans ((hB k j _).trans ?_)
  exact Finset.single_le_sum (f := B) (fun k _ ↦ hB0 k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Trigonometric functions of the integral phases. -/
theorem seedTaperClass_cos_sin (u : ℤ × ℤ) (φ₀ : ℝ) :
    SeedTaperClass W (fun _ q ↦ Real.cos (angularPhase u φ₀ q.2)) ∧
      SeedTaperClass W (fun _ q ↦ Real.sin (angularPhase u φ₀ q.2)) := by
  have hsm : ContDiff ℝ ∞ fun q : Lift ↦ angularPhase u φ₀ q.2 :=
    (contDiff_angularPhase u φ₀).comp contDiff_snd
  have hp₁ (s t : ℝ) : angularPhase u φ₀ (s + 2 * Real.pi, t) =
      angularPhase u φ₀ (s, t) + u.1 * (2 * Real.pi) := by
    unfold angularPhase
    ring
  have hp₂ (s t : ℝ) : angularPhase u φ₀ (s, t + 2 * Real.pi) =
      angularPhase u φ₀ (s, t) + u.2 * (2 * Real.pi) := by
    unfold angularPhase
    ring
  have hc : SeedTaperReg W (fun _ q ↦ Real.cos (angularPhase u φ₀ q.2)) :=
    ⟨fun _ ↦ (Real.contDiff_cos.comp hsm).contDiffOn, fun _ _ _ t s ↦ by
      change Real.cos (angularPhase u φ₀ (s + 2 * Real.pi, t)) = _
      rw [hp₁, Real.cos_add_int_mul_two_pi], fun _ _ _ s t ↦ by
      change Real.cos (angularPhase u φ₀ (s, t + 2 * Real.pi)) = _
      rw [hp₂, Real.cos_add_int_mul_two_pi]⟩
  have hs : SeedTaperReg W (fun _ q ↦ Real.sin (angularPhase u φ₀ q.2)) :=
    ⟨fun _ ↦ (Real.contDiff_sin.comp hsm).contDiffOn, fun _ _ _ t s ↦ by
      change Real.sin (angularPhase u φ₀ (s + 2 * Real.pi, t)) = _
      rw [hp₁, Real.sin_add_int_mul_two_pi], fun _ _ _ s t ↦ by
      change Real.sin (angularPhase u φ₀ (s, t + 2 * Real.pi)) = _
      rw [hp₂, Real.sin_add_int_mul_two_pi]⟩
  let ℓ : Lift →L[ℝ] ℝ := ((u.1 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (u.2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  have hℓ (q : Lift) : HasFDerivAt (fun q : Lift ↦ angularPhase u φ₀ q.2) ℓ q :=
    ℓ.hasFDerivAt.add_const φ₀
  have key (n : ℕ) : SeedTaperJets W n (fun (_ : K) (q : Lift) ↦ Real.cos (angularPhase u φ₀ q.2)) ∧
      SeedTaperJets W n (fun (_ : K) (q : Lift) ↦ Real.sin (angularPhase u φ₀ q.2)) := by
    induction n with
    | zero =>
      exact ⟨seedTaperJets_zero_of_abs_le hc zero_le_one 0 fun _ _ _ ↦ by
          rw [pow_zero, mul_one]
          exact Real.abs_cos_le_one _,
        seedTaperJets_zero_of_abs_le hs zero_le_one 0 fun _ _ _ ↦ by
          rw [pow_zero, mul_one]
          exact Real.abs_sin_le_one _⟩
    | succ n ih =>
      have hC (d : Lift) : SeedTaperClass W fun (_ : K) (_ : Lift) ↦ ℓ d :=
        seedTaperClass_const (C := |ℓ d|) fun _ ↦ le_rfl
      constructor
      · refine SeedTaperJets.succ_of_dir (seedTaperJets_zero_of_abs_le hc zero_le_one 0
          fun _ _ _ ↦ by
            rw [pow_zero, mul_one]
            exact Real.abs_cos_le_one _) fun d ↦ (((hC d).neg n).mul ih.2).congr fun k q _ ↦ ?_
        change fderiv ℝ (fun q : Lift ↦ Real.cos (angularPhase u φ₀ q.2)) q d =
          -ℓ d * Real.sin (angularPhase u φ₀ q.2)
        rw [(hℓ q).cos.fderiv]
        change -Real.sin (angularPhase u φ₀ q.2) * ℓ d = _
        ring
      · refine SeedTaperJets.succ_of_dir (seedTaperJets_zero_of_abs_le hs zero_le_one 0
          fun _ _ _ ↦ by
            rw [pow_zero, mul_one]
            exact Real.abs_sin_le_one _) fun d ↦ ((hC d n).mul ih.1).congr fun k q _ ↦ ?_
        change fderiv ℝ (fun q : Lift ↦ Real.sin (angularPhase u φ₀ q.2)) q d =
          ℓ d * Real.cos (angularPhase u φ₀ q.2)
        rw [(hℓ q).sin.fderiv]
        change Real.cos (angularPhase u φ₀ q.2) * ℓ d = _
        ring
  exact ⟨fun n ↦ (key n).1, fun n ↦ (key n).2⟩

/-- The slow trace of the outgoing waves belongs to the class, for envelopes with
uniform bounds of all derivatives. -/
theorem seedTaperClass_slowTrace (N Λ : ℕ) {h : K → ℝ × ℝ → ℝ} (hs : ∀ k, ContDiff ℝ ∞ (h k))
    {B : ℕ → ℝ} (hB : ∀ k j y, ‖iteratedFDeriv ℝ j (h k) y‖ ≤ B j) (hB0 : ∀ j, 0 ≤ B j) :
    SeedTaperClass W (fun k q ↦ qOutSlowTrace N Λ (h k) q.1.2 q.2) := by
  have hC (c : ℝ) : SeedTaperClass W fun (_ : K) (_ : Lift) ↦ c :=
    seedTaperClass_const (C := |c|) fun _ ↦ le_rfl
  have hA : SeedTaperClass W (fun k q ↦ incidentAmplitude N Λ (h k) q.1.2) :=
    ((hC (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ)))).mul (seedTaperClass_planar hs hB hB0)).congr
      fun k q _ ↦ by
        unfold incidentAmplitude
        ring
  have hdA (e : ℝ × ℝ) : SeedTaperClass W
      (fun k q ↦ fderiv ℝ (incidentAmplitude N Λ (h k)) q.1.2 e) := by
    refine (hA.dir ((0, e), 0)).congr fun k q _ ↦ ?_
    have h1 : DifferentiableAt ℝ (incidentAmplitude N Λ (h k)) (planarCLM q) :=
      ((contDiff_const.mul (hs k)).div_const _).differentiable (by simp) _
    exact (DFunLike.congr_fun ((h1.hasFDerivAt.comp q planarCLM.hasFDerivAt).fderiv)
      ((0, e), 0)).symm
  refine SeedTaperClass.sum _ fun i _ ↦ ?_
  have ht := seedTaperClass_cos_sin (W := W) (angularLabel N i) (angularOffset N i)
  have h1 := ((hdA (incidentVelocity N Λ i)).neg.mul ht.1).add
    (((hC (angularRadial N Λ i / angularTemporal N i)).mul hA).mul ht.1)
  exact h1.add ((((hC (angularRadial N Λ i ^ 2 / angularTemporal N i)).mul (hA.mul hA)).mul
    ht.1).mul ht.2) |>.congr fun k q _ ↦ by ring

end NLW
