module

public import NLW.Acoustic.SeedTaperInward
import all NLW.Acoustic.SeedTaperFamily
import NLW.Angular.LayerActualMotionJets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first fast coefficient near `κ = 1`

Section 3.4, (3.33). The first fast coefficient `G̃₀` depends on the null height `κ` and on the
independent axial variable `x`. Its derivatives in both variables, evaluated at `κ = 1 + ε x`,
belong to the class of the slices. The derivative in the scaled variable is the axial derivative
plus `ε` times the derivative in `κ`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The point of the independent variables over a point of a slice. -/
@[expose] def axialPoint (k : H.family.ChartIndex) (q : Lift) : InwardTracePoint :=
  ((1 + k.1.eps * q.1.1, q.1.1), (q.1.2, q.2))

/-- Families of functions of the independent variables with uniform bounds of all
derivatives over the slices, periodic in the angles. -/
structure AxialClass (g : H.family.ChartIndex → InwardTracePoint → ℝ) : Prop where
  smooth : ∀ k, ∀ q ∈ H.family.atlas.dom k, ContDiffAt ℝ ∞ (g k) (H.axialPoint k q)
  bound : ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k, ∀ n,
    ‖iteratedFDeriv ℝ n (g k) (H.axialPoint k q)‖ ≤ C n
  period : ∀ k (z : InwardTracePoint) (j : ℤ × ℤ), g k (z + ((0, 0), (0,
    (j.1 * (2 * Real.pi), j.2 * (2 * Real.pi))))) = g k z

/-- The evaluation of a family of functions of the independent variables. -/
@[expose] def axialEval (g : H.family.ChartIndex → InwardTracePoint → ℝ)
    (k : H.family.ChartIndex) (q : Lift) : ℝ := g k (H.axialPoint k q)

/-- A directional derivative of a family of functions of the independent variables. -/
@[expose] def axialDir (e : InwardTracePoint) (g : H.family.ChartIndex → InwardTracePoint → ℝ)
    (k : H.family.ChartIndex) (z : InwardTracePoint) : ℝ := fderiv ℝ (g k) z e

variable {H} {g : H.family.ChartIndex → InwardTracePoint → ℝ}

private theorem axialPoint_eq (k : H.family.ChartIndex) (q : Lift) :
    fastCLM k.1.eps q + ((1, 0), 0) = H.axialPoint k q := fastCLM_add _ _

theorem AxialClass.dir (h : H.AxialClass g) (e : InwardTracePoint) :
    H.AxialClass (H.axialDir e g) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  refine ⟨fun k q hq ↦ ((h.smooth k q hq).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const, ⟨fun n ↦ ‖e‖ * C (n + 1), fun n ↦ mul_nonneg (norm_nonneg _) (hC _),
      fun k q hq n ↦ ?_⟩, fun k z j ↦ ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (g k)) (H.axialPoint k q) :=
      (h.smooth k q hq).fderiv_right (m := ∞) (by simp)
    have h2 : ‖ContinuousLinearMap.apply ℝ ℝ e‖ ≤ ‖e‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ by
        rw [mul_comm]
        exact L.le_opNorm e
    have h3 := (ContinuousLinearMap.apply ℝ ℝ e).norm_iteratedFDeriv_comp_left (n := n) h1
      (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h3
    exact h3.trans (mul_le_mul h2 (hb k q hq (n + 1)) (norm_nonneg _) (norm_nonneg _))
  · let c : InwardTracePoint := ((0, 0), (0, (j.1 * (2 * Real.pi), j.2 * (2 * Real.pi))))
    have h1 : (fun z ↦ g k (z + c)) = g k := funext fun z ↦ h.period k z j
    have h2 : fderiv ℝ (fun z ↦ g k (z + c)) z = fderiv ℝ (g k) (z + c) :=
      fderiv_comp_add_right c
    change fderiv ℝ (g k) (z + c) e = fderiv ℝ (g k) z e
    rw [← h2, h1]

theorem AxialClass.eval (h : H.AxialClass g) :
    SeedTaperClass H.family.atlas.toSeedTaperWindow (H.axialEval g) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  have hper (k : H.family.ChartIndex) (z : ℝ × (ℝ × ℝ)) (s t : ℝ) (j : ℤ × ℤ) :
      H.axialPoint k (z, (s + j.1 * (2 * Real.pi), t + j.2 * (2 * Real.pi))) =
        H.axialPoint k (z, (s, t)) + ((0, 0), (0,
          (j.1 * (2 * Real.pi), j.2 * (2 * Real.pi)))) := by
    refine Prod.ext (Prod.ext (add_zero _).symm (add_zero _).symm) (Prod.ext (add_zero _).symm rfl)
  have hp₁ : ∀ k, ∀ z ∈ H.family.atlas.slab k, ∀ t, Function.Periodic
      (fun s ↦ g k (fastCLM k.1.eps (z, (s, t)) + ((1, 0), 0))) (2 * Real.pi) := by
    intro k z _ t s
    have h1 := h.period k (H.axialPoint k (z, (s, t))) (1, 0)
    rw [← hper] at h1
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
    beta_reduce
    rw [axialPoint_eq, axialPoint_eq]
    exact h1
  have hp₂ : ∀ k, ∀ z ∈ H.family.atlas.slab k, ∀ s, Function.Periodic
      (fun t ↦ g k (fastCLM k.1.eps (z, (s, t)) + ((1, 0), 0))) (2 * Real.pi) := by
    intro k z _ s t
    have h1 := h.period k (H.axialPoint k (z, (s, t))) (0, 1)
    rw [← hper] at h1
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
    beta_reduce
    rw [axialPoint_eq, axialPoint_eq]
    exact h1
  have h1 := seedTaperClass_of_affine (W := H.family.atlas.toSeedTaperWindow)
    (fun k : H.family.ChartIndex ↦ fastCLM k.1.eps)
    (fun k ↦ norm_fastCLM_le k.1.eps_pos.le (H.scales k.1).eps_le_one)
    (fun _ ↦ ((1, 0), 0)) (f := g)
    (fun k q hq ↦ by rw [axialPoint_eq]; exact h.smooth k q hq) hC
    (fun k q hq ↦ by rw [axialPoint_eq]; exact hb k q hq) hp₁ hp₂
  exact h1.congr fun k q _ ↦ congrArg (g k) (axialPoint_eq k q).symm

/-- The derivative in the scaled variable. -/
theorem AxialClass.dir_eval (h : H.AxialClass g) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : seedTaperDir ((1, 0), 0) (H.axialEval g) k q =
      H.axialEval (H.axialDir ((0, 1), 0) g) k q +
        k.1.eps * H.axialEval (H.axialDir ((1, 0), 0) g) k q := by
  have h1 : HasFDerivAt (fun p ↦ fastCLM k.1.eps p + ((1, 0), 0)) (fastCLM k.1.eps) q :=
    (fastCLM k.1.eps).hasFDerivAt.add_const _
  have h2 : HasFDerivAt (g k) (fderiv ℝ (g k) (H.axialPoint k q))
      (fastCLM k.1.eps q + ((1, 0), 0)) := by
    rw [axialPoint_eq]
    exact ((h.smooth k q hq).differentiableAt (by simp)).hasFDerivAt
  have h3 : H.axialEval g k = g k ∘ fun p ↦ fastCLM k.1.eps p + ((1, 0), 0) :=
    funext fun p ↦ congrArg (g k) (axialPoint_eq k p).symm
  have h4 : fastCLM k.1.eps ((1, 0), 0) = ((0, 1), 0) + k.1.eps • ((1, 0), 0) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact (zero_add _).symm
    · change (1 : ℝ) = 1 + k.1.eps * 0
      rw [mul_zero, add_zero]
    · change (0 : InwardTraceParameters) = 0 + k.1.eps • 0
      rw [smul_zero, add_zero]
  change fderiv ℝ (H.axialEval g k) q ((1, 0), 0) = _
  rw [h3, (h2.comp q h1).fderiv]
  change fderiv ℝ (g k) (H.axialPoint k q) (fastCLM k.1.eps ((1, 0), 0)) = _
  rw [h4, map_add, map_smul]
  rfl

variable (H)

/-- The first fast coefficient of the packets as a function of the independent
variables. -/
@[expose] def axialFirst : H.family.ChartIndex → InwardTracePoint → ℝ
  | ⟨u, .inl k⟩ => fun z ↦
      fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k 0 z
  | ⟨_, .inr _⟩ => fun _ ↦ 0

private theorem fastFun_zero (k : H.family.ChartIndex) : H.fastFun 0 k = H.axialFirst k := by
  obtain ⟨u, k | e⟩ := k
  · funext z
    change u.eps ^ (0 - 1) * _ = _
    rw [Nat.zero_sub, pow_zero, one_mul]
    rfl
  · rfl

/-- (3.30) for `G̃₀`, in the independent variables. -/
theorem axialFirst_class : H.AxialClass H.axialFirst := by
  obtain ⟨C, hC, hb⟩ := H.exists_fastFun_bound (m := 0) (Nat.zero_le _)
  refine ⟨fun k q hq ↦ ?_, ⟨C, hC, fun k q hq n ↦ ?_⟩, fun k z j ↦ ?_⟩
  · have h1 := (hb k q hq).1
    rwa [axialPoint_eq, H.fastFun_zero] at h1
  · have h1 := (hb k q hq).2 n
    rwa [axialPoint_eq, H.fastFun_zero] at h1
  · obtain ⟨u, k | e⟩ := k
    · have h1 := latticeReconstruct_add_period (incidentLabels hN hΛ).d
        (((H.stage u r).fast () k 0).representative (z.1.1, z.2.1)) z.2.2 z.1.2 j
      have h2 : z + ((0, 0), (0, (j.1 * (2 * Real.pi), j.2 * (2 * Real.pi)))) =
          ((z.1.1, z.1.2), (z.2.1, (z.2.2.1 + j.1 * (2 * Real.pi),
            z.2.2.2 + j.2 * (2 * Real.pi)))) :=
        Prod.ext (Prod.ext (add_zero _) (add_zero _)) (Prod.ext (add_zero _) rfl)
      rw [h2]
      exact congrArg Complex.re h1
    · rfl

theorem axialEval_first (k : H.family.ChartIndex) (q : Lift) :
    H.axialEval H.axialFirst k q = H.family.onPackets (H.fastPart 0) k q := by
  obtain ⟨u, k | e⟩ := k <;> rfl

end SeedTaperHistory

end NLW
