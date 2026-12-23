module

public import NLW.Acoustic.OuterSlowRetract
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The geometry of a moving graph through the difference to the simple graph

Section 4.1, (4.8), and Section 6.2. For a graph `κ = height (s, θ, y)` let `δ = 1 + ε² c₀ - s -
height`. The speed, the shear and the derivatives of the weight of the moving section are expressed
through the derivatives of `δ` along `∂_s`, the two time angles and the rotations divided by `J`.
The identities are exact and hold at every point for a smooth height. The connection is expressed
through the speed and the shear in `OuterSlowGraphConnection`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Dir" => AcousticPhysicalDirection
local notation "MixedLetter" => AcousticMixedLetter

/-- The difference between the simple graph `κ = 1 + ε² c₀ - s` and the graph `κ = height`. -/
@[expose] def outerSlowDefect (ε c₀ : ℝ) (height : Phys → ℝ) (q : ℝ × E) : ℝ :=
  1 + ε ^ 2 * c₀ - q.1 - height q

theorem contDiff_outerSlowDefect {n : ℕ∞ω} (ε c₀ : ℝ) {height : Phys → ℝ} (hh : ContDiff ℝ n height) :
    ContDiff ℝ n (outerSlowDefect ε c₀ height) := by
  unfold outerSlowDefect
  exact (contDiff_const.sub contDiff_fst).sub hh

/-- The components of the five section vectors along the letters. -/
def outerSlowGen (Ω : Angles) (a : Fin 5) (j : MixedLetter) : ℝ :=
  match j with
  | none => if a = 0 then 1 else 0
  | some (.inl k) => if a = 1 then (if k = 0 then Ω.1 else Ω.2) else 0
  | some (.inr l) => Fin.cases 0 (Fin.cases 0 fun m ↦ if l = m then 1 else 0) a

theorem abs_outerSlowGen_le (Ω : Angles) (a : Fin 5) (j : MixedLetter) :
    |outerSlowGen Ω a j| ≤ 1 + ‖Ω‖ := by
  have h₀ : 0 ≤ ‖Ω‖ := norm_nonneg _
  have h₁ : |Ω.1| ≤ ‖Ω‖ := norm_fst_le Ω
  have h₂ : |Ω.2| ≤ ‖Ω‖ := norm_snd_le Ω
  have h₃ : |(1 : ℝ)| ≤ 1 + ‖Ω‖ := by rw [abs_one]; linarith only [h₀]
  have h₄ : |(0 : ℝ)| ≤ 1 + ‖Ω‖ := by rw [abs_zero]; linarith only [h₀]
  rcases j with _ | k | l
  · change |if a = 0 then (1 : ℝ) else 0| ≤ _
    split_ifs
    exacts [h₃, h₄]
  · change |if a = 1 then (if k = 0 then Ω.1 else Ω.2) else 0| ≤ _
    split_ifs
    exacts [by linarith only [h₁], by linarith only [h₂], h₄]
  · refine Fin.cases h₄ (fun a ↦ Fin.cases h₄ (fun m ↦ ?_) a) a
    change |if l = m then (1 : ℝ) else 0| ≤ _
    split_ifs
    exacts [h₃, h₄]

private theorem generator_one (J : ℝ) (Ω : Angles) (y : Space) :
    acousticPhysicalSectionGenerators J Ω y 1 = (0, Ω, 0) := by rfl

private theorem generator_rotation (J : ℝ) (Ω : Angles) (y : Space) (m : Fin 3) :
    acousticPhysicalSectionGenerators J Ω y m.succ.succ =
      (0, (0, 0), J⁻¹ • acousticOuterRotationVector y m) := by rfl

private theorem gen_one_rotation (Ω : Angles) (l : Fin 3) : outerSlowGen Ω 1 (some (.inr l)) = 0 := by
  rfl

private theorem gen_rotation (Ω : Angles) (m l : Fin 3) :
    outerSlowGen Ω m.succ.succ (some (.inr l)) = if l = m then 1 else 0 := by rfl

private theorem gen_rotation_none (Ω : Angles) (m : Fin 3) : outerSlowGen Ω m.succ.succ none = 0 := by
  exact ite_eq_right (Fin.succ_ne_zero _)

private theorem gen_rotation_torus (Ω : Angles) (m : Fin 3) (k : Fin 2) :
    outerSlowGen Ω m.succ.succ (some (.inl k)) = 0 := by
  refine ite_eq_right fun h ↦ ?_
  have := congrArg Fin.val h
  simp at this

/-- A section vector is the combination of the letters. -/
theorem outerSlow_generator_eq (J : ℝ) (Ω : Angles) (x : Phys) (a : Fin 5) :
    acousticPhysicalSectionGenerators J Ω x.2.2 a =
      ∑ j : MixedLetter, outerSlowGen Ω a j • dampingVelocity J j x := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two]
  refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun m ↦ ?_) a) a
  · have h (l : Fin 3) : outerSlowGen Ω 0 (some (.inr l)) = 0 := rfl
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero]
    simp [acousticPhysicalSectionGenerators, outerSlowGen, dampingVelocity]
  · simp only [show (0 : Fin 4).succ = (1 : Fin 5) from rfl, generator_one, gen_one_rotation, zero_smul,
      Finset.sum_const_zero, add_zero]
    ext <;> simp [outerSlowGen, dampingVelocity, flowVelocity, tracePhaseVelocity]
  · simp only [generator_rotation, gen_rotation, gen_rotation_none, gen_rotation_torus, zero_smul,
      zero_add, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

/-- The derivative of a function along a section vector is a combination of its words. -/
theorem outerSlow_fderiv_generator {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (J : ℝ)
    (Ω : Angles) (f : Phys → W) (x : Phys) (a : Fin 5) :
    fderiv ℝ f x (acousticPhysicalSectionGenerators J Ω x.2.2 a) =
      ∑ j : MixedLetter, outerSlowGen Ω a j • dampingAmbientWord J f [j] x := by
  rw [outerSlow_generator_eq, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _

variable {ε J c₀ : ℝ} {Ω : Angles} {height : Phys → ℝ}

private theorem fderiv_height (hh : ContDiff ℝ ∞ height) (x v : Phys) :
    fderiv ℝ height x v = -v.1 - fderiv ℝ (outerSlowDefect ε c₀ height) x v := by
  have h₁ := (hh.differentiable (by simp) x).hasFDerivAt
  have h₂ : HasFDerivAt (outerSlowDefect ε c₀ height)
      (0 - ContinuousLinearMap.fst ℝ ℝ E - fderiv ℝ height x) x :=
    ((hasFDerivAt_const (1 + ε ^ 2 * c₀) x).sub hasFDerivAt_fst).sub h₁
  rw [h₂.fderiv]
  change _ = -v.1 - ((0 : ℝ) - v.1 - fderiv ℝ height x v)
  ring

/-- The speed of the graph. -/
theorem outerSlow_speed_eq (hh : ContDiff ℝ ∞ height) (x : Phys) :
    acousticPhysicalHeightSpeed .outgoing ε height x =
      1 + dampingAmbientWord J (outerSlowDefect ε c₀ height) [none] x := by
  change -(fderiv ℝ height x (1, (0, 0), 0)) = 1 + fderiv ℝ (outerSlowDefect ε c₀ height) x (1, 0)
  rw [fderiv_height (ε := ε) (c₀ := c₀) hh]
  change -(-(1 : ℝ) - fderiv ℝ (outerSlowDefect ε c₀ height) x (1, 0)) = _
  ring

/-- The shear of the graph. -/
theorem outerSlow_shear_eq (hh : ContDiff ℝ ∞ height) (x : Phys) (k : Fin 4) :
    acousticPhysicalSectionGradient J Ω height x k = ∑ j : MixedLetter,
      -(outerSlowGen Ω k.succ j) * dampingAmbientWord J (outerSlowDefect ε c₀ height) [j] x := by
  have h₀ : (acousticPhysicalSectionGenerators J Ω x.2.2 k.succ).1 = 0 := by
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · rw [show (0 : Fin 4).succ = (1 : Fin 5) from rfl, generator_one]
    · rw [generator_rotation]
  have h : acousticPhysicalSectionGradient J Ω height x k =
      fderiv ℝ height x (acousticPhysicalSectionGenerators J Ω x.2.2 k.succ) := rfl
  rw [h, fderiv_height (ε := ε) (c₀ := c₀) hh, h₀, neg_zero, zero_sub, outerSlow_fderiv_generator,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (neg_mul _ _).symm

private theorem weight_eq (hh : ContDiff ℝ ∞ height) (hε : ε ≠ 0) :
    (fun x ↦ FiniteGraphNormalization.b .outgoing ε (acousticPhysicalHeightSpeed .outgoing ε height x)) =
      fun x ↦ (2 * ε)⁻¹ + (2 * ε)⁻¹ *
        dampingAmbientWord J (outerSlowDefect ε c₀ height) [none] x := by
  funext x
  rw [outerSlow_speed_eq (J := J) (c₀ := c₀) hh]
  simp only [FiniteGraphNormalization.b]
  field_simp

/-- The derivatives of the weight of the graph. -/
theorem outerSlow_weight_fderiv (hh : ContDiff ℝ ∞ height) (hε : ε ≠ 0) (x : Phys) (a : Fin 5) :
    fderiv ℝ (fun x ↦ FiniteGraphNormalization.b .outgoing ε
      (acousticPhysicalHeightSpeed .outgoing ε height x)) x (acousticPhysicalSectionGenerators J Ω x.2.2 a) =
        ∑ j : MixedLetter, (2 * ε)⁻¹ * (outerSlowGen Ω a j *
          dampingAmbientWord J (outerSlowDefect ε c₀ height) [j, none] x) := by
  have hd := ((contDiff_outerExactWord (J := J) (contDiff_outerSlowDefect ε c₀ hh) [none]).differentiable
    (by simp) x).hasFDerivAt
  rw [weight_eq (J := J) (c₀ := c₀) hh hε, ((hd.const_mul (2 * ε)⁻¹).const_add (2 * ε)⁻¹).fderiv]
  change (2 * ε)⁻¹ * fderiv ℝ (dampingAmbientWord J (outerSlowDefect ε c₀ height) [none]) x _ = _
  rw [outerSlow_fderiv_generator, Finset.mul_sum]
  rfl

end NLW
