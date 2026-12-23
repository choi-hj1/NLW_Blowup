module

public import NLW.Radial.SmallProductAveraged
public import NLW.Radial.SmallProductTangential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average on the outer interval

Proposition 5.8, step 3 of the proof and Lemma B.1. The average `Π_τ` on the outer interval is the
product of the radial average of width `τ` and a tangential average. Given a tangential average with
`SmallTangentialAverage`, for `|τ| ≤ δ ≤ 1` it satisfies the hypotheses of the estimate for `Π E Π`
on the intervals `[a, b]`, `[a + 2, b + δ]`, `[a + 1, b + δ]` and `[a, b + 2 δ]`, for periodic
functions and for coefficients supported in `x ≥ a + 2`. Its commutator with a radial function
having bounded derivatives, applied to `∂_x u`, is bounded uniformly in `τ`.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The smooth functions supported in `x ≥ x₁`. -/
@[expose] def smallRadialIdeal (x₁ : ℝ) : Ideal Smooth where
  carrier := {u | JoinedRadialSupport (Ici x₁) u}
  add_mem' {u v} hu hv z hz := by
    change (u : Outer → ℝ) z + (v : Outer → ℝ) z = 0
    rw [hu z hz, hv z hz, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' u v hv z hz := by
    change (u : Outer → ℝ) z * (v : Outer → ℝ) z = 0
    rw [hv z hz, mul_zero]

theorem mem_smallRadialIdeal {x₁ : ℝ} {u : Smooth} :
    u ∈ smallRadialIdeal x₁ ↔ JoinedRadialSupport (Ici x₁) u := Iff.rfl

/-- The average on the outer interval: the tangential average `T` followed by
the radial average of width `τ`. -/
@[expose] noncomputable def smallOuterAverage (T : Smooth →ₗ[ℝ] Smooth) (τ : ℝ) :
    Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothAverage joinedRadialUnit τ ∘ₗ T

variable {S : ℝ} {ρ : Cell → ℝ} {hρ : Continuous ρ} {T : Smooth →ₗ[ℝ] Smooth} {C_T : ℝ}
  {d : JoinedOuterCalculus Letters Smooth} {a b δ τ : ℝ}

private theorem letter_apply (hY : ∀ j, ∃ c : Letters → ℝ, ∀ u,
      d.Y j u = ∑ i, c i • joinedSmoothLetter S i u) {P : Smooth → Prop} (h₀ : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v)) (hsmul : ∀ (c : ℝ) u, P u → P (c • u)) {u : Smooth}
    (hu : ∀ i, P (joinedSmoothLetter S i u)) (j : Letters) : P (d.Y j u) := by
  obtain ⟨c, hc⟩ := hY j
  rw [hc]
  exact Finset.sum_induction _ P hadd h₀ fun i _ => hsmul _ _ (hu i)

private theorem radialAverage_le (hτ : |τ| ≤ δ) (a b : ℝ) (u : Smooth) :
    smallSeminorm S a b hρ (joinedSmoothAverage joinedRadialUnit τ u) ≤
      smallKernelConstant * smallSeminorm S (a - δ) (b + δ) hρ u := by
  have h := smallSeminorm_le_of_translates (S := S) hρ (F := joinedSmoothAverage joinedRadialUnit τ u)
    (u := u) (a := a) (b := b) (a' := a - δ) (b' := b + δ) zero_le_one hτ
    (fun z hz hz' => absurd hz hz') (enorm_radialAverage_le τ u)
  rwa [one_mul] at h

private theorem comm_eq (h : SmallTangentialAverage S hρ T C_T) {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t)
    (u : Smooth) :
    joinedSmoothRadialFunction t ht * smallOuterAverage T τ (joinedSmoothRadial u) -
      smallOuterAverage T τ (joinedSmoothRadialFunction t ht * joinedSmoothRadial u) =
    joinedSmoothRadialFunction t ht * joinedSmoothAverage joinedRadialUnit τ
        (joinedSmoothRadial (T u)) -
      joinedSmoothAverage joinedRadialUnit τ
        (joinedSmoothRadialFunction t ht * joinedSmoothRadial (T u)) := by
  rw [smallOuterAverage, LinearMap.comp_apply, LinearMap.comp_apply, h.mul, h.radial]

/-- The functions supported in `x ≥ a + 2` contribute only from there. -/
private theorem support_window {u : Smooth} (hu : u ∈ smallRadialIdeal (a + 2)) (z : Outer)
    (hz : z.1 ∈ Icc (a - δ) (b + δ)) (hz' : z.1 ∉ Icc (a + 2) (b + δ)) : (u : Outer → ℝ) z = 0 :=
  hu z fun h => hz' ⟨h, hz.2⟩

/-- Lemma B.1: given a tangential average, the average on the outer interval commutes with the
derivatives and is bounded for the weighted norms on the enlarged intervals. The letters are
combinations of the torus derivatives and the scaled rotations. -/
theorem smallAverage_outer (h : SmallTangentialAverage S hρ T C_T) (hT : 0 ≤ C_T)
    (hdx : d.dx = joinedSmoothRadial) (hY : ∀ j, ∃ c : Letters → ℝ, ∀ u,
      d.Y j u = ∑ i, c i • joinedSmoothLetter S i u) (hδ : δ ≤ 1)
    (hτ : |τ| ≤ δ) :
    d.SmallAverage (smallOuterAverage T τ) smallPeriodic (smallRadialIdeal (a + 2))
      (smallSeminorm S a b hρ) (smallSeminorm S (a + 2) (b + δ) hρ)
      (smallSeminorm S (a + 1) (b + δ) hρ) (smallSeminorm S a (b + 2 * δ) hρ)
      (smallKernelConstant * C_T) where
  dx_av u := by
    rw [hdx, smallOuterAverage, LinearMap.comp_apply, joinedSmoothRadial_average, h.radial]
    rfl
  Y_av j u := by
    obtain ⟨c, hc⟩ := hY j
    rw [hc, hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smallOuterAverage, LinearMap.comp_apply, joinedSmoothLetter_average, h.letter]
    rfl
  dx_mem u hu := by
    rw [hdx]
    exact radial_mem_smallPeriodic hu
  Y_mem j u hu := letter_apply hY (P := (· ∈ smallPeriodic)) (zero_mem _)
    (fun _ _ h h' => add_mem h h') (fun c _ h => smallPeriodic.smul_mem h c)
    (fun i => letter_mem_smallPeriodic S i hu) j
  av_mem u hu := average_mem_smallPeriodic _ τ (h.periodic u hu)
  dx_ideal u hu := by
    rw [hdx]
    exact JoinedRadialSupport.radial isClosed_Ici hu
  Y_ideal j u hu := letter_apply hY (P := (· ∈ smallRadialIdeal (a + 2))) (zero_mem _)
    (fun _ _ h h' => add_mem h h') (fun c _ h => Submodule.smul_of_tower_mem _ c h)
    (fun i => JoinedRadialSupport.letter isClosed_Ici hu S i) j
  outer_le u hu hI := by
    have h₁ := smallSeminorm_le_of_translates (S := S) hρ
      (F := smallOuterAverage T τ u) (u := T u) (a := a) (b := b) zero_le_one hτ
      (support_window (h.support _ u hI)) (enorm_radialAverage_le τ (T u))
    rw [one_mul] at h₁
    refine h₁.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le _ _ u hu) smallKernelConstant_nonneg
  inner_le u hu := by
    refine (radialAverage_le hτ _ _ (T u)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h.norm_le _ _ u hu).trans ?_) smallKernelConstant_nonneg
    exact mul_le_mul_of_nonneg_left (smallSeminorm_mono hρ (by linarith) (by linarith) u) hT

private theorem comm_le (h : SmallTangentialAverage S hρ T C_T) {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t)
    {B : ℝ} (hB : 0 ≤ B) (hBt : ∀ x, |deriv t x| ≤ B) (hτ : |τ| ≤ δ) {a b a' b' : ℝ} {u : Smooth}
    (hu : u ∈ smallPeriodic)
    (hs : ∀ z : Outer, z.1 ∈ Icc (a - δ) (b + δ) → z.1 ∉ Icc a' b' → (T u : Outer → ℝ) z = 0) :
    smallSeminorm S a b hρ (joinedSmoothRadialFunction t ht *
      smallOuterAverage T τ (joinedSmoothRadial u) - smallOuterAverage T τ
        (joinedSmoothRadialFunction t ht * joinedSmoothRadial u)) ≤
      B * (smallKernelConstant * C_T) * smallSeminorm S a' b' hρ u := by
  rw [comm_eq h ht]
  refine (smallSeminorm_le_of_translates hρ hB hτ hs
    (enorm_radialAverage_comm_le ht hB hBt τ (T u))).trans ?_
  rw [mul_assoc, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.norm_le _ _ u hu)
    smallKernelConstant_nonneg) hB

private theorem radial_radialFunction {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) :
    ∃ ht' : ContDiff ℝ ∞ (deriv t), joinedSmoothRadial (joinedSmoothRadialFunction t ht) =
      joinedSmoothRadialFunction (deriv t) ht' := by
  have ht' : ContDiff ℝ ∞ (deriv t) := by
    have h := (contDiff_infty_iff_deriv.1 ht).2
    exact h
  refine ⟨ht', Subtype.ext <| funext fun z => ?_⟩
  have h := derivationPower_radialFunction_apply t ht 1 z
  rw [iteratedDeriv_one] at h
  exact h

/-- Proposition 5.8, step 3 of the proof: the commutator of the average on the outer interval with a
radial function having three derivatives at most `B`, applied to `∂_x u`, for a given tangential
average. The bound is uniform in the width `τ`. -/
theorem smallAverageComm_outer (h : SmallTangentialAverage S hρ T C_T)
    (hdx : d.dx = joinedSmoothRadial) (hδ : δ ≤ 1) (hτ : |τ| ≤ δ) {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) {B : ℝ} (hB : 0 ≤ B) (h₁ : ∀ x, |deriv t x| ≤ B)
    (h₂ : ∀ x, |deriv (deriv t) x| ≤ B) (h₃ : ∀ x, |deriv (deriv (deriv t)) x| ≤ B) :
    d.SmallAverageComm (smallOuterAverage T τ) smallPeriodic (smallRadialIdeal (a + 2))
      (smallSeminorm S a b hρ) (smallSeminorm S (a + 2) (b + δ) hρ)
      (smallSeminorm S (a + 1) (b + δ) hρ) (smallSeminorm S a (b + 2 * δ) hρ)
      (B * (smallKernelConstant * C_T)) (joinedSmoothRadialFunction t ht) := by
  obtain ⟨ht', he⟩ := radial_radialFunction ht
  obtain ⟨ht'', he'⟩ := radial_radialFunction ht'
  have hinner {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hBs : ∀ x, |deriv s x| ≤ B) (u : Smooth)
      (hu : u ∈ smallPeriodic) : smallSeminorm S (a + 1) (b + δ) hρ (joinedSmoothRadialFunction s hs *
      smallOuterAverage T τ (joinedSmoothRadial u) - smallOuterAverage T τ
        (joinedSmoothRadialFunction s hs * joinedSmoothRadial u)) ≤
      B * (smallKernelConstant * C_T) * smallSeminorm S a (b + 2 * δ) hρ u :=
    comm_le h hs hB hBs hτ hu fun z hz hz' =>
      absurd ⟨by linarith [hz.1], by linarith [hz.2]⟩ hz'
  refine ⟨fun u hu hI => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hdx]
    exact comm_le h ht hB h₁ hτ hu (support_window (h.support _ u hI))
  · rw [hdx]
    exact hinner ht h₁ u hu
  · rw [hdx, he]
    exact hinner ht' h₂ u hu
  · rw [hdx, he, he']
    exact hinner ht'' h₃ u hu

end NLW
