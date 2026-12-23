module

public import NLW.Angular.LayerCompactAlgebra
public import NLW.Angular.LayerMeanAtZero
public import NLW.Angular.LayerUniform

import NLW.Angular.LayerCompactLeading
import NLW.Angular.LayerCompactMean
import NLW.Angular.LayerCompactRadial
import NLW.Angular.LayerUniformDifferential

/-! # Compact bounds for leading profiles and layer inverses

The mean inverse uses source jets between zero and the evaluation radius.
The left-normalized radial primitive also uses the inward exponential bound
to control its trace at zero uniformly in the left endpoint.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

variable {ι : Type} {a : ι → ℝ} {Γ : ι → ℝ × ℝ → ℝ} {R : ℝ}
variable {f : ∀ i, SlowProfile (a i)}

variable (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {lo hi : ℝ} (hlo : 0 < lo)
variable (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi)
variable {B : ℕ → ℝ} (hB : ∀ k, 1 ≤ k → ∀ i y, ‖iteratedFDeriv ℝ k (Γ i) y‖ ≤ B k)

include hB

/-- The leading velocity has uniform compact radial jet bounds for rates in a
positive box with uniform derivative bounds. -/
theorem layerCompactBound_layerProfileU₀ :
    LayerCompactBound a R (fun i ↦
      layerProfileU₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)) := by
  intro n j
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_jetSeminorm_layerProfileU₀_le_on_Icc Γ hΓ hlo hbox B hB R n j
  exact ⟨C, hC, fun i x hx ↦ hbound i (a i) x hx.1 hx.2⟩

/-- The inward-normalized leading potential has uniform compact radial jet
bounds for rates in a positive box with uniform derivative bounds. -/
theorem layerCompactBound_layerProfileH₀ :
    LayerCompactBound a R (fun i ↦
      layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)) := by
  intro n j
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_jetSeminorm_layerProfileH₀_le_on_Icc Γ hΓ hlo hbox B hB R n j
  exact ⟨C, hC, fun i x hx ↦ hbound i (a i) x hx.1 hx.2⟩

include hlo hbox in
/-- Lifting the rate to the zero mode preserves uniform bounds on compact radial
intervals. The positive box supplies the zeroth-order bound. -/
theorem layerCompactBound_layerProfileGamma :
    LayerCompactBound a R (fun i ↦ layerProfileGamma (a i) (Γ i) (hΓ i)) := by
  intro n j
  cases n with
  | zero =>
    refine ⟨max 0 hi, le_max_left _ _, fun i x _ ↦ ?_⟩
    refine (jetSeminorm_layerProfileGamma_le (hΓ i) 0 j x).trans ?_
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hlo.le.trans (hbox i x.val.2).1)]
    exact (hbox i x.val.2).2.trans (le_max_right _ _)
  | succ n =>
    refine ⟨max 0 (B (n + 1)), le_max_left _ _, fun i x _ ↦ ?_⟩
    exact (jetSeminorm_layerProfileGamma_le (hΓ i) (n + 1) j x).trans
      ((hB (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) i x.val.2).trans (le_max_right _ _))

/-- The radius-zero normalized mean inverse preserves compact radial
bounds for a family with uniformly controlled positive rates. -/
theorem LayerCompactBound.layerProfileLinearInverseAtZero
    (hf : LayerCompactBound a R f) (ha : ∀ i, a i ≤ 0) :
    LayerCompactBound a R (fun i ↦ SlowProfile.layerProfileLinearInverseAtZero
      (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) (ha i) (f i)) := by
  intro n j
  obtain ⟨A, hA, hsource⟩ := hf.uniform n j
  let D := ∑ k ∈ Finset.range (n + 1), |B k|
  have hD (k : ℕ) (hk : k ≤ n) : B k ≤ D :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (B k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨C, hC, hinv⟩ :=
    jetSeminorm_layerProfileLinearInverseAtZero_le_on_Icc (hi := hi) hlo R n D
  refine ⟨C * A, mul_nonneg hC.le hA, fun i x hx ↦ ?_⟩
  exact hinv (Γ i) (hΓ i) (hbox i)
    (fun k hk hkn y ↦ (hB k hk i y).trans (hD k hkn))
    (ha i) (f i) j hA (fun k hk ↦ hsource k hk i) x hx

omit hB

/-- The left-normalized radial primitive preserves compact radial bounds when
the forcing also satisfies a uniform inward exponential-polynomial bound. -/
theorem LayerCompactBound.layerRadialPrimitive
    (hf : LayerCompactBound a R f)
    (hinward : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    (ha : ∀ i, a i ≤ 0) (hR : 0 ≤ R) {G : ℝ} (hG : 0 < G)
    (hrate : ∀ i y, 0 < Γ i y ∧ Γ i y ≤ G) :
    LayerCompactBound a R (fun i ↦ (f i).layerRadialPrimitive) := by
  intro n j
  obtain ⟨C, hC, hbound⟩ := hinward.layerRadialPrimitive_on_nonnegative
    ha hR hG hrate n j (hf.uniform n j)
  exact ⟨C, hC, hbound n le_rfl⟩

end NLW.SlowProfile
