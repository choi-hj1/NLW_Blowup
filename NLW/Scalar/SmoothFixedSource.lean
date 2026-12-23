module

public import NLW.Scalar.SmoothSchedule
public import NLW.Scalar.SourceContraction

import NLW.Scalar.GapSubsequence
import Mathlib.Tactic.NormNum

/-! # The fixed source for a smooth threshold schedule

The transition delays and the frequency subsequence are chosen before the
residual, coefficient and field estimates are used. The decoded equation uses
the threshold-count Fourier weight and the locally finite smooth exponent.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

variable {h δ : ℝ}

local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "μ[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "H" => (sourceScheduleScale h δ)
local notation "γ" => (100 * δ)

/-- Given gap centers tending to infinity, choose the paper's separated frequency subsequence, then
construct the smooth transitions for any prescribed stagewise delay, scale and curvature bounds. The
residual and coefficient slice estimates and the real-linear field estimates for these weights then
give a unique source in the coordinate unit ball on every sufficiently late tail. -/
theorem exists_smooth_schedule_eventually_existsUnique_sourceDecode_fixedPoint
    {p : ℕ} {C : ℝ} {centers : ℕ → ℝ} (hcenters : Tendsto centers atTop atTop)
    (hp : 1 ≤ p) (hC : 1 ≤ C) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ index : ℕ → ℕ,
      let K := centers ∘ index
      StrictMono index ∧ StrictMono K ∧ Tendsto K atTop atTop ∧
      100 * C < K 0 ∧ (∀ i, 0 < K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      ∀ (threshold b τ : ℕ → ℝ), (∀ i, 0 < threshold i) → (∀ i, 0 < τ i) →
      ∃ t A : ℕ → ℝ,
      (∀ i, 0 < t i) ∧ (∀ i, 0 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, b i ≤ A i - Real.sqrt (A i)) ∧
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ) ∧ H a < threshold i ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i) ∧
      let weight := fun (s : ℝ) (z : ℝ × Space) ↦ Real.exp
        (smoothLevel γ (δ / 32) A t
          ({i | s * K i ≤ H z.1 * japaneseBracket z.2} : Set ℕ).ncard z.1)
      let W := weight C⁻¹
      let f := smoothLevelLimit γ (δ / 32) A t
      let U := fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x)
      let V := fun a (x : Space) ↦ weight (4 * C) (a, x) * d4 (H a) (japaneseBracket x)
      ∀ (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ a, E[a] → ℝ → Space → ℂ)
        {a₀ D D_R Cq : ℝ},
        0 ≤ a₀ → 0 ≤ D → 0 ≤ D_R → 0 ≤ Cq →
        Measurable R →
        (∀ᵐ a ∂μ[a₀],
          let r := fun x : Space ↦ U a x • R (a, x)
          MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (γ * a) * H a ^ 180) →
        (∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l))) →
        (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[a₀],
          Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
            lpNorm (c l a) 1 volume ≤ D ∧
            lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (γ * a)) →
        (∀ a ≥ a₀, ∀ u, Measurable (Function.uncurry (q a u))) →
        (∀ a ≥ a₀, ∀ u v,
          Function.uncurry (q a (u + v)) =ᵐ[sourceTailMeasure a]
            Function.uncurry (q a u) + Function.uncurry (q a v)) →
        (∀ a ≥ a₀, ∀ (r : ℝ) u,
          Function.uncurry (q a (r • u)) =ᵐ[sourceTailMeasure a]
            r • Function.uncurry (q a u)) →
        (∀ a ≥ a₀, ∀ u, ∀ᵐ s ∂μ[a],
          Integrable (q a u s) ∧ MemLp (fun x ↦ V s x • q a u s x) 2 volume ∧
            Real.exp (γ * s) * H s ^ (20 : ℕ) * lpNorm (q a u s) 1 volume ≤ Cq * ‖u‖) →
        (∀ a ≥ a₀, ∀ u,
          let mass := fun s ↦ Real.exp (γ * s) * H s ^ (20 : ℕ) * lpNorm (q a u s) 1 volume
          let weighted := fun s ↦ lpNorm (fun x ↦ V s x • q a u s x) 2 volume
          MemLp mass 2 (μ[a]) ∧ MemLp weighted 2 (μ[a]) ∧
            lpNorm mass 2 (μ[a]) ≤ Cq * ‖u‖ ∧ lpNorm weighted 2 (μ[a]) ≤ Cq * ‖u‖) →
        ∀ᶠ a in atTop, ∃! F : E[a], ‖F‖ ≤ 1 ∧ ∀ᵐ z ∂sourceTailMeasure a,
          sourceDecode H f W F z = R z -
            ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q a) (fun _ : Fin l ↦ F) z := by
  have hpReal : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hfactor : (1 : ℝ) ≤ 10 ^ 5 * (p : ℝ) * C ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hpReal) (one_le_pow₀ hC)
  obtain ⟨index, hindex, hKmono, hKlim, hKfirst, hK, hKgap⟩ :=
    exists_geometrically_separated_subsequence hcenters (100 * C) _ hfactor
  let K := centers ∘ index
  refine ⟨index, hindex, hKmono, hKlim, hKfirst, hK, hKgap, ?_⟩
  intro threshold b τ hthreshold hτ
  obtain ⟨t, A, ht, hA, hAmono, hAlim, hleft, htimeGap, hb, _, hcurv, hstage⟩ :=
    exists_smooth_schedule_delays γ K threshold b τ hh hδ (fun i ↦ (hK i).le) hthreshold hτ
  refine ⟨t, A, ht, hA, hAmono, hAlim, hleft, htimeGap, hb, hcurv, hstage, ?_⟩
  intro weight W f U V c R q a₀ D D_R Cq ha₀ hD hDR hCq hR hRslice hc hcoeff
    hq hqAdd hqSmul hfieldSlice hfieldTime
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hleft
  let Δ := smoothStageIncrement A t δ
  let base := fun a : ℝ ↦ γ * a
  have hweight (s : ℝ) (hs : 0 < s) (z : ℝ × Space) :
      thresholdWeight (levels z.1) K (fun i ↦ Δ i z.1) (base z.1) s
        (H z.1) (japaneseBracket z.2) = weight s z :=
    thresholdWeight_smooth_eq_exp_level_of_count ht hleft hKmono.monotone hKlim hs
      γ δ z.1 (H z.1) (japaneseBracket z.2)
  have hW : sourcePlusWeight levels K Δ base H C = W :=
    funext (hweight C⁻¹ (inv_pos.mpr (zero_lt_one.trans_le hC)))
  have hU : (fun s (x : Space) ↦
      sourcePlusWeight levels K Δ base H C (s, x) * d4 (H s) (japaneseBracket x)) = U := by
    rw [hW]
  have hV : (fun s (x : Space) ↦
      thresholdWeightOut (levels s) K (fun i ↦ Δ i s) (base s) C (H s)
        (japaneseBracket x) * thresholdD4 (H s) (japaneseBracket x)) = V := by
    funext s x
    exact congrArg (fun w : ℝ ↦ w * d4 (H s) (japaneseBracket x))
      (hweight (4 * C) (mul_pos (by norm_num) (zero_lt_one.trans_le hC)) (s, x))
  have hf : sourceFullExponent levels Δ base = f :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hleft γ δ)
  have hactive := measurable_smoothStageIncrement_active ht hleft δ
  have hΔ : ∀ᵐ a ∂μ[a₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := a₀))] with a ha
    exact fun i _ ↦ smoothStageIncrement_nonneg_le (ht i) (hA i).le hδ.le
      (ha₀.trans (show a₀ < a from ha).le)
  have hcap : ∀ᵐ a ∂μ[a₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ) :=
    Eventually.of_forall fun a i hi ↦ (hstage i a (mem_sourceActiveLevels.mp hi)).1
  rw [← hf, ← hW]
  rw [← hU] at hRslice hcoeff
  rw [← hV] at hfieldSlice hfieldTime
  exact eventually_existsUnique_sourceDecode_nonproduct_fixedPoint c R q hh hh₁ hδ ha₀
    hC hD hDR hCq (fun i ↦ (hK i).le) hKgap hactive hΔ hcap hR hRslice hc hcoeff
      hq hqAdd hqSmul hfieldSlice hfieldTime

end NLW
