module

public import NLW.Acoustic.VanishCloseLowActualLocalize
public import NLW.Acoustic.VanishCloseLowActualPosition

import NLW.Acoustic.VanishCloseLowPreCommutator
import NLW.Acoustic.VanishCloseLowPreLocal
import Mathlib.Tactic.NormNum

/-! # Localization of the position component by a Schwartz cutoff

Step 2 of the proof of Lemma 8.11. If the displacements are supported in the closed ball of radius
`outer`, every Schwartz function which is one on the ball fixes the position components `Op(λ) w` up
to an error which tends to zero.

* `tendsto_lowActual_cut_position`: the statement for the sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile
local notation "Cut" => lowPreCut

variable {K : Set Space} {y₀ : Space} {κ D N : ℝ}

/-- Step 2 of the proof of Lemma 8.11: the localization of the position components for displacements
with support in the closed ball of radius `outer`, bounded bracket norms and `L²` norms `ε n → 0`.
-/
theorem tendsto_lowActual_cut_position {outer : ℝ} (hO : 0 < outer) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hκ : 0 < κ) {A : ℕ → ℝ → Space → Mat} {w : ℕ → CT → ℂ} {ε : ℕ → ℝ}
    (hA : ∀ n, VanishCloseLowActualField K y₀ D (A n))
    (hE : ∀ n t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A n t y v⟫_ℝ) (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hc : ∀ n, HasCompactSupport (w n)) (hN : ∀ n, Le 1 (𝓟 (w n)) N)
    (hwε : ∀ n, Le 0 (𝓟 (w n)) (ε n)) (hε : Tendsto ε atTop (𝓝 0))
    (hsupp : ∀ n, ∀ x ∈ tsupport (w n), WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) outer)
    (k : 𝓢(Space, ℂ)) (hk : ∀ x ∈ ball (0 : Space) outer, k x = 1) :
    let X := fun n ↦ vanishCloseLowTwoPi (vanishCloseLowActualPosition y₀ (A n) (w n))
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1) (X n) - X n) 2 MFT) atTop (𝓝 0) := by
  intro X
  have hw₀ (u : FT → ℂ) : spatialFourierWeight 0 u = u := by
    funext x
    simp only [spatialFourierWeight, Real.rpow_zero, one_smul]
  have hk' (y : Space) (hy : y ∈ closedBall (0 : Space) outer) : k y = 1 := by
    rw [← closure_ball (0 : Space) hO.ne'] at hy
    exact closure_minimal (t := {y | k y = 1}) (fun x hx ↦ hk x hx)
      (isClosed_eq k.continuous continuous_const) hy
  obtain ⟨M, hM, hs⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨C, hC, h₁⟩ := exists_lowActual_cut_commutator_le k hK hy₀ (j := 1) hM (by norm_num)
  refine squeeze_zero (fun n ↦ lpNorm_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hε.const_mul C)
  let y := vanishCloseLowActualPosition y₀ (A n) (w n)
  have h₂ : Le 0 (fun x ↦ Cut (lowPreRadianCut k) y x - y x) (C * ε n) := by
    have h₀ : Le (1 - 1) (𝓟 (w n)) (ε n) := by
      rw [sub_self]
      exact hwε n
    have h := h₁ (hs (hA n) (hE n)) (hN n) h₀
    rwa [lowPreCut_physicalCarrierAngularProfile (hw n) (hc n)
      fun y hy ↦ hk' _ (hsupp n y (subset_tsupport _ hy))] at h
  have h₃ := h₂.memLp
  have h₄ := h₂.le
  rw [hw₀] at h₃ h₄
  have h₅ : timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
      (vanishCloseLowTwoPi y) - vanishCloseLowTwoPi y =
        vanishCloseLowTwoPi fun x ↦ Cut (lowPreRadianCut k) y x - y x := by
    have h₆ : timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
      (vanishCloseLowTwoPi y) = _ := lowPreCut_vanishCloseLowTwoPi k y
    rw [h₆]
    funext x
    simp only [Pi.sub_apply, vanishCloseLowTwoPi, smul_sub]
  change lpNorm (timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ 𝓕 (k : Space → ℂ) w.2.1)
    (vanishCloseLowTwoPi y) - vanishCloseLowTwoPi y) 2 MFT ≤ C * ε n
  rw [h₅, (memLp_vanishCloseLowTwoPi h₃).2]
  exact h₄

end NLW
