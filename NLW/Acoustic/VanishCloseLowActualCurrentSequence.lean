module

public import NLW.Acoustic.VanishCloseLowActualBasicData
public import NLW.Acoustic.VanishCloseLowActualCurrentField

import NLW.Acoustic.VanishCloseLowActualCurrentIdentity
import NLW.Acoustic.VanishCloseLowActualMember
import NLW.Oscillator.Existence
import all NLW.Acoustic.VanishCloseLowActualBasicData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut velocities of a sequence of displacements

Lemma 8.2, and step 4 of the proof of Lemma 8.11. For a sequence of displacements with bounded
bracket norms, `L²` norms tending to zero and small residuals, the velocities, cut off at
frequencies `H ⟨ξ⟩ ≥ η`, are bounded in `L²` and tend to zero in the weight of order minus one.

* `VanishCloseLowActualDisplacements.exists_velocity`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ C₁ η : ℝ} {p : ℕ} {P g χ : ℝ → ℝ}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
  {ε : ℕ → ℝ}

/-- The transports, multiplied by the saturating factor, are bounded in `L²` along the sequence. -/
private theorem exists_saturated_le (hK : IsCompact K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (hδ : 0 ≤ δ)
    (Q : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      MemLp (vanishCloseLowActualSaturated (carrierScale (h k) δ) (B k) (w k)) 2 volume ∧
        lpNorm (vanishCloseLowActualSaturated (carrierScale (h k) δ) (B k) (w k)) 2 volume ≤ C := by
  have hD : 0 ≤ D := (norm_nonneg _).trans ((Q.geometry 0).metric.jets 0 0 (by norm_num) 0)
  have hC₁ : 0 ≤ C₁ := (scalarL2Norm_nonneg _).trans (Q.bracket_le 0)
  obtain ⟨F₀, hF₀⟩ := Q.tendsto_residual.bddAbove_range
  have hPs : ContDiff ℝ ∞ P := (oscillator_contDiff hP hg).1
  let Pm := max 1 (smallHillEnergy p P g / oscillatorAlpha p)
  have hPa (a : ℝ) : |(p : ℝ) * P a ^ (p - 1)| ≤ p * Pm ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (carrier_oscillator_bounds hp ho hP hg a).2 _) (Nat.cast_nonneg p)
  obtain ⟨Cz, hCz, hsat⟩ := exists_lowActual_saturated_le hK y₀ hD hδ c κ hPs hPa
  refine ⟨Cz * (C₁ + max F₀ 0), by positivity, fun k ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hsat (Q.geometry k) (Q.drift_rate k) (Q.hasDerivAt_drift k) (Q.drift_exterior k)
    (Q.metric_exterior k) (Q.drift_smooth k) (Q.drift_eq k) (Q.metric_eq k) (Q.potential_smooth k)
    (Q.potential_le k) (Q.potential_exterior k) (Q.scale_pos k) (Q.scale_le k) (Q.smooth k)
    (Q.compact k) (fun x hx ↦ (Q.start k x hx).le)
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left (add_le_add (Q.bracket_le k)
    ((hF₀ (mem_range_self k)).trans (le_max_left F₀ 0))) hCz)⟩

/-- Step 4 of the proof of Lemma 8.11. The velocities of a sequence of displacements, cut off at
frequencies `H ⟨ξ⟩ ≥ η`, vanish for nonpositive times, are bounded in `L²`, and tend to zero in the
weight of order minus one. -/
theorem VanishCloseLowActualDisplacements.exists_velocity (hK : IsCompact K) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    {N : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hδ : 0 ≤ δ) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hη₁ : η ≤ 1)
    (Q : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w)
    (hdata : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ (A k) (A' k) (b k)
      (carrierScale (h k) δ) (Θ k) (B k) (G k) (W k) (w k) (ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (C : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧ ∀ k,
      let v := vanishCloseLowActualCutTransport η (carrierScale (h k) δ) (B k) (w k)
      VanishCloseLowActualBounded v ∧ (∀ t ≤ 0, ∀ ξ, v (t, ξ) = 0) ∧ Le 0 v C ∧ Le (-1) v (e k) := by
  obtain ⟨C, -, hsat⟩ := exists_saturated_le hK hp ho hP hg hδ Q
  let L := N ^ p + (1 + |oscillatorAlpha p|) * N * C₀
  refine ⟨√2 / η * C, fun k ↦ η⁻¹ * (L * ε k + |c + δ / 2| * (ε k * ε k)), ?_, fun k ↦ ?_⟩
  · have h₁ := ((hε.const_mul L).add ((hε.mul hε).const_mul |c + δ / 2|)).const_mul η⁻¹
    simpa only [mul_zero, add_zero] using h₁
  have hd := hdata k
  have hHm : Measurable (carrierScale (h k) δ) := (continuous_iff_continuousAt.2 fun t ↦
    (hd.geometry.hasDerivAt_scale t).continuousAt).measurable
  obtain ⟨-, -, -, -, -, hv⟩ := hd.velocity_le hp ho hP hg h₀ hN
  obtain ⟨h₁, h₂, h₃⟩ := vanishCloseLowActualCutTransport_le hη hη₁ hd.geometry.scale_pos hHm
    hd.drift_smooth hd.smooth hd.compact (hsat k).1 (hsat k).2 hv
  exact ⟨h₁, fun t ht ξ ↦ vanishCloseLowActualCutTransport_eq_zero
    (fun y hy ↦ (hd.start _ hy).not_ge ht) ξ, h₂, h₃⟩

end NLW
