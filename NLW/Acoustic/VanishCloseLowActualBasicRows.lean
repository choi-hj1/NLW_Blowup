module

public import NLW.Acoustic.VanishCloseLowActualBasicData
public import NLW.Acoustic.VanishCloseLowActualSequence

import Mathlib.Tactic.Linarith

/-! # The rows of the basic sequence

(8.1) and (8.2), and Lemmas 8.7 and 8.11. Displacements with bounded bracket norm, whose residuals
and whose `L²` norms tend to zero, give the signed fields `Y₊`, `Y₋` with all conditions of
`VanishCloseLowActualRows`. The metric, the drift and the potential may change with the member of
the sequence.

* `VanishCloseLowActualDisplacements.exists_rows`: the rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

variable {K : Set Space} {y₀ : Space} {κ D δ c C₁ Λ K₁ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}
  {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space} {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}

/-- Lemma 8.11, for the tests of (8.1). After finitely many members have been removed, the fields
`Y₊`, `Y₋` built from the displacements with the frame cutoff `χ` and the frequency cutoff `χ₀`
satisfy the signed rows. One constant `E` serves all members and all choices of the comparison
metric, the phases and the angles. The assumptions are those of `VanishCloseLowActualDisplacements`,
with coefficients which may depend on the member. -/
theorem VanishCloseLowActualDisplacements.exists_rows {outer c₁ : ℝ} (hO : 0 < outer) (hc₁ : 0 < c₁)
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : 0 < P 0)
    (hanti : Antiperiodic P Real.pi) (hδ : 0 ≤ δ) (hK₁ : 1 ≤ K₁)
    (hχ : VanishCloseLowActualCutoffProfile K₁ (2 * K₁) χ₀) (hχb : ∀ a, χ₀ a ∈ Icc (0 : ℝ) 1)
    {hPc : Continuous P} {hgc : Continuous g} (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (Q : VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P A A' b b' h Θ B G W w) :
    let H := fun k ↦ carrierScale (h k) δ
    ∃ (E : ℝ) (k₀ : ℕ) (Γ : Bool → ℕ → ℝ → Space → Space → ℂ) (F : Bool → ℕ → FT → ℂ) (R : ℕ → ℝ),
      0 ≤ E ∧ ∀ (Bf : Metric₃) {phase : ℕ → ℝ → WeylPhaseAmbient} {θ : ℕ → ℝ → Circle},
      VanishCloseLowScales δ phase H θ →
      Nonempty (VanishCloseLowActualRows hO c₁ Bf (fun k ↦ phase (k + k₀)) (fun k ↦ H (k + k₀))
        (fun k ↦ θ (k + k₀)) (fun k ↦ A (k + k₀)) ζ Γ
        (fun j k ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ j) (A (k + k₀))
          (H (k + k₀)) (Θ (k + k₀)) (vanishCloseLowActualU p P g χ₀ H Θ B c δ w (k + k₀))
          (vanishCloseLowActualV p P g χ₀ H Θ B c δ w (k + k₀))) F E R) := by
  intro H
  have hper : Function.Periodic g (2 * Real.pi) := by
    have h₁ : Function.Antiperiodic g Real.pi := fun x ↦ by
      have h₂ := (hP (x + Real.pi)).comp_add_const x Real.pi
      have h₃ : (fun y ↦ P (y + Real.pi)) = fun y ↦ -P y := funext hanti
      rw [h₃] at h₂
      exact h₂.unique (hP x).neg
    exact h₁.periodic_two_mul
  obtain ⟨N, hN⟩ := exists_lowActual_profile_le hP hgc hanti
  obtain ⟨C₀, ε, hC₀, hε, hQ⟩ := Q.exists_data hK hp ho hP hg h₀.ne' Real.two_pi_pos hper hδ hK₁ hχ hχb
  exact exists_vanishCloseLowActualRows_of_data hO hc₁ hK hy₀ hκ hp ho hP hg h₀.ne' hN hC₀
    (by linarith only [hK₁]) hχ hC hQ hε

end NLW
