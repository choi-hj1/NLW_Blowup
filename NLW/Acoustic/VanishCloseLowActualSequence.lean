module

public import NLW.Acoustic.VanishCloseLowActualAssembly
public import NLW.Acoustic.VanishCloseLowActualSize

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The rows of a sequence of displacements

Lemmas 8.7 and 8.11. A sequence of displacements, each with its own graph metric, drift, scale and
fast angle, whose residuals tend to zero and whose amplitudes tend to zero one order below their
bounds, gives signed fields with all conditions of `VanishCloseLowActualRows`. The constants `C` and
`E` are common to all members of the sequence.

* `exists_vanishCloseLowActualSequence`: the sequence of low pairs.
* `exists_vanishCloseLowActualRows_of_data`: the signed rows.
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

variable {K : Set Space} {y₀ : Space} {κ D δ c C₀ Λ Λ₀ Λ₁ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}
  {A A' : ℕ → ℝ → Space → Mat} {b : ℕ → ℝ → Space → Space} {H Θ : ℕ → ℝ → ℝ}
  {B : ℕ → Fin 3 → CT → ℝ} {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
  {ε : ℕ → ℝ}

/-- The low field `U` of the member `k` of a sequence of displacements. -/
@[expose] def vanishCloseLowActualU (p : ℕ) (P g χ₀ : ℝ → ℝ) (H Θ : ℕ → ℝ → ℝ)
    (B : ℕ → Fin 3 → CT → ℝ) (c δ : ℝ) (w : ℕ → CT → ℂ) (k : ℕ) : FT → ℂ :=
  vanishCloseLowActualCarrier χ₀ (H k) (vanishCloseLowActualFirst p P g (H k) (Θ k) (B k) c δ (w k))

/-- The low field `V` of the member `k` of a sequence of displacements. -/
@[expose] def vanishCloseLowActualV (p : ℕ) (P g χ₀ : ℝ → ℝ) (H Θ : ℕ → ℝ → ℝ)
    (B : ℕ → Fin 3 → CT → ℝ) (c δ : ℝ) (w : ℕ → CT → ℂ) (k : ℕ) : FT → ℂ :=
  vanishCloseLowActualCarrier χ₀ (H k) (vanishCloseLowActualSecond p P g (H k) (Θ k) (B k) c δ (w k))

/-- A sequence of displacements with vanishing sizes gives a sequence of low pairs, after finitely
many members have been removed. The metrics and the drifts depend on the member. -/
theorem exists_vanishCloseLowActualSequence (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hp : 1 < p)
    (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {N : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀)
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (C : ℝ) (k₀ : ℕ) (U' V' e₁ e₂ : ℕ → FT → ℂ) (R : ℕ → ℝ), 1 ≤ C ∧
      VanishCloseLowActualSequence K y₀ κ D δ C Λ₀ p P g (fun k ↦ A (k + k₀)) (fun k ↦ A' (k + k₀))
        (fun k ↦ b (k + k₀)) (fun k ↦ H (k + k₀)) (fun k ↦ Θ (k + k₀))
        (fun k ↦ vanishCloseLowActualU p P g χ₀ H Θ B c δ w (k + k₀))
        (fun k ↦ vanishCloseLowActualV p P g χ₀ H Θ B c δ w (k + k₀)) U' V' e₁ e₂
        (fun k ↦ C * ε (k + k₀)) R := by
  obtain ⟨C, hC, hsize⟩ := exists_lowActual_size (K := K) (p := p) κ D δ c hK hy₀ hP hg hN hC₀ hχ
  have hlim : Tendsto (fun k ↦ C * ε k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul C
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const one_pos)
  choose a₀ R ha₀ hR hzero using fun k ↦
    exists_vanishCloseLowActual_times (h (k + k₀)).compact (h (k + k₀)).start
  have hone (k : ℕ) : C * ε (k + k₀) ≤ 1 := (hk₀ _ (Nat.le_add_left _ _)).le
  have hε₀ (k : ℕ) : 0 ≤ ε k := (h k).first_small.nonneg
  refine ⟨C, k₀, _, _, _, _, R, hC, fun k ↦ (h (k + k₀)).geometry, fun k ↦ ⟨a₀ k,
    (h (k + k₀)).pair hK hy₀ hp ho hP hg h₀ hχ (ha₀ k) (hzero k)⟩, fun k ↦ hsize ?_ (h (k + k₀)),
    hlim.comp (tendsto_add_atTop_nat k₀), hone, hR⟩
  exact (le_mul_of_one_le_left (hε₀ _) hC).trans (hone k)

/-- Lemma 8.11. The signed fields of a sequence of displacements satisfy the signed rows. The
hypotheses are the common jets of the metrics and drifts of all members, the energy bounds of the
displacements and of their amplitudes, and the convergence to zero of the residuals, of the scales,
and of the amplitudes one order below their bounds. -/
theorem exists_vanishCloseLowActualRows_of_data {outer c₁ : ℝ} (hO : 0 < outer) (hc₁ : 0 < c₁)
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) (hp : 1 < p)
    (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {N : ℝ} (hN : ∀ x, |P x| ≤ N ∧ |g x| ≤ N) (hC₀ : 0 ≤ C₀) (hΛ₀ : 0 ≤ Λ₀)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀) {hPc : Continuous P} {hgc : Continuous g}
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ)
    (h : ∀ k, VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ (A k) (A' k) (b k) (H k) (Θ k) (B k)
      (G k) (W k) (w k) (ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (E : ℝ) (k₀ : ℕ) (Γ : Bool → ℕ → ℝ → Space → Space → ℂ) (F : Bool → ℕ → FT → ℂ) (R : ℕ → ℝ),
      0 ≤ E ∧ ∀ (Bf : Metric₃) {phase : ℕ → ℝ → WeylPhaseAmbient} {θ : ℕ → ℝ → Circle},
      VanishCloseLowScales δ phase H θ →
      Nonempty (VanishCloseLowActualRows hO c₁ Bf (fun k ↦ phase (k + k₀)) (fun k ↦ H (k + k₀))
        (fun k ↦ θ (k + k₀)) (fun k ↦ A (k + k₀)) ζ Γ
        (fun j k ↦ vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ j) (A (k + k₀))
          (H (k + k₀)) (Θ (k + k₀)) (vanishCloseLowActualU p P g χ₀ H Θ B c δ w (k + k₀))
          (vanishCloseLowActualV p P g χ₀ H Θ B c δ w (k + k₀))) F E R) := by
  obtain ⟨C, k₀, U', V', e₁, e₂, R, hC₁, Q⟩ := exists_vanishCloseLowActualSequence hK hy₀ hp ho hP hg
    h₀ hN hC₀ hχ h hε
  obtain ⟨E, hE, hrows⟩ := exists_vanishCloseLowActualRows hO hc₁ hK hy₀ hκ
    (zero_le_one.trans hC₁) hΛ₀ hN hC Q
  refine ⟨E, k₀, _, _, R, hE, fun Bf {phase θ} hS ↦ hrows Bf
    ⟨fun k ↦ hS.phase_smooth _, fun k ↦ hS.phase_mem _, ?_, fun k ↦ hS.scale_smooth _,
      fun k ↦ hS.scale_pos _, fun k ↦ hS.scale_deriv _, fun k ↦ hS.angle_smooth _,
      fun k ↦ hS.angle_deriv _⟩⟩
  obtain ⟨S, hS₁, hS₂⟩ := hS.phase_deriv
  exact ⟨S, hS₁, fun k ↦ hS₂ _⟩

end NLW
