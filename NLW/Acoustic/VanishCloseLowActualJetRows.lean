module

public import NLW.Acoustic.VanishCloseLowActualJetRoot
public import NLW.Acoustic.VanishCloseLowActualSigned

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivatives of the symbols of the low rows

Lemma 8.7. The symbols of the rows have first derivatives in the classes of symbols, and the bracket
of any symbol with the entry `G(θ, H λ)` is a multiple of its bracket with `λ`.

* `VanishCloseLowActualDeriv`: the metric and the drift with first derivatives which are fields.
* `exists_lowActual_jets`: the jets of the symbols of the rows.
* `vanishCloseLowActualPoisson_entry₂`: the bracket with the second entry.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

/-- The metric and the drift have first derivatives in the position which are fields. -/
structure VanishCloseLowActualDeriv (K : Set Space) (y₀ : Space) (D : ℝ) (A : ℝ → Space → Mat)
    (b : ℝ → Space → Space) : Prop where
  metric : VanishCloseLowActualFieldJet K y₀ D A
  drift : VanishCloseLowActualFieldJet K y₀ D b

/-- The root of the metric as a symbol. -/
@[expose] def vanishCloseLowActualRootSymbol (A : ℝ → Space → Mat) : Sym :=
  fun t y ξ ↦ (vanishCloseLowActualRoot (A t y) ξ : ℂ)

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {G : ℝ × ℝ → ℂ}

/-- The square of the root. -/
theorem vanishCloseLowActualSquare_eq (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) : vanishCloseLowActualSquare A = fun t y ξ ↦
      vanishCloseLowActualRootSymbol A t y ξ * vanishCloseLowActualRootSymbol A t y ξ := by
  funext t y ξ
  have h₁ := h.elliptic t y ξ
  have h₂ : 0 ≤ κ * ‖ξ‖ ^ 2 := by positivity
  rw [vanishCloseLowActualSquare, vanishCloseLowActualRootSymbol, ← Complex.ofReal_mul,
    vanishCloseLowActualRoot, Real.mul_self_sqrt (by linarith only [h₁, h₂])]
  push_cast
  rfl

private theorem deriv_slice (hG : VanishCloseLowActualPeriodic Λ G) (a x : ℝ) :
    vanishCloseLowActualScaling G (a, x) = x * deriv (fun κ ↦ G (a, κ)) x := by
  have h := hG.hasDerivAt (θ := fun _ ↦ a) (κ := fun x ↦ x) (hasDerivAt_const x a) (hasDerivAt_id x)
  rw [h.deriv, vanishCloseLowActualScaling]
  simp

/-- The symbols of the rows are symbols with their derivatives. -/
theorem exists_lowActual_jets (K : Set Space) (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ → VanishCloseLowActualDeriv K y₀ D A b →
      VanishCloseLowActualJet K y₀ 1 M (vanishCloseLowActualDrift b) ∧
      VanishCloseLowActualJet K y₀ 1 M (vanishCloseLowActualRootSymbol A) ∧
      VanishCloseLowActualJet K y₀ 2 M (vanishCloseLowActualSquare A) ∧
      VanishCloseLowActualJet K y₀ 1 M (vanishCloseLowActualEntry₁ G A H θ) ∧
      VanishCloseLowActualJet K y₀ 0 M (vanishCloseLowActualEntry₂ G A H θ) := by
  obtain ⟨B, hB, hprof⟩ := hG.exists_profile
  obtain ⟨B', hB', hprof'⟩ := hG.scaling.exists_profile
  obtain ⟨M₁, hM₁, hdrift⟩ := exists_lowActual_drift_jet K y₀ D
  obtain ⟨M₂, hM₂, hroot⟩ := exists_lowActual_root_jet K y₀ D hκ
  obtain ⟨M₃, hM₃, hΦ⟩ := exists_lowActual_profile_jet K y₀ D Λ (max B B') hκ
    (hB.trans (le_max_left _ _))
  let M := M₁ + M₂ + 2 ^ 15 * (M₂ * M₂) + 2 ^ 15 * (M₂ * M₃) + M₃
  have h₁ : 0 ≤ 2 ^ 15 * (M₂ * M₂) := by positivity
  have h₂ : 0 ≤ 2 ^ 15 * (M₂ * M₃) := by positivity
  refine ⟨M, by positivity, fun {A A' b H θ} hA hD ↦ ?_⟩
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  have hr : VanishCloseLowActualJet K y₀ 1 M₂ (vanishCloseLowActualRootSymbol A) :=
    hroot hD.metric hA.elliptic
  have p₁ : VanishCloseLowActualProfile Λ (max B B') fun t κ ↦ G (θ t, κ) :=
    ⟨(hprof hθm).smooth, (hprof hθm).measurable,
      fun t n hn κ ↦ ((hprof hθm).bound t n hn κ).trans (le_max_left _ _), (hprof hθm).support⟩
  have p₂ : VanishCloseLowActualProfile Λ (max B B')
      fun t κ ↦ vanishCloseLowActualScaling G (θ t, κ) :=
    ⟨(hprof' hθm).smooth, (hprof' hθm).measurable,
      fun t n hn κ ↦ ((hprof' hθm).bound t n hn κ).trans (le_max_right _ _), (hprof' hθm).support⟩
  have he : VanishCloseLowActualJet K y₀ 0 M₃ (vanishCloseLowActualEntry₂ G A H θ) :=
    hΦ hD.metric hA.elliptic p₁ p₂ (fun t x ↦ deriv_slice hG (θ t) x) hA.scale_pos hHm
  have hsq : VanishCloseLowActualJet K y₀ 2 (2 ^ 15 * (M₂ * M₂)) (vanishCloseLowActualSquare A) := by
    have h := hr.mul hr
    rw [vanishCloseLowActualSquare_eq hA hκ]
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have he' : VanishCloseLowActualJet K y₀ 1 (2 ^ 15 * (M₂ * M₃))
      (vanishCloseLowActualEntry₁ G A H θ) := by
    have h := hr.mul he
    rwa [add_zero] at h
  exact ⟨(hdrift hD.drift).mono (by dsimp only [M]; linarith only [h₁, h₂, hM₂, hM₃]),
    hr.mono (by dsimp only [M]; linarith only [h₁, h₂, hM₁, hM₃]),
    hsq.mono (by dsimp only [M]; linarith only [h₂, hM₁, hM₂, hM₃]),
    he'.mono (by dsimp only [M]; linarith only [h₁, hM₁, hM₂, hM₃]),
    he.mono (by dsimp only [M]; linarith only [h₁, h₂, hM₁, hM₂])⟩

section Bracket

/-- The derivatives of the second entry are multiples of the derivatives of the root. -/
theorem fderiv_vanishCloseLowActualEntry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) (v : Space × Space) :
    fderiv ℝ (uncurry (vanishCloseLowActualEntry₂ G A H θ t)) (y, ξ) v =
      vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ *
        (fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v *
          ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ)) := by
  obtain ⟨L, hL, -, -⟩ := hasFDerivAt_lowActual_root hκ
    ((h.metric.smooth t).differentiable (by simp)) (h.elliptic t) y ξ
  have h₂ : fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v = (L v : ℂ) :=
    congrArg (fun M ↦ M v) (Complex.ofRealCLM.hasFDerivAt.comp (y, ξ) hL).fderiv
  have hs : Differentiable ℝ fun κ ↦ G (θ t, κ) :=
    (hG.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [h₂]
  exact fderiv_lowActual_profile hs (fun x ↦ deriv_slice hG (θ t) x) hL
    (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ).ne' (H t) v

/-- The bracket of a symbol with the second entry. -/
theorem vanishCloseLowActualPoisson_entry₂ (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hG : VanishCloseLowActualPeriodic Λ G) (s : Sym) (t : ℝ) (y ξ : Space) :
    vanishCloseLowActualPoisson s (vanishCloseLowActualEntry₂ G A H θ) t y ξ =
      vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ *
        (vanishCloseLowActualPoisson s (vanishCloseLowActualRootSymbol A) t y ξ *
          ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ)) := by
  simp only [vanishCloseLowActualPoisson_eq, vanishCloseLowActualSpace, vanishCloseLowActualFrequency,
    fderiv_vanishCloseLowActualEntry₂ h hκ hG,
    Fin.sum_univ_three]
  ring

end Bracket

end NLW
