module

public import NLW.Acoustic.VanishCloseLowActualProfiles
public import NLW.Acoustic.VanishCloseLowActualSystem

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The symbols of the signed low fields

Lemmas 8.7 and 8.11. The signed fields have the symbols `λ Φ₀(θ, H λ)` and `Φ₁(θ, H λ)`, where `Φ`
is a row of the cut-off inverse frame and `λ` is the root of the metric at time `t`. Their time
derivatives are the derivative in the fast angle, which carries `1 / H`, plus remainders of the same
order as the symbols themselves. The remainders contain the rate of the metric and the scaling
derivative of the frame.

* `VanishCloseLowActualGeometry`: the metric, its rate, the drift, the scale and the fast angle.
* `exists_lowActual_symbols`: the classes of all symbols, uniformly in the geometry.
* `hasDerivAt_vanishCloseLowActualEntry₁`, `hasDerivAt_vanishCloseLowActualEntry₂`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)

/-- The geometry of one member of the sequence: a smooth metric `A` with time derivative `A'`, the
drift `b`, the scale `H' = -δ H` and the fast angle `θ' = 1 / H`. The jets in the position are
bounded by `D`, and the metric is elliptic with constant `κ`. -/
structure VanishCloseLowActualGeometry (K : Set Space) (y₀ : Space) (κ D δ : ℝ)
    (A A' : ℝ → Space → Mat) (b : ℝ → Space → Space) (H θ : ℝ → ℝ) : Prop where
  metric : VanishCloseLowActualField K y₀ D A
  rate : VanishCloseLowActualField K y₀ D A'
  drift : VanishCloseLowActualField K y₀ D b
  elliptic : ∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ
  smooth : ContDiff ℝ ∞ (uncurry A)
  hasDerivAt_metric : ∀ t y, HasDerivAt (fun s ↦ A s y) (A' t y) t
  scale_pos : ∀ t, 0 < H t
  hasDerivAt_scale : ∀ t, HasDerivAt H (-δ * H t) t
  hasDerivAt_angle : ∀ t, HasDerivAt θ (H t)⁻¹ t

/-- The symbol `λ G(θ, H λ)` of order one. -/
@[expose] def vanishCloseLowActualEntry₁ (G : ℝ × ℝ → ℂ) (A : ℝ → Space → Mat) (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualRoot (A t y) ξ *
    G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)

/-- The symbol `G(θ, H λ)` of order zero. -/
@[expose] def vanishCloseLowActualEntry₂ (G : ℝ × ℝ → ℂ) (A : ℝ → Space → Mat) (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ)

/-- The square `1 + ⟨ξ, A ξ⟩` of the root of the metric. -/
@[expose] def vanishCloseLowActualSquare (A : ℝ → Space → Mat) : Sym :=
  fun t y ξ ↦ 1 + (⟪ξ, A t y ξ⟫_ℝ : ℂ)

/-- The drift symbol `⟨b, ξ⟩`. -/
@[expose] def vanishCloseLowActualDrift (b : ℝ → Space → Space) : Sym :=
  fun t y ξ ↦ (⟪b t y, ξ⟫_ℝ : ℂ)

/-- The logarithmic rate `∂ₜ λ / λ` of the root of the metric. -/
@[expose] def vanishCloseLowActualRate (A A' : ℝ → Space → Mat) : Sym :=
  fun t y ξ ↦ (1 / 2) * ((⟪ξ, A' t y ξ⟫_ℝ : ℂ) *
    ((((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ) : ℂ) *
      (((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ) : ℂ)))

/-- The remainder of order one in the time derivative of `λ G(θ, H λ)`. -/
@[expose] def vanishCloseLowActualRemainder₁ (δ : ℝ) (G : ℝ × ℝ → ℂ) (A A' : ℝ → Space → Mat)
    (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualRate A A' t y ξ * vanishCloseLowActualEntry₁ G A H θ t y ξ +
    (vanishCloseLowActualRate A A' t y ξ + -δ) *
      vanishCloseLowActualEntry₁ (vanishCloseLowActualScaling G) A H θ t y ξ

/-- The remainder of order zero in the time derivative of `G(θ, H λ)`. -/
@[expose] def vanishCloseLowActualRemainder₂ (δ : ℝ) (G : ℝ × ℝ → ℂ) (A A' : ℝ → Space → Mat)
    (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ (vanishCloseLowActualRate A A' t y ξ + -δ) *
    vanishCloseLowActualEntry₂ (vanishCloseLowActualScaling G) A H θ t y ξ

section Classes

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ}

/-- All symbols of the rows are in the classes of their orders, with a constant which only depends
on the constants of the geometry and on the profile. -/
theorem exists_lowActual_symbols (K : Set Space) (y₀ : Space) (D δ : ℝ) (hκ : 0 < κ)
    {G : ℝ × ℝ → ℂ} (hG : VanishCloseLowActualPeriodic Λ G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ →
      VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualDrift b) ∧
      VanishCloseLowActualSymbol K y₀ 2 M (vanishCloseLowActualSquare A) ∧
      VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualEntry₁ G A H θ) ∧
      VanishCloseLowActualSymbol K y₀ 0 M (vanishCloseLowActualEntry₂ G A H θ) ∧
      VanishCloseLowActualSymbol K y₀ 1 M (vanishCloseLowActualRemainder₁ δ G A A' H θ) ∧
      VanishCloseLowActualSymbol K y₀ 0 M (vanishCloseLowActualRemainder₂ δ G A A' H θ) := by
  obtain ⟨B, hB, hprof⟩ := hG.exists_profile
  obtain ⟨B', hB', hprof'⟩ := hG.scaling.exists_profile
  obtain ⟨M₁, hM₁, hdrift⟩ := exists_lowActual_linear_symbol K y₀ D
  obtain ⟨M₂, hM₂, hquad⟩ := exists_lowActual_quadratic_symbol K y₀ D
  obtain ⟨M₃, hM₃, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  obtain ⟨M₄, hM₄, hinv⟩ := exists_lowActual_inverse_root_symbol K y₀ D hκ
  obtain ⟨M₅, hM₅, hΦ⟩ := exists_lowActual_profile_symbol K y₀ D Λ B hκ hB
  obtain ⟨M₆, hM₆, hΦ'⟩ := exists_lowActual_profile_symbol K y₀ D Λ B' hκ hB'
  let N₁ := 2 ^ 14 * (M₃ * M₅)
  let N₂ := 2 ^ 14 * (M₃ * M₆)
  let R := ‖(1 / 2 : ℂ)‖ * (2 ^ 14 * (M₂ * (2 ^ 14 * (M₄ * M₄))))
  let Rδ := R + ‖(-δ : ℂ)‖
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  have hR : 0 ≤ R := by positivity
  have hRδ : 0 ≤ Rδ := by positivity
  let M := M₁ + (‖(1 : ℂ)‖ + M₂) + N₁ + M₅ + (2 ^ 14 * (R * N₁) + 2 ^ 14 * (Rδ * N₂)) +
    2 ^ 14 * (Rδ * M₆)
  have h₁ : 0 ≤ ‖(1 : ℂ)‖ + M₂ := by positivity
  have h₂ : 0 ≤ 2 ^ 14 * (R * N₁) + 2 ^ 14 * (Rδ * N₂) := by positivity
  have h₃ : 0 ≤ 2 ^ 14 * (Rδ * M₆) := by positivity
  refine ⟨M, by positivity, fun {A A' b H θ} hA ↦ ?_⟩
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hθm : Measurable θ :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_angle t).continuousAt).measurable
  have hl := hroot hA.metric hA.elliptic
  have hli := hinv hA.metric hA.elliptic
  have he := hΦ hA.metric hA.elliptic (hprof hθm) hA.scale_pos hHm
  have he' := hΦ' hA.metric hA.elliptic (hprof' hθm) hA.scale_pos hHm
  have e₁ : VanishCloseLowActualSymbol K y₀ 1 N₁ (vanishCloseLowActualEntry₁ G A H θ) :=
    (add_zero (1 : ℝ)) ▸ hl.mul he
  have e₁' : VanishCloseLowActualSymbol K y₀ 1 N₂
      (vanishCloseLowActualEntry₁ (vanishCloseLowActualScaling G) A H θ) :=
    (add_zero (1 : ℝ)) ▸ hl.mul he'
  have hr : VanishCloseLowActualSymbol K y₀ 0 R (vanishCloseLowActualRate A A') := by
    have h := (((hquad hA.rate).mul (hli.mul hli)).const_mul (c := fun _ ↦ (1 / 2 : ℂ))
      measurable_const fun _ ↦ le_rfl)
    rw [show (2 : ℝ) + (-1 + -1) = 0 by norm_num] at h
    exact h
  have hrδ : VanishCloseLowActualSymbol K y₀ 0 Rδ
      fun t y ξ ↦ vanishCloseLowActualRate A A' t y ξ + -δ :=
    hr.add (vanishCloseLowActualSymbol_const K y₀ (-δ : ℂ))
  refine ⟨(hdrift hA.drift).mono ?_, (((vanishCloseLowActualSymbol_const K y₀ 1).of_le
    two_pos.le).add (hquad hA.metric)).mono ?_, e₁.mono ?_, he.mono ?_, ?_, ?_⟩
  · dsimp only [M]; linarith only [h₁, h₂, h₃, hN₁, hM₅]
  · dsimp only [M]; linarith only [hM₁, h₂, h₃, hN₁, hM₅]
  · dsimp only [M]; linarith only [hM₁, h₁, h₂, h₃, hM₅]
  · dsimp only [M]; linarith only [hM₁, h₁, h₂, h₃, hN₁]
  · have h := (hr.mul e₁).add (hrδ.mul e₁')
    rw [zero_add] at h
    exact h.mono (by dsimp only [M]; linarith only [hM₁, h₁, h₃, hN₁, hM₅])
  · have h := hrδ.mul he'
    rw [zero_add] at h
    exact h.mono (by dsimp only [M]; linarith only [hM₁, h₁, h₂, hN₁, hM₅])

end Classes

section Derivative

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {G : ℝ × ℝ → ℂ}

/-- The root of the metric has the logarithmic rate `∂ₜ λ / λ`. -/
private theorem hasDerivAt_root (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (t : ℝ) (y ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualRoot (A s y) ξ)
      ((vanishCloseLowActualRate A A' t y ξ).re * vanishCloseLowActualRoot (A t y) ξ) t := by
  have hr := vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have h₁ : HasDerivAt (fun s ↦ 1 + ⟪ξ, A s y ξ⟫_ℝ) ⟪ξ, A' t y ξ⟫_ℝ t := by
    have h₂ := (h.hasDerivAt_metric t y).clm_apply (hasDerivAt_const t ξ)
    have h₃ := ((hasDerivAt_const t ξ).inner ℝ h₂).const_add 1
    refine h₃.congr_deriv ?_
    simp
  have h₄ : 1 + ⟪ξ, A t y ξ⟫_ℝ ≠ 0 := (Real.sqrt_pos.1 hr).ne'
  refine (h₁.sqrt h₄).congr_deriv ?_
  have h₅ : (vanishCloseLowActualRate A A' t y ξ).re = 1 / 2 * (⟪ξ, A' t y ξ⟫_ℝ *
      ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ * (vanishCloseLowActualRoot (A t y) ξ)⁻¹)) := by
    have h₆ : vanishCloseLowActualRate A A' t y ξ = ((1 / 2 * (⟪ξ, A' t y ξ⟫_ℝ *
        ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ * (vanishCloseLowActualRoot (A t y) ξ)⁻¹)) : ℝ) :
          ℂ) := by
      rw [vanishCloseLowActualRate]
      push_cast
      ring
    rw [h₆, Complex.ofReal_re]
  rw [h₅]
  change ⟪ξ, A' t y ξ⟫_ℝ / (2 * vanishCloseLowActualRoot (A t y) ξ) = _
  field_simp

private theorem rate_real (t : ℝ) (y ξ : Space) :
    ((vanishCloseLowActualRate A A' t y ξ).re : ℂ) = vanishCloseLowActualRate A A' t y ξ := by
  have h₆ : vanishCloseLowActualRate A A' t y ξ = ((1 / 2 * (⟪ξ, A' t y ξ⟫_ℝ *
      ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ * (vanishCloseLowActualRoot (A t y) ξ)⁻¹)) : ℝ) :
        ℂ) := by
    rw [vanishCloseLowActualRate]
    push_cast
    ring
  rw [h₆, Complex.ofReal_re]

/-- The time derivative of the entry of order zero. -/
theorem hasDerivAt_vanishCloseLowActualEntry₂
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualEntry₂ G A H θ s y ξ)
      (((H t)⁻¹ : ℝ) * fderiv ℝ G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) (1, 0) +
        vanishCloseLowActualRemainder₂ δ G A A' H θ t y ξ) t := by
  have h₁ : HasDerivAt (fun s ↦ H s * vanishCloseLowActualRoot (A s y) ξ) _ t :=
    (h.hasDerivAt_scale t).mul (hasDerivAt_root h hκ t y ξ)
  refine (hG.hasDerivAt (h.hasDerivAt_angle t) h₁).congr_deriv ?_
  rw [vanishCloseLowActualRemainder₂, vanishCloseLowActualEntry₂, vanishCloseLowActualScaling]
  have h₂ := rate_real (A := A) (A' := A') t y ξ
  push_cast
  rw [h₂]
  ring

/-- The time derivative of the entry of order one. -/
theorem hasDerivAt_vanishCloseLowActualEntry₁
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hG : VanishCloseLowActualPeriodic Λ G) (t : ℝ) (y ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualEntry₁ G A H θ s y ξ)
      (vanishCloseLowActualRoot (A t y) ξ * (((H t)⁻¹ : ℝ) *
        fderiv ℝ G (θ t, H t * vanishCloseLowActualRoot (A t y) ξ) (1, 0)) +
          vanishCloseLowActualRemainder₁ δ G A A' H θ t y ξ) t := by
  have h₁ := (hasDerivAt_root h hκ t y ξ).ofReal_comp.mul
    (hasDerivAt_vanishCloseLowActualEntry₂ h hκ hG t y ξ)
  refine h₁.congr_deriv ?_
  rw [vanishCloseLowActualRemainder₁, vanishCloseLowActualRemainder₂, vanishCloseLowActualEntry₂,
    vanishCloseLowActualEntry₂, vanishCloseLowActualEntry₁, vanishCloseLowActualEntry₁]
  have h₂ := rate_real (A := A) (A' := A') t y ξ
  push_cast
  rw [h₂]
  ring

end Derivative

end NLW
