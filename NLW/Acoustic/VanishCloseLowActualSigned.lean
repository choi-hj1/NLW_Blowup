module

public import NLW.Acoustic.VanishCloseLowActualEvolve
public import NLW.Acoustic.VanishCloseLowActualForcing

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed low fields of one member of the sequence

Lemmas 8.7 and 8.11. The signed field `Y_±` is the image of the pair `(λ U, V)` under a row of the
cut-off inverse frame. The frame equation gives the time derivatives of its symbols.

* `vanishCloseLowActualCoefficient`: the coefficients of the equations of the pair.
* `vanishCloseLowActualSigned`, `vanishCloseLowActualGenerator`: the field and its generator.
* `hasDerivAt_vanishCloseLowActualEntry₁_main`, `hasDerivAt_vanishCloseLowActualEntry₂_main`: the
  symbols solve the frame equation.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp

/-- The coefficients of the equations of the pair `(U, V)` at positive times, with
`ℓ = α P(θ)`: they are `H ℓ g / E`, `H² ℓ² / E`, `g² / E` and `H g ℓ / E`. -/
@[expose] def vanishCloseLowActualCoefficient (P g : ℝ → ℝ) (α E : ℝ) (H θ : ℝ → ℝ) (i : Fin 4)
    (t : ℝ) : ℂ :=
  if 0 < t then ((![H t * (α * P (θ t)) * g (θ t) / E, (H t * (α * P (θ t))) ^ 2 / E,
    g (θ t) ^ 2 / E, H t * g (θ t) * (α * P (θ t)) / E] i : ℝ) : ℂ) else 0

/-- The signed field `Op(λ Φ₀(θ, H λ)) U + Op(Φ₁(θ, H λ)) V`. -/
@[expose] def vanishCloseLowActualSigned (y₀ : Space) (Φ : Fin 2 → ℝ × ℝ → ℂ)
    (A : ℝ → Space → Mat) (H θ : ℝ → ℝ) (U V : FT → ℂ) (x : FT) : ℂ :=
  Op y₀ (vanishCloseLowActualEntry₁ (Φ 0) A H θ) U x +
    Op y₀ (vanishCloseLowActualEntry₂ (Φ 1) A H θ) V x

/-- The symbol `π = λ ζ(H λ)` of the Bloch phase. -/
@[expose] def vanishCloseLowActualPhase (ζ : ℝ → ℝ) (A : ℝ → Space → Mat) (H θ : ℝ → ℝ) : Sym :=
  vanishCloseLowActualEntry₁ (fun x ↦ (ζ x.2 : ℂ)) A H θ

/-- The symbol `⟨b, ξ⟩ ∓ λ ζ(H λ)` of the generator of the signed field. -/
@[expose] def vanishCloseLowActualGenerator (ζ : ℝ → ℝ) (i : Bool) (A : ℝ → Space → Mat)
    (b : ℝ → Space → Space) (H θ : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualDrift b t y ξ -
    lowSheetSign i * vanishCloseLowActualPhase ζ A H θ t y ξ

section Symbols

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {p : ℕ} {P g : ℝ → ℝ} {hP : Continuous P}
  {hg : Continuous g} {χ ζ : ℝ → ℝ}

local notation "Φ" => vanishCloseLowActualFrame p hP hg χ
local notation "cf" => vanishCloseLowActualCoefficient P g (oscillatorAlpha p) (smallHillEnergy p P g) H θ

private theorem fderiv_frame (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) (i : Bool) (j : Fin 2)
    (a x : ℝ) : fderiv ℝ (Φ i j) (a, x) (1, 0) =
      (x * (-(Φ i 0 (a, x) *
        (smallHillReducedGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) x a 0 j : ℂ) +
          Φ i 1 (a, x) *
            (smallHillReducedGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) x a 1 j : ℂ)) +
        Complex.I * lowSheetSign i * ζ x * Φ i j (a, x)) : ℂ) := by
  have h₁ := (hC.periodic_frame i j).hasDerivAt (hasDerivAt_id a) (hasDerivAt_const a x)
  have h₂ := h₁.unique (hC.angle i j a x)
  rw [← h₂]
  simp

private theorem square_eq (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (t : ℝ) (y ξ : Space) : vanishCloseLowActualSquare A t y ξ =
      ((vanishCloseLowActualRoot (A t y) ξ : ℝ) : ℂ) ^ 2 := by
  have h₁ : 0 < 1 + ⟪ξ, A t y ξ⟫_ℝ :=
    Real.sqrt_pos.1 (vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ)
  rw [vanishCloseLowActualSquare, vanishCloseLowActualRoot, ← Complex.ofReal_pow, Real.sq_sqrt h₁.le]
  push_cast
  rfl

/-- The time derivative of the first symbol of the signed field. -/
theorem hasDerivAt_vanishCloseLowActualEntry₁_main
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) (i : Bool) {t : ℝ} (ht : 0 < t) (y ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualEntry₁ (Φ i 0) A H θ s y ξ)
      (vanishCloseLowActualMain₁ (lowSheetSign i) cf (vanishCloseLowActualSquare A)
        (vanishCloseLowActualPhase ζ A H θ) (vanishCloseLowActualEntry₁ (Φ i 0) A H θ)
          (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) t y ξ +
        vanishCloseLowActualRemainder₁ δ (Φ i 0) A A' H θ t y ξ) t := by
  refine (hasDerivAt_vanishCloseLowActualEntry₁ h hκ (hC.periodic_frame i 0) t y ξ).congr_deriv ?_
  rw [fderiv_frame hC, vanishCloseLowActualMain₁, square_eq h hκ]
  simp only [vanishCloseLowActualPhase, vanishCloseLowActualEntry₁, vanishCloseLowActualEntry₂,
    vanishCloseLowActualCoefficient, ite_eq_left ht, smallHillReducedGenerator, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  have h₁ : (H t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.scale_pos t).ne'
  have h₂ : (smallHillEnergy p P g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.energy.ne'
  push_cast
  field_simp
  ring

/-- The time derivative of the second symbol of the signed field. -/
theorem hasDerivAt_vanishCloseLowActualEntry₂_main
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hκ : 0 < κ)
    (hC : VanishCloseLowActualCutoff p hP hg χ ζ Λ) (i : Bool) {t : ℝ} (ht : 0 < t) (y ξ : Space) :
    HasDerivAt (fun s ↦ vanishCloseLowActualEntry₂ (Φ i 1) A H θ s y ξ)
      (vanishCloseLowActualMain₂ (lowSheetSign i) cf (vanishCloseLowActualSquare A)
        (vanishCloseLowActualPhase ζ A H θ) (vanishCloseLowActualEntry₁ (Φ i 0) A H θ)
          (vanishCloseLowActualEntry₂ (Φ i 1) A H θ) t y ξ +
        vanishCloseLowActualRemainder₂ δ (Φ i 1) A A' H θ t y ξ) t := by
  refine (hasDerivAt_vanishCloseLowActualEntry₂ h hκ (hC.periodic_frame i 1) t y ξ).congr_deriv ?_
  rw [fderiv_frame hC, vanishCloseLowActualMain₂, square_eq h hκ]
  simp only [vanishCloseLowActualPhase, vanishCloseLowActualEntry₁, vanishCloseLowActualEntry₂,
    vanishCloseLowActualCoefficient, ite_eq_left ht, smallHillReducedGenerator, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  have h₁ : (H t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.scale_pos t).ne'
  have h₂ : (smallHillEnergy p P g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.energy.ne'
  push_cast
  field_simp
  ring

end Symbols

end NLW
