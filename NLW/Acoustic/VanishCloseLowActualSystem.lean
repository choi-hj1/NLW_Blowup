module

public import NLW.Acoustic.VanishCloseLowActualLinear

import all NLW.Acoustic.VanishCloseLowActualLinear
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forcing of the signed low fields

Lemmas 8.7 and 8.11. The two equations of the low field `U` and of the second amplitude `V` give the
rows of `Op(q₁) U + Op(q₂) V`, if the symbols solve the frame equation. This file defines the
equations and the forcing and gives the calculus of the symbols. The bound of the forcing in the
weight `⟨ξ⟩⁻¹` is `exists_lowActual_forcing_le` in `VanishCloseLowActualForcing`.

* `VanishCloseLowActualEquations`: the equations of the pair with small errors.
* `vanishCloseLowActualForcing`: the forcing of the signed field.
* `exists_lowActual_symbol_comp_le`: products of operators in the weighted norms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)

/-- The operator of a symbol over the common shift measure. -/
@[expose] def vanishCloseLowActualSymbolOp (y₀ : Space) (s : Sym) (u : FT → ℂ) : FT → ℂ :=
  vanishCloseLowActualOp (fun t ↦ vanishCloseLowActualAmp y₀ (s t)) u

local notation "Op" => vanishCloseLowActualSymbolOp

/-- The equations of the low field `U` and of the second amplitude `V`, with drift symbol `d`, the
square `l` of the root of the metric and coefficients `c`, up to errors. The number `ε` bounds the
fields and the errors in the norms in which they vanish along a sequence. -/
structure VanishCloseLowActualEquations (K : Set Space) (y₀ : Space) (M ε : ℝ) (d l : Sym)
    (c : Fin 4 → ℝ → ℂ) (U V U' V' e₁ e₂ : FT → ℂ) : Prop where
  drift : VanishCloseLowActualSymbol K y₀ 1 M d
  square : VanishCloseLowActualSymbol K y₀ 2 M l
  coefficient : ∀ i, Measurable (c i)
  coefficient_le : ∀ i t, ‖c i t‖ ≤ M
  measurable₁ : Measurable U
  measurable₂ : Measurable V
  slices₁ : VanishCloseLowActualSlices U
  slices₂ : VanishCloseLowActualSlices V
  bounded₁ : VanishCloseLowActualBounded e₁
  bounded₂ : VanishCloseLowActualBounded e₂
  row₁ : ∀ x, U' x = -Complex.I * Op y₀ d U x + V x +
    Op y₀ l (fun x ↦ c 0 x.1 * U x + c 1 x.1 * V x) x + e₁ x
  row₂ : ∀ x, V' x = -Complex.I * Op y₀ d V x -
    Op y₀ l (fun x ↦ c 2 x.1 * U x + c 3 x.1 * V x) x + e₂ x
  small₁ : VanishCloseLowActualLe 0 U ε
  small₂ : VanishCloseLowActualLe (-1) V ε
  small₃ : VanishCloseLowActualLe 1 (fun x ↦ c 0 x.1 * U x) ε
  small₄ : VanishCloseLowActualLe 1 (fun x ↦ c 1 x.1 * V x) ε
  small₅ : VanishCloseLowActualLe 0 (fun x ↦ c 2 x.1 * U x) ε
  small₆ : VanishCloseLowActualLe 0 (fun x ↦ c 3 x.1 * V x) ε
  small₇ : VanishCloseLowActualLe 0 e₁ ε
  small₈ : VanishCloseLowActualLe (-1) e₂ ε

/-- The main part of the time derivative of the first symbol of a signed row. -/
@[expose] def vanishCloseLowActualMain₁ (s : ℂ) (c : Fin 4 → ℝ → ℂ) (l π q₁ q₂ : Sym) : Sym :=
  fun t y ξ ↦ -(c 0 t) * (q₁ t y ξ * l t y ξ) + c 2 t * (q₂ t y ξ * l t y ξ) +
    Complex.I * s * (π t y ξ * q₁ t y ξ)

/-- The main part of the time derivative of the second symbol of a signed row. -/
@[expose] def vanishCloseLowActualMain₂ (s : ℂ) (c : Fin 4 → ℝ → ℂ) (l π q₁ q₂ : Sym) : Sym :=
  fun t y ξ ↦ -q₁ t y ξ + (-(c 1 t) * (q₁ t y ξ * l t y ξ) + c 3 t * (q₂ t y ξ * l t y ξ)) +
    Complex.I * s * (π t y ξ * q₂ t y ξ)

/-- The forcing `∂ₐ Y + i Op(d - s π) Y` of the signed field `Y = Op(q₁) U + Op(q₂) V`, where the
symbols have the time derivatives `q₁'` and `q₂'`. -/
@[expose] def vanishCloseLowActualForcing (y₀ : Space) (s : ℂ) (d π q₁ q₂ q₁' q₂' : Sym)
    (U V U' V' : FT → ℂ) (x : FT) : ℂ :=
  (Op y₀ q₁' U x + Op y₀ q₁ U' x) + (Op y₀ q₂' V x + Op y₀ q₂ V' x) +
    Complex.I * Op y₀ (fun t y ξ ↦ d t y ξ - s * π t y ξ)
      (fun x ↦ Op y₀ q₁ U x + Op y₀ q₂ V x) x

section Tools

variable {K : Set Space} {y₀ : Space}

/-- A symbol of order `j` maps the weight `r + j` to the weight `r`. -/
theorem exists_lowActual_symbol_op_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j r r' M : ℝ}
    (hM : 0 ≤ M) (hr : r' = r + j) (hrr : |r| + |r'| ≤ 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualSymbol K y₀ j M s →
      VanishCloseLowActualLe r' u ε → VanishCloseLowActualLe r (Op y₀ s u) (C * ε) := by
  obtain ⟨D, hD₀, hD⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  exact ⟨vanishCloseLowActualMoment * D, mul_nonneg vanishCloseLowActualMoment_nonneg hD₀,
    fun hs hu ↦ hu.op_family (hD _ hs) hr hrr⟩

/-- The product of two symbols, with an error of one order less. -/
theorem exists_lowActual_symbol_comp_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hr : r' = r + (j + k - 1)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualSymbol K y₀ j M a →
      VanishCloseLowActualSymbol K y₀ k M b → VanishCloseLowActualSlices u →
      VanishCloseLowActualLe r' u ε → VanishCloseLowActualLe r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x) (C * ε) := by
  obtain ⟨A, hA₀, hA⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  obtain ⟨B, hB₀, hB⟩ := exists_lowActual_family hK hy₀ (j := k) hM
  obtain ⟨D, hD₀, hD⟩ := exists_lowActual_family hK hy₀ (j := j + k) (C := 2 ^ 14 * (M * M))
    (by positivity)
  refine ⟨2 * vanishCloseLowActualMoment ^ 2 * (A * B), by positivity, fun ha hb hus hu ↦ ?_⟩
  exact hu.comp (hA _ ha) (hB _ hb) (hD _ (ha.mul hb)) hj hk
    (fun t y ξ ↦ by rw [ha.symbol hK, hb.symbol hK, (ha.mul hb).symbol hK]) hus hr hrr

end Tools

namespace VanishCloseLowActualSymbol

variable {K : Set Space} {y₀ : Space} {j k M M' : ℝ} {a b : Sym} {u v : FT → ℂ}

private theorem op_add (ha : VanishCloseLowActualSymbol K y₀ j M a) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hj : |j| ≤ 8) (hu : VanishCloseLowActualBounded u)
    (hv : VanishCloseLowActualBounded v) (x : FT) :
    Op y₀ a (fun x ↦ u x + v x) x = Op y₀ a u x + Op y₀ a v x := by
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j) ha.nonneg
  exact vanishCloseLowActualOp_add (hD a ha) hj hu hv x

private theorem op_bounded (ha : VanishCloseLowActualSymbol K y₀ j M a) (hK : IsCompact K)
    (hy₀ : y₀ ∉ K) (hj : |j| ≤ 4) (hu : Measurable u) (hs : VanishCloseLowActualSlices u) :
    VanishCloseLowActualBounded (Op y₀ a u) := by
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j) ha.nonneg
  exact .op (hD a ha) hj hu hs

end VanishCloseLowActualSymbol

private theorem slices_smul {u : FT → ℂ} (hu : VanishCloseLowActualSlices u) (c : ℝ → ℂ) :
    VanishCloseLowActualSlices fun x ↦ c x.1 * u x := fun t ↦
  let ⟨R, B, hB⟩ := hu t
  ⟨R, ‖c t‖ * B, fun ξ ↦ ⟨(norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hB ξ).1 (norm_nonneg _)), fun h ↦
      mul_eq_zero_of_right _ ((hB ξ).2 h)⟩⟩

private theorem op_smul (y₀ : Space) (s : Sym) (c : ℝ → ℂ) (u : FT → ℂ) (x : FT) :
    Op y₀ s (fun x ↦ c x.1 * u x) x = c x.1 * Op y₀ s u x :=
  vanishCloseLowActualOp_smul _ c u x

end NLW
