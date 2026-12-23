module

public import NLW.Acoustic.VanishCloseLowActualExpand
public import NLW.Acoustic.VanishCloseLowActualForcing

import all NLW.Acoustic.VanishCloseLowActualDecay
import all NLW.Acoustic.VanishCloseLowActualForcing
import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The forcing of a signed field to the order of the coefficients

Step 3 of the proof of Lemma 8.11. The forcing of a signed field is the sum of the terms with the
rates `r₁`, `r₂` of the entries, of the terms with the Poisson brackets of the drift with the
entries, and of the errors of the rows, up to an error which is small in `L²`.

* `exists_lowActual_forcing_expand_le`: the statement for symbols whose brackets with the functions
  of the root vanish.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

variable {K : Set Space} {y₀ : Space}

/-- The forcing of a signed field, up to an error which is small in `L²`. -/
theorem exists_lowActual_forcing_expand_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {d l π q₁ q₂ r₁ r₂ : Sym} {c : Fin 4 → ℝ → ℂ}
      {U V U' V' e₁ e₂ : FT → ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
      VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂ →
      VanishCloseLowActualJet K y₀ 1 M d → VanishCloseLowActualJet K y₀ 2 M l →
      VanishCloseLowActualJet K y₀ 1 M π → VanishCloseLowActualJet K y₀ 1 M q₁ →
      VanishCloseLowActualJet K y₀ 0 M q₂ → VanishCloseLowActualSymbol K y₀ 1 M r₁ →
      VanishCloseLowActualSymbol K y₀ 0 M r₂ →
      (∀ t y ξ, vanishCloseLowActualPoisson l q₁ t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson l q₂ t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson q₁ π t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson q₂ π t y ξ = 0) →
      Le 0 (fun x ↦ vanishCloseLowActualForcing y₀ s d π q₁ q₂
        (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
        (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V' x -
          ((Op y₀ r₁ U x + Op y₀ r₂ V x + Op y₀ q₁ e₁ x + Op y₀ q₂ e₂ x) +
            (Op y₀ (vanishCloseLowActualPoisson d q₁) U x +
              Op y₀ (vanishCloseLowActualPoisson d q₂) V x))) (C * ε) := by
  have hM2 : 0 ≤ 2 * M := by positivity
  have hMM : M ≤ 2 * M := by linarith only [hM]
  obtain ⟨B₁, hB₁, b₁⟩ := exists_lowActual_jet_comp_le hK hy₀ (j := 1) (k := 1) (r := 0)
    (r' := 0) hM2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₂, hB₂, b₂⟩ := exists_lowActual_jet_comp_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := -1) hM2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₃, hB₃, b₃⟩ := exists_lowActual_jet_comp_zero_le hK hy₀ (j := 1) (k := 2) (r := 0)
    (r' := 1) hM2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₄, hB₄, b₄⟩ := exists_lowActual_jet_comp_zero_le hK hy₀ (j := 0) (k := 2) (r := 0)
    (r' := 0) hM2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B₅, hB₅, b₅⟩ := exists_lowActual_jet_comp_le hK hy₀ (j := 1) (k := 0) (r := 0)
    (r' := -1) hM2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(B₁ + B₂) + (B₃ + B₃) + (B₄ + B₄) + (B₁ + B₅), by positivity, ?_⟩
  intro ε d l π q₁ q₂ r₁ r₂ c U V U' V' e₁ e₂ s hs h hd hl hπ hq₁ hq₂ hr₁ hr₂ z₁ z₂ z₃ z₄
  have hG : VanishCloseLowActualJet K y₀ 1 (2 * M) fun t y ξ ↦ d t y ξ - s * π t y ξ := by
    have h₁ := hd.add (hπ.const_mul (c := fun _ ↦ -s) measurable_const
      fun _ ↦ (norm_neg s).trans_le hs)
    have hf : (fun t y ξ ↦ d t y ξ - s * π t y ξ) = fun t y ξ ↦ d t y ξ + -s * π t y ξ := by
      funext t y ξ
      ring
    rw [hf]
    exact h₁.mono (by linarith only)
  have hI {u : FT → ℂ} {D : ℝ} (hu : Le 0 u D) {z : ℂ} (hz : ‖z‖ = 1) : Le 0 (fun x ↦ z * u x) D :=
    (hu.mul (c := fun _ ↦ z) measurable_const zero_le_one fun _ _ ↦ hz.le).mono (one_mul D).le
  have hn : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hPG {q : Sym} (hz : ∀ t y ξ, vanishCloseLowActualPoisson q π t y ξ = 0) :
      vanishCloseLowActualPoisson q (fun t y ξ ↦ d t y ξ - s * π t y ξ) =
        fun t y ξ ↦ -1 * vanishCloseLowActualPoisson d q t y ξ := by
    funext t y ξ
    have hf : (fun t y ξ ↦ d t y ξ - s * π t y ξ) = fun t y ξ ↦ d t y ξ + -s * π t y ξ := by
      funext t y ξ
      ring
    rw [hf, VanishCloseLowActualJet.poisson_add hd (hπ.const_mul (c := fun _ ↦ -s) measurable_const
      fun _ ↦ (norm_neg s).trans_le hs), VanishCloseLowActualJet.poisson_const_mul hπ (fun _ ↦ -s),
      hz, vanishCloseLowActualPoisson_swap]
    ring
  have q₁' := hq₁.mono hMM
  have q₂' := hq₂.mono hMM
  have d' := hd.mono hMM
  have l' := hl.mono hMM
  have dU := VanishCloseLowActualDecay.of_slices h.measurable₁ h.slices₁
  have dV := VanishCloseLowActualDecay.of_slices h.measurable₂ h.slices₂
  have dc {u : FT → ℂ} (hu : Measurable u) (hs : VanishCloseLowActualSlices u) (i : Fin 4) :
      VanishCloseLowActualDecay fun x ↦ c i x.1 * u x :=
    .of_slices (((h.coefficient i).comp measurable_fst).mul hu) (slices_smul hs _)
  have t₂ := (hI (b₁ q₁' d' dU h.small₁) hn).add (hI (b₂ q₂' d' dV h.small₂) hn)
  have t₃ := (b₃ q₁' l' z₁ (dc h.measurable₁ h.slices₁ 0) h.small₃).add
    (b₃ q₁' l' z₁ (dc h.measurable₂ h.slices₂ 1) h.small₄)
  have t₄ := (b₄ q₂' l' z₂ (dc h.measurable₁ h.slices₁ 2) h.small₅).add
    (b₄ q₂' l' z₂ (dc h.measurable₂ h.slices₂ 3) h.small₆)
  have t₅ := (hI (b₁ hG q₁' dU h.small₁) Complex.norm_I).add
    (hI (b₅ hG q₂' dV h.small₂) Complex.norm_I)
  have hsum := ((t₂.add t₃).sub t₄).add t₅
  refine ((congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp hsum).mono (by linarith only)
  rw [vanishCloseLowActualForcing_eq (s := s) hK hy₀ h hπ.symbol hq₁.symbol hq₂.symbol hr₁ hr₂ x,
    hPG z₃, hPG z₄, vanishCloseLowActualOp_symbol_smul, vanishCloseLowActualOp_symbol_smul]
  linear_combination (Op y₀ (vanishCloseLowActualPoisson d q₁) U x +
    Op y₀ (vanishCloseLowActualPoisson d q₂) V x) * Complex.I_mul_I

end NLW
