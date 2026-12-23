module

public import NLW.Acoustic.VanishCloseLowActualTested

import all NLW.Acoustic.VanishCloseLowActualForcing
import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualTested
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tested forcing is a combination of the signed fields

Step 3 of the proof of Lemma 8.11. On the support of a test `q` of order zero, the rate of an entry,
its Poisson bracket with the drift and the damping of its row add up to a combination of the entries
of the two signed fields. Then `Op(q)` of the forcing of a signed field is the same combination of
the two signed fields, up to an error which is small in `L²`.

* `exists_lowActual_tested_forcing_le`: the statement for symbols.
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

/-- The operator of a combination of three symbols which is equal to a sum of two symbols. -/
private theorem op_identity (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} (hj : |j| ≤ 8)
    {a b e f f' : Sym} {c : ℂ} (ha : VanishCloseLowActualSymbol K y₀ j M a)
    (hb : VanishCloseLowActualSymbol K y₀ j M b) (he : VanishCloseLowActualSymbol K y₀ j M e)
    (hf : VanishCloseLowActualSymbol K y₀ j M f) (hf' : VanishCloseLowActualSymbol K y₀ j M f')
    (h : ∀ t y ξ, a t y ξ + b t y ξ - c * e t y ξ = f t y ξ + f' t y ξ) {u : FT → ℂ}
    (hu : VanishCloseLowActualBounded u) (x : FT) :
    Op y₀ a u x + Op y₀ b u x - c * Op y₀ e u x = Op y₀ f u x + Op y₀ f' u x := by
  have he' := he.const_mul (c := fun _ ↦ -c) measurable_const fun _ ↦ le_rfl
  have h₁ := op_amp_add (ha.add hb) he' hK hy₀ hj hj hu x
  rw [op_amp_add ha hb hK hy₀ hj hj hu, vanishCloseLowActualOp_symbol_smul] at h₁
  rw [← op_amp_add hf hf' hK hy₀ hj hj hu, sub_eq_add_neg, ← neg_mul, ← h₁]
  refine congrArg (fun s ↦ Op y₀ s u x) (funext fun t ↦ funext fun y ↦ funext fun ξ ↦ ?_)
  rw [← h]
  ring

/-- The forcing of a signed field after a test of order zero. -/
theorem exists_lowActual_tested_forcing_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε ε₁ ε₂ : ℝ} {q d l π q₁ q₂ r₁ r₂ : Sym} {c : Fin 4 → ℝ → ℂ}
      {U V U' V' e₁ e₂ : FT → ℂ} {s c₁ c₂ : ℂ} {g p₁ p₂ : Bool → Sym}, ‖s‖ ≤ 1 →
      VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂ →
      Measurable U' → VanishCloseLowActualSlices U' → Measurable V' → VanishCloseLowActualSlices V' →
      VanishCloseLowActualJet K y₀ 1 M d → VanishCloseLowActualJet K y₀ 2 M l →
      VanishCloseLowActualJet K y₀ 1 M π → VanishCloseLowActualJet K y₀ 1 M q₁ →
      VanishCloseLowActualJet K y₀ 0 M q₂ → VanishCloseLowActualSymbol K y₀ 1 M r₁ →
      VanishCloseLowActualSymbol K y₀ 0 M r₂ →
      (∀ t y ξ, vanishCloseLowActualPoisson l q₁ t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson l q₂ t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson q₁ π t y ξ = 0) →
      (∀ t y ξ, vanishCloseLowActualPoisson q₂ π t y ξ = 0) →
      VanishCloseLowActualSymbol K y₀ 0 M q →
      (∀ j, VanishCloseLowActualSymbol K y₀ 0 M (g j) ∧ VanishCloseLowActualSymbol K y₀ 1 M (p₁ j) ∧
        VanishCloseLowActualSymbol K y₀ 0 M (p₂ j)) →
      (∀ t y ξ, q t y ξ * (r₁ t y ξ + vanishCloseLowActualPoisson d q₁ t y ξ - c₁ * q₁ t y ξ) =
        g true t y ξ * p₁ true t y ξ + g false t y ξ * p₁ false t y ξ) →
      (∀ t y ξ, q t y ξ * (r₂ t y ξ + vanishCloseLowActualPoisson d q₂ t y ξ - c₂ * q₂ t y ξ) =
        g true t y ξ * p₂ true t y ξ + g false t y ξ * p₂ false t y ξ) →
      Le 0 (fun x ↦ Op y₀ (fun t y ξ ↦ q t y ξ * q₁ t y ξ) e₁ x +
        c₁ * Op y₀ (fun t y ξ ↦ q t y ξ * q₁ t y ξ) U x) ε₁ →
      Le 0 (fun x ↦ Op y₀ (fun t y ξ ↦ q t y ξ * q₂ t y ξ) e₂ x +
        c₂ * Op y₀ (fun t y ξ ↦ q t y ξ * q₂ t y ξ) V x) ε₂ →
      Le 0 (fun x ↦ Op y₀ q (vanishCloseLowActualForcing y₀ s d π q₁ q₂
          (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
          (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V') x -
        (Op y₀ (g true) (fun x ↦ Op y₀ (p₁ true) U x + Op y₀ (p₂ true) V x) x +
          Op y₀ (g false) (fun x ↦ Op y₀ (p₁ false) U x + Op y₀ (p₂ false) V x) x))
        (C * ε + ε₁ + ε₂) := by
  let N := 2 ^ 17 * (M * M) + M
  have hN : 0 ≤ N := by positivity
  have hMN : M ≤ N := le_add_of_nonneg_left (by positivity)
  obtain ⟨S, hS, hs⟩ := exists_lowActual_forcing_expand_le hK hy₀ hM
  obtain ⟨A₀, hA₀, a₀⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hM
    (by norm_num) (by norm_num)
  obtain ⟨A₁, hA₁, a₁⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := 0) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, a₂⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 0) (r := 0)
    (r' := -1) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨A₀ * S + (A₁ + A₂) * 5, by positivity, ?_⟩
  intro ε ε₁ ε₂ q d l π q₁ q₂ r₁ r₂ c U V U' V' e₁ e₂ s c₁ c₂ g p₁ p₂ hs1 h hU' hUs' hV' hVs' hd hl hπ
    hq₁ hq₂ hr₁ hr₂ z₁ z₂ z₃ z₄ hq hg i₁ i₂ s₁ s₂
  obtain ⟨de₁, de₂⟩ := h.decay_errors hK hy₀ hU' hUs' hV' hVs'
  have dU := VanishCloseLowActualDecay.of_slices h.measurable₁ h.slices₁
  have dV := VanishCloseLowActualDecay.of_slices h.measurable₂ h.slices₂
  have h0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have h1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have h0' : |(0 : ℝ)| ≤ 8 := by norm_num
  have P₁ : VanishCloseLowActualSymbol K y₀ 1 N (vanishCloseLowActualPoisson d q₁) := by
    have h₁ := (hd.poisson hq₁).mono (le_add_of_nonneg_right hM)
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at h₁
  have P₂ : VanishCloseLowActualSymbol K y₀ 0 N (vanishCloseLowActualPoisson d q₂) := by
    have h₁ := (hd.poisson hq₂).mono (le_add_of_nonneg_right hM)
    rwa [show (1 : ℝ) + 0 - 1 = 0 by norm_num] at h₁
  have hqN := hq.mono hMN
  let F := vanishCloseLowActualForcing y₀ s d π q₁ q₂
    (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
    (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V'
  have hF : VanishCloseLowActualBounded F := h.bounded_forcing hK hy₀ hU' hUs' hV' hVs' hπ.symbol
    hq₁.symbol hq₂.symbol hr₁ hr₂
  let G (x : FT) : ℂ := (Op y₀ r₁ U x + Op y₀ r₂ V x + Op y₀ q₁ e₁ x + Op y₀ q₂ e₂ x) +
    (Op y₀ (vanishCloseLowActualPoisson d q₁) U x + Op y₀ (vanishCloseLowActualPoisson d q₂) V x)
  have hR : Le 0 (fun x ↦ F x - G x) (S * ε) := hs hs1 h hd hl hπ hq₁ hq₂ hr₁ hr₂ z₁ z₂ z₃ z₄
  have b₁ := bounded_op' hK hy₀ hr₁ h1 dU
  have b₂ := bounded_op' hK hy₀ hr₂ h0 dV
  have b₃ := bounded_op' hK hy₀ hq₁.symbol h1 de₁
  have b₄ := bounded_op' hK hy₀ hq₂.symbol h0 de₂
  have b₅ := bounded_op' hK hy₀ P₁ h1 dU
  have b₆ := bounded_op' hK hy₀ P₂ h0 dV
  have hG : VanishCloseLowActualBounded G := (((b₁.add b₂).add b₃).add b₄).add (b₅.add b₆)
  have hFG : VanishCloseLowActualBounded fun x ↦ F x - G x := by
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp
      (hF.add (hG.smul (c := fun _ ↦ -1) measurable_const))
    ring
  have eF (x : FT) : Op y₀ q F x = Op y₀ q (fun x ↦ F x - G x) x +
      ((Op y₀ q (Op y₀ r₁ U) x + Op y₀ q (Op y₀ r₂ V) x + Op y₀ q (Op y₀ q₁ e₁) x +
        Op y₀ q (Op y₀ q₂ e₂) x) + (Op y₀ q (Op y₀ (vanishCloseLowActualPoisson d q₁) U) x +
          Op y₀ q (Op y₀ (vanishCloseLowActualPoisson d q₂) V) x)) := by
    rw [← hq.op_add hK hy₀ h0' b₅ b₆, ← hq.op_add hK hy₀ h0' b₁ b₂,
      ← hq.op_add hK hy₀ h0' (b₁.add b₂) b₃, ← hq.op_add hK hy₀ h0' ((b₁.add b₂).add b₃) b₄,
      ← hq.op_add hK hy₀ h0' (((b₁.add b₂).add b₃).add b₄) (b₅.add b₆)]
    refine Eq.trans ?_ (hq.op_add hK hy₀ h0' hFG hG x)
    exact congrArg (fun u ↦ Op y₀ q u x) (funext fun x ↦ (sub_add_cancel _ _).symm)
  have eY (j : Bool) (x : FT) : Op y₀ (g j) (fun x ↦ Op y₀ (p₁ j) U x + Op y₀ (p₂ j) V x) x =
      Op y₀ (g j) (Op y₀ (p₁ j) U) x + Op y₀ (g j) (Op y₀ (p₂ j) V) x :=
    (hg j).1.op_add hK hy₀ h0' (bounded_op' hK hy₀ (hg j).2.1 h1 dU)
      (bounded_op' hK hy₀ (hg j).2.2 h0 dV) x
  have hE : 0 ≤ (2 : ℝ) ^ 14 * (N * N) := by positivity
  have m₁ {a b : Sym} (ha : VanishCloseLowActualSymbol K y₀ 0 N a)
      (hb : VanishCloseLowActualSymbol K y₀ 1 N b) : VanishCloseLowActualSymbol K y₀ 1
        (2 ^ 14 * (N * N)) fun t y ξ ↦ a t y ξ * b t y ξ := by
    have h₁ := ha.mul hb
    rwa [zero_add] at h₁
  have m₂ {a b : Sym} (ha : VanishCloseLowActualSymbol K y₀ 0 N a)
      (hb : VanishCloseLowActualSymbol K y₀ 0 N b) : VanishCloseLowActualSymbol K y₀ 0
        (2 ^ 14 * (N * N)) fun t y ξ ↦ a t y ξ * b t y ξ := by
    have h₁ := ha.mul hb
    rwa [zero_add] at h₁
  have g' (j : Bool) := (hg j).1.mono hMN
  have p₁' (j : Bool) := (hg j).2.1.mono hMN
  have p₂' (j : Bool) := (hg j).2.2.mono hMN
  have q₁' := hq₁.symbol.mono hMN
  have q₂' := hq₂.symbol.mono hMN
  have iU (x : FT) := op_identity hK hy₀ (by norm_num) (m₁ hqN (hr₁.mono hMN)) (m₁ hqN P₁)
    (m₁ hqN q₁') (m₁ (g' true) (p₁' true)) (m₁ (g' false) (p₁' false)) (c := c₁)
    (fun t y ξ ↦ by rw [← i₁]; ring) dU.bounded x
  have iV (x : FT) := op_identity hK hy₀ (by norm_num) (m₂ hqN (hr₂.mono hMN)) (m₂ hqN P₂)
    (m₂ hqN q₂') (m₂ (g' true) (p₂' true)) (m₂ (g' false) (p₂' false)) (c := c₂)
    (fun t y ξ ↦ by rw [← i₂]; ring) dV.bounded x
  have t₀ := a₀ hq hR
  have t₁ := (((a₁ hqN (hr₁.mono hMN) dU h.small₁).add (a₁ hqN q₁' de₁ h.small₇)).add
    (a₁ hqN P₁ dU h.small₁)).add ((a₂ hqN (hr₂.mono hMN) dV h.small₂).add
      ((a₂ hqN q₂' de₂ h.small₈).add (a₂ hqN P₂ dV h.small₂)))
  have t₂ := ((a₁ (g' true) (p₁' true) dU h.small₁).add (a₁ (g' false) (p₁' false) dU h.small₁)).add
    ((a₂ (g' true) (p₂' true) dV h.small₂).add (a₂ (g' false) (p₂' false) dV h.small₂))
  refine ((congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp (((t₀.add t₁).sub t₂).add
    (s₁.add s₂))).mono (by linarith only)
  change _ = Op y₀ q F x - _
  rw [eF, eY, eY]
  linear_combination -iU x - iV x

end NLW
