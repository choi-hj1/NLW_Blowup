module

public import NLW.Acoustic.VanishCloseLowActualSystem

import all NLW.Acoustic.VanishCloseLowActualSystem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bound of the forcing of the signed low fields

Lemma 8.7 and step 3 of the proof of Lemma 8.11.

* `vanishCloseLowActualForcing_eq`: the forcing is a sum of errors of products and small terms.
* `exists_lowActual_forcing_le`: the forcing is small in the norm with weight `⟨ξ⟩⁻¹`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp

variable {K : Set Space} {y₀ : Space} {M ε : ℝ} {d l π q₁ q₂ r₁ r₂ : Sym} {c : Fin 4 → ℝ → ℂ}
  {U V U' V' e₁ e₂ : FT → ℂ} {s : ℂ}

private theorem op_amp_add {j k M M' : ℝ} {a b : Sym} {u : FT → ℂ}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) (hb : VanishCloseLowActualSymbol K y₀ k M' b)
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hj : |j| ≤ 8) (hk : |k| ≤ 8)
    (hu : VanishCloseLowActualBounded u) (x : FT) :
    Op y₀ (fun t y ξ ↦ a t y ξ + b t y ξ) u x = Op y₀ a u x + Op y₀ b u x :=
  vanishCloseLowActualOp_amp_add ha hb hK hy₀ hj hk hu x

private theorem op_amp_smul (c : ℝ → ℂ) (a : Sym) (u : FT → ℂ) (x : FT) :
    Op y₀ (fun t y ξ ↦ c t * a t y ξ) u x = c x.1 * Op y₀ a u x :=
  vanishCloseLowActualOp_amp_smul y₀ c a u x

/-- The operator of a combination of three symbols. -/
private theorem op_amp_combination {j k m A B D : ℝ} {a b e : Sym} {u : FT → ℂ} {α β γ : ℝ → ℂ}
    (hα : Measurable α) (hβ : Measurable β) (hγ : Measurable γ) {N : ℝ} (hαN : ∀ t, ‖α t‖ ≤ N)
    (hβN : ∀ t, ‖β t‖ ≤ N) (hγN : ∀ t, ‖γ t‖ ≤ N)
    (ha : VanishCloseLowActualSymbol K y₀ j A a) (hb : VanishCloseLowActualSymbol K y₀ k B b)
    (he : VanishCloseLowActualSymbol K y₀ m D e) (hj : j ∈ Icc (0 : ℝ) 3) (hk : k ∈ Icc (0 : ℝ) 3)
    (hm : m ∈ Icc (0 : ℝ) 3) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hu : VanishCloseLowActualBounded u) (x : FT) :
    (∃ E, VanishCloseLowActualSymbol K y₀ 3 E fun t y ξ ↦
      α t * a t y ξ + β t * b t y ξ + γ t * e t y ξ) ∧
    Op y₀ (fun t y ξ ↦ α t * a t y ξ + β t * b t y ξ + γ t * e t y ξ) u x =
      α x.1 * Op y₀ a u x + β x.1 * Op y₀ b u x + γ x.1 * Op y₀ e u x := by
  have h₁ := (ha.const_mul hα hαN).of_le hj.2
  have h₂ := (hb.const_mul hβ hβN).of_le hk.2
  have h₃ := (he.const_mul hγ hγN).of_le hm.2
  have h3 : |(3 : ℝ)| ≤ 8 := by norm_num
  refine ⟨⟨_, (h₁.add h₂).add h₃⟩, ?_⟩
  rw [op_amp_add (h₁.add h₂) h₃ hK hy₀ h3 h3 hu, op_amp_add h₁ h₂ hK hy₀ h3 h3 hu, op_amp_smul,
    op_amp_smul, op_amp_smul]

/-- The operator of the first main symbol with its remainder. -/
private theorem op_main₁ (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hl : VanishCloseLowActualSymbol K y₀ 2 M l) (hc : ∀ i, Measurable (c i))
    (hcM : ∀ i t, ‖c i t‖ ≤ M)
    (hπ : VanishCloseLowActualSymbol K y₀ 1 M π) (hq₁ : VanishCloseLowActualSymbol K y₀ 1 M q₁)
    (hq₂ : VanishCloseLowActualSymbol K y₀ 0 M q₂) (hr₁ : VanishCloseLowActualSymbol K y₀ 1 M r₁)
    (hU : VanishCloseLowActualBounded U) (x : FT) :
    Op y₀ (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ) U x =
      -(c 0 x.1) * Op y₀ (fun t y ξ ↦ q₁ t y ξ * l t y ξ) U x +
        c 2 x.1 * Op y₀ (fun t y ξ ↦ q₂ t y ξ * l t y ξ) U x +
        Complex.I * s * Op y₀ (fun t y ξ ↦ π t y ξ * q₁ t y ξ) U x + Op y₀ r₁ U x := by
  obtain ⟨⟨_, hm⟩, he⟩ := op_amp_combination (α := fun t ↦ -(c 0 t)) (β := c 2)
    (γ := fun _ ↦ Complex.I * s) (N := max M ‖Complex.I * s‖) (hc 0).neg (hc 2) measurable_const
    (fun t ↦ (norm_neg _).trans_le ((hcM 0 t).trans (le_max_left _ _)))
    (fun t ↦ (hcM 2 t).trans (le_max_left _ _)) (fun _ ↦ le_max_right _ _)
    (hq₁.mul hl) (hq₂.mul hl) (hπ.mul hq₁) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) hK hy₀ hU x
  rw [← he]
  exact op_amp_add hm hr₁ hK hy₀ (by norm_num) (by norm_num) hU x

/-- The operator of the second main symbol with its remainder. -/
private theorem op_main₂ (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hl : VanishCloseLowActualSymbol K y₀ 2 M l) (hc : ∀ i, Measurable (c i))
    (hcM : ∀ i t, ‖c i t‖ ≤ M)
    (hπ : VanishCloseLowActualSymbol K y₀ 1 M π) (hq₁ : VanishCloseLowActualSymbol K y₀ 1 M q₁)
    (hq₂ : VanishCloseLowActualSymbol K y₀ 0 M q₂) (hr₂ : VanishCloseLowActualSymbol K y₀ 0 M r₂)
    (hV : VanishCloseLowActualBounded V) (x : FT) :
    Op y₀ (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) V x =
      -(c 1 x.1) * Op y₀ (fun t y ξ ↦ q₁ t y ξ * l t y ξ) V x +
        c 3 x.1 * Op y₀ (fun t y ξ ↦ q₂ t y ξ * l t y ξ) V x +
        Complex.I * s * Op y₀ (fun t y ξ ↦ π t y ξ * q₂ t y ξ) V x - Op y₀ q₁ V x +
          Op y₀ r₂ V x := by
  obtain ⟨⟨_, hm⟩, he⟩ := op_amp_combination (α := fun t ↦ -(c 1 t)) (β := c 3)
    (γ := fun _ ↦ Complex.I * s) (N := max M ‖Complex.I * s‖) (hc 1).neg (hc 3) measurable_const
    (fun t ↦ (norm_neg _).trans_le ((hcM 1 t).trans (le_max_left _ _)))
    (fun t ↦ (hcM 3 t).trans (le_max_left _ _)) (fun _ ↦ le_max_right _ _)
    (hq₁.mul hl) (hq₂.mul hl) (hπ.mul hq₂) (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
    (by norm_num [mem_Icc]) hK hy₀ hV x
  have hn := (hq₁.const_mul (c := fun _ ↦ -1) measurable_const (D := 1)
    (fun _ ↦ by simp)).of_le (by norm_num : (1 : ℝ) ≤ 3)
  have hf : (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) =
      fun t y ξ ↦ ((-(c 1 t) * (q₁ t y ξ * l t y ξ) + c 3 t * (q₂ t y ξ * l t y ξ) +
        Complex.I * s * (π t y ξ * q₂ t y ξ)) + -1 * q₁ t y ξ) + r₂ t y ξ := by
    funext t y ξ
    rw [vanishCloseLowActualMain₂]
    ring
  rw [hf, op_amp_add (hm.add hn) hr₂ hK hy₀ (by norm_num) (by norm_num) hV,
    op_amp_add hm hn hK hy₀ (by norm_num) (by norm_num) hV, he,
    op_amp_smul (fun _ ↦ -1) q₁ V x]
  ring

/-- The operator of the product with the generator. -/
private theorem op_generator (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j : ℝ} {q : Sym} {u : FT → ℂ}
    (hd : VanishCloseLowActualSymbol K y₀ 1 M d) (hπ : VanishCloseLowActualSymbol K y₀ 1 M π)
    (hq : VanishCloseLowActualSymbol K y₀ j M q) (hj : |1 + j| ≤ 8)
    (hu : VanishCloseLowActualBounded u) (x : FT) :
    Op y₀ (fun t y ξ ↦ (d t y ξ - s * π t y ξ) * q t y ξ) u x =
      Op y₀ (fun t y ξ ↦ q t y ξ * d t y ξ) u x -
        s * Op y₀ (fun t y ξ ↦ π t y ξ * q t y ξ) u x := by
  have h₂ := (hπ.mul hq).const_mul (c := fun _ ↦ -s) measurable_const (D := ‖s‖)
    fun _ ↦ (norm_neg s).le
  have hf : (fun t y ξ ↦ (d t y ξ - s * π t y ξ) * q t y ξ) =
      fun t y ξ ↦ d t y ξ * q t y ξ + -s * (π t y ξ * q t y ξ) := by
    funext t y ξ
    ring
  have hg : (fun t y ξ ↦ q t y ξ * d t y ξ) = fun t y ξ ↦ d t y ξ * q t y ξ := by
    funext t y ξ
    ring
  rw [hf, hg, op_amp_add (hd.mul hq) h₂ hK hy₀ hj hj hu, op_amp_smul (fun _ ↦ -s)]
  ring

/-- The forcing is a sum of errors of products and of small terms: the main symbols cancel. -/
private theorem vanishCloseLowActualForcing_eq (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (h : VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂)
    (hπ : VanishCloseLowActualSymbol K y₀ 1 M π) (hq₁ : VanishCloseLowActualSymbol K y₀ 1 M q₁)
    (hq₂ : VanishCloseLowActualSymbol K y₀ 0 M q₂) (hr₁ : VanishCloseLowActualSymbol K y₀ 1 M r₁)
    (hr₂ : VanishCloseLowActualSymbol K y₀ 0 M r₂) (x : FT) :
    vanishCloseLowActualForcing y₀ s d π q₁ q₂
      (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
      (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V' x =
    (Op y₀ r₁ U x + Op y₀ r₂ V x + Op y₀ q₁ e₁ x + Op y₀ q₂ e₂ x) +
    (-Complex.I * (Op y₀ q₁ (Op y₀ d U) x - Op y₀ (fun t y ξ ↦ q₁ t y ξ * d t y ξ) U x) +
      -Complex.I * (Op y₀ q₂ (Op y₀ d V) x - Op y₀ (fun t y ξ ↦ q₂ t y ξ * d t y ξ) V x)) +
    ((Op y₀ q₁ (Op y₀ l fun x ↦ c 0 x.1 * U x) x -
        Op y₀ (fun t y ξ ↦ q₁ t y ξ * l t y ξ) (fun x ↦ c 0 x.1 * U x) x) +
      (Op y₀ q₁ (Op y₀ l fun x ↦ c 1 x.1 * V x) x -
        Op y₀ (fun t y ξ ↦ q₁ t y ξ * l t y ξ) (fun x ↦ c 1 x.1 * V x) x)) -
    ((Op y₀ q₂ (Op y₀ l fun x ↦ c 2 x.1 * U x) x -
        Op y₀ (fun t y ξ ↦ q₂ t y ξ * l t y ξ) (fun x ↦ c 2 x.1 * U x) x) +
      (Op y₀ q₂ (Op y₀ l fun x ↦ c 3 x.1 * V x) x -
        Op y₀ (fun t y ξ ↦ q₂ t y ξ * l t y ξ) (fun x ↦ c 3 x.1 * V x) x)) +
    (Complex.I * (Op y₀ (fun t y ξ ↦ d t y ξ - s * π t y ξ) (Op y₀ q₁ U) x -
        Op y₀ (fun t y ξ ↦ (d t y ξ - s * π t y ξ) * q₁ t y ξ) U x) +
      Complex.I * (Op y₀ (fun t y ξ ↦ d t y ξ - s * π t y ξ) (Op y₀ q₂ V) x -
        Op y₀ (fun t y ξ ↦ (d t y ξ - s * π t y ξ) * q₂ t y ξ) V x)) := by
  have hU : VanishCloseLowActualBounded U := .of_slices h.measurable₁ h.slices₁
  have hV : VanishCloseLowActualBounded V := .of_slices h.measurable₂ h.slices₂
  have h1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have h1' : |(1 : ℝ)| ≤ 8 := by norm_num
  have h0' : |(0 : ℝ)| ≤ 8 := by norm_num
  have h0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have h2 : |(2 : ℝ)| ≤ 4 := by norm_num
  have h2' : |(2 : ℝ)| ≤ 8 := by norm_num
  have hcb {u : FT → ℂ} (hu : Measurable u) (hs : VanishCloseLowActualSlices u) (i : Fin 4) :
      VanishCloseLowActualBounded (Op y₀ l fun x ↦ c i x.1 * u x) :=
    h.square.op_bounded hK hy₀ h2 (((h.coefficient i).comp measurable_fst).mul hu)
      (slices_smul hs _)
  have hdU := (h.drift.op_bounded hK hy₀ h1 h.measurable₁ h.slices₁).smul
    (c := fun _ ↦ -Complex.I) measurable_const
  have hdV := (h.drift.op_bounded hK hy₀ h1 h.measurable₂ h.slices₂).smul
    (c := fun _ ↦ -Complex.I) measurable_const
  have b₀ := hcb h.measurable₁ h.slices₁ 0
  have b₁ := hcb h.measurable₂ h.slices₂ 1
  have b₂ := (hcb h.measurable₁ h.slices₁ 2).smul (c := fun _ ↦ -1) measurable_const
  have b₃ := (hcb h.measurable₂ h.slices₂ 3).smul (c := fun _ ↦ -1) measurable_const
  have hU' : U' = fun x ↦ (((-Complex.I * Op y₀ d U x + V x) +
      Op y₀ l (fun x ↦ c 0 x.1 * U x) x) + Op y₀ l (fun x ↦ c 1 x.1 * V x) x) + e₁ x := by
    funext x
    rw [h.row₁ x, h.square.op_add hK hy₀ h2' (hU.smul (h.coefficient 0))
      (hV.smul (h.coefficient 1))]
    ring
  have hV' : V' = fun x ↦ ((-Complex.I * Op y₀ d V x +
      -1 * Op y₀ l (fun x ↦ c 2 x.1 * U x) x) + -1 * Op y₀ l (fun x ↦ c 3 x.1 * V x) x) +
        e₂ x := by
    funext x
    rw [h.row₂ x, h.square.op_add hK hy₀ h2' (hU.smul (h.coefficient 2))
      (hV.smul (h.coefficient 3))]
    ring
  have a₁ : Op y₀ q₁ U' x = -Complex.I * Op y₀ q₁ (Op y₀ d U) x + Op y₀ q₁ V x +
      Op y₀ q₁ (Op y₀ l fun x ↦ c 0 x.1 * U x) x + Op y₀ q₁ (Op y₀ l fun x ↦ c 1 x.1 * V x) x +
        Op y₀ q₁ e₁ x := by
    rw [hU', hq₁.op_add hK hy₀ h1' (((hdU.add hV).add b₀).add b₁) h.bounded₁,
      hq₁.op_add hK hy₀ h1' ((hdU.add hV).add b₀) b₁, hq₁.op_add hK hy₀ h1' (hdU.add hV) b₀,
      hq₁.op_add hK hy₀ h1' hdU hV, op_smul y₀ q₁ (fun _ ↦ -Complex.I)]
  have a₂ : Op y₀ q₂ V' x = -Complex.I * Op y₀ q₂ (Op y₀ d V) x -
      Op y₀ q₂ (Op y₀ l fun x ↦ c 2 x.1 * U x) x - Op y₀ q₂ (Op y₀ l fun x ↦ c 3 x.1 * V x) x +
        Op y₀ q₂ e₂ x := by
    rw [hV', hq₂.op_add hK hy₀ h0' ((hdV.add b₂).add b₃) h.bounded₂,
      hq₂.op_add hK hy₀ h0' (hdV.add b₂) b₃, hq₂.op_add hK hy₀ h0' hdV b₂,
      op_smul y₀ q₂ (fun _ ↦ -Complex.I), op_smul y₀ q₂ (fun _ ↦ -1), op_smul y₀ q₂ (fun _ ↦ -1)]
    ring
  have hG : VanishCloseLowActualSymbol K y₀ 1 (M + ‖s‖ * M) fun t y ξ ↦ d t y ξ - s * π t y ξ := by
    have h₁ := h.drift.add (hπ.const_mul (c := fun _ ↦ -s) measurable_const
      fun _ ↦ (norm_neg s).le)
    have hf : (fun t y ξ ↦ d t y ξ - s * π t y ξ) = fun t y ξ ↦ d t y ξ + -s * π t y ξ := by
      funext t y ξ
      ring
    rw [hf]
    exact h₁
  have a₃ := hG.op_add hK hy₀ h1' (hq₁.op_bounded hK hy₀ h1 h.measurable₁ h.slices₁)
    (hq₂.op_bounded hK hy₀ h0 h.measurable₂ h.slices₂) x
  rw [vanishCloseLowActualForcing, a₁, a₂,
    op_main₁ hK hy₀ h.square h.coefficient h.coefficient_le hπ hq₁ hq₂ hr₁ hU x,
    op_main₂ hK hy₀ h.square h.coefficient h.coefficient_le hπ hq₁ hq₂ hr₂ hV x,
    show Op y₀ (fun t y ξ ↦ d t y ξ - s * π t y ξ) (fun x ↦ Op y₀ q₁ U x + Op y₀ q₂ V x) x = _
      from a₃, op_generator hK hy₀ h.drift hπ hq₁ (by norm_num) hU x,
    op_generator hK hy₀ h.drift hπ hq₂ (by norm_num) hV x, op_smul y₀ _ (c 0), op_smul y₀ _ (c 1),
    op_smul y₀ _ (c 2), op_smul y₀ _ (c 3)]
  ring

/-- Lemma 8.7 and step 3 of the proof of Lemma 8.11. If the symbols of the signed field have the
time derivatives given by the frame equation, up to symbols of one order less, then the forcing of
the signed field is bounded by `ε` in the norm with weight `⟨ξ⟩⁻¹`. -/
theorem exists_lowActual_forcing_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {d l π q₁ q₂ r₁ r₂ : Sym} {c : Fin 4 → ℝ → ℂ}
      {U V U' V' e₁ e₂ : FT → ℂ} {s : ℂ}, ‖s‖ ≤ 1 →
      VanishCloseLowActualEquations K y₀ M ε d l c U V U' V' e₁ e₂ →
      VanishCloseLowActualSymbol K y₀ 1 M π → VanishCloseLowActualSymbol K y₀ 1 M q₁ →
      VanishCloseLowActualSymbol K y₀ 0 M q₂ → VanishCloseLowActualSymbol K y₀ 1 M r₁ →
      VanishCloseLowActualSymbol K y₀ 0 M r₂ →
      VanishCloseLowActualLe (-1) (vanishCloseLowActualForcing y₀ s d π q₁ q₂
        (fun t y ξ ↦ vanishCloseLowActualMain₁ s c l π q₁ q₂ t y ξ + r₁ t y ξ)
        (fun t y ξ ↦ vanishCloseLowActualMain₂ s c l π q₁ q₂ t y ξ + r₂ t y ξ) U V U' V')
          (C * ε) := by
  have hM2 : 0 ≤ 2 * M := by positivity
  have hMM : M ≤ 2 * M := by linarith only [hM]
  obtain ⟨A₁, hA₁, a₁⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := -1) (r' := 0) hM2
    (by norm_num) (by norm_num)
  obtain ⟨A₂, hA₂, a₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := -1) (r' := -1) hM2
    (by norm_num) (by norm_num)
  obtain ⟨B₁, hB₁, b₁⟩ := exists_lowActual_symbol_comp_le hK hy₀ (j := 1) (k := 1) (r := -1)
    (r' := 0) hM2 (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨B₂, hB₂, b₂⟩ := exists_lowActual_symbol_comp_le hK hy₀ (j := 0) (k := 1) (r := -1)
    (r' := -1) hM2 (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨B₃, hB₃, b₃⟩ := exists_lowActual_symbol_comp_le hK hy₀ (j := 1) (k := 2) (r := -1)
    (r' := 1) hM2 (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨B₄, hB₄, b₄⟩ := exists_lowActual_symbol_comp_le hK hy₀ (j := 0) (k := 2) (r := -1)
    (r' := 0) hM2 (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num) (by norm_num)
  obtain ⟨B₅, hB₅, b₅⟩ := exists_lowActual_symbol_comp_le hK hy₀ (j := 1) (k := 0) (r := -1)
    (r' := -1) hM2 (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (by norm_num) (by norm_num)
  refine ⟨((A₁ + A₂) + A₁ + A₂) + (B₁ + B₂) + (B₃ + B₃) + (B₄ + B₄) + (B₁ + B₅), by positivity,
    fun {ε d l π q₁ q₂ r₁ r₂ c U V U' V' e₁ e₂ s} hs h hπ hq₁ hq₂ hr₁ hr₂ ↦ ?_⟩
  have hG : VanishCloseLowActualSymbol K y₀ 1 (2 * M) fun t y ξ ↦ d t y ξ - s * π t y ξ := by
    have h₁ := h.drift.add (hπ.const_mul (c := fun _ ↦ -s) measurable_const
      fun _ ↦ (norm_neg s).trans_le hs)
    have hf : (fun t y ξ ↦ d t y ξ - s * π t y ξ) = fun t y ξ ↦ d t y ξ + -s * π t y ξ := by
      funext t y ξ
      ring
    rw [hf]
    exact h₁.mono (by linarith only)
  have hI {u : FT → ℂ} {D : ℝ} (hu : VanishCloseLowActualLe (-1) u D) {z : ℂ} (hz : ‖z‖ = 1) :
      VanishCloseLowActualLe (-1) (fun x ↦ z * u x) D :=
    (hu.mul (c := fun _ ↦ z) measurable_const zero_le_one fun _ _ ↦ hz.le).mono (one_mul D).le
  have hn : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have q₁' := hq₁.mono hMM
  have q₂' := hq₂.mono hMM
  have d' := h.drift.mono hMM
  have l' := h.square.mono hMM
  have t₁ := ((a₁ (hr₁.mono hMM) h.small₁).add (a₂ (hr₂.mono hMM) h.small₂)).add
    (a₁ q₁' h.small₇) |>.add (a₂ q₂' h.small₈)
  have t₂ := (hI (b₁ q₁' d' h.slices₁ h.small₁) hn).add (hI (b₂ q₂' d' h.slices₂ h.small₂) hn)
  have t₃ := (b₃ q₁' l' (slices_smul h.slices₁ (c 0)) h.small₃).add
    (b₃ q₁' l' (slices_smul h.slices₂ (c 1)) h.small₄)
  have t₄ := (b₄ q₂' l' (slices_smul h.slices₁ (c 2)) h.small₅).add
    (b₄ q₂' l' (slices_smul h.slices₂ (c 3)) h.small₆)
  have t₅ := (hI (b₁ hG q₁' h.slices₁ h.small₁) Complex.norm_I).add
    (hI (b₅ hG q₂' h.slices₂ h.small₂) Complex.norm_I)
  have hsum := (((t₁.add t₂).add t₃).sub t₄).add t₅
  have hfun := funext fun x ↦ vanishCloseLowActualForcing_eq (s := s) hK hy₀ h hπ hq₁ hq₂ hr₁ hr₂ x
  rw [hfun]
  exact hsum.mono (by linarith only)

end NLW
