module

public import NLW.Acoustic.VanishCloseLowActualReconstruct

import NLW.Acoustic.VanishCloseLowActualCoordinate
import all NLW.Acoustic.VanishCloseLowActualSystem
import NLW.Acoustic.VanishCloseLowActualZero
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut velocity in a band of positive frequencies

Step 4 of the proof of Lemma 8.11. The velocity `D w` of a displacement is only of size `1 / H`. In
a band where `H λ` is bounded below a symbol `a` of order zero is `H` times a symbol of order one.
Hence the operator of `a` on the velocity is the operator of a symbol of order one on the field `H D
w`, which is small, and the cutoff of the velocity at lower frequencies has no influence.

* `exists_lowActual_current_op_le`: the comparison of the cut velocity with the reconstructed field.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

variable {K : Set Space} {y₀ : Space} {κ D : ℝ}

private theorem decay_smul {u : FT → ℂ} (hu : VanishCloseLowActualDecay u) {c : ℝ → ℂ}
    (hc : Measurable c) : VanishCloseLowActualDecay fun x ↦ c x.1 * u x :=
  hu.of_norm_le ((hc.comp measurable_fst).mul hu.measurable) fun t ↦
    ⟨‖c t‖, fun _ ↦ norm_mul_le _ _⟩

/-- Step 4 of the proof of Lemma 8.11. Let `H a E λ = a` for symbols `a`, `E` of order zero, and let
`S` be a multiplier which is `1` where `a` does not vanish. Then `Op(a)` of `Op(E) Op(λ) (H (Z + d
X))` is `Op(a) (S Z)` up to an error which is small in `L²`. Only the smallness of `H Z` and of `X`,
`H X` in `L²` is used. -/
theorem exists_lowActual_current_op_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ) {M : ℝ}
    (hM : 0 ≤ M) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ → Space → Mat} {H : ℝ → ℝ} {a E : Sym} {S : ℝ → Space → ℝ}
      {Z X : FT → ℂ} {ε : ℝ}, VanishCloseLowActualField K y₀ D A →
      (∀ t y v, κ * ‖v‖ ^ 2 ≤ ⟪v, A t y v⟫_ℝ) → Measurable H →
      VanishCloseLowActualSymbol K y₀ 0 M a → VanishCloseLowActualSymbol K y₀ 0 M E →
      VanishCloseLowActualSymbol K y₀ 0 M (fun t _ ξ ↦ ((1 - S t ξ : ℝ) : ℂ)) →
      (∀ t y ξ, (H t : ℂ) * (a t y ξ * E t y ξ * vanishCloseLowActualLength A t y ξ) = a t y ξ) →
      (∀ t y ξ, a t y ξ ≠ 0 → S t ξ = 1) → VanishCloseLowActualDecay Z →
      VanishCloseLowActualDecay X → Le 0 (fun x : FT ↦ (H x.1 : ℂ) * Z x) ε → Le 0 X ε →
      Le 0 (fun x : FT ↦ (H x.1 : ℂ) * X x) ε →
      VanishCloseLowActualBounded (Op y₀ E (Op y₀ (vanishCloseLowActualLength A)
        fun x ↦ (H x.1 : ℂ) * (Z x + (d : ℂ) * X x))) ∧
      Le 0 (fun x ↦ Op y₀ a (Op y₀ E (Op y₀ (vanishCloseLowActualLength A)
        fun x ↦ (H x.1 : ℂ) * (Z x + (d : ℂ) * X x))) x -
          Op y₀ a (fun x ↦ (S x.1 x.2 : ℂ) * Z x) x) (C * ε) := by
  obtain ⟨M₁, hM₁, hroot⟩ := exists_lowActual_root_symbol K y₀ D hκ
  let N₁ := 2 ^ 14 * (M * M)
  let N₂ := 2 ^ 14 * (N₁ * M₁)
  let N := M + M₁ + N₁ + N₂
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  have hN : 0 ≤ N := by positivity
  obtain ⟨C₁, hC₁, hc₁⟩ := exists_lowActual_symbol_comp_bounded_le hK hy₀ (j := 0) (k := 0) (r := 0)
    (r' := -1) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hc₂⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := 1) (r := 0)
    (r' := 0) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hc₃⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 1) (k := 0) (r := 0)
    (r' := 0) hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, hop⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 0) (r := 0) (r' := 0) hN
    (by norm_num) (by norm_num)
  obtain ⟨C₅, hC₅, hop'⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := 1) (r := -1) (r' := 0) hN
    (by norm_num) (by norm_num)
  refine ⟨C₁ * (C₅ * (1 + |d|)) + C₂ * (1 + |d|) + C₃ + |d| * C₄, by positivity, ?_⟩
  intro A H a E S Z X ε hA hell hHm ha hE hS hid hSa hZd hXd hZ hX hHX
  have hl : VanishCloseLowActualSymbol K y₀ 1 N (vanishCloseLowActualLength A) :=
    (hroot hA hell).mono (by dsimp only [N]; linarith only [hM, hN₁, hN₂])
  have hMN : M ≤ N := by dsimp only [N]; linarith only [hM₁, hN₁, hN₂]
  have ha' := ha.mono hMN
  have hE' := hE.mono hMN
  let f : Sym := fun t y ξ ↦ a t y ξ * E t y ξ
  let s : Sym := fun t y ξ ↦ f t y ξ * vanishCloseLowActualLength A t y ξ
  have hf₀ : VanishCloseLowActualSymbol K y₀ 0 N₁ f := by
    have h := ha.mul hE
    rwa [add_zero] at h
  have hf := hf₀.mono (show N₁ ≤ N by dsimp only [N]; linarith only [hM, hM₁, hN₂])
  have hs : VanishCloseLowActualSymbol K y₀ 1 N s := by
    have h := hf₀.mul (hroot hA hell)
    rw [zero_add] at h
    exact h.mono (by dsimp only [N]; linarith only [hM, hM₁, hN₁])
  have hHm' : Measurable fun t ↦ (H t : ℂ) := Complex.measurable_ofReal.comp hHm
  -- the operator of `s` on `H u` is the operator of `a` on `u`
  have hHs (u : FT → ℂ) (x : FT) : Op y₀ s (fun x ↦ (H x.1 : ℂ) * u x) x = Op y₀ a u x := by
    have h₁ : Op y₀ s (fun x ↦ (H x.1 : ℂ) * u x) x = (H x.1 : ℂ) * Op y₀ s u x :=
      vanishCloseLowActualOp_smul _ (fun t ↦ (H t : ℂ)) u x
    have h₂ : Op y₀ (fun t y ξ ↦ (H t : ℂ) * s t y ξ) u x = (H x.1 : ℂ) * Op y₀ s u x :=
      vanishCloseLowActualOp_amp_smul y₀ (fun t ↦ (H t : ℂ)) s u x
    rw [h₁, ← h₂]
    exact congrArg (fun s : Sym ↦ Op y₀ s u x) (funext fun t ↦ funext fun y ↦ funext fun ξ ↦ hid t y ξ)
  -- the fields
  let V : FT → ℂ := fun x ↦ (H x.1 : ℂ) * Z x
  let W : FT → ℂ := fun x ↦ (H x.1 : ℂ) * (Z x + (d : ℂ) * X x)
  have hdX : VanishCloseLowActualDecay fun x ↦ (d : ℂ) * X x :=
    decay_smul hXd (c := fun _ ↦ (d : ℂ)) measurable_const
  have hVd : VanishCloseLowActualDecay V := decay_smul hZd hHm'
  have hWd : VanishCloseLowActualDecay W := decay_smul (hZd.add hdX) hHm'
  have hW : Le 0 W ((1 + |d|) * ε) := by
    have h₁ := hZ.add (hHX.mul (c := fun _ ↦ (d : ℂ)) measurable_const (abs_nonneg d)
      fun x _ ↦ (Complex.norm_real d).le)
    refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) ?_).mp h₁
    · change (H x.1 : ℂ) * Z x + (d : ℂ) * ((H x.1 : ℂ) * X x) = (H x.1 : ℂ) * (Z x + (d : ℂ) * X x)
      ring
    · ring
  let z := Op y₀ (vanishCloseLowActualLength A) W
  have hzb : VanishCloseLowActualBounded z := by
    obtain ⟨_, _, hF⟩ := exists_lowActual_family hK hy₀ (j := 1) hl.nonneg
    exact hWd.op (hF _ hl) (by norm_num)
  have hz : Le (-1) z (C₅ * ((1 + |d|) * ε)) := hop' hl hW
  refine ⟨hE.op_bounded hK hy₀ le_rfl hzb, ?_⟩
  -- the three compositions
  have e₁ : Le 0 (fun x ↦ Op y₀ a (Op y₀ E z) x - Op y₀ f z x) (C₁ * (C₅ * ((1 + |d|) * ε))) :=
    hc₁ ha' hE' hzb hz
  have e₂ : Le 0 (fun x ↦ Op y₀ f z x - Op y₀ s W x) (C₂ * ((1 + |d|) * ε)) := hc₂ hf hl hWd hW
  have e₃ := hc₃ hs (hS.mono hMN) hVd hZ
  have e₄ : Le 0 (fun x ↦ (d : ℂ) * Op y₀ a X x) (|d| * (C₄ * ε)) :=
    (hop ha' hX).mul (c := fun _ ↦ (d : ℂ)) measurable_const (abs_nonneg d)
      fun x _ ↦ (Complex.norm_real d).le
  have hzero (x : FT) : Op y₀ (fun t y ξ ↦ s t y ξ * ((1 - S t ξ : ℝ) : ℂ)) V x = 0 := by
    have h₁ : (fun t y ξ ↦ s t y ξ * ((1 - S t ξ : ℝ) : ℂ) : Sym) = fun t y ξ ↦ (0 : ℂ) * s t y ξ := by
      funext t y ξ
      by_cases h : a t y ξ = 0
      · simp only [s, f, h, zero_mul]
      · rw [hSa t y ξ h, sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [h₁]
    exact (vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ (0 : ℂ)) s V x).trans (zero_mul _)
  -- the field with the complementary cutoff
  have hSm : Measurable fun x : FT ↦ ((1 - S x.1 x.2 : ℝ) : ℂ) := by
    have h : Measurable fun x : FT ↦ (x.1, (0 : Space), x.2) := by fun_prop
    exact hS.measurable.comp h
  have hSb (t : ℝ) (ξ : Space) : ‖((1 - S t ξ : ℝ) : ℂ)‖ ≤ M := by
    have h := hS.jets t 0 (Nat.zero_le _) 0 ξ
    have hJ := (japaneseBracket_pos ξ).ne'
    rw [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one] at h
    dsimp only at h
    rwa [smul_inv_smul₀ hJ] at h
  let R : FT → ℂ := fun x ↦ ((1 - S x.1 x.2 : ℝ) : ℂ) * Z x
  have hRd : VanishCloseLowActualDecay R := hZd.of_norm_le (hSm.mul hZd.measurable) fun t ↦
    ⟨M, fun ξ ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hSb t ξ) (norm_nonneg _))⟩
  let R' : FT → ℂ := fun x ↦ (S x.1 x.2 : ℂ) * Z x
  have hR'e : R' = fun x ↦ Z x + -1 * R x := funext fun x ↦ by
    simp only [R', R, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hR'b : VanishCloseLowActualBounded R' := by
    rw [hR'e]
    exact hZd.bounded.add (hRd.bounded.smul (c := fun _ ↦ (-1 : ℂ)) measurable_const)
  have h08 : |(0 : ℝ)| ≤ 8 := by norm_num
  have hsplit (x : FT) : Op y₀ a Z x = Op y₀ a R' x + Op y₀ a R x := by
    rw [← ha'.op_add hK hy₀ h08 hR'b hRd.bounded]
    refine congrArg (Op y₀ a · x) (funext fun x ↦ ?_)
    simp only [R', R, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hR (x : FT) : Op y₀ s (Op y₀ (fun t _ ξ ↦ ((1 - S t ξ : ℝ) : ℂ)) V) x = Op y₀ a R x := by
    rw [← hHs]
    refine congrArg (Op y₀ s · x) (funext fun x ↦ ?_)
    rw [vanishCloseLowActualSymbolOp_multiplier y₀ (fun t ξ ↦ ((1 - S t ξ : ℝ) : ℂ)) V x]
    change _ * ((H x.1 : ℂ) * Z x) = (H x.1 : ℂ) * (_ * Z x)
    ring
  have hWa (x : FT) : Op y₀ s W x = Op y₀ a Z x + (d : ℂ) * Op y₀ a X x := by
    have h₁ : Op y₀ a (fun x ↦ (d : ℂ) * X x) x = (d : ℂ) * Op y₀ a X x :=
      vanishCloseLowActualOp_smul _ (fun _ ↦ (d : ℂ)) X x
    rw [← h₁, ← ha'.op_add hK hy₀ h08 hZd.bounded hdX.bounded]
    exact hHs _ x
  refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) ?_).mp (((e₁.add e₂).add e₃).add e₄)
  · rw [hzero, hR, hWa, hsplit]
    ring
  · ring

end NLW
