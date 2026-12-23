module

public import NLW.Acoustic.VanishCloseLowActualExpand
public import NLW.Acoustic.VanishCloseLowActualResidual

import all NLW.Acoustic.VanishCloseLowActualDecay
import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualExpand
import NLW.Acoustic.VanishCloseLowActualCoordinate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests at low frequencies do not see the errors of the cutoff

Lemma 8.7. The rows of the low fields carry the errors of a cutoff `m` in the frequency. An operator
whose symbol is supported where `m = 1` near the frequency sees these errors only through terms with
a gain of one order against the fields of the full rows.

* `exists_lowActual_separate_commutator_le`: the commutator of the cutoff with an operator.
* `exists_lowActual_separate_error_le`: all errors of the cutoff. Up to small terms only the
  damping term is left.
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

private theorem op_zero_symbol {a : Sym} (h : ∀ t y ξ, a t y ξ = 0) (u : FT → ℂ) (x : FT) :
    Op y₀ a u x = 0 := by
  have h₁ : a = fun t y ξ ↦ 0 * a t y ξ :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ by rw [h, mul_zero]
  rw [h₁, vanishCloseLowActualOp_symbol_smul, zero_mul]

private theorem bounded_op (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} {a : Sym}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) (hj : |j| ≤ 4) {u : FT → ℂ}
    (hu : VanishCloseLowActualDecay u) : VanishCloseLowActualBounded (Op y₀ a u) :=
  let ⟨_, h⟩ := family_op hK hy₀ ha
  hu.op h hj

private theorem bounded_sub {u v : FT → ℂ} (hu : VanishCloseLowActualBounded u)
    (hv : VanishCloseLowActualBounded v) : VanishCloseLowActualBounded fun x ↦ u x - v x := by
  have h := hu.add (hv.smul (c := fun _ ↦ -1) measurable_const)
  refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp h
  ring

private theorem decay_multiplier {M : ℝ} {m : ℝ → Space → ℂ}
    (hm : VanishCloseLowActualSymbol K y₀ 0 M fun t _ ξ ↦ m t ξ) {u : FT → ℂ}
    (hu : VanishCloseLowActualDecay u) : VanishCloseLowActualDecay fun x ↦ m x.1 x.2 * u x := by
  have hmm : Measurable fun x : FT ↦ m x.1 x.2 :=
    hm.measurable.comp (measurable_fst.prodMk (measurable_const (a := (0 : Space)) |>.prodMk
      measurable_snd))
  refine hu.of_norm_le (hmm.mul hu.measurable) fun t ↦ ⟨M, fun ξ ↦ ?_⟩
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := hm.jets t 0 (Nat.zero_le _) 0 ξ
  rw [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one] at h
  simpa only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne'] using h

private theorem bounded_multiplier {M : ℝ} {m : ℝ → Space → ℂ}
    (hm : VanishCloseLowActualSymbol K y₀ 0 M fun t _ ξ ↦ m t ξ) {u : FT → ℂ}
    (hu : VanishCloseLowActualBounded u) : VanishCloseLowActualBounded fun x ↦ m x.1 x.2 * u x := by
  have hmm : Measurable fun x : FT ↦ m x.1 x.2 :=
    hm.measurable.comp (measurable_fst.prodMk (measurable_const (a := (0 : Space)) |>.prodMk
      measurable_snd))
  refine ⟨hmm.mul hu.measurable, fun t ↦ ?_⟩
  obtain ⟨B, hB⟩ := hu.bound t
  refine ⟨M * B, fun ξ ↦ ?_⟩
  rw [norm_mul]
  refine mul_le_mul ?_ (hB ξ) (norm_nonneg _) hm.nonneg
  have h := hm.jets t 0 (Nat.zero_le _) 0 ξ
  rw [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one] at h
  simpa only [smul_inv_smul₀ (japaneseBracket_pos ξ).ne'] using h

/-- An operator of order `j` whose symbol vanishes where the bracket of `s` with the cutoff `m` does
not, applied to the commutator of `m` with the operator of a symbol `s` of order `k`, has order
`j + k - 2`. -/
theorem exists_lowActual_separate_commutator_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (1 : ℝ) 2) (hr : r' = r + (j + k - 2))
    (h₁ : |r + j| + |r'| ≤ 2) (h₂ : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℝ → Space → ℂ} {a s : Sym} {u : FT → ℂ} {ε : ℝ},
      VanishCloseLowActualSymbol K y₀ j M a → VanishCloseLowActualJet K y₀ 0 M (fun t _ ξ ↦ m t ξ) →
      VanishCloseLowActualJet K y₀ k M s →
      (∀ t y ξ, a t y ξ * vanishCloseLowActualPoisson s (fun t _ ξ ↦ m t ξ) t y ξ = 0) →
      VanishCloseLowActualDecay u → Le r' u ε →
      Le r (Op y₀ a fun x ↦ m x.1 x.2 * Op y₀ s u x - Op y₀ s (fun x ↦ m x.1 x.2 * u x) x)
        (C * ε) := by
  have h₀ : (0 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hk' : k ∈ Icc (-2 : ℝ) 3 := ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hj' : j ∈ Icc (-2 : ℝ) 3 := ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hM' : 0 ≤ 2 ^ 17 * (M * M) + M := by positivity
  obtain ⟨C₁, hC₁, c₁⟩ := exists_lowActual_jet_commutator_le hK hy₀ (j := 0) (k := k) (r := r + j)
    (r' := r') hM h₀ hk' ⟨by linarith only [hk.1], by linarith only [hk.2]⟩ (by rw [hr]; ring) h₁
  obtain ⟨C₂, hC₂, c₂⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := j) (r := r) (r' := r + j) hM rfl
    (by
      have h₃ := abs_le.1 ((le_add_of_nonneg_right (abs_nonneg r')).trans h₁)
      have h₄ := abs_le.1 ((le_add_of_nonneg_right (abs_nonneg r')).trans h₂)
      have h₅ : |r| ≤ 2 := abs_le.2 h₄
      have h₆ : |r + j| ≤ 2 := abs_le.2 h₃
      linarith only [h₅, h₆])
  obtain ⟨C₃, hC₃, c₃⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := j) (k := k - 1) (r := r)
    (r' := r') hM' hj' ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
    (abs_le.2 ⟨by linarith only [hj.1, hk.1], by linarith only [hj.2, hk.2]⟩) (by rw [hr]; ring) h₂
  refine ⟨C₂ * C₁ + C₃, by positivity, fun {m a s u ε} ha hm hs haz hud hu ↦ ?_⟩
  let p := vanishCloseLowActualPoisson s fun t _ ξ ↦ m t ξ
  have hp : VanishCloseLowActualSymbol K y₀ (k - 1) (2 ^ 17 * (M * M) + M) p := by
    have h := (hs.poisson hm).mono (le_add_of_nonneg_right hM)
    rwa [add_zero] at h
  let g (x : FT) : ℂ := m x.1 x.2 * Op y₀ s u x - Op y₀ s (fun x ↦ m x.1 x.2 * u x) x -
    Complex.I * Op y₀ p u x
  have hks : |k| ≤ 4 := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hkp : |k - 1| ≤ 4 := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hj8 : |j| ≤ 8 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hbp : VanishCloseLowActualBounded fun x ↦ Complex.I * Op y₀ p u x :=
    (bounded_op hK hy₀ hp hkp hud).smul (c := fun _ ↦ Complex.I) measurable_const
  have hbg : VanishCloseLowActualBounded g := bounded_sub (bounded_sub
    (bounded_multiplier hm.symbol (bounded_op hK hy₀ hs.symbol hks hud))
    (bounded_op hK hy₀ hs.symbol hks (decay_multiplier hm.symbol hud))) hbp
  have hg : Le (r + j) g (C₁ * ε) := by
    refine (congrArg (Le (r + j) · _) (funext fun x ↦ ?_)).mp (c₁ hm hs hud hu)
    rw [vanishCloseLowActualSymbolOp_multiplier,
      funext (vanishCloseLowActualSymbolOp_multiplier y₀ m u)]
  have hz : Le r (fun x ↦ Complex.I * (Op y₀ a (Op y₀ p u) x -
      Op y₀ (fun t y ξ ↦ a t y ξ * p t y ξ) u x)) (C₃ * ε) :=
    ((c₃ (ha.mono (le_add_of_nonneg_left (by positivity))) hp hud hu).mul
      (measurable_const (a := Complex.I)) zero_le_one fun _ _ ↦ Complex.norm_I.le).mono
        (one_mul _).le
  have h := (c₂ ha hg).add hz
  rw [← mul_assoc, ← add_mul] at h
  refine (congrArg (Le r · _) (funext fun x ↦ ?_)).mp h
  have h₃ : (fun x : FT ↦ m x.1 x.2 * Op y₀ s u x - Op y₀ s (fun x ↦ m x.1 x.2 * u x) x) =
      fun x ↦ g x + Complex.I * Op y₀ p u x := funext fun x ↦ by dsimp only [g]; ring
  rw [h₃, ha.op_add hK hy₀ hj8 hbg hbp, op_smul y₀ a (fun _ ↦ Complex.I),
    op_zero_symbol (a := fun t y ξ ↦ a t y ξ * p t y ξ) haz, sub_zero]

/-- An operator of order `j ≤ 1` whose symbol is supported where the cutoff is one near the frequency
sees only the damping term of the errors of the cutoff,
up to small terms. -/
theorem exists_lowActual_separate_error_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} (hM : 0 ≤ M)
    (hj : j = 0 ∨ j = 1) (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m m' : ℝ → Space → ℂ} {a d l : Sym} {κ : ℝ → ℂ} {u w G : FT → ℂ}
      {ε σ σ' N : ℝ}, VanishCloseLowActualSymbol K y₀ j M a →
      VanishCloseLowActualJet K y₀ 0 M (fun t _ ξ ↦ m t ξ) →
      VanishCloseLowActualSymbol K y₀ 0 M (fun t _ ξ ↦ m' t ξ) →
      VanishCloseLowActualJet K y₀ 1 M d → VanishCloseLowActualJet K y₀ 2 M l →
      (∀ t y ξ, a t y ξ * m' t ξ = 0) →
      (∀ t y ξ, a t y ξ * vanishCloseLowActualPoisson d (fun t _ ξ ↦ m t ξ) t y ξ = 0) →
      (∀ t y ξ, a t y ξ * vanishCloseLowActualPoisson l (fun t _ ξ ↦ m t ξ) t y ξ = 0) →
      Measurable κ → 0 ≤ N → (∀ t > 0, ‖κ t‖ ≤ N) →
      VanishCloseLowActualDecay u → VanishCloseLowActualDecay w → VanishCloseLowActualBounded G →
      (∀ t ≤ 0, ∀ ξ, w (t, ξ) = 0) → Le (j - 1) u ε → Le j w σ →
      Le j (fun x ↦ κ x.1 * (m x.1 x.2 * G x)) σ' →
      Le 0 (fun x ↦ Op y₀ a (vanishCloseLowActualCutError y₀ m m' d l κ c u w G) x +
        c * Op y₀ a (fun x ↦ m x.1 x.2 * u x) x) (C * (ε + N * σ + σ')) := by
  have hj' : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> norm_num
  have hj'' : j ∈ Icc (-2 : ℝ) 3 := by rcases hj with rfl | rfl <;> norm_num
  have hj8 : |j| ≤ 8 := by rcases hj with rfl | rfl <;> norm_num
  obtain ⟨C₁, hC₁, c₁⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := j) (k := 0) (r := 0)
    (r' := j - 1) hM hj'' (by norm_num) (by rcases hj with rfl | rfl <;> norm_num) (by ring)
    (by rcases hj with rfl | rfl <;> norm_num)
  obtain ⟨C₂, hC₂, c₂⟩ := exists_lowActual_separate_commutator_le hK hy₀ (j := j) (k := 1) (r := 0)
    (r' := j - 1) hM hj' (by norm_num) (by ring) (by rcases hj with rfl | rfl <;> norm_num)
    (by rcases hj with rfl | rfl <;> norm_num)
  obtain ⟨C₃, hC₃, c₃⟩ := exists_lowActual_separate_commutator_le hK hy₀ (j := j) (k := 2) (r := 0)
    (r' := j) hM hj' (by norm_num) (by ring) (by rcases hj with rfl | rfl <;> norm_num)
    (by rcases hj with rfl | rfl <;> norm_num)
  obtain ⟨C₄, hC₄, c₄⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := j) (r := 0) (r' := j) hM
    (by ring) (by rcases hj with rfl | rfl <;> norm_num)
  refine ⟨(C₁ + C₂) + C₃ + C₄, by positivity, ?_⟩
  intro m m' a d l κ u w G ε σ σ' N ha hm hm' hd hl ham had hal hκ hN hκN hud hwd hG hzero hu hw hGs
  let e₁ (x : FT) : ℂ := m' x.1 x.2 * u x
  let e₂ (x : FT) : ℂ := m x.1 x.2 * u x
  let e₃ (x : FT) : ℂ := m x.1 x.2 * Op y₀ d u x - Op y₀ d (fun x ↦ m x.1 x.2 * u x) x
  let e₄ (x : FT) : ℂ := m x.1 x.2 * Op y₀ l w x - Op y₀ l (fun x ↦ m x.1 x.2 * w x) x
  let e₅ (x : FT) : ℂ := κ x.1 * (m x.1 x.2 * G x)
  have b₁ : VanishCloseLowActualBounded e₁ := bounded_multiplier hm' hud.bounded
  have b₂ : VanishCloseLowActualBounded e₂ := bounded_multiplier hm.symbol hud.bounded
  have b₃ : VanishCloseLowActualBounded e₃ := bounded_sub
    (bounded_multiplier hm.symbol (bounded_op hK hy₀ hd.symbol (by norm_num) hud))
    (bounded_op hK hy₀ hd.symbol (by norm_num) (decay_multiplier hm.symbol hud))
  have b₄ : VanishCloseLowActualBounded e₄ := bounded_sub
    (bounded_multiplier hm.symbol (bounded_op hK hy₀ hl.symbol (by norm_num) hwd))
    (bounded_op hK hy₀ hl.symbol (by norm_num) (decay_multiplier hm.symbol hwd))
  have b₅ : VanishCloseLowActualBounded e₅ := (bounded_multiplier hm.symbol hG).smul hκ
  have t₁ : Le 0 (Op y₀ a e₁) (C₁ * ε) := by
    refine (congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp (c₁ ha hm' hud hu)
    rw [op_zero_symbol (a := fun t y ξ ↦ a t y ξ * m' t ξ) ham, sub_zero,
      funext (vanishCloseLowActualSymbolOp_multiplier y₀ m' u)]
  have t₃ : Le 0 (fun x ↦ Complex.I * Op y₀ a e₃ x) (C₂ * ε) :=
    ((c₂ ha hm hd had hud hu).mul (measurable_const (a := Complex.I)) zero_le_one
      fun _ _ ↦ Complex.norm_I.le).mono (one_mul _).le
  have hz (t : ℝ) (ht : t ≤ 0) (ξ : Space) : e₄ (t, ξ) = 0 := by
    have h₆ := vanishCloseLowActualSymbolOp_eq_zero (y₀ := y₀) l (u := w) (hzero t ht) ξ
    have h₇ := vanishCloseLowActualSymbolOp_eq_zero (y₀ := y₀) l (u := fun x ↦ m x.1 x.2 * w x)
      (t := t) (fun ξ ↦ by rw [hzero t ht, mul_zero]) ξ
    dsimp only [e₄]
    rw [h₆, h₇]
    ring
  have t₄ : Le 0 (fun x ↦ κ x.1 * Op y₀ a e₄ x) (N * (C₃ * σ)) :=
    (c₃ ha hm hl hal hwd hw).mul (hκ.comp measurable_fst) hN fun x hx ↦ hκN x.1 (by
      by_contra ht
      exact hx (vanishCloseLowActualSymbolOp_eq_zero (y₀ := y₀) a (u := e₄) (t := x.1)
        (hz x.1 (not_lt.1 ht)) x.2))
  have t₅ : Le 0 (Op y₀ a e₅) (C₄ * σ') := c₄ ha hGs
  refine (((t₁.sub t₃).add t₄).add t₅ |> fun h ↦ (congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp h).mono ?_
  · have he : vanishCloseLowActualCutError y₀ m m' d l κ c u w G = fun x ↦
        (((e₁ x + -c * e₂ x) + -Complex.I * e₃ x) + κ x.1 * e₄ x) + e₅ x := by
      funext x
      dsimp only [e₁, e₂, e₃, e₄, e₅, vanishCloseLowActualCutError]
      ring
    have b₂' := b₂.smul (c := fun _ ↦ -c) measurable_const
    have b₃' := b₃.smul (c := fun _ ↦ -Complex.I) measurable_const
    have b₄' := b₄.smul hκ
    rw [he, ha.op_add hK hy₀ hj8 (((b₁.add b₂').add b₃').add b₄') b₅,
      ha.op_add hK hy₀ hj8 ((b₁.add b₂').add b₃') b₄', ha.op_add hK hy₀ hj8 (b₁.add b₂') b₃',
      ha.op_add hK hy₀ hj8 b₁ b₂', op_smul y₀ a (fun _ ↦ -c), op_smul y₀ a (fun _ ↦ -Complex.I),
      op_smul y₀ a κ e₄, show Op y₀ a (fun x ↦ m x.1 x.2 * u x) x = Op y₀ a e₂ x from rfl]
    change _ = Op y₀ a e₁ x + -c * Op y₀ a e₂ x + -Complex.I * Op y₀ a e₃ x +
      κ x.1 * Op y₀ a e₄ x + Op y₀ a e₅ x + c * Op y₀ a e₂ x
    ring
  · have hε := hu.nonneg
    have hσ := mul_nonneg hN hw.nonneg
    have hσ' := hGs.nonneg
    have h₁ : (C₁ + C₂) * ε ≤ (C₁ + C₂) * (ε + N * σ + σ') :=
      mul_le_mul_of_nonneg_left (by linarith only [hσ, hσ']) (by positivity)
    have h₂ : C₃ * (N * σ) ≤ C₃ * (ε + N * σ + σ') :=
      mul_le_mul_of_nonneg_left (by linarith only [hε, hσ']) hC₃
    have h₃ : C₄ * σ' ≤ C₄ * (ε + N * σ + σ') :=
      mul_le_mul_of_nonneg_left (by linarith only [hε, hσ]) hC₄
    linarith only [h₁, h₂, h₃]

end NLW
