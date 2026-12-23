module

public import NLW.Acoustic.VanishCloseLowActualPosition

import NLW.Acoustic.VanishCloseLowActualCoordinate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed fields are localized in the ball of the displacements

Lemma 8.7. If the displacement is supported in a closed ball and the smooth function `φ` is one on
the ball, the operator of `φ` fixes the angular profile of the displacement and of its amplitudes.
The operators of the frame and the cutoff of the frequency commute with it up to one order, so that
`Op(φ) Y - Y` is as small as the parameter of the displacement.

* `exists_lowActual_localized_le`: the estimate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe
local notation "𝓟" => physicalCarrierAngularProfile

variable {K : Set Space} {y₀ : Space}

/-- A smooth function of the position with support in `K` is a symbol of order zero. -/
theorem exists_lowActual_position_symbol (hK : IsCompact K) (hy₀ : y₀ ∉ K) {φ : Space → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφK : ∀ y ∉ K, φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ VanishCloseLowActualSymbol K y₀ 0 C fun _ y _ ↦ (φ y : ℂ) := by
  have hc : HasCompactSupport φ := HasCompactSupport.intro hK hφK
  have hbd (n : ℕ) : ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ n φ y‖ ≤ B :=
    (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hφ.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top))
  choose B hB using hbd
  have hB₀ (n : ℕ) : 0 ≤ B n := (norm_nonneg _).trans (hB n 0)
  let C := ∑ n ∈ Finset.range 15, B n
  have h : VanishCloseLowActualField K y₀ C fun _ : ℝ ↦ φ :=
    ⟨fun _ ↦ hφ, hφ.continuous.measurable.comp measurable_snd, fun _ y hy ↦ by
      rw [hφK y hy, hφK y₀ hy₀], fun _ n hn y ↦ (hB n y).trans
        (Finset.single_le_sum (f := B) (fun n _ ↦ hB₀ n) (Finset.mem_range.2 (by omega)))⟩
  exact ⟨C, Finset.sum_nonneg fun n _ ↦ hB₀ n, vanishCloseLowActualSymbol_coefficient h⟩

/-- The operator of a function which is one on the support of a displacement fixes its profile. -/
theorem op_position_profile (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M : ℝ} {φ : Space → ℝ}
    (hs : VanishCloseLowActualSymbol K y₀ 0 M fun _ y _ ↦ (φ y : ℂ)) {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) (h : ∀ y : CT, u y ≠ 0 → φ (WithLp.toLp 2 y.2) = 1) :
    Op y₀ (fun _ y _ ↦ (φ y : ℂ)) (𝓟 u) = 𝓟 u := by
  funext x
  rw [vanishCloseLowActualSymbolOp_coefficient hK hy₀ (a := fun _ y ↦ (φ y : ℂ)) hs hu hc x]
  refine congrArg (fun v ↦ 𝓟 v x) (funext fun y ↦ ?_)
  by_cases hy : u y = 0
  · rw [hy, mul_zero]
  · rw [h y hy, Complex.ofReal_one, one_mul]

/-- The operator of a symbol of order one or zero applied to a field which is fixed up to a small
error. -/
private theorem exists_op_localized_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {M j : ℝ} (hM : 0 ≤ M)
    (hj : j ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ s : Sym} {u : FT → ℂ} {e : ℝ},
      VanishCloseLowActualSymbol K y₀ 0 M φ → VanishCloseLowActualSymbol K y₀ j M s →
      VanishCloseLowActualDecay u → Le (j - 1) u e → Le j (fun x ↦ Op y₀ φ u x - u x) e →
      Le 0 (fun x ↦ Op y₀ φ (Op y₀ s u) x - Op y₀ s u x) (C * e) := by
  have hj₂ : j ∈ Icc (-2 : ℝ) 3 := ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have h02 : (0 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have hrr : |(0 : ℝ)| + |j - 1| ≤ 2 := by
    rw [abs_zero, zero_add, abs_le]
    exact ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := 0) (k := j) (r := 0)
    (r' := j - 1) hM h02 hj₂ (by rw [zero_add, abs_le]; constructor <;> linarith only [hj.1, hj.2])
      (by ring) hrr
  obtain ⟨C₂, hC₂, h₂⟩ := exists_lowActual_symbol_comp_decay_le hK hy₀ (j := j) (k := 0) (r := 0)
    (r' := j - 1) hM hj₂ h02 (by rw [add_zero, abs_le]; constructor <;> linarith only [hj.1, hj.2])
      (by ring) hrr
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lowActual_symbol_op_le hK hy₀ (j := j) (r := 0) (r' := j) hM
    (by ring) (by rw [abs_zero, zero_add, abs_le]; constructor <;> linarith only [hj.1, hj.2])
  refine ⟨C₁ + C₂ + C₃, by positivity, fun {φ s u e} hφ hs hu hue hue' ↦ ?_⟩
  obtain ⟨D₀, -, hD₀⟩ := exists_lowActual_family hK hy₀ (j := 0) hM
  obtain ⟨D, -, hD⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  have hb : VanishCloseLowActualBounded (Op y₀ φ u) := hu.op (hD₀ φ hφ) (by norm_num)
  have hd : VanishCloseLowActualBounded fun x ↦ Op y₀ φ u x - u x := by
    refine (congrArg VanishCloseLowActualBounded (funext fun x ↦ ?_)).mp
      (hb.add (hu.bounded.smul (c := fun _ ↦ -1) measurable_const))
    ring
  have e₁ := h₁ hφ hs hu hue
  have e₂ := h₂ hs hφ hu hue
  have e₃ := h₃ hs hue'
  have hadd (x : FT) : Op y₀ s (Op y₀ φ u) x =
      Op y₀ s u x + Op y₀ s (fun x ↦ Op y₀ φ u x - u x) x := by
    have hj₈ : |j| ≤ 8 := by
      rw [abs_le]
      constructor <;> linarith only [hj.1, hj.2]
    exact (congrArg (fun v ↦ Op y₀ s v x) (funext fun x ↦ by ring :
      Op y₀ φ u = fun x ↦ u x + (Op y₀ φ u x - u x))).trans
        (vanishCloseLowActualOp_add (hD s hs) hj₈ hu.bounded hd x)
  have hcomm : (fun t y ξ ↦ s t y ξ * φ t y ξ) = fun t y ξ ↦ φ t y ξ * s t y ξ := by
    funext t y ξ
    ring
  refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) (by ring)).mp ((e₁.sub e₂).add e₃)
  rw [hadd, hcomm]
  ring

section Fields

variable {κ D δ c C₀ Λ Λ₀ Λ₁ : ℝ} {p : ℕ} {P g χ χ₀ ζ : ℝ → ℝ}

/-- Lemma 8.7. If the displacement is supported in the closed ball of radius `r` and `φ = 1` on that
ball, the signed fields are fixed by the operator of `φ` up to an error of the size of the parameter
`ε` of the displacement. -/
theorem exists_lowActual_localized_le (D δ c : ℝ) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hκ : 0 < κ)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hχ : VanishCloseLowActualCutoffProfile Λ₁ Λ₀ χ₀) {hPc : Continuous P} {hgc : Continuous g}
    (hC : VanishCloseLowActualCutoff p hPc hgc χ ζ Λ) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφK : ∀ y ∉ K, φ y = 0) {r : ℝ} (hφ₁ : ∀ y ∈ closedBall (0 : Space) r, φ y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ}
      {B : Fin 3 → CT → ℝ} {G : Fin 3 → Fin 3 → CT → ℝ} {W : CT → ℝ} {w : CT → ℂ} {ε : ℝ},
      VanishCloseLowActualData K y₀ κ D δ c C₀ p P g χ₀ A A' b H θ B G W w ε →
      (∀ x ∈ tsupport w, WithLp.toLp 2 x.2 ∈ closedBall (0 : Space) r) → ∀ i : Bool,
      let Y := vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
        (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      Le 0 (fun x ↦ Op y₀ (fun _ y _ ↦ (φ y : ℂ)) Y x - Y x) (C * ε) := by
  obtain ⟨M₀, hM₀, hs₀⟩ := exists_lowActual_position_symbol hK hy₀ hφ hφK
  obtain ⟨M₁, hM₁, hs₁⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame true 0)
  obtain ⟨M₂, hM₂, hs₂⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame true 1)
  obtain ⟨M₃, hM₃, hs₃⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame false 0)
  obtain ⟨M₄, hM₄, hs₄⟩ := exists_lowActual_symbols K y₀ D δ hκ (hC.periodic_frame false 1)
  obtain ⟨M₅, hM₅, hband⟩ := exists_lowActual_cutoff_symbol K y₀ hχ
  obtain ⟨M₆, hM₆, hbd⟩ := exists_lowActual_cutoff_le 0 hχ
  let M := M₀ + M₁ + M₂ + M₃ + M₄ + M₅
  have hM : 0 ≤ M := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_op_localized_le hK hy₀ (j := 1) hM (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_op_localized_le hK hy₀ (j := 0) hM (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_lowActual_commutator_le hK hy₀ (j := 0) (r := 1) (r' := 0) hM
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C₄, hC₄, h₄⟩ := exists_lowActual_commutator_le hK hy₀ (j := 0) (r := 0) (r' := -1) hM
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C₁ * (M₆ + C₃) + C₂ * (M₆ + C₄), by positivity, fun {A A' b H θ B G W w ε} h hw i ↦ ?_⟩
  have hA := h.geometry
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have hε₀ : 0 ≤ ε := h.first_small.nonneg
  let S : Sym := fun _ y _ ↦ (φ y : ℂ)
  have hS : VanishCloseLowActualSymbol K y₀ 0 M S :=
    hs₀.mono (by dsimp only [M]; linarith only [hM₁, hM₂, hM₃, hM₄, hM₅])
  have hm := (hband hA.scale_pos hHm).mono
    (show M₅ ≤ M by dsimp only [M]; linarith only [hM₀, hM₁, hM₂, hM₃, hM₄])
  obtain ⟨⟨hmm, -⟩, hmb⟩ := hbd H hHm hA.scale_pos
  obtain ⟨⟨hu, hus⟩, hv, hvs⟩ := h.amplitudes hP hg
  -- the carriers are fixed up to a small error
  have key {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hus : tsupport u ⊆ tsupport w) :
      VanishCloseLowActualDecay (𝓟 u) ∧ VanishCloseLowActualDecay (vanishCloseLowActualCarrier χ₀ H u) ∧
        Op y₀ S (𝓟 u) = 𝓟 u := by
    have hc : HasCompactSupport u := h.compact.of_isClosed_subset (isClosed_tsupport _) hus
    have hd := physicalCarrierAngularProfile_decay hu hc
    refine ⟨hd, hd.of_norm_le (hmm.mul hd.measurable) fun t ↦ ⟨M₆, fun ξ ↦ (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hmb t ξ).1 (norm_nonneg _))⟩, op_position_profile hK hy₀ hs₀
        hu.continuous hc fun y hy ↦ hφ₁ _ (hw y (hus (subset_tsupport _ hy)))⟩
  have hcar {r e : ℝ} {u : CT → ℂ} (hu : Le r (𝓟 u) e) :
      Le r (vanishCloseLowActualCarrier χ₀ H u) (M₆ * e) :=
    hu.mul hmm hM₆ fun x _ ↦ (hmb x.1 x.2).1
  obtain ⟨d₁, D₁, f₁⟩ := key hu hus
  obtain ⟨d₂, D₂, f₂⟩ := key hv hvs
  have l₁ := h.first_small
  have l₂ := h.second_small
  have g₁ : Le 1 (fun x ↦ Op y₀ S (vanishCloseLowActualCarrier χ₀ H
      (vanishCloseLowActualFirst p P g H θ B c δ w)) x -
        vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w) x) (C₃ * ε) := by
    refine (congrArg (Le 1 · _) (funext fun x ↦ ?_)).mp (h₃ hm hS d₁ l₁).neg
    rw [f₁]
    exact neg_sub _ _
  have g₂ : Le 0 (fun x ↦ Op y₀ S (vanishCloseLowActualCarrier χ₀ H
      (vanishCloseLowActualSecond p P g H θ B c δ w)) x -
        vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w) x) (C₄ * ε) := by
    refine (congrArg (Le 0 · _) (funext fun x ↦ ?_)).mp (h₄ hm hS d₂ l₂).neg
    rw [f₂]
    exact neg_sub _ _
  have hl₁ : M₆ * ε ≤ (M₆ + C₃) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃) hε₀
  have hl₂ : C₃ * ε ≤ (M₆ + C₃) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM₆) hε₀
  have hl₃ : M₆ * ε ≤ (M₆ + C₄) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₄) hε₀
  have hl₄ : C₄ * ε ≤ (M₆ + C₄) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM₆) hε₀
  have n₁ : Le (1 - 1) (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
      ((M₆ + C₃) * ε) := by
    rw [sub_self]
    exact (hcar l₁).mono hl₁
  have n₂ : Le (0 - 1) (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))
      ((M₆ + C₄) * ε) := by
    rw [zero_sub]
    exact (hcar l₂).mono hl₃
  -- the symbols of the frame
  have hframe : VanishCloseLowActualSymbol K y₀ 1 M
      (vanishCloseLowActualEntry₁ (vanishCloseLowActualFrame p hPc hgc χ i 0) A H θ) ∧
      VanishCloseLowActualSymbol K y₀ 0 M
        (vanishCloseLowActualEntry₂ (vanishCloseLowActualFrame p hPc hgc χ i 1) A H θ) := by
    cases i
    · exact ⟨(hs₃ hA).2.2.1.mono (by dsimp only [M]; linarith only [hM₀, hM₁, hM₂, hM₄, hM₅]),
        (hs₄ hA).2.2.2.1.mono (by dsimp only [M]; linarith only [hM₀, hM₁, hM₂, hM₃, hM₅])⟩
    · exact ⟨(hs₁ hA).2.2.1.mono (by dsimp only [M]; linarith only [hM₀, hM₂, hM₃, hM₄, hM₅]),
        (hs₂ hA).2.2.2.1.mono (by dsimp only [M]; linarith only [hM₀, hM₁, hM₃, hM₄, hM₅])⟩
  obtain ⟨D₀, -, hD₀⟩ := exists_lowActual_family hK hy₀ (j := 0) hM
  obtain ⟨D₅, -, hD₅⟩ := exists_lowActual_family hK hy₀ (j := 1) hM
  have b₁ := D₁.op (hD₅ _ hframe.1) (by norm_num)
  have b₂ := D₂.op (hD₀ _ hframe.2) (by norm_num)
  have t₁ := h₁ hS hframe.1 D₁ n₁ (g₁.mono hl₂)
  have t₂ := h₂ hS hframe.2 D₂ n₂ (g₂.mono hl₄)
  refine (congrArg₂ (Le 0) (funext fun x ↦ ?_) (by ring)).mp (t₁.add t₂)
  have hadd := vanishCloseLowActualOp_add (hD₀ S hS) (by norm_num) b₁ b₂ x
  have hadd' : Op y₀ S (vanishCloseLowActualSigned y₀ (vanishCloseLowActualFrame p hPc hgc χ i) A H θ
      (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualFirst p P g H θ B c δ w))
      (vanishCloseLowActualCarrier χ₀ H (vanishCloseLowActualSecond p P g H θ B c δ w))) x = _ := hadd
  rw [hadd', vanishCloseLowActualSigned]
  exact (add_sub_add_comm _ _ _ _).symm

end Fields

end NLW
