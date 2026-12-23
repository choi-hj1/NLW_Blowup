module

public import NLW.Acoustic.SeedInnerRead
public import NLW.Acoustic.SeedTaperTraces
import NLW.Acoustic.SeedTaperMeanRot
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounds of the traces at `κ = 1`

Section 3.4, (3.30) and Section 4.2. The constants of the comparison through the transition are
fixed before the stage of the inward history. They depend on the traces of the potentials at `κ = 1`
only through the bounds in this file: a sequence `B`, whose term `B n` bounds the words of
derivatives through order `n`, and a lower bound `c` of the coefficient `Γ`. The bounds are required
for small `ε` only. The threshold may depend on the traces and on `n`.

This file defines the bounds and shows that all given traces satisfy them with some `B` and `c > 0`.
It does not prove that one choice of `B` and `c` is possible for the histories of all stages. -/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*}

namespace SeedTaperAtlas

/-- The words of the family `F` through order `n` in the letters of Section 6.2 (the first variable,
the two angles of period one, the three scaled rotations) are at most `B n` at `κ = 1`, for all `ε`
below a threshold which may depend on `n`. -/
@[expose] def SeedInnerTraceBound (S : SeedTaperAtlas ι K) (B : ℕ → ℝ) (F : K → Lift → ℝ) : Prop :=
  ∀ n, ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k) ≤ ε₁ → ∀ y ∈ S.disk k, ∀ α : Angles, ∀ w : List MixedLetter,
    w.length ≤ n → |S.seedInnerWord F w k ((0, y), α)| ≤ B n

variable {S : SeedTaperAtlas ι K} {F : K → Lift → ℝ} {B B' : ℕ → ℝ}

theorem SeedInnerTraceBound.mono (h : S.SeedInnerTraceBound B F) (hB : ∀ n, B n ≤ B' n) :
    S.SeedInnerTraceBound B' F := fun n ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h n
  exact ⟨ε₁, hε₁, fun k hk y hy α w hw ↦ (h k hk y hy α w hw).trans (hB n)⟩

/-- A function of the algebra has bounds at `κ = 1` for all `ε`. -/
theorem Good.exists_seedInnerTraceBound (hF : S.Good F) (hlo : ∀ k, S.lo k = -2) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ S.SeedInnerTraceBound B F := by
  have h (w : List MixedLetter) := ((hF.seedInner_word w).1 0).exists_abs_le
  choose C hC b hb using h
  have hS : 0 ≤ 1 + S.hi := by linarith only [S.hi_pos]
  have hfin (n : ℕ) : {w : List MixedLetter | w.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  have h₀ (w : List MixedLetter) : 0 ≤ C w * (1 + S.hi) ^ b w := mul_nonneg (hC w) (pow_nonneg hS _)
  refine ⟨fun n ↦ ∑ w ∈ (hfin n).toFinset, C w * (1 + S.hi) ^ b w, fun n ↦ Finset.sum_nonneg fun w _ ↦ h₀ w,
    fun n ↦ ⟨1, one_pos, fun k _ y hy α w hw ↦ ?_⟩⟩
  have hm : (((0, y), α) : Lift) ∈ S.dom k := by
    refine ⟨⟨?_, hy⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩
  refine (hb w k _ hm).trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w ↦ C w * (1 + S.hi) ^ b w)
    (fun w _ ↦ h₀ w) ((hfin n).mem_toFinset.mpr hw)))
  change C w * (1 + S.hi - 0) ^ b w = _
  rw [sub_zero]

end SeedTaperAtlas

namespace SeedTaperTraces

/-- Section 4.2: the traces `T` have the bounds `B` and `c`. For small `ε` and at `κ = 1`, the words
through order `n` of the outgoing primitive, of the scaled inward velocity, of the charge and its
inverse time derivative, of the errors of order `ε` of the two slopes and of the correction of the
graphs, and of `Γ` are at most `B n`; the slow rotations of `Γ` are at most `B 1`; and `Γ` is at
least `c`. The constant of the graphs is at most `B 0` in absolute value. -/
structure SeedInnerBounds {S : SeedTaperAtlas ι K} (T : SeedTaperTraces S) (B : ℕ → ℝ) (c : ℝ) : Prop where
  outgoing : S.SeedInnerTraceBound B T.outgoing
  wave : S.SeedInnerTraceBound B T.wave
  charge : S.SeedInnerTraceBound B T.charge
  chargeInv : S.SeedInnerTraceBound B (seedTaperTimeInv S.time T.charge)
  slope : S.SeedInnerTraceBound B T.slope
  outgoingSlope : S.SeedInnerTraceBound B T.outgoingSlope
  correction : S.SeedInnerTraceBound B T.correction
  gap : S.SeedInnerTraceBound B T.gap
  gap_slow : ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k) ≤ ε₁ → ∀ y ∈ S.disk k, ∀ α : Angles, ∀ a : Plane,
    |S.slowRot a T.gap k ((0, y), α)| ≤ B 1
  gap_lower : ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k) ≤ ε₁ → ∀ y ∈ S.disk k, ∀ α : Angles, c ≤ T.gap k ((0, y), α)
  shift : |T.shift| ≤ B 0

/-- Every `T` satisfies the bounds with some `B` and some `c > 0`, which may depend on `T`. -/
theorem exists_seedInnerBounds {S : SeedTaperAtlas ι K} (T : SeedTaperTraces S) :
    ∃ B : ℕ → ℝ, ∃ c > (0 : ℝ), T.SeedInnerBounds B c := by
  have hlo := T.lo_eq
  have hgap : S.Good T.gap := ⟨T.gap_prop.cls, T.gap_global⟩
  obtain ⟨c, hc, hlow⟩ := T.gap_prop.exists_lower
  obtain ⟨B₁, p₁, h₁⟩ := T.outgoing_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₂, p₂, h₂⟩ := T.wave_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₃, p₃, h₃⟩ := T.charge_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₄, p₄, h₄⟩ := T.charge_good.timeInv.exists_seedInnerTraceBound hlo
  obtain ⟨B₅, p₅, h₅⟩ := T.slope_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₆, p₆, h₆⟩ := T.outgoingSlope_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₇, p₇, h₇⟩ := T.correction_good.exists_seedInnerTraceBound hlo
  obtain ⟨B₈, p₈, h₈⟩ := hgap.exists_seedInnerTraceBound hlo
  choose B₉ p₉ h₉ using fun a : Plane ↦
    (hgap.slowRot T.gap_prop.slow a).exists_seedInnerTraceBound hlo
  let s := ∑ a, B₉ a 0
  have hs : 0 ≤ s := Finset.sum_nonneg fun a _ ↦ p₉ a 0
  have hsh := abs_nonneg T.shift
  let B : ℕ → ℝ := fun n ↦ B₁ n + B₂ n + B₃ n + B₄ n + B₅ n + B₆ n + B₇ n + B₈ n + s + |T.shift|
  have hB (n : ℕ) : B₁ n ≤ B n ∧ B₂ n ≤ B n ∧ B₃ n ≤ B n ∧ B₄ n ≤ B n ∧ B₅ n ≤ B n ∧ B₆ n ≤ B n ∧ B₇ n ≤ B n ∧
      B₈ n ≤ B n ∧ s ≤ B n ∧ |T.shift| ≤ B n := by
    have := p₁ n
    have := p₂ n
    have := p₃ n
    have := p₄ n
    have := p₅ n
    have := p₆ n
    have := p₇ n
    have := p₈ n
    simp only [B]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨B, c, hc, h₁.mono fun n ↦ (hB n).1, h₂.mono fun n ↦ (hB n).2.1, h₃.mono fun n ↦ (hB n).2.2.1,
    h₄.mono fun n ↦ (hB n).2.2.2.1, h₅.mono fun n ↦ (hB n).2.2.2.2.1, h₆.mono fun n ↦ (hB n).2.2.2.2.2.1,
    h₇.mono fun n ↦ (hB n).2.2.2.2.2.2.1, h₈.mono fun n ↦ (hB n).2.2.2.2.2.2.2.1, ?_,
    ⟨1, one_pos, fun k _ y hy α ↦ ?_⟩, (hB 0).2.2.2.2.2.2.2.2.2⟩
  · choose e he h using fun a : Plane ↦ h₉ a 0
    refine ⟨Finset.univ.inf' Finset.univ_nonempty e, (Finset.lt_inf'_iff _).mpr fun a _ ↦ he a, fun k hk y hy α a ↦ ?_⟩
    refine (h a k (hk.trans (Finset.inf'_le _ (Finset.mem_univ a))) y hy α [] le_rfl).trans ?_
    exact (Finset.single_le_sum (f := fun a ↦ B₉ a 0) (fun a _ ↦ p₉ a 0) (Finset.mem_univ a)).trans
      (hB 1).2.2.2.2.2.2.2.2.1
  · refine hlow k _ ⟨⟨?_, hy⟩, mem_univ _⟩
    rw [hlo]
    exact ⟨by norm_num, S.hi_pos⟩

end SeedTaperTraces

end NLW
