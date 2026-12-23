module

public import NLW.Acoustic.OuterChartDataSeedGraph
public import NLW.Acoustic.OuterChartDataSeedFields
public import NLW.Acoustic.SeedStageClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Bounds of the traces which precede the inward history

(3.30), (3.26), and Sections 4.2 and 4.3. The constants of the outgoing problem are chosen before
the length of the inward history. They depend on the inward potential only through the bounds in
this file: a sequence `B`, whose term `B m` bounds derivatives through order `m`, and a lower bound
`c > 0` of the coefficient `Γ`. The derivatives in the chart position have no factor of `ε`. Except
for the envelopes and for the constant `c₀` the bounds are required for small `ε` only, and the
threshold may depend on the history and on the order. For one history such bounds exist by
`OuterChartSeedLink.exists_stageBounds`. This file does not show that one choice of `B` and `c` is
possible for histories of all lengths. The correction `H_*` in this file is the function `B₁` of
Lemma 3.10.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- For each order `m` the derivatives of `F k` through order `m` are at most `B m` on `Y k`, for all `ε` below a
threshold which may depend on the family and on `m`. -/
@[expose] def OuterChartStageJetLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SeedTaperAtlas ι K) (Y : K → Set E) (B : ℕ → ℝ) (F : K → E → ℝ) : Prop :=
  ∀ m, ∃ ε₁ > (0 : ℝ), ∀ k, outerChartScale S k ≤ ε₁ → ∀ z ∈ Y k, ∀ l ≤ m,
    ‖iteratedFDeriv ℝ l (F k) z‖ ≤ B m

/-- The traces `T`, the envelopes `lam`, the heat trace `heat` and the term `rest` of order `ε³` of the potential at
`κ = 1` have the bounds `B` and `c`:

* the derivatives of order `m` of the envelopes are at most `B m`, for all `ε`;
* on the slices `|x| < 2` the derivatives through order `m` of the outgoing primitive, of the scaled inward
  velocity, of the difference `value` of the two velocities, of the correction `H_*` and of `Γ` are at most `B m`
  for small `ε`, and `Γ ≥ c` for small `ε`;
* over the charts the derivatives through order `m` of `rest` and of `heat` are at most `B m` for small `ε`;
* `|c₀| ≤ B 0`. -/
structure OuterChartStageBounds (T : SeedTaperTraces S) (lam heat : K → ℝ × ℝ → ℝ)
    (rest : K → InwardTraceParameters → ℝ) (B : ℕ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  envelopes : ∀ m k y, ‖iteratedFDeriv ℝ m (lam k) y‖ ≤ B m
  outgoing : S.SeedStageJetBound B T.outgoing
  wave : S.SeedStageJetBound B T.wave
  value : S.SeedStageJetBound B T.value
  correction : S.SeedStageJetBound B T.correction
  gap : S.SeedStageJetBound B T.gap
  gap_ge : ∃ ε₁ > (0 : ℝ), ∀ k, outerChartScale S k ≤ ε₁ → ∀ q ∈ S.dom k, c ≤ T.gap k q
  rest : OuterChartStageJetLE S (fun k ↦ outerChartSlab (S.disk k)) B rest
  heat : OuterChartStageJetLE S S.disk B heat
  shift : |T.shift| ≤ B 0

theorem OuterChartStageJetLE.of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : K → Set E} {F : K → E → ℝ} (h : ∀ m, OuterChartJetBounded m Y Y F) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ OuterChartStageJetLE S Y B F := by
  choose C hC using fun m ↦ (h m).2
  exact ⟨fun m ↦ |C m|, fun _ ↦ abs_nonneg _, fun m ↦ ⟨1, one_pos, fun k _ z hz l hl ↦
    (hC m l hl k z hz).trans (le_abs_self _)⟩⟩

theorem OuterChartStageJetLE.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : K → Set E} {F : K → E → ℝ} {B B' : ℕ → ℝ} (h : OuterChartStageJetLE S Y B F)
    (hB : ∀ m, B m ≤ B' m) : OuterChartStageJetLE S Y B' F := fun m ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h m
  exact ⟨ε₁, hε₁, fun k hk z hz l hl ↦ (h k hk z hz l hl).trans (hB m)⟩

/-- The traces of one history have bounds of this kind, with constants which may depend on the history. -/
theorem OuterChartSeedLink.exists_stageBounds (h : OuterChartSeedLink T N Λ lam mean heat rest) :
    ∃ B : ℕ → ℝ, ∃ c, OuterChartStageBounds T lam heat rest B c := by
  have hlo := T.lo_eq
  have hgap : S.Good T.gap := ⟨T.gap_prop.cls, T.gap_global⟩
  obtain ⟨c, hc, hlow⟩ := T.gap_prop.exists_lower
  choose B₀ hB₀ using h.envelopes.jets
  obtain ⟨B₁, p₁, h₁⟩ := T.outgoing_good.exists_seedStageJetBound hlo
  obtain ⟨B₂, p₂, h₂⟩ := T.wave_good.exists_seedStageJetBound hlo
  obtain ⟨B₃, p₃, h₃⟩ := T.value_good.exists_seedStageJetBound hlo
  obtain ⟨B₄, p₄, h₄⟩ := T.correction_good.exists_seedStageJetBound hlo
  obtain ⟨B₅, p₅, h₅⟩ := hgap.exists_seedStageJetBound hlo
  obtain ⟨B₆, p₆, h₆⟩ := OuterChartStageJetLE.of_bounded (S := S) h.rest_bounded
  obtain ⟨B₇, p₇, h₇⟩ := OuterChartStageJetLE.of_bounded (S := S) h.heat_trace.bounded
  let B : ℕ → ℝ := fun m ↦ |B₀ m| + B₁ m + B₂ m + B₃ m + B₄ m + B₅ m + B₆ m + B₇ m + |T.shift|
  have key (m : ℕ) := abs_nonneg (B₀ m)
  have hs := abs_nonneg T.shift
  exact ⟨B, c,
    { pos := hc
      envelopes := fun m k y ↦ (hB₀ m k y).trans (by
        linarith [le_abs_self (B₀ m), p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m])
      outgoing := h₁.mono fun m ↦ by
        linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      wave := h₂.mono fun m ↦ by linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      value := h₃.mono fun m ↦ by linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      correction := h₄.mono fun m ↦ by
        linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      gap := h₅.mono fun m ↦ by linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      gap_ge := ⟨1, one_pos, fun k _ q hq ↦ hlow k q hq⟩
      rest := h₆.mono fun m ↦ by linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      heat := h₇.mono fun m ↦ by linarith [key m, p₁ m, p₂ m, p₃ m, p₄ m, p₅ m, p₆ m, p₇ m]
      shift := by linarith [key 0, p₁ 0, p₂ 0, p₃ 0, p₄ 0, p₅ 0, p₆ 0, p₇ 0] }⟩

end NLW
