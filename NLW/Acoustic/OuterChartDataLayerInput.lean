module

public import NLW.Acoustic.OuterChartDataLayerUniform
public import NLW.Acoustic.OuterChartDataSeedControl
import NLW.Acoustic.OuterChartDataActualExists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exact outgoing solutions together with the outgoing potential

Section 4.3, (4.15), (3.26) and Proposition 4.6. The statement `OuterChartLayerMatched` gives exact
outgoing solutions which start from a transition layer, but it does not name the outgoing potential.
The statement `OuterChartLayerMatchedInput` of this module contains more: the outgoing potentials of
all charts of small scale are those of one family `I` of outgoing data with uniform bounds, the mean
of these data is the mean of the inward potential at `κ = 1` up to a correction of size `ε³`, and
the initial potential of the difference is at most `ε³` with two derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}

/-- The family `I` of outgoing data belongs to the charts `j i`, which are disks of radius `r i`, for the scales
`ε ≤ t`. It satisfies the uniform input bounds on these charts. For each of them its envelope is `lam (j i)`, its source is
`ℓ`, its disk has the radius `3 r i / 4`, and on this disk its mean is `mean (j i) + ε³ μ i`, where the functions `μ i` are
smooth with bounds for the derivatives of every order which are uniform over the family. -/
structure OuterChartLayerInput (S : SeedTaperAtlas ι K) (lam mean : K → ℝ × ℝ → ℝ) (j : P → K) (r : P → ℝ)
    (ℓ t : ℝ) (I : P → OuterChartInput) : Prop where
  bounds : OuterChartInputBounds (fun i : {i : P // outerChartScale S (j i) ≤ t} ↦ outerChartScale S (j i.1))
    fun i ↦ I i.1
  envelope : ∀ i, outerChartScale S (j i) ≤ t → (I i).lam = lam (j i)
  source : ∀ i, outerChartScale S (j i) ≤ t → (I i).source = ℓ
  disk : ∀ i, outerChartScale S (j i) ≤ t → (I i).disk = outerChartInner (3 / 4) r i
  mean : ∃ μ : P → ℝ × ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (μ i)) ∧
    (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) ∧
    ∀ i, outerChartScale S (j i) ≤ t → ∀ y ∈ outerChartInner (3 / 4) r i,
      (I i).mean y = mean (j i) y + outerChartScale S (j i) ^ 3 * μ i y

variable {lam mean : K → ℝ × ℝ → ℝ} {j : P → K} {r : P → ℝ} {ℓ t : ℝ} {I : P → OuterChartInput}

theorem OuterChartLayerInput.anti (h : OuterChartLayerInput S lam mean j r ℓ t I) {t' : ℝ} (ht : t' ≤ t) :
    OuterChartLayerInput S lam mean j r ℓ t' I where
  bounds := h.bounds.comp fun i : {i : P // outerChartScale S (j i) ≤ t'} ↦ ⟨i.1, i.2.trans ht⟩
  envelope i hi := h.envelope i (hi.trans ht)
  source i hi := h.source i (hi.trans ht)
  disk i hi := h.disk i (hi.trans ht)
  mean := by
    obtain ⟨μ, h₁, h₂, h₃⟩ := h.mean
    exact ⟨μ, h₁, h₂, fun i hi ↦ h₃ i (hi.trans ht)⟩

/-- A family of outgoing data on the charts of scale at most `t`, extended by zero data to all charts. -/
@[expose] noncomputable def outerChartExtendInput (S : SeedTaperAtlas ι K) (j : P → K) (t : ℝ)
    (I : {i : P // outerChartScale S (j i) ≤ t} → OuterChartInput) (i : P) : OuterChartInput :=
  open scoped Classical in if h : outerChartScale S (j i) ≤ t then I ⟨i, h⟩ else ⟨0, 0, 0, 0, ∅, 0⟩

theorem outerChartExtendInput_eq (I : {i : P // outerChartScale S (j i) ≤ t} → OuterChartInput) {i : P}
    (hi : outerChartScale S (j i) ≤ t) : outerChartExtendInput S j t I i = I ⟨i, hi⟩ := dite_eq_left hi

/-- The extension by zero data belongs to all charts, for the scales at most `t' ≤ t`. -/
theorem OuterChartLayerInput.extend_of_le {I : {i : P // outerChartScale S (j i) ≤ t} → OuterChartInput} {t' : ℝ}
    (h : OuterChartLayerInput S lam mean (fun i : {i : P // outerChartScale S (j i) ≤ t} ↦ j i.1)
      (fun i ↦ r i.1) ℓ t' I) (ht : t' ≤ t) :
    OuterChartLayerInput S lam mean j r ℓ t' (outerChartExtendInput S j t I) where
  bounds := by
    have h₁ := h.bounds.comp fun i : {i : P // outerChartScale S (j i) ≤ t'} ↦
      (⟨⟨i.1, i.2.trans ht⟩, i.2⟩ :
        {i' : {i : P // outerChartScale S (j i) ≤ t} // outerChartScale S (j i'.1) ≤ t'})
    have h₂ : (fun i : {i : P // outerChartScale S (j i) ≤ t'} ↦ outerChartExtendInput S j t I i.1) =
        fun i ↦ I ⟨i.1, i.2.trans ht⟩ := funext fun i ↦ outerChartExtendInput_eq I (i.2.trans ht)
    rw [h₂]
    exact h₁
  envelope i hi := by
    rw [outerChartExtendInput_eq I (hi.trans ht)]
    exact h.envelope ⟨i, hi.trans ht⟩ hi
  source i hi := by
    rw [outerChartExtendInput_eq I (hi.trans ht)]
    exact h.source ⟨i, hi.trans ht⟩ hi
  disk i hi := by
    rw [outerChartExtendInput_eq I (hi.trans ht)]
    exact h.disk ⟨i, hi.trans ht⟩ hi
  mean := by
    classical
    obtain ⟨μ, h₁, h₂, h₃⟩ := h.mean
    let ν (i : P) : ℝ × ℝ → ℝ := if h : outerChartScale S (j i) ≤ t then μ ⟨i, h⟩ else fun _ ↦ 0
    have hν {i : P} (hi : outerChartScale S (j i) ≤ t) : ν i = μ ⟨i, hi⟩ := dite_eq_left hi
    have hν₀ {i : P} (hi : ¬outerChartScale S (j i) ≤ t) : ν i = fun _ ↦ 0 := dite_eq_right hi
    refine ⟨ν, fun i ↦ ?_, fun k ↦ ?_, fun i hi y hy ↦ ?_⟩
    · by_cases hi : outerChartScale S (j i) ≤ t
      · rw [hν hi]
        exact h₁ _
      · rw [hν₀ hi]
        exact contDiff_const
    · obtain ⟨C, hC⟩ := h₂ k
      refine ⟨max C 0, fun i y ↦ ?_⟩
      by_cases hi : outerChartScale S (j i) ≤ t
      · rw [hν hi]
        exact (hC _ y).trans (le_max_left _ _)
      · rw [hν₀ hi, iteratedFDeriv_fun_zero]
        exact norm_zero.le.trans (le_max_right _ _)
    · rw [outerChartExtendInput_eq I (hi.trans ht), hν (hi.trans ht)]
      exact h₃ ⟨i, hi.trans ht⟩ hi y hy

theorem OuterChartLayerInput.extend {I : {i : P // outerChartScale S (j i) ≤ t} → OuterChartInput}
    (h : OuterChartLayerInput S lam mean (fun i : {i : P // outerChartScale S (j i) ≤ t} ↦ j i.1)
      (fun i ↦ r i.1) ℓ t I) : OuterChartLayerInput S lam mean j r ℓ t (outerChartExtendInput S j t I) :=
  h.extend_of_le le_rfl

/-- For the transition layer `D` there are exact outgoing solutions with the bound `B` for the constants as in
`OuterChartLayerMatched`. In addition there is one family `I` of outgoing data, chosen after the layer and before the
chart, which belongs to the charts of scale at most `ε₁`; for each of these charts the outgoing potential of the
solution is `outerChartPhysical N Λ ε (I i)`, and the initial potential `g₀` of the difference is at most `ε³` in all
words of coordinate derivatives of length at most two. -/
@[expose] def OuterChartLayerMatchedInput (N Λ : ℕ) (lam mean : K → ℝ × ℝ → ℝ) (j : P → K) (r : P → ℝ) (ℓ : ℝ)
    (m : ℕ) (B : ℝ) {J n : ℕ} (D : OuterChartLayer T J n) : Prop :=
  ∃ C, 4 ≤ C ∧ C ≤ B ∧ ∃ ε₁ > (0 : ℝ), ∃ I : P → OuterChartInput, OuterChartLayerInput S lam mean j r ℓ ε₁ I ∧
    ∀ i, outerChartScale S (j i) ≤ ε₁ → ∀ {ρ : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ ρ →
      (∀ y, bootRadius o y < ρ → y ∈ outerChartInner (1 / 2) r i) →
        ∃ Q, 0 ≤ Q ∧ Q ≤ B ∧ ∃ O G w₀ g₀ W w p, OuterChartLayerSolution N Λ lam ℓ m D (j i)
          (3 / 4 * r i) B C Q (ρ - 2) o O (outerChartPhysical N Λ (outerChartScale S (j i)) (I i)) G w₀ g₀ W w p ∧
            ∀ (Y : InwardTraceParameters) (u : List BootLetter), u.length ≤ 2 →
              |outerChartWord outerChartDirection u g₀ Y| ≤ outerChartScale S (j i) ^ 3

namespace OuterChartLayerMatchedInput

variable {m J n : ℕ} {B B' : ℝ} {D : OuterChartLayer T J n}

/-- The statement without the outgoing data. -/
theorem matched (h : OuterChartLayerMatchedInput N Λ lam mean j r ℓ m B D) :
    OuterChartLayerMatched N Λ lam j r ℓ m B D := by
  obtain ⟨C, hC, hCB, ε₁, hε₁, I, -, h⟩ := h
  refine ⟨C, hC, hCB, ε₁, hε₁, fun i hi ρ o hρ hy ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, O, G, w₀, g₀, W, w, p, hsol, -⟩ := h i hi hρ hy
  exact ⟨Q, hQ, hQB, O, _, G, w₀, g₀, W, w, p, hsol⟩

theorem mono (h : OuterChartLayerMatchedInput N Λ lam mean j r ℓ m B D) (hB : B ≤ B') :
    OuterChartLayerMatchedInput N Λ lam mean j r ℓ m B' D := by
  obtain ⟨C, hC, hCB, ε₁, hε₁, I, hI, h⟩ := h
  refine ⟨C, hC, hCB.trans hB, ε₁, hε₁, I, hI, fun i hi ρ o hρ hy ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, O, G, w₀, g₀, W, w, p, hsol, hg⟩ := h i hi hρ hy
  exact ⟨Q, hQ, hQB.trans hB, O, G, w₀, g₀, W, w, p, { hsol with profile := hsol.profile.mono hB }, hg⟩

/-- The solutions from a layer do not depend on the order of the residual which is recorded with the layer. -/
theorem of_lower {J' : ℕ} (hJ : J' ≤ J) (h : OuterChartLayerMatchedInput N Λ lam mean j r ℓ m B (D.lower hJ)) :
    OuterChartLayerMatchedInput N Λ lam mean j r ℓ m B D := by
  obtain ⟨C, hC, hCb, ε₁, hε₁, I, hI, h⟩ := h
  refine ⟨C, hC, hCb, ε₁, hε₁, I, hI, fun i hi {ρ o} hρ hy ↦ ?_⟩
  obtain ⟨Q, hQ, hQb, O, G, w₀, g₀, W, w, p, h, hg⟩ := h i hi hρ hy
  exact ⟨Q, hQ, hQb, O, G, w₀, g₀, W, w, p,
    ⟨h.profile, h.outgoing, h.height, h.exact, h.potential, h.velocity, h.small, h.control⟩, hg⟩

end OuterChartLayerMatchedInput

end NLW
