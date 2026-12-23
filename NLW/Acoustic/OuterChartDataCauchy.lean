module

public import NLW.Acoustic.OuterChartDataStart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Cauchy comparison with the transition approximation on the chart

Proposition 4.6, Step 1 of the proof: assuming the bounds `∂_r^i U = O(ε^(j+1-i))`, `∂_r^i P =
O(ε^(j+3-i))` for the solution with the data of the transition approximation (the hypothesis `hw`),
with `j > n + 2`, one obtains the comparison bounds for the initial data in the chart letters.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

namespace OutgoingInitialGraph

variable (g : OutgoingInitialGraph InwardTraceParameters)

/-- The comparison functions for a solution `g.potential`, `g.velocity`, the
transition approximation `g.layerPotential`, `g.layerVelocity` and an outgoing
profile `Gout`, `Rout` on the graph `g.graph`. -/
@[expose] noncomputable def outerChartInitialLayer (F : OuterFrame) (ε : ℝ) (Gout Rout : OuterChartPoint → ℝ)
    (Γ C₂ : InwardTraceParameters → ℝ) (mean : ℝ × ℝ → ℝ) (rest : InwardTraceParameters → ℝ) :
    OuterInitialLayer where
  Γ := Γ
  C₂ := C₂
  velocity := g.velocityDifference
  layer := outgoingGraphDifference g.graph g.layerVelocity Rout
  gradient := fun v ↦ g.gradientDifference ε (F.Y ε v)
  gap := outgoingGraphDifference g.graph g.layerPotential Gout
  mean := mean
  rest := rest

variable {g} {F : OuterFrame} {ε : ℝ} {Gout Rout : OuterChartPoint → ℝ}
  {Γ C₂ : InwardTraceParameters → ℝ} {mean : ℝ × ℝ → ℝ} {rest : InwardTraceParameters → ℝ}

/-- The velocity unknown is the difference to the outgoing velocity. -/
theorem outerChartInitialLayer_w : (g.outerChartInitialLayer F ε Gout Rout Γ C₂ mean rest).w =
    outgoingGraphDifference g.graph g.velocity Rout :=
  funext fun _ ↦ sub_add_sub_cancel _ _ _

private theorem contDiff_graphDifference {B f k : OuterChartPoint → ℝ} (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (outgoingGraphDifference B f k) :=
  (hf.comp (hB.prodMk contDiff_snd)).sub (hk.comp (hB.prodMk contDiff_snd))

/-- The gradient unknown is the scaled gradient of the difference to the
outgoing potential. -/
theorem outerChartInitialLayer_p (hB : ContDiff ℝ ∞ g.graph) (hG : ContDiff ℝ ∞ g.potential)
    (hGL : ContDiff ℝ ∞ g.layerPotential) (hGout : ContDiff ℝ ∞ Gout) (v : Fin 2)
    (z : OuterChartPoint) : (g.outerChartInitialLayer F ε Gout Rout Γ C₂ mean rest).p F ε v z =
      outgoingGradient ε (outgoingGraphDifference g.graph g.potential Gout) z.1 z.2 (F.Y ε v) := by
  have h₁ := contDiff_graphDifference hB hG hGL
  have h₂ := contDiff_graphDifference hB hGL hGout
  have h₃ := contDiff_graphDifference hB hG hGout
  change outgoingGradient ε (outgoingGraphDifference g.graph g.potential g.layerPotential)
    z.1 z.2 (F.Y ε v) + ε⁻¹ * outerDir (F.Y ε v)
      (outgoingGraphDifference g.graph g.layerPotential Gout) z = _
  unfold outgoingGradient
  rw [outerDir_slice h₁, outerDir_slice h₃]
  have e : outgoingGraphDifference g.graph g.potential Gout = fun z ↦
      outgoingGraphDifference g.graph g.potential g.layerPotential z +
        outgoingGraphDifference g.graph g.layerPotential Gout z :=
    funext fun _ ↦ (sub_add_sub_cancel _ _ _).symm
  have h₄ := congrFun (outerChartDirectional_add' h₁ h₂ (0, F.Y ε v)) z
  rw [← e] at h₄
  change outerDir (F.Y ε v) (outgoingGraphDifference g.graph g.potential Gout) z =
    outerDir (F.Y ε v) _ z + outerDir (F.Y ε v) _ z at h₄
  rw [h₄]
  ring

/-- The comparison of the solution with the transition approximation in the
chart letters. The hypothesis `hw` is the conclusion of
`outgoing_initial_jets_of_layer_mass_expansion` with `m = n`, `l = 0`, at one
member of the family; the residual has order `j > n + 2`. -/
theorem outerChartInitialLayer_words {n j : ℕ} (hj : n + 2 < j) {R₀ T : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hT : 0 ≤ T) {V : Set InwardTraceParameters} (hV : ∀ k, outerChartDirection k ∈ V)
    (hF₁ : g.angular₁ = F.Y ε 0) (hF₂ : g.angular₂ = F.Y ε 1) {x : InwardTraceParameters}
    (hv : ContDiff ℝ ∞ g.velocityDifference)
    (hgv : ∀ v, ContDiff ℝ ∞ (g.gradientDifference ε (F.Y ε v)))
    (hw : ∀ w : List (Option InwardTraceParameters),
      w.length ≤ n + 0 → w.countP Option.isNone ≤ n → (∀ v, some v ∈ w → v ∈ V) →
      |outgoingJetWord 1 w (fun q => g.velocityDifference (ε ^ 2 * q.1, q.2)) (R₀, x)| ≤
        T * ε ^ (j + 1 - w.countP Option.isNone) ∧
      (∀ v ∈ ({g.angular₁, g.angular₂} : Set InwardTraceParameters),
        |outgoingJetWord 1 w (fun q => g.gradientDifference ε v (ε ^ 2 * q.1, q.2))
          (R₀, x)| ≤ T * ε ^ (j + 3 - w.countP Option.isNone))) :
    (∀ w : List (Option BootLetter), w.length ≤ n →
      |outerChartWord (outerChartLetter ε) w g.velocityDifference (ε ^ 2 * R₀, x)| ≤
        T * ε ^ 3) ∧
    ∀ v, ∀ u : List BootLetter, u.length ≤ n →
      |outerChartWord (outerChartLetter ε) (u.map some) (g.gradientDifference ε (F.Y ε v))
        (ε ^ 2 * R₀, x)| ≤ T * ε ^ 4 := by
  have key (w : List (Option BootLetter)) (hl : w.length ≤ n) :=
    hw (w.map (Option.map outerChartDirection)) (by simpa using hl)
      ((List.countP_le_length).trans (by simpa using hl)) fun v hv ↦ by
        obtain ⟨c, _, hc⟩ := List.mem_map.mp hv
        rcases c with - | k
        · simp at hc
        · rw [Option.map_some, Option.some_inj] at hc
          exact hc ▸ hV k
  have hpow {a b : ℕ} (hab : a ≤ b) : T * ε ^ b ≤ T * ε ^ a :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε₁ hab) hT
  constructor
  · intro w hl
    have hcount : (w.map (Option.map outerChartDirection)).countP Option.isNone ≤ n :=
      (List.countP_le_length).trans (by simpa using hl)
    have h := (key w hl).1
    rw [← outerChartWord_eq_jetWord, outerChartWord_radius ε hv] at h
    exact h.trans (hpow (by omega))
  · intro v u hl
    have hl' : (u.map some).length ≤ n := by simpa using hl
    have hcount : ((u.map some).map (Option.map outerChartDirection)).countP Option.isNone ≤ n :=
      (List.countP_le_length).trans (by simpa using hl)
    have hmem : F.Y ε v ∈ ({g.angular₁, g.angular₂} : Set InwardTraceParameters) := by
      fin_cases v
      · exact Or.inl hF₁.symm
      · exact Or.inr hF₂.symm
    have h := (key (u.map some) hl').2 _ hmem
    rw [← outerChartWord_eq_jetWord, outerChartWord_radius ε (hgv v)] at h
    exact h.trans (hpow (by omega))

end OutgoingInitialGraph

end NLW
