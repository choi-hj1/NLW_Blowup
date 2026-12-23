module

public import NLW.Acoustic.OuterOverlapCoeff
public import NLW.Acoustic.OuterSlowStartPotential
public import NLW.Acoustic.OuterChartDataLayerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition approximation where the traces are flat

Proposition 4.3(iv), for the potential and the velocity of the transition approximation on the
moving graphs. On smaller chart disks where the traces near `κ = 1` are flat of every order, both
are flat of the order of the residual of the layer equation. For the potential the flatness of the
inward potential at `κ = 1` is a further hypothesis.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K K₂ : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {W : SeedTaperWindow K₂} {j : K₂ → K}
  {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀
local notation "𝕎" => outerOverlapLayerWindow S W j M hi ε₀ hM hhi hε₀
local notation "𝕛" => outerOverlapLayerChart S j ε₀

/-- The relative velocity of a layer with residual of order `J` is flat of order `J` where the traces are flat. -/
theorem OuterOverlapTraceFlat.layer (h : OuterOverlapTraceFlat T W j) (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} (hw : (𝔸).Good w) {J : ℕ}
    (hres : ∃ G, (𝔸).Good G ∧ ∀ k, ∀ q ∈ (𝔸).dom k, hs.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) J w := by
  obtain ⟨G, hG, hres⟩ := hres
  exact h.sub.layer.layer_flat (h.coeff hs) hw hG hres J le_rfl

/-- The velocity of the transition approximation on the moving graphs. -/
theorem OuterOverlapTraceFlat.outerChartVel (h : OuterOverlapTraceFlat T W j) (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} {a : ℕ} (hw : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a w) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (hs.graph.outerChartVel w) := by
  have hone := OuterOverlapFlat.mono (OuterOverlapSub.eps_mem _ _) (OuterOverlapSub.one hw) (Nat.le_succ a)
  have hroot : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a hs.coeff.root := h.sub.layer.root
  refine OuterOverlapFlat.congr (((OuterOverlapSub.const 1).add (OuterOverlapSub.eps_same ((h.coeff hs).velocity a))).sub
    (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same (OuterOverlapSubFlat.mul hroot hone)))) fun k q _ ↦ ?_
  unfold SeedTaperGraph.outerChartVel
  ring

/-- The potential of the transition approximation on the moving graphs, if the inward potential at `κ = 1` is flat. -/
theorem OuterOverlapTraceFlat.outerSlowStartPot (h : OuterOverlapTraceFlat T W j) (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} {a : ℕ} (hw : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a w)
    (hone : OuterOverlapSubFlat S W j a fun k q ↦ T.inward k ((1, q.1.2), q.2)) :
    OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (T.outerSlowStartPot hs w) := by
  have hpot := OuterOverlapFlat.mono (OuterOverlapSub.eps_mem _ _) (h.sub.layer.pot (h.coeff hs) hw) (Nat.le_succ a)
  have hroot : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a hs.coeff.root := h.sub.layer.root
  have hin : OuterOverlapSubFlat (𝔸) (𝕎) (𝕛) a (T.inArg ε₀) := OuterOverlapSub.eps_same (h.rise hs)
  have h₁ := h.traceAt (hM := hM) (hhi := hhi) (hε₀ := hε₀) hone
  have h₂ := hin.mul (h.inAt hs ((h.wave a).avg 0))
  have h₃ := OuterOverlapSubFlat.mul hroot hpot
  refine OuterOverlapFlat.congr (((h₁.add (OuterOverlapSub.eps_same ((OuterOverlapSub.const (1 / 2)).mul hin))).add
    (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same ((OuterOverlapSub.const (1 / 2)).mul h₂)))).add
      (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same (OuterOverlapSub.eps_same h₃)))))
        fun k q hq ↦ ?_
  let k' := outerOverlapLayerChart S j ε₀ k
  let ε := S.eps (S.base k'.1)
  have h₄ : T.inward k'.1 ((1 + ε * T.inArg ε₀ k' q, q.1.2), q.2) = T.inward k'.1 ((1, q.1.2), q.2) +
      ε / 2 * T.inArg ε₀ k' q + ε ^ 2 / 2 * (T.inArg ε₀ k' q * S.evalAt (seedTaperAvg 0 T.wave) (T.inArg ε₀) k' q) :=
    SeedTaperTraces.outerSlowStart_inward_eq (T := T) (hs.in_mem (h.sub.layer.dom hq))
  change T.inward k'.1 ((1 + ε * T.inArg ε₀ k' q, q.1.2), q.2) + ε ^ 4 * (hs.coeff.root k' q * hs.coeff.pot w k' q) =
    T.inward k'.1 ((1, q.1.2), q.2) + ε * (1 / 2 * T.inArg ε₀ k' q) + ε * (ε * (1 / 2 * (T.inArg ε₀ k' q *
      S.evalAt (seedTaperAvg 0 T.wave) (T.inArg ε₀) k' q))) + ε * (ε * (ε * (ε *
        (hs.coeff.root k' q * hs.coeff.pot w k' q))))
  rw [h₄]
  ring

end NLW
