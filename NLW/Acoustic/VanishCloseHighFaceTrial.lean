module

public import NLW.Acoustic.GraphJoinFrozenProfiles
public import NLW.Acoustic.VanishCloseHighFaceSeparate
public import NLW.Acoustic.VanishCloseSymbolsActual

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.VanishCloseHighFaceCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the realized trial

Proposition 8.6 and Section 8.11: for the failure sequence of the realized trial the coefficients
are the values of the symbols of the graph at the slow parameter `√H` (`H` is the scale `h` of the
paper) and at the slow phases, and the potential is the fixed function `V` of the rapid angle.

* `rapidPotential_frozenProfiles`: the potential as a function of the rapid angle.
* `vanishCloseHighSymbols_trial`: the hypothesis `VanishCloseHighSymbols` for the realized trial.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The potential of a member of the failure sequence of frozen profiles is the fixed function `V` of the
rapid angle `1 / (δ H)`. -/
theorem rapidPotential_frozenProfiles {B : ℝ → Fin 3 → ST → ℝ} {d : ℝ → Fin 3 → Fin 3 → ST → ℝ}
    {W : ℝ → ST → ℝ} {V : ℝ → ℝ} {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp
      (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V) g) (m : ℕ) (t : ℝ) :
    S.rapidPotential (S.σ m) t = V (S.bandSumAngle (fun _ ↦ 0) m t) := by
  change V (1 / (δ * carrierScale (S.k (S.σ m)) δ t)) = V (1 / (δ * S.bandScale m t) + 0)
  rw [add_zero]
  rfl

/-- The entries of the operator of a matrix. -/
private theorem highEntry_toEuclideanCLM (A : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    highEntry i j (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of A)) = A i j := by
  unfold highEntry
  rw [Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply, Pi.single_apply]

section Trial

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {a r R₀ ε w M : ℝ} {P v : ℝ → ℝ}
  {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ} {t₀ b μ q : ℝ}

/-- Section 8.11 and Proposition 8.6: for the failure sequence of the realized trial with tests
supported after `t₀ + 2 η` the metric and the drift are the values of the symbols
`graphJoinTrialSymbols`. The hypotheses are the realized trial data and the base inputs. -/
theorem vanishCloseHighSymbols_trial (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R₀)
    (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P v corr wave
      t₀ h₀ b μ) (hw : 0 < w) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) {W : ℝ → ST → ℝ} {V : ℝ → ℝ} :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp
        (fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V)
        (fun h s a i j y ↦ d h i j (a + s, y)),
      S.VanishCloseHighSymbols (graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)) := by
  intro ψ B d S
  have hh (m : ℕ) : S.h (S.σ m) ∈ Ioo (0 : ℝ) h₀ := (S.mem _).1
  -- the arguments of the symbols
  have hscale (m : ℕ) (t : ℝ) :
      acousticScale (S.h (S.σ m)) δ (t + S.s (S.σ m)) = S.bandScale m t := by
    change S.h (S.σ m) * Real.exp (-δ * (t + S.s (S.σ m))) =
      S.h (S.σ m) * Real.exp (-δ * S.s (S.σ m)) * Real.exp (-δ * t)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hphase (m : ℕ) (t : ℝ) : graphJoinLargeRebasedPhase rate L₁ L₂ 0 (t + S.s (S.σ m)) =
      graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ m)) t := by
    simp only [graphJoinLargeRebasedPhase, add_zero]
  have key (m : ℕ) {t : ℝ} (ht : t ∈ S.highTimes m) (y : Space) :=
    graphJoinTrialSymbols_eq_physical hq hqr hrR hA hData (outer + 1) hw hη (hh m)
      (z := (t + S.s (S.σ m), y)) ht.2.le
  have hx (m : ℕ) (t : ℝ) (y : Space) :
      ((√(acousticScale (S.h (S.σ m)) δ (t + S.s (S.σ m))),
        graphJoinChartPhase (graphJoinLargeRebasedPhase rate L₁ L₂ 0 (t + S.s (S.σ m))), y) :
          ℝ × TorusPhase × Space) = (S.highSlow m t, (S.highPhase m t, y)) := by
    rw [hscale, hphase]
    rfl
  refine ⟨rfl, rfl, fun m t ht y i j ↦ ?_, fun m t ht y ↦ ?_⟩
  · have h := (key m ht y).2
    dsimp only at h
    rw [hx] at h
    rw [h]
    exact (highEntry_toEuclideanCLM (fun i j ↦ d (S.h (S.σ m)) i j (t + S.s (S.σ m), y)) i j).symm
  · have h := (key m ht y).1
    dsimp only at h
    rw [hx] at h
    rw [h]
    have hB := (graph_join_frozen_profiles_translate (B := B (S.h (S.σ m))) (d := d (S.h (S.σ m)))
      (W := W (S.h (S.σ m))) (V := V) 0 1 0 (hh m).1 (S.k_pos (S.σ m)) hδ.ne').1
    have hlog : Real.log (S.h (S.σ m) / S.k (S.σ m)) / δ = S.s (S.σ m) := by
      change Real.log (S.h (S.σ m) / (S.h (S.σ m) * Real.exp (-δ * S.s (S.σ m)))) / δ = _
      have h₀ := (hh m).1.ne'
      rw [Real.log_div h₀ (mul_ne_zero h₀ (Real.exp_ne_zero _)), Real.log_mul h₀ (Real.exp_ne_zero _),
        Real.log_exp]
      field_simp
      ring
    ext i
    refine (hB (levelPhysicalCoordinates.symm (t, y)) i).trans ?_
    change B (S.h (S.σ m)) i (levelPhysicalCoordinates (levelPhysicalCoordinates.symm (t, y)) + _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, hlog, Prod.mk_add_mk, add_zero]

end Trial

end NLW
