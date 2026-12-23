module

public import NLW.Acoustic.FinalAssemblySequences

import NLW.Acoustic.GraphJoinPlateauVanishing
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import NLW.Acoustic.GraphJoinSignedMetric
import NLW.Acoustic.GraphJoinVanishingAssembly
import NLW.Acoustic.VanishCloseLowActualFailureLow
import NLW.Acoustic.VanishCloseLowActualTrial
import NLW.Acoustic.VanishCloseMeasureTransportRealized
import all NLW.Scalar.AdjointCoercivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The low system for the failure sequences of the realized trial

Lemma 8.7, Lemma 8.11 and (7.1), and Section 8.11, Corollary 7.2. The measures of a failure sequence
belong to the metric root of the displacement and to the velocity with the cutoff at `H Λ ≈ 1`. The
low system is used for the displacement and the velocity with the cutoff at a lower level, along a
further subsequence. Both families have the same limits above a small bound of the covectors, and no
position mass below it, since the low norm of the sequence tends to zero.

* `exists_finalAssemblyFailureLow_trial`: the input `FinalAssemblyFailureLow`, that is the field `low` of
  `VanishCloseAssembleFailureInputs`, for all exponents above a numerical bound.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space

/-- Lemma 8.11, for the failure sequences of the realized trial. The hypotheses are the realized
trial data, the base inputs, the regularity and ellipticity of the comparison metric, a nonnegative
lower bound of the shifts, and that the exponent is odd and above a numerical bound. The failure
sequence is arbitrary, and so is the radius `outer` of its tests. -/
theorem exists_finalAssemblyFailureLow_trial :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
      [Measure.IsAddHaarMeasure (volume : Measure G)] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
      [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]
      [Measure.IsAddHaarMeasure (volume : Measure Y)] {p : ℕ}
      {δ h₀ c₀ c₁ a r R₀ ε w M t₀ b₀ μ₀ q outer L₁ L₂ : ℝ} (ho : 0 < outer) {rate : ℝ × ℝ}
      {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ}
      {wave : ℕ → Wave → ℝ} {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ},
      p₀ ≤ p → Odd p → (hPc : Continuous P) → (hgc : Continuous g) →
      (hq : 0 < q) → (hqr : q < r) → (hrR : r ≤ R₀) → (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R₀ ε base) →
      (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a r R₀ ε w M P g corr wave
        t₀ h₀ b₀ μ₀) → 0 < w → 0 ≤ c₀ → 0 < κ → ContDiff ℝ ∞ Bcomp →
      (∀ q ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) → ∀ {η : ℝ}, 0 < η →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (graphJoinTrialBase eG R₀ base) (graphJoinTrialCorr eG R₀ corr)
        ((z.1 • rate, acousticScale h δ z.1), z)
      let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
        (P ∘ graphTrialBallFastAngle eW)
        (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R₀ (wave i)) ∘
          graphTrialClock rate h δ
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
      let L := graphJoinTrialSymbols hq hqr hrR hA hData (outer + 1)
      ∀ S : GraphJoinFailureSequence δ h₀ c₀ c₁ (t₀ + 2 * η) outer ho rate L₁ L₂ Bcomp F
          (fun h s a i j y ↦ d h i j (a + s, y)),
        FinalAssemblyFailureLow ho L Bcomp p hPc hgc S := by
  obtain ⟨p₀, hp₀, hmain⟩ := exists_lowActual_failure
  refine ⟨p₀, hp₀, ?_⟩
  intro G Y _ _ _ _ _ _ _ _ _ _ _ _ p δ h₀ c₀ c₁ a r R₀ ε w M t₀ b₀ μ₀ q outer L₁ L₂ ho rate eG eW base P g
    corr wave Bcomp κ hp hodd hPc hgc hq hqr hrR hA hData hw hc₀ hκ hBc hEll' η hη ψ Φ B d W V F L S
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  obtain ⟨hP, hg, hP₀, heven, hanti⟩ : (∀ θ, HasDerivAt P (g θ) θ) ∧
      (∀ θ, HasDerivAt g (-(P θ ^ p)) θ) ∧ 0 < P 0 ∧ Function.Even P ∧ Antiperiodic P Real.pi := by
    rcases hData with ⟨-, -, h₁, -, h₂, h₃, h₄, h₅, -⟩
    exact ⟨h₂, h₃, h₁, h₄, h₅⟩
  -- the constants of the comparison metric and of the limiting metric
  obtain ⟨β₀, -, hfr⟩ := exists_fixedRowsFrame ho hBc hEll'
  obtain ⟨κ₁, hκ₁, hlim⟩ := exists_fixedRowsLimit_trial hq hqr hrR hA hData (outer + 1)
  let κ' := min 1 (min κ κ₁)
  have hκ' : 0 < κ' := lt_min one_pos (lt_min hκ hκ₁)
  have hframe := hfr hκ' (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hb := hlim κ' ((min_le_right _ _).trans (min_le_right _ _))
  -- the coefficients and the energy
  obtain ⟨J, -, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κ₂, B₀, hκ₂, hB₀, hK₂, ⟨y₂, hy₂⟩, hmet⟩ := exists_graph_join_realized_rebased_metric_data
    rate eG eW base hData hη hq hqr hw hε
  have hVc : Continuous V := continuous_const.mul (hPc.pow _)
  let V' : C(ℝ, ℝ) := ⟨V, hVc⟩
  have hper : Periodic V' (2 * Real.pi) := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, hleast, _⟩
    intro t
    change (p : ℝ) * P (t + 2 * Real.pi) ^ (p - 1) = (p : ℝ) * P t ^ (p - 1)
    rw [hleast.1.2 t]
  have hh (n : ℕ) : S.h n ∈ Ioo (0 : ℝ) h₀ := (S.mem n).1
  have hco := fixedRowsCoefficients_trial hq hqr hrR hA hData (outer + 1) hw hη
    (h := fun n ↦ S.h (S.σ n)) (s := fun n ↦ S.s (S.σ n)) (fun n ↦ hh (S.σ n))
    (S.tendsto_k.comp S.strictMono.tendsto_atTop)
    (fun n i ↦ (hcoeff _ (hh _)).2.1 i) (fun n i j ↦ (hcoeff _ (hh _)).2.2 i j)
  have he (n : ℕ) := graphJoinFrozenProfiles_eq_fixedRows (s := S.s n) (hh n).1 hδ
    (B (S.h n)) (d (S.h n)) (W (S.h n)) V
  have hD : (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) = fun n i x ↦
      B (S.h (S.σ n)) i (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he _).1
  have hd : (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0) = fun n i j x ↦
      d (S.h (S.σ n)) i j (levelPhysicalCoordinates (adjointTimeRebase (S.s (S.σ n)) x)) :=
    funext fun n ↦ (he _).2
  have hball := S.ae_norm_le_of_metric_bounds hδ hc₀ (fun h hh ↦ (hcoeff h hh).1) hK₂ hy₂ hB₀ hκ₂ hmet
  obtain ⟨n₀, K₀, K₁, A⟩ := S.exists_rootData (V := V') hper hframe hb hδ hc₀ (fun h hh ↦ (hcoeff h hh).1)
    (fun h ↦ rfl) (by rw [hD, hd]; exact hco) hball
  have hfam : BasicNullFamily δ h₀ J κ₂ B₀ _ F (fun h s a i j y ↦ d h i j (a + s, y)) :=
    { energy := fun h hh ↦ (hcoeff h hh).1
      metric_eq := fun h hh s a y i j ↦
        graph_join_signed_metric_evaluated hh.1 hδ (B h) (d h) (W h) V 0 1 0 a y i j
      isCompact := hK₂
      exterior := ⟨y₂, hy₂⟩
      elliptic_pos := hκ₂
      bound_pos := hB₀
      metric := hmet }
  -- the members
  obtain ⟨K, y₀, κ₃, D₃, hK, hy₀, hKo, hκ₃, hEll, hmem⟩ :=
    exists_lowActual_trial_members hq hqr hrR hA hData hw hη outer (outer + 1)
  obtain ⟨ht₁, ht₂, ht₃, ht₄, ht₅⟩ := S.lowActual_tests hδ.le
  have hres := S.lowActual_residual hδ.ne'
  have Q := (hmem S.cStar 1 S.h S.lowActualStart (fun n ↦ levelCoordinateTest (S.u n)) hh
    (fun n ↦ le_max_right _ _) ht₅ ht₁ ht₂ ht₃ ht₄ hres).mono_radius
      (le_add_of_nonneg_right zero_le_one : outer ≤ outer + 1)
  refine hmain hp hodd hPc hgc hP hg hP₀ heven hanti L S hδ hc₀ A hfam hball hK hy₀ hKo hκ₃ hEll (fun m i x ↦ ?_) Q
  refine Eq.symm ((congrFun (congrFun (he m).1 i) _).trans ?_)
  refine congrArg (fun y ↦ B (S.h m) i (levelPhysicalCoordinates y)) ?_
  simp only [adjointTimeRebase_apply]
  exact Prod.ext (by change x.1 + (S.lowActualStart m - S.s m) + S.s m = x.1 + S.lowActualStart m; ring) rfl

end NLW
