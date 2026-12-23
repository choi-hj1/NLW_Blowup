module

public import NLW.Acoustic.VanishCloseLowActualMembers
public import NLW.Acoustic.VanishCloseLowActualRebase
public import NLW.Acoustic.VanishCloseLowActualTrialFields
public import NLW.Acoustic.VanishCloseSymbolsLocal

import NLW.Acoustic.GraphJoinSignedChartTransport
import NLW.Acoustic.VanishCloseFixedRowsTrial
import NLW.Acoustic.VanishCloseLowActualShift
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The members of the realized trial

(8.1) and (8.2), and Lemma 8.7. The basic sequences of the realized trial, translated in time by the
start of the tests, are sequences of actual members for the symbols of the trial. The constants do
not depend on the sequence.

* `VanishCloseLowActualMembers.mono_radius`: the symbols over a smaller ball.
* `exists_lowActual_trial_members`: the statement.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Slow" => (ℝ × ℝ) × Space
local notation "Wave" => ((ℝ × ℝ) × ℝ) × Space
local notation "Mat" => (Space →L[ℝ] Space)

/-- The members depend on the symbols only, and not on the radius over which the symbols are taken. -/
theorem VanishCloseLowActualMembers.mono_radius {R R' : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    {outer r : ℝ} {K : Set Space} {y₀ : Space} {κ D δ c C₁ : ℝ} {p : ℕ} {P : ℝ → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {A A' : ℕ → ℝ → Space → Mat} {b b' : ℕ → ℝ → Space → Space}
    {h : ℕ → ℝ} {Θ : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {B : ℕ → Fin 3 → CT → ℝ}
    {G : ℕ → Fin 3 → Fin 3 → CT → ℝ} {W : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
    (M : VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W w)
    (hR : R' ≤ R) :
    VanishCloseLowActualMembers (L.mono hR) outer r K y₀ κ D δ c C₁ p P phase A A' b b' h Θ θ B G W
      w where
  displacements := M.displacements
  symbolic := {
    frozen := M.symbolic.frozen
    smooth := M.symbolic.smooth
    exterior := M.symbolic.exterior
    metric := M.symbolic.metric
    drift := M.symbolic.drift
    phase_mem := M.symbolic.phase_mem
    hasDerivAt_phase := M.symbolic.hasDerivAt_phase
    scale_pos := M.symbolic.scale_pos
    hasDerivAt_scale := M.symbolic.hasDerivAt_scale
    scale_small := M.symbolic.scale_small }
  deriv := M.deriv
  scales := M.scales
  angle := M.angle
  support := M.support

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} {rate : ℝ × ℝ} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave} {base : Slow → ℝ}
  {L₁ L₂ δ a₁ r R ε w M : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  {t₀ h₀ b₀ μ q : ℝ} (hq : 0 < q) (hqr : q < r) (hrR : r ≤ R)
  (hA : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base)
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₁ r R ε w M P g corr wave
    t₀ h₀ b₀ μ)

/-- (8.1) and (8.2): a sequence of tests of the realized trial, which are supported at the times
after `a n ≥ t₀ + 2 η` and in the ball of radius `outer`, bounded in the bracket norm, small in `L²`
and with small residual, gives after the translations by `a n` a sequence of actual members if the
scales at the times `a n` tend to zero. The compact set, the ellipticity constant and the bound of
the coefficients depend on the trial, on `outer`, on `η` and on `Rad` only. -/
theorem exists_lowActual_trial_members (hw : 0 < w) {η : ℝ} (hη : 0 < η) (outer Rad : ℝ) :
    let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
      (graphJoinTrialBase eG R base) (graphJoinTrialCorr eG R corr)
      ((z.1 • rate, acousticScale h δ z.1), z)
    let Φ := fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
      (P ∘ graphTrialBallFastAngle eW)
      (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
        graphTrialClock rate h δ
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
      (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let m := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
    let d := fun h ↦ graphGlobalDrift t₀ η hq hqr (ψ h)
    let L := graphJoinTrialSymbols hq hqr hrR hA hData Rad
    ∃ (K : Set Space) (y₀ : Space) (κ D : ℝ), IsCompact K ∧ y₀ ∉ K ∧
      closedBall (0 : Space) (outer + 1) ⊆ K ∧ 0 < κ ∧
      (∀ θ ∈ torusPhaseSet, ∀ y v, 2 * κ * ‖v‖ ^ 2 ≤ ⟪v, L.b (0, (θ, y)) v⟫_ℝ) ∧
      ∀ (c C₁ : ℝ) (h a : ℕ → ℝ) (v : ℕ → CT → ℂ), (∀ n, h n ∈ Ioo (0 : ℝ) h₀) →
        (∀ n, t₀ + 2 * η ≤ a n) → Tendsto (fun n ↦ carrierScale (h n) δ (a n)) atTop (𝓝 0) →
        (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧
          ∀ x ∈ tsupport (v n), x.2 ∈ graphJoinTestBall outer) →
        (∀ n, ∀ x ∈ tsupport (v n), a n < x.1) → (∀ n, adjointBracketNorm (v n) ≤ C₁) →
        Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
          (fun i x ↦ d (h n) (levelPhysicalCoordinates x) i)
          (fun i j x ↦ m (h n) i j (levelPhysicalCoordinates x))
          (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 *
            (p * P (1 / (δ * carrierScale (h n) δ x.1)) ^ (p - 1)) +
              W (h n) (levelPhysicalCoordinates x)) c (v n))) atTop (𝓝 0) →
        VanishCloseLowActualMembers L outer r K y₀ κ D δ c C₁ p P
          (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (a n))
          (fun n t y ↦ vanishCloseLowActualJointMetric (m (h n)) (t + a n, y))
          (fun n t y ↦ fderiv ℝ (vanishCloseLowActualJointMetric (m (h n))) (t + a n, y) (1, 0))
          (fun n t y ↦ d (h n) (t + a n, y)) (fun n t y ↦ fderiv ℝ (d (h n)) (t + a n, y) (1, 0))
          (fun n ↦ carrierScale (h n) δ (a n))
          (fun n t ↦ 1 / (δ * carrierScale (carrierScale (h n) δ (a n)) δ t))
          (fun n t ↦ Circle.exp (1 / (δ * carrierScale (carrierScale (h n) δ (a n)) δ t)))
          (fun n i x ↦ d (h n) (levelPhysicalCoordinates (adjointTimeRebase (a n) x)) i)
          (fun n i j x ↦ m (h n) i j (levelPhysicalCoordinates (adjointTimeRebase (a n) x)))
          (fun n x ↦ W (h n) (levelPhysicalCoordinates (adjointTimeRebase (a n) x)))
          (fun n ↦ v n ∘ adjointTimeRebase (a n)) := by
  intro ψ Φ W m d L
  have hδ : 0 < δ := hA.2.2.1
  have hε : 0 < ε := hA.2.2.2.2.1
  have hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a, t₀ + 2 * η ≤ a → carrierScale h δ a ≤ 1 := by
    have hData' := hData
    rcases hData' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hrealize⟩
    exact fun h hh a ha ↦ (hrealize h hh).2.1 a (by linarith only [hη, ha])
  -- the compact set and the exterior point
  let R₀ := max r (outer + 1)
  let K : Set Space := closedBall 0 R₀
  let y₀ : Space := EuclideanSpace.single 0 (|R₀| + 1)
  have hy₀ : y₀ ∉ K := fun h ↦ by
    have h₁ := mem_closedBall_zero_iff.1 h
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)] at h₁
    linarith only [h₁, le_abs_self R₀]
  have hK : IsCompact K := isCompact_closedBall _ _
  have hrK : ball (0 : Space) r ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨κ₀, hκ₀, D₀, hF⟩ :=
    exists_lowActual_trial_fields hq hqr hData hw hε hδ hη hK.isClosed hrK hy₀
  obtain ⟨J, hJ, hpot⟩ := exists_lowActual_trial_potential hq hqr hData hw hε hδ hη
  obtain ⟨κ₁, hκ₁, hell⟩ := exists_graphJoinTrialSymbols_elliptic hq hqr hrR hA hData Rad
  have hκ : 0 < min κ₀ (κ₁ / 2) := lt_min hκ₀ (half_pos hκ₁)
  refine ⟨K, y₀, min κ₀ (κ₁ / 2), max D₀ J, hK, hy₀, closedBall_subset_closedBall (le_max_right _ _),
    hκ, fun θ hθ y v ↦ ?_, ?_⟩
  · rw [real_inner_comm]
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (hell θ hθ y v)
    linarith only [min_le_right κ₀ (κ₁ / 2)]
  intro c C₁ h a v hh ha hh' hv hva hvb hv₀ hres
  have hfield (n : ℕ) := hF (max D₀ J) (le_max_left _ _) (h n) (hh n)
  have hp (n : ℕ) : 0 < carrierScale (h n) δ (a n) := mul_pos (hh n).1 (Real.exp_pos _)
  have hf (n : ℕ) := (hfield n).2.2.2 (a n) _ (hp n)
  have hphys (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Space) :=
    graphJoinTrialSymbols_eq_physical hq hqr hrR hA hData Rad hw hη (hh n) (z := (t + a n, y))
      ((ha n).trans (le_add_of_nonneg_left ht))
  have hsc := vanishCloseLowScales_trial rate L₁ L₂ a hδ hp
  exact
    { displacements := vanishCloseLowActualDisplacements_rebase hy₀ (fun n ↦ (hfield n).1)
        (fun n i j ↦ funext fun z ↦ graph_global_matrix_symm hq hqr (ψ (h n)) i j z)
        (fun n ↦ (hfield n).2.2.1)
        (fun n ↦ { (hf n).1 with
          elliptic := fun t y v ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
            ((hf n).1.elliptic t y v) })
        (fun n ↦ (hf n).2.2.1) (fun n ↦ (hf n).2.2.2) (fun n ↦ (hpot (h n) (hh n)).1)
        (fun n z ↦ ((hpot (h n) (hh n)).2.1 z).trans (le_max_right _ _))
        (fun n z hz ↦ (hpot (h n) (hh n)).2.2 z fun hz' ↦ hz (hrK hz')) (fun n ↦ (hh n).1)
        (fun n ↦ hscale _ (hh n) _ (ha n)) hh' (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) hva hvb hv₀ hres
      symbolic :=
      { frozen := rfl
        smooth := (contDiff_fixedRows_trial hq hqr hrR hA hData Rad).1
        exterior := fun ρ θ y hy ↦ (graphJoinTrialSymbols_exterior hq hqr hrR hA hData Rad ρ θ
          fun h ↦ (mem_ball_zero_iff.mp h).not_ge hy).1
        metric := fun n t ht y ↦ by
          have h₁ := (hphys n t ht y).2
          rw [acousticScale_add_fixedRows, graphJoinLargeRebasedPhase_add] at h₁
          exact h₁.symm
        drift := fun n t ht y ↦ by
          have h₁ := (hphys n t ht y).1
          rw [acousticScale_add_fixedRows, graphJoinLargeRebasedPhase_add] at h₁
          exact h₁.symm
        phase_mem := hsc.phase_mem
        hasDerivAt_phase := fun n t ↦ hasDerivAt_graph_join_chart_phase rate L₁ L₂ (a n) t
        scale_pos := hsc.scale_pos
        hasDerivAt_scale := hsc.scale_deriv
        scale_small := fun e he ↦ by
          filter_upwards [hh'.eventually_le_const he] with n hn t ht
          exact (carrierScale_mem_Icc (hp n).le hδ.le ht).2.trans hn }
      deriv := fun n ↦ (hf n).2.1
      scales := hsc
      angle := fun _ _ ↦ rfl
      support := fun n x hx ↦ by
        have h₁ := (hv n).2.2 _
          (_root_.tsupport_comp_subset_preimage (v n) (adjointTimeRebase (a n)).continuous hx)
        exact ball_subset_closedBall h₁ }

end NLW
