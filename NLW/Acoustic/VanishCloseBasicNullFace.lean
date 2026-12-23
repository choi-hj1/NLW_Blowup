module

public import NLW.Acoustic.VanishCloseBasicNullConcentrate
public import NLW.Acoustic.VanishCloseBasicNullFaceBound
public import NLW.Acoustic.VanishCloseBasicNullSequence
public import NLW.Acoustic.VanishCloseRowsEvolution

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.AdjointCoercivity
import NLW.Acoustic.VanishClosePositiveBasic
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # No mass at infinite magnitude for the basic sequence

Section 8.10, steps 2 and 3 of the proof of Proposition 8.1, for the sequences of the basic
estimate. If the limit measures of a basic sequence have mass on the face `k = ∞`, then normalized
cuts of its members to large values of `H ⟨ξ⟩` form a failure sequence in a slightly larger ball,
whose limit measures are carried by the face `k = ∞`. So the statement for failure sequences in the
larger ball gives the statement for the basic sequence.

* `BasicNullSequence.face_eq_zero`: the reduction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The velocity field of the basic extraction: the transport with a cutoff at `H ⟨ξ⟩ ≥ 1`. -/
@[expose] def basicNullVelocity (h δ : ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale h δ z.1) z.2 • Fo (scalarTransport D v) z

variable {δ c a outer A L J E : ℝ} {K : Set Space} {h : ℕ → ℝ} {u : ℕ → ST → ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g γ : ℕ → Fin 3 → Fin 3 → CT → ℝ} {r : ℕ → ℝ → ℝ} {W : ℕ → CT → ℝ}

private theorem adjoint_test (S : BasicNullSequence δ c a outer A L J E K h u D g γ r W) (n : ℕ) :
    IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n)) := by
  refine ⟨contDiff_levelCoordinateTest (S.smooth n), hasCompactSupport_levelCoordinateTest (S.compact n),
    fun x hx ↦ ?_⟩
  have hz := S.support n (levelCoordinateTest_tsupport_subset_preimage (u n) hx)
  exact ⟨S.start.trans_lt hz.1, hz.2⟩

/-- The saturated transport of the members is bounded. -/
private theorem saturated_le (S : BasicNullSequence δ c a outer A L J E K h u D g γ r W) (n : ℕ) :
    lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1) (adjointAngularFrequency z.2) •
      Fo (scalarTransport (D n) (levelCoordinateTest (u n))) z) 2 MST ≤ (1 + 4 * L) * E := by
  obtain ⟨k, hk, hkb, C, hC, hsym⟩ := exists_basicNullSymbol
  have hP := basicNullPair_of_test hk hkb (hsym 1 one_pos) (S.scale_pos n) (S.scale_le n) S.damping (S.smooth n)
    (S.compact n) fun p hp ↦ S.start.trans_lt (S.support n hp).1
  obtain ⟨hT, hTn⟩ := hP.lpNorm_saturated_transport_le (S.drift n)
  have hL : 0 ≤ L := (abs_nonneg _).trans ((S.drift 0).bound 0 0)
  refine le_trans ?_ (hTn.trans (mul_le_mul_of_nonneg_left (S.energy n) (by positivity)))
  rw [← lpNorm_norm hT.aestronglyMeasurable]
  refine lpNorm_mono_real hT.norm fun p ↦ ?_
  have hH := hP.carrier_pos p.1
  have hJ := one_le_bracketFrequency p.2
  have hx : 0 ≤ carrierScale (h n) δ p.1 * scalarBracketFrequency p.2 := by positivity
  have h₀ : 0 ≤ min 1 (carrierScale (h n) δ p.1 * scalarBracketFrequency p.2) := le_min zero_le_one hx
  have hR : carrierR (carrierScale (h n) δ p.1) (adjointAngularFrequency p.2) =
      carrierScale (h n) δ p.1 * scalarBracketFrequency p.2 /
        √(1 + (carrierScale (h n) δ p.1 * scalarBracketFrequency p.2) ^ 2) := by
    rw [carrierR, carrierQ, japaneseBracket_adjointAngularFrequency, mul_div_assoc]
  have hs : 1 ≤ √(1 + (carrierScale (h n) δ p.1 * scalarBracketFrequency p.2) ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₀, hR, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (le_min ?_ (div_le_self hx hs)) (norm_nonneg _)
  rw [div_le_one (zero_lt_one.trans_le hs)]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

variable {h₀ c₀ c₁ J' κ₀ B₀ κ outer' : ℝ} {ho : 0 < outer} {ho' : 0 < outer'} {K' : Set Space}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)} {gm : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}

/-- Steps 2 and 3 of the proof of Proposition 8.1, for the basic estimate: if the limit measures of
all failure sequences with tests in the larger ball of radius `outer'` have no mass on the face `k =
∞`, the same holds for the limit measures of a basic sequence with tests in the ball of radius
`outer`. -/
theorem BasicNullSequence.face_eq_zero (S : BasicNullSequence δ c a outer A L J E K h u D g γ r W)
    (hG : BasicNullFamily δ h₀ J' κ₀ B₀ K' F gm) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hc : c ∈ Icc c₀ c₁)
    (hh : ∀ n, h n ∈ Ioo (0 : ℝ) h₀)
    (hop : ∀ n w, (F (h n)).operator δ 0 1 (h n) 0 c w =
      scalarShiftedOperator (D n) (g n) (fun x ↦ r n x.1 + W n x) c w)
    (hdr : ∀ n, (F (h n)).B δ 0 1 (h n) 0 = D n)
    (hbr : ∀ n, adjointBracketNorm (levelCoordinateTest (u n)) ≤ 1)
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ Bcomp)
    (hEll : ∀ θ ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) (hoo : outer < outer')
    (hface : ∀ S' : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer' ho' rate L₁ L₂ Bcomp F gm,
      (S'.μ 0 + S'.μ 1) (graphJoinInfiniteFrequencyFace outer') = 0)
    {μ : Fin 4 → Measure (Carrier outer)} (hμ : ∀ j, IsFiniteMeasure (μ j))
    (hpair : ∀ j {f : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ f →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) f
        (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h n) δ)
        (fun a ↦ max 1 (Real.log (1 / carrierScale (h n) δ a)))
        (weylLpPolarization (rowsBracketField (levelCoordinateTest (u n)))
          (basicNullVelocity (h n) δ (D n) (levelCoordinateTest (u n))) j)) atTop
        (𝓝 (∫ x : Carrier outer, f x ∂μ j))) :
    (μ 0 + μ 1) (graphJoinInfiniteFrequencyFace outer) = 0 := by
  have hμ₀ := hμ 0
  have hμ₁ := hμ 1
  by_contra hne
  let X (n : ℕ) : ST → ℂ := rowsBracketField (levelCoordinateTest (u n))
  let Y (n : ℕ) : ST → ℂ := basicNullVelocity (h n) δ (D n) (levelCoordinateTest (u n))
  have hv := adjoint_test S
  -- the fields escape bounded frequencies
  have hXm (n : ℕ) : Measurable (X n) :=
    (by unfold scalarBracketFrequency; fun_prop : Measurable fun z : ST ↦ scalarBracketFrequency z.2).smul
      (memLp_scalarSpatialFourier_of_continuous (hv n).1.continuous (hv n).2.1).1
  have hXf : free_of_bounded_frequencies MST X := graph_join_large_bracket_escape hv hbr S.tendsto_l2
  obtain ⟨χ₀, hχ₀⟩ := exists_schwartz_eq_one_on_ball ho
  have hYe (n : ℕ) : vanishClosePositiveTransport 1 (carrierScale (h n) δ) (D n) (levelCoordinateTest (u n)) =
      Y n := by
    funext z
    rw [vanishClosePositiveTransport, div_one]
    rfl
  obtain ⟨hYm, hYf, -⟩ := vanishClosePositive_transport_tightness (outer := outer) hδ.le one_pos le_rfl
    (fun n ↦ ⟨S.scale_pos n, S.scale_le n⟩) S.tendsto_scale hv (fun n ↦ (S.drift n).smooth) χ₀ hχ₀
    ⟨_, fun n ↦ saturated_le S n⟩
  simp only [hYe] at hYm hYf
  have hTz (n : ℕ) (z : ST) (hz : z.1 ≤ 0) : Fo (scalarTransport (D n) (levelCoordinateTest (u n))) z = 0 := by
    have hD : IsAdjointTest (graphJoinTestBall outer) (scalarTransport (D n) (levelCoordinateTest (u n))) := by
      have h := isTest_transport (S.drift n).smooth (show IsTest (levelCoordinateTest (u n)) from
        ⟨(hv n).1, (hv n).2.1⟩)
      exact ⟨h.1, h.2, fun x hx ↦ (hv n).2.2 x (tsupport_scalarTransport_subset _ _ hx)⟩
    exact graph_join_signed_fourier_zero hD hz
  have hX₀ (n : ℕ) (z : ST) (hz : X n z ≠ 0) : 0 < z.1 := by
    by_contra ht
    refine hz ?_
    change scalarBracketFrequency z.2 • Fo (levelCoordinateTest (u n)) z = 0
    rw [graph_join_signed_fourier_zero (hv n) (not_lt.mp ht), smul_zero]
  have hY₀ (n : ℕ) (z : ST) (hz : Y n z ≠ 0) : 0 < z.1 := by
    by_contra ht
    refine hz ?_
    change _ • Fo (scalarTransport (D n) (levelCoordinateTest (u n))) z = 0
    rw [hTz n z (not_lt.mp ht), smul_zero]
  -- the mass on the face is seen at all large values of `H ⟨ξ⟩`
  have hphase : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ 0) := by
    apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  have hN (n : ℕ) : Measurable fun b : ℝ ↦ max 1 (Real.log (1 / carrierScale (h n) δ b)) :=
    measurable_const.max ((measurable_const.div (scale_continuous _ δ).measurable).log)
  obtain ⟨C, hC, hCb⟩ := exists_basicNull_face_le (ho := ho) hκ hB hEll
    (phase := fun _ ↦ graphJoinLargeRebasedPhase rate L₁ L₂ 0) (fun _ ↦ hphase)
    (fun _ t ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 t) (H := fun n ↦ carrierScale (h n) δ)
    (fun n ↦ (scale_continuous _ δ).measurable) (fun n t ↦ (mul_pos (S.scale_pos n) (Real.exp_pos _)).le) hN
    (fun n t ↦ zero_lt_one.trans_le (le_max_left _ _)) S.tendsto_scale
    (fun n t ht ↦ (carrierScale_mem_Icc (S.scale_pos n).le hδ.le ht.le).2)
  let M := (μ 0).real (graphJoinInfiniteFrequencyFace outer) + (μ 1).real (graphJoinInfiniteFrequencyFace outer)
  have hM : 0 < M := by
    have h₁ : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
    refine h₁.lt_of_ne fun h₂ ↦ hne ?_
    have h₃ : 0 ≤ (μ 0).real (graphJoinInfiniteFrequencyFace outer) := measureReal_nonneg
    have h₄ : 0 ≤ (μ 1).real (graphJoinInfiniteFrequencyFace outer) := measureReal_nonneg
    have h₂' : 0 = (μ 0).real (graphJoinInfiniteFrequencyFace outer) +
      (μ 1).real (graphJoinInfiniteFrequencyFace outer) := h₂
    have h₅ : (μ 0).real (graphJoinInfiniteFrequencyFace outer) = 0 := by linarith only [h₂', h₃, h₄]
    have h₆ : (μ 1).real (graphJoinInfiniteFrequencyFace outer) = 0 := by linarith only [h₂', h₃, h₄]
    rw [add_apply, (measureReal_eq_zero_iff).mp h₅, (measureReal_eq_zero_iff).mp h₆, add_zero]
  have hmass (R : ℝ) : ∀ᶠ n in atTop, M / (2 * (C + 1)) ≤
      lpNorm ((basicNullHighSet (h n) δ R).indicator fun p : ST ↦
        scalarBracketFrequency p.2 • Fo (levelCoordinateTest (u n)) p) 2 MST ^ 2 +
      lpNorm ((basicNullHighSet (h n) δ R).indicator
        (Fo (scalarTransport (D n) (levelCoordinateTest (u n))))) 2 MST ^ 2 := by
    have h₁ := hCb hXm hXf hX₀ (μ := μ 0) (fun hf ↦ hpair 0 hf) R (M / 4) (by positivity)
    have h₂ := hCb hYm hYf hY₀ (μ := μ 1) (fun hf ↦ hpair 1 hf) R (M / 4) (by positivity)
    filter_upwards [h₁, h₂] with n h₃ h₄
    have hle₁ : lpNorm ({x : ST | R ≤ carrierScale (h n) δ x.1 * japaneseBracket x.2}.indicator (X n)) 2 MST =
        lpNorm ((basicNullHighSet (h n) δ R).indicator fun p : ST ↦
          scalarBracketFrequency p.2 • Fo (levelCoordinateTest (u n)) p) 2 MST := by
      congr 1
      funext x
      by_cases hx : x ∈ basicNullHighSet (h n) δ R
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : ST | R ≤ carrierScale (h n) δ x.1 *
          japaneseBracket x.2} from hx.2)]
        rfl
      · rw [indicator_of_notMem hx, indicator_apply_eq_zero]
        intro hx'
        by_contra hz
        exact hx ⟨hX₀ n x hz, hx'⟩
    have hTm := (memLp_scalarSpatialFourier_of_continuous (isTest_transport (S.drift n).smooth
      (show IsTest (levelCoordinateTest (u n)) from ⟨(hv n).1, (hv n).2.1⟩)).1.continuous
        (isTest_transport (S.drift n).smooth (show IsTest (levelCoordinateTest (u n)) from
          ⟨(hv n).1, (hv n).2.1⟩)).2).2.2.1
    have hI := hTm.indicator (measurableSet_basicNullHighSet (h n) δ R).nullMeasurableSet
    have hle₂ : lpNorm ({x : ST | R ≤ carrierScale (h n) δ x.1 * japaneseBracket x.2}.indicator (Y n)) 2 MST ≤
        lpNorm ((basicNullHighSet (h n) δ R).indicator
          (Fo (scalarTransport (D n) (levelCoordinateTest (u n))))) 2 MST := by
      rw [← lpNorm_norm hI.aestronglyMeasurable]
      refine lpNorm_mono_real hI.norm fun x ↦ ?_
      by_cases hx : x ∈ {x : ST | R ≤ carrierScale (h n) δ x.1 * japaneseBracket x.2}
      · rw [indicator_of_mem hx]
        by_cases hz : Y n x = 0
        · rw [hz, norm_zero]
          exact norm_nonneg _
        · rw [indicator_of_mem (show x ∈ basicNullHighSet (h n) δ R from ⟨hY₀ n x hz, hx⟩)]
          change ‖carrierP (fun t ↦ Real.smoothTransition (t - 1)) (carrierScale (h n) δ x.1) x.2 • _‖ ≤ _
          rw [norm_smul, carrierP, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx, norm_zero]
        exact norm_nonneg _
    rw [hle₁] at h₃
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hle₂ 2) hC
    rw [div_le_iff₀ (by positivity)]
    have hM' : (μ 0).real (graphJoinInfiniteFrequencyFace outer) +
      (μ 1).real (graphJoinInfiniteFrequencyFace outer) = M := rfl
    have hp₁ := sq_nonneg (lpNorm ((basicNullHighSet (h n) δ R).indicator fun p : ST ↦
        scalarBracketFrequency p.2 • Fo (levelCoordinateTest (u n)) p) 2 MST)
    have hp₂ := sq_nonneg (lpNorm ((basicNullHighSet (h n) δ R).indicator
        (Fo (scalarTransport (D n) (levelCoordinateTest (u n))))) 2 MST)
    linarith only [h₃, h₄, hsq, hM', hp₁, hp₂]
  -- the cut tests and their failure sequence
  obtain ⟨ν, w, hν, hw₁, hw₂, hw₃, hw₄, hw₅⟩ := S.exists_cut_tests hoo (show 0 < M / (2 * (C + 1)) by positivity) hmass
  obtain ⟨S', ι, hι, hS'⟩ := hG.exists_failureSequence (ho := ho') hδ hc₀ hc S.start hκ hB hEll rate L₁ L₂
    (h := fun i ↦ h (ν i)) (u := w) (fun i ↦ hh _) (S.tendsto_scale.comp hν) hw₁
    (hw₂.congr fun i ↦ by simp only [basicNullResidual, hop]) hw₃
  refine S'.basicNull_face_ne_zero hG hδ hc₀ hκ hB hEll ?_ (fun b hb ↦ ?_) (hface S')
  · refine (hw₄.comp hι).congr fun n ↦ ?_
    rw [(hS' n).2.1, (hS' n).2.2]
    rfl
  · refine ((hw₅ b hb).comp hι).congr fun n ↦ ?_
    simp only [GraphJoinFailureSequence.basicNullTransport]
    rw [(hS' n).2.1, (hS' n).1, (hS' n).2.2, hdr]
    rfl

end NLW
