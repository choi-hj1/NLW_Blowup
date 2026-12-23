module

public import NLW.Acoustic.VanishCloseMeasureTransportLaw
public import NLW.Acoustic.VanishCloseMeasureTransportSignedLimit
public import NLW.Acoustic.VanishCloseAssembleFaceFailure
public import NLW.Acoustic.VanishCloseFixedRowsFailureSequence

import all NLW.Acoustic.VanishCloseFixedRowsFailureSequence
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishCloseLowLimitFace
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.WeylPolynomialTests
import NLW.Acoustic.VanishCloseFixedRowsFailure
import NLW.Acoustic.VanishClosePairingLaw
import NLW.Acoustic.VanishCloseReadoutLimits
import NLW.Acoustic.VanishCloseSymbolsSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport law of the failure sequence

(8.13), for the failure sequence of Section 8.11. Its first field is the metric root of the
displacement, so its measures enter without weights. The displacement and the velocity themselves
have the limits with the weights `ρ ^ (-2)` and `ρ ^ (-1)`, and these cancel the weights of the
transport law.

* `GraphJoinFailureSequence.exists_rootData`: the failure sequence as a sequence with a metric root.
* `GraphJoinFailureSequence.assembleTransport`: the transport law.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- Converging coefficients along a subsequence. -/
private theorem coefficients_comp {r : ℝ} {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (h : FixedRowsCoefficients r b phase S D g) {ι : ℕ → ℕ}
    (hι : Tendsto ι atTop atTop) : FixedRowsCoefficients r b (fun n ↦ phase (ι n)) (fun n ↦ S (ι n))
      (fun n ↦ D (ι n)) (fun n ↦ g (ι n)) where
  drift_smooth n := h.drift_smooth (ι n)
  metric_smooth n := h.metric_smooth (ι n)
  drift_support n := h.drift_support (ι n)
  metric_support n := h.metric_support (ι n)
  drift_bound := h.drift_bound.imp fun _ hC ↦ ⟨hC.1, fun n ↦ hC.2 (ι n)⟩
  metric_tendsto ε hε := hι.eventually (h.metric_tendsto ε hε)

/-- Two reciprocal densities cancel. -/
private theorem weighted_cancel {outer : ℝ} (μ : Measure (Carrier outer)) (f k : C(Carrier outer, ℝ))
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x * k x = 1) :
    assembleFaceWeighted (assembleFaceWeighted μ f) k = μ := by
  unfold assembleFaceWeighted
  have hm (f : C(Carrier outer, ℝ)) : Measurable fun x ↦ ENNReal.ofReal (f x) :=
    ENNReal.measurable_ofReal.comp f.continuous.measurable
  rw [← withDensity_mul μ (hm f) (hm k)]
  have e : ((fun x ↦ ENNReal.ofReal (f x)) * fun x ↦ ENNReal.ofReal (k x)) = 1 := by
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hf x), h x, ENNReal.ofReal_one, Pi.one_apply]
  rw [e, withDensity_one]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : ℝ → Ftest}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)

/-- The four measures of the failure sequence are carried by the closed ball of the sources, if the sign measures are. -/
theorem ae_ball_limits (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) (j : Fin 4) :
    ∀ᵐ x ∂S.μ j, ‖x.val.2.1‖ ≤ outer := by
  have hm : MeasurableSet {x : Carrier outer | ‖x.val.2.1‖ ≤ outer}ᶜ :=
    (measurableSet_le (continuous_snd.fst.comp continuous_subtypeVal).norm.measurable
      measurable_const).compl
  rw [S.plus_add_minus] at hball
  have h₀ : (S.μ 0 + S.μ 1) {x : Carrier outer | ‖x.val.2.1‖ ≤ outer}ᶜ = 0 := by
    have h : ((1 / 2 : ℝ≥0) • (S.μ 0 + S.μ 1)) {x : Carrier outer | ‖x.val.2.1‖ ≤ outer}ᶜ = 0 := hball
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  rw [add_apply, add_eq_zero] at h₀
  exact lowLimit_polarization_null S.isFiniteMeasure S.posSemidef hm h₀.1 h₀.2 j

/-- Section 8.11 and Lemma 8.10: a tail of the extraction of the failure sequence is a sequence with
a metric root, if the coefficients of the members converge and the sign measures are carried by the
closed ball of the sources. -/
theorem exists_rootData {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {κ β₀ r : ℝ}
    {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β₀ Bcomp)
    (hb : FixedRowsLimit κ r b) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    (hrapid : ∀ h, (F h).rapidPotential = V)
    (hco : FixedRowsCoefficients r b (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ n)})
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0)
      (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) :
    ∃ n₀ : ℕ, ∃ K₀ K : ℝ, MeasureTransportRootData outer κ β₀ r δ Bcomp b (fun n ↦ S.k (S.σ (n + n₀)))
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ (n + n₀))))
      (fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ (n + n₀))})
      (fun n ↦ (F (S.h (S.σ (n + n₀)))).B δ 0 1 (S.k (S.σ (n + n₀))) 0)
      (fun n ↦ (F (S.h (S.σ (n + n₀)))).b δ 0 1 (S.k (S.σ (n + n₀))) 0)
      (fun n ↦ S.v (S.σ (n + n₀))) K₀ K S.μ := by
  have hσ := S.strictMono.tendsto_atTop
  have hE (n : ℕ) := hF _ (S.mem n).1
  have hlarge (n : ℕ) : adjointLargeNorm (carrierScale (S.k n) δ) (S.v n) = 1 := (S.mem n).2.2.2
  -- uniform bounds
  obtain ⟨E, hE'⟩ := S.tendsto_residual.bddAbove_range
  have hR (n : ℕ) : scalarL2Norm ((F (S.h n)).operator δ 0 1 (S.k n) 0 S.cStar (S.v n)) ≤ max E 0 :=
    (hE' (mem_range_self n)).trans (le_max_left _ _)
  let K₁ := Real.sqrt ((4 * (1 + (3 : ℝ) * J + c₁ ^ 2 + J) + 3 * J ^ 2 * ((3 : ℝ) + 1)) *
    (2 + max E 0))
  have hT (n : ℕ) : scalarL2Norm (scalarTransport ((F (S.h n)).B δ 0 1 (S.k n) 0) (S.v n)) ≤ K₁ :=
    scalarL2Norm_transport_le_of_large (F (S.h n)) hδ (hE n) hc₀ S.cStar_mem (S.k_pos n)
      (S.v_isAdjointTest n).1 (S.v_isAdjointTest n).2.1 (hlarge n) (le_max_right _ _) (hR n)
  have hbr (n : ℕ) : adjointBracketNorm (S.v n) ≤ 1 := by
    have h₁ := hlarge n
    unfold adjointLargeNorm at h₁
    linarith only [h₁, scalarL2Norm_nonneg (scalarTimeDeriv (S.v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n) from scalarL2Norm_nonneg _]
  let K₀ := max 1 (max K₁ (max E 0))
  have h₁ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : max E 0 ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hbr' (n : ℕ) : adjointBracketNorm (S.v n) ≤ K₀ := (hbr n).trans (le_max_left _ _)
  have hphase (n : ℕ) (t : ℝ) : graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)) t ∈ weylPhaseTorus :=
    graph_join_large_rebased_phase_mem rate L₁ L₂ (S.s (S.σ n)) t
  have htime (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hts : t ∉ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ n)}) (y : Fin 3 → ℝ) :
      ((t, y) : CT) ∉ tsupport (S.v (S.σ n)) :=
    S.notMem_tsupport_fixedRows (S.σ n) (fun h ↦ hts ⟨ht, h.le⟩) y
  have hk₀ : Tendsto (fun n ↦ S.k (S.σ n)) atTop (𝓝 0) := S.tendsto_k.comp hσ
  -- the velocity tends to zero at intermediate frequencies
  have hgate (α : ℝ) (hα : 0 < α) := tendsto_fixedRows_low_velocity hV hb hphase (c := S.cStar) hδ
    (hE 0).nonneg (fun n ↦ S.k_pos (S.σ n)) hk₀ hco (v := fun n ↦ S.v (S.σ n))
    (fun n ↦ S.v_isAdjointTest (S.σ n)) htime (K₀ := K₀) (fun n ↦ hbr' (S.σ n))
    (fun n ↦ (hT (S.σ n)).trans h₁) (W₀ := fun n ↦ (F (S.h (S.σ n))).W₀ δ 0 1 (S.k (S.σ n)) 0)
    (fun n ↦ (hE _).continuous_slow _ (S.k_pos _) 0) (fun n x _ ↦ (hE _).slow_bound _ (S.k_pos _) 0 x)
    (fun n ↦ by
      refine Eq.trans_le ?_ ((hR (S.σ n)).trans h₂)
      unfold AdjointProfiles.operator AdjointProfiles.V₀
      rw [hrapid]) (S.tendsto_l2.comp hσ) (S.tendsto_low.comp hσ) hα
  -- a tail with small scales and good slices
  have hκ := hB.pos
  have hκ₁ := hB.le_one
  obtain ⟨L₀, hmet⟩ := exists_fixedRows_approximation hκ₁ hb
  obtain ⟨b', Cp, hb', -, hb'j, hb'L⟩ := hmet (κ / 2) (half_pos hκ) le_rfl
  have hjets (p : WeylPhaseAmbient) (hp : p ∈ weylPhaseTorus) : FixedRowsJets L₀ fun y ↦ b' (p, y) :=
    ⟨(contDiff_infty.mp hb'.smooth 8).comp (contDiff_const.prodMk contDiff_id), hb'L p hp⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hk₀.eventually (eventually_le_nhds one_pos)).and
    (hco.eventually_good_slice hphase hκ₁ hb (half_pos hκ) le_rfl hb'j hjets))
  have hle (n : ℕ) := hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  have hshift : Tendsto (fun n : ℕ ↦ n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  obtain ⟨C₅, hC₅, hroot⟩ := memLp_fixedRowsSignedRoot hκ hκ₁ (r + 1) (L₀ + 1)
  have hHm (n : ℕ) : Measurable (carrierScale (S.k (S.σ n)) δ) := (scale_continuous _ δ).measurable
  have hroot' (n : ℕ) := hroot (hHm (n + n₀)) (hco.metric_smooth (n + n₀)) (S.v_isAdjointTest (S.σ (n + n₀))).1
    (S.v_isAdjointTest (S.σ (n + n₀))).2.1 fun t ↦ by
      by_cases ht : 0 ≤ t
      · by_cases hts : t ∈ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ (n + n₀))}
        · exact .inr ⟨_, _, _, (hle n).2 t hts⟩
        · exact .inl (htime (n + n₀) t ht hts)
      · exact .inl fun y hy ↦ ht ((S.v_isAdjointTest (S.σ (n + n₀))).2.2 _ hy).1.le
  have hout (n : ℕ) (t : ℝ) (ht : t < 0) (y : Fin 3 → ℝ) : ((t, y) : CT) ∉ tsupport (S.v (S.σ n)) :=
    fun hy ↦ (not_lt_of_ge ht.le) ((S.v_isAdjointTest (S.σ n)).2.2 _ hy).1
  -- the two fields are those of the extraction
  have hmetric (n : ℕ) (a : ℝ) : (fun i j (y : Space) ↦ (F (S.h n)).b δ 0 1 (S.k n) 0 i j
      (scalarSliceMap a y)) = g (S.h n) (S.s n) a :=
    funext fun i ↦ funext fun j ↦ funext fun y ↦ S.metric_eq n a y i j
  have hfirst (n : ℕ) : fixedRowsSignedRoot (carrierScale (S.k n) δ) ((F (S.h n)).b δ 0 1 (S.k n) 0) (S.v n) =
      (graphJoinMetricSignedPair (g (S.h n) (S.s n)) (F (S.h n)) δ (S.k n) (S.v n)).1 := by
    funext z
    simp only [fixedRowsSignedRoot, graphJoinMetricSignedPair, hmetric]
  have hv₂ (n : ℕ) := (scalarL2Norm_le_adjointBracketNorm (S.v_isAdjointTest n).1
    (S.v_isAdjointTest n).2.1).trans (hbr' n)
  refine ⟨n₀, K₀, max (C₅ * (K₀ + K₀)) K₀, ?_⟩
  refine
    { frame := hB
      limit := hb
      damping := hδ
      scale_mem := fun n ↦ ⟨S.k_pos _, (hle n).1⟩
      coefficients := coefficients_comp hco hshift
      test := fun n ↦ S.v_isAdjointTest _
      time := fun n ↦ htime (n + n₀)
      bracket_le := fun n ↦ hbr' _
      velocity_le := fun n ↦ (hT _).trans h₁
      mass := (S.tendsto_l2.comp hσ).comp hshift
      low := (S.tendsto_low.comp hσ).comp hshift
      gate := fun α hα ↦ (hgate α hα).comp hshift
      slow := fun ho' ↦ ?_ }
  have hphasem (n : ℕ) : Measurable (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) := by
    apply Continuous.measurable
    unfold graphJoinLargeRebasedPhase
    fun_prop
  refine
    { scale_measurable := fun n ↦ hHm (n + n₀)
      phase_measurable := fun n ↦ hphasem (n + n₀)
      phase_mem := fun n ↦ hphase (n + n₀)
      scale := fun n t ht ↦ ⟨scale_pos (S.k_pos _) δ t, (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht).2⟩
      small := hk₀.comp hshift
      first := fun n ↦ ⟨(hroot' n).1, (hroot' n).2.2.1, (hroot' n).2.1, fun t ht x ↦
        (fixedRowsSigned_eq_zero (D := fun _ _ ↦ 0) (hout (n + n₀) t ht) x).2.2.1⟩
      second := fun n ↦ ?_
      first_le := fun n ↦ (((hroot' n).2.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add (hv₂ _) (hbr' _))
        hC₅)).trans (le_max_left _ _))
      second_le := fun n ↦ ?_
      finite := S.isFiniteMeasure
      direction := S.vanishClose_ae_unit_direction_limit
      ball := S.ae_ball_limits hball
      faces := S.ae_faces
      limit := fun j {q} hq ↦ ?_ }
  · obtain ⟨-, -, -, -, -, hm, hm₂, -⟩ := memLp_fixedRows_signed_fields (δ := δ) (S.k_pos (S.σ (n + n₀)))
      (hco.drift_smooth (n + n₀)) (S.v_isAdjointTest (S.σ (n + n₀))).1 (S.v_isAdjointTest (S.σ (n + n₀))).2.1 1
    refine ⟨hm, hm₂, fun t ↦ ?_, fun t ht x ↦
      (fixedRowsSigned_eq_zero (g := fun _ _ _ ↦ 0) (hout (n + n₀) t ht) x).2.2.2⟩
    exact memLp_fixedRows_smul_slice (m := graphJoinSignedCutoff (carrierScale (S.k (S.σ (n + n₀))) δ t))
      (memLp_fixedRows_signed_slices (hco.drift_smooth (n + n₀))
        (S.v_isAdjointTest (S.σ (n + n₀))).1 (S.v_isAdjointTest (S.σ (n + n₀))).2.1 t).2.2.2
          (measurable_graphJoinSignedCutoff _) (graphJoinSignedCutoff_mem_Icc _)
  · obtain ⟨-, -, -, -, -, -, -, hn⟩ := memLp_fixedRows_signed_fields (δ := δ) (S.k_pos (S.σ (n + n₀)))
      (hco.drift_smooth (n + n₀)) (S.v_isAdjointTest (S.σ (n + n₀))).1 (S.v_isAdjointTest (S.σ (n + n₀))).2.1 1
    exact (hn.trans ((hT _).trans h₁)).trans (le_max_right _ _)
  · have hl := (S.tendsto_pairing j hq).comp hshift
    refine hl.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hfirst]
    rfl

/-- (8.13), for the failure sequence: the input `transport` of `VanishCloseAssembleFailureInputs`.
If the finite-scale balances hold along the extraction, then the measures of the failure sequence
satisfy the transport law at every positive magnitude. The assumptions on the sequence are the
convergence of its coefficients, the uniform energy bounds and the support of the sign measures in
the closed ball of the sources; the limiting symbols have eight derivatives and flat exterior. -/
theorem assembleTransport {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {κ β₀ r r₁ r₂ : ℝ}
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (hL : VanishCloseMeasureTransportSymbols L r₁)
    (hr : r₁ + 1 ≤ r₂) (hB : FixedRowsFrame outer κ β₀ Bcomp)
    (hb : FixedRowsLimit κ r fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2)) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀)
    {J : ℝ} (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    (hrapid : ∀ h, (F h).rapidPotential = V)
    (hco : FixedRowsCoefficients r (fun x ↦ L.b (L.p₀, graphJoinChartPhase x.1, x.2))
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ n)})
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0)
      (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer)
    (hbal : VanishCloseAssembleBalances L r₂ δ S.cStar (fun n ↦ carrierScale (S.k (S.σ n)) δ)
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))) (fun n ↦ S.v (S.σ n))
      fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0) :
    VanishCloseAssembleTransport L Bcomp δ S.cStar (S.μ 0) S.assembleCurrent := by
  intro d hd
  obtain ⟨n₀, K₀, K, A⟩ := S.exists_rootData hV hB hb hδ hc₀ hF hrapid hco hball
  obtain ⟨β, hβ, hlaw⟩ := exists_measureTransport_law L ho hB.pos hB.smooth.continuous hB.lower hL hr hd
  have hshift : Tendsto (fun n : ℕ ↦ n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  -- the weights
  let ρ : C(Carrier outer, ℝ) := ⟨vanishCloseGapMetricRatio L, continuous_vanishCloseGapMetricRatio L⟩
  have hρ (x : Carrier outer) : 0 < ρ x := vanishCloseGapMetricRatio_pos L x
  let w (m : ℕ) : C(Carrier outer, ℝ) :=
    ⟨fun x ↦ (ρ x)⁻¹ ^ m, (ρ.continuous.inv₀ fun x ↦ (hρ x).ne').pow m⟩
  have hw₀ (m : ℕ) (x : Carrier outer) : 0 ≤ w m x := pow_nonneg (inv_pos.mpr (hρ x)).le m
  have hfin := S.isFiniteMeasure
  have hp := S.isFiniteMeasure_plus
  have hm := S.isFiniteMeasure_minus
  -- the supports of the measures
  have hs (j : Fin 4) : ∀ᵐ x ∂S.μ j, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer :=
    (S.vanishClose_ae_unit_direction_limit j).and (S.ae_ball_limits hball j)
  have hsum : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer := by
    rw [S.plus_add_minus]
    exact Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hs 0, hs 1⟩) _
  obtain ⟨hsp, hsm⟩ := ae_add_measure_iff.mp hsum
  have hsign : S.μPlus + (1 / 2 : ℝ≥0) • (S.μ 0 + S.μ 1) = S.μMinus + (1 / 2 : ℝ≥0) • S.μ 3 := by
    have h₃ : (1 / 2 : ℝ≥0) • S.μ 3 = S.μPlus + S.μPlus := by
      rw [S.plus_eq, ← add_smul]
      congr 1
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    rw [← S.plus_add_minus, h₃]
    abel
  -- the limits of the displacement and the velocity
  have hlim := measureTransportLimits_of_forms (ho := ho) (B := Bcomp) hβ hδ.le A.scale_mem (A.slow ho).small
    (A.slow ho).phase_measurable A.test A.coefficients.drift_smooth (fun n ↦ (A.basic_le 1 n).1)
    ⟨K₀, fun n ↦ (lpNorm_carrierR_velocity_le (fun t ↦ scale_pos (A.scale_mem n).1 δ t)
      (A.coefficients.drift_smooth n) (A.test n).1 (A.test n).2.1).trans (A.velocity_le n)⟩
    (ν₀ := assembleFaceWeighted (S.μ 0) (w 2)) (νP := assembleFaceWeighted S.μPlus (w 1))
    (νM := assembleFaceWeighted S.μMinus (w 1)) fun {F} hF hFr ↦
      A.tendsto_basic ho hβ hF hFr w (fun m x ↦ rfl) hp hm (hsp.mono fun x hx ↦ hx.1)
        (hsm.mono fun x hx ↦ hx.1) hsign
  have hac {μ : Measure (Carrier outer)} (f : C(Carrier outer, ℝ))
      (h : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer) :
      ∀ᵐ x ∂assembleFaceWeighted μ f, ‖x.val.2.2.1‖ = 1 ∧ ‖x.val.2.1‖ ≤ outer :=
    h.filter_mono (assembleFaceWeighted_ac μ f).ae_le
  have h := hlaw (isFiniteMeasure_assembleFaceWeighted (S.μ 0) (w 2))
    (isFiniteMeasure_assembleFaceWeighted S.μPlus (w 1)) (isFiniteMeasure_assembleFaceWeighted S.μMinus (w 1))
    (hac (w 2) (hs 0)) (hac (w 1) hsp) (hac (w 1) hsm) hlim (hbal.comp hshift)
  -- the weights cancel
  let ρ₂ : C(Carrier outer, ℝ) := ⟨fun x ↦ vanishCloseGapMetricRatio L x ^ 2, ρ.continuous.pow 2⟩
  have e₀ : assembleFacePosition L (assembleFaceWeighted (S.μ 0) (w 2)) = S.μ 0 :=
    weighted_cancel (S.μ 0) (w 2) ρ₂ (hw₀ 2) fun x ↦ by
      change (ρ x)⁻¹ ^ 2 * ρ x ^ 2 = 1
      rw [← mul_pow, inv_mul_cancel₀ (hρ x).ne', one_pow]
  have e₁ (μ : Measure (Carrier outer)) :
      assembleFaceWeighted (assembleFaceWeighted μ (w 1)) (vanishCloseGapMetricRatio L) = μ :=
    weighted_cancel μ (w 1) ρ (hw₀ 1) fun x ↦ by
      change (ρ x)⁻¹ ^ 1 * ρ x = 1
      rw [pow_one, inv_mul_cancel₀ (hρ x).ne']
  rw [e₀, e₁, e₁] at h
  exact h

end GraphJoinFailureSequence

end NLW
