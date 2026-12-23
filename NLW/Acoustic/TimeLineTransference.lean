module

public import NLW.Acoustic.GraphTrialActualPhase
public import NLW.Acoustic.AcousticTubeWeakExhaustion

import NLW.Radial.WeakPairing
import Mathlib.Tactic.Ring

/-! # Time-line transference for the shifted acoustic operator

We put the actual-time graph linearization into ordered nondivergence form.
Its time shift changes the coefficients of orders zero and one, not the
coordinate derivatives used for tube averaging.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "d" => spacetimeBasisDirection
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- The contribution of one unshifted derivative of the variation to the shifted jet, with `∂_τ - γ`
in each time slot. -/
noncomputable def shiftedAcousticTubeJetBasis (γ : ℝ) : Q → Jet
  | none => (1, fun i ↦ -γ * rate i, fun i j ↦ (γ * rate i) * (γ * rate j))
  | some (.inl k) => (0, Pi.single (M := fun _ : Fin 4 ↦ ℝ) k 1, fun i j ↦
      -(γ * rate j) * Pi.single (M := fun _ : Fin 4 ↦ ℝ) k 1 i -
      (γ * rate i) * Pi.single (M := fun _ : Fin 4 ↦ ℝ) k 1 j)
  | some (.inr (k, l)) => (0, 0, fun i j ↦ Pi.single (M := fun _ : Fin 4 ↦ ℝ) k 1 i *
      Pi.single (M := fun _ : Fin 4 ↦ ℝ) l 1 j)

private theorem trialDegreeJet_eq_sum_tubeJet (γ : ℝ) {u : ST → ℝ} {z : ST}
    (hu : ContDiffAt ℝ 2 u z) :
    trialDegreeJet γ rate trialChartDirection 1 u z =
      ∑ q : Q, tubeJet d u q z • shiftedAcousticTubeJetBasis γ q := by
  classical
  have hsecond (i j : Fin 4) :
      trialDegreeField γ (rate i) (trialChartDirection i) 1
        (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z =
      tubeDeriv (d i) (tubeDeriv (d j) u) z - (γ * rate j) * tubeDeriv (d i) u z -
        (γ * rate i) * tubeDeriv (d j) u z + (γ * rate i) * (γ * rate j) * u z := by
    have hj : DifferentiableAt ℝ (tubeDeriv (d j) u) z :=
      (hu.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (differentiableAt_const _)
    have hd := (hj.hasFDerivAt.sub
      ((hu.differentiableAt (by simp)).hasFDerivAt.const_mul (γ * rate j))).fderiv
    have he : trialDegreeField γ (rate j) (trialChartDirection j) 1 u =
        tubeDeriv (d j) u - fun x ↦ (γ * rate j) * u x := by
      funext x
      simp only [trialDegreeField, trialChartDirection, acousticFieldDeriv, tubeDeriv,
        Nat.cast_one, one_mul, Pi.sub_apply]
    simp only [trialDegreeField, trialChartDirection, acousticFieldDeriv, Nat.cast_one, one_mul]
    change fderiv ℝ (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z (d i) - _ = _
    rw [he, show fderiv ℝ (tubeDeriv (d j) u - fun x ↦ γ * rate j * u x) z = _ from hd]
    change (tubeDeriv (d i) (tubeDeriv (d j) u) z - γ * rate j * tubeDeriv (d i) u z) -
      γ * rate i * (tubeDeriv (d j) u z - γ * rate j * u z) = _
    ring
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply Prod.ext
  · simp only [trialDegreeJet, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
      shiftedAcousticTubeJetBasis, tubeJet, smul_eq_mul, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
  · apply Prod.ext
    · funext i
      simp only [trialDegreeJet, trialDegreeField, trialChartDirection, acousticFieldDeriv,
        Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
        shiftedAcousticTubeJetBasis, tubeJet, tubeDeriv, Pi.zero_apply, Pi.smul_apply,
        Pi.add_apply, Finset.sum_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        Nat.cast_one, one_mul]
      ring
    · funext i j
      simp only [trialDegreeJet, hsecond, Prod.snd_add, Prod.smul_snd, Prod.snd_sum,
        Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        shiftedAcousticTubeJetBasis, tubeJet]
      simp only [Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_neg]
      ring

/-- The ordered coefficients of the actual-time phase linearization. There
is no carrier weight or fast oscillator potential in this operator. -/
noncomputable def graphTrialTimeLineCoefficient (α δ γ : ℝ) (ψ : ST → ℝ)
    (q : Q) (z : ST) : ℝ :=
  fderiv ℝ (graphTrialAcousticJetMap α δ z)
    (trialDegreeJet δ rate trialChartDirection 0 ψ z) (shiftedAcousticTubeJetBasis γ q)

/-- The actual-time shifted operator agrees with the ordered tube operator
on twice differentiable variations. -/
theorem graphTrialShiftedPhaseLinearization_eq_tubeOperator
    (α δ γ : ℝ) (ψ : ST → ℝ) {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    graphTrialShiftedPhaseLinearization α δ γ ψ u z =
      tubeOperator d (graphTrialTimeLineCoefficient α δ γ ψ) u z := by
  rw [graphTrialShiftedPhaseLinearization, trialDegreeJet_eq_sum_tubeJet γ hu, map_sum]
  simp only [map_smul, smul_eq_mul, graphTrialTimeLineCoefficient, tubeOperator, mul_comm]

private theorem acousticSegmentOperator_eq_ordered_sum_ae
    {k : ℕ} (hk : 2 ≤ k) {I : Set ℝ} {B : Set Space}
    (c : Q → ST → ℝ) (b : AcousticMultiIndex k → Lp ℝ ∞ (volume.restrict (I ×ˢ B)))
    (hb : ∀ a, (b a : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      acousticTubeCentralCoefficient hk (fun q (z : ST × ℝ) ↦ c q z.1) a)
    (u : AcousticSegmentJet k I B) :
    (acousticSegmentOperator b u : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      fun z ↦ ∑ q, c q z * u (acousticTubeJetMultiIndex hk q) z := by
  classical
  filter_upwards [acousticSegmentOperator_apply_ae b u, ae_all_iff.mpr hb] with z hz hbz
  rw [hz]
  simp_rw [hbz, acousticTubeCentralCoefficient, Finset.sum_mul]
  let f := acousticTubeJetMultiIndex hk
  let S := Finset.univ.filter (fun a : AcousticMultiIndex k ↦ a.order ≤ 2)
  have hf (q : Q) (_ : q ∈ (Finset.univ : Finset Q)) : f q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, acousticTubeJetMultiIndex_order_le hk q⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf (fun q ↦ c q z * u (f q) z)]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun q hq ↦ by
    rw [(Finset.mem_filter.mp hq).2]

local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- The normalized transverse cutoffs which are used for Theorem 3(ii) have the same unit norm on
the full transverse line and on the chart on which the field is averaged. -/
theorem exists_timeLine_chart_bump {J r : ℝ} (hJ : 0 < J) (hr : 0 < r) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ chart[r / 2] ∧
      eLpNorm χ 2 (ENNReal.ofReal J • volume) = 1 ∧
      eLpNorm χ 2 ((ENNReal.ofReal J • volume).restrict chart[r]) = 1 := by
  obtain ⟨χ, hχ, hc, hs, hn⟩ := exists_normalized_transverse_bump hJ hr
  have hsub : support χ ⊆ chart[r] :=
    fun t ht ↦ (hs (subset_tsupport _ ht)).trans (half_lt_self hr)
  have hnorm := eLpNorm_two_transverse_bump hJ hχ.continuous hc hn
  refine ⟨χ, hχ, hc, hs, hnorm, ?_⟩
  exact (eLpNorm_restrict_eq_of_support_subset hχ.continuous.aestronglyMeasurable hsub).trans hnorm

/-- Componentwise lift of the source jet. Only the base (time and spatial)
derivatives are included; no derivative falls on the transverse factor. -/
noncomputable def acousticTubeSourceJet {k : ℕ} {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
    [SFinite ν] {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    (F : AcousticSegmentJet k I B) : AcousticWeakTubeJet k I B ν :=
  WithLp.toLp 2 fun a ↦ transverseEmbedLp hχ hn (F a)

/-- The normalized transverse lift preserves the entire source jet norm,
including order zero and any number of longitudinal and spatial derivatives. -/
theorem norm_acousticTubeSourceJet {k : ℕ} {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
    [SFinite ν] {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    (F : AcousticSegmentJet k I B) :
    ‖acousticTubeSourceJet hχ hn F‖ = ‖F‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [acousticTubeSourceJet, PiLp.toLp_apply, norm_transverseEmbedLp]

/-- Theorem 3(ii): the restriction and exhaustion step for the actual shifted acoustic operator,
given directional solutions on injective tubes. The coefficient perturbation inserted into the torus
equation is the difference between the actual operator and the central reference coefficient. The
bound retains the original directional constant, independently of the transverse widths.

This assertion concerns the Dirichlet part of the construction; it does not
assert the torus directional estimate or continuation outside that region. -/
theorem exists_graphTrial_timeLine_solution_of_directional_tube_solves
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1))
    (he : planarDet v e ≠ 0) {R : ℝ} {y : Space}
    {m : ℕ} (hm : 2 ≤ m + 1) (α δ γ : ℝ) (ψ : ST → ℝ)
    (F : AcousticSegmentJet m univ (Metric.ball y R))
    (c₀ : Q → ST × ℝ → ℝ) (hc : ∀ q, Measurable (c₀ q))
    (hc₀ : ∀ n : ℕ, ∀ q, ContinuousOn (c₀ q)
      ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall y R) ×ˢ univ))
    (hd : ∀ q, Continuous (fun z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z - c₀ q (z, 0)))
    (hb : ∀ q, MemLp (graphTrialTimeLineCoefficient α δ γ ψ q) ∞
      (volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)))
    {C : ℝ} (hC : 0 ≤ C)
    (hSolve : ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
      InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
      eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
      ∃ U : AcousticWeakTubeJet (m + 1) I[n] (Metric.ball y R)
          ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
        IsAcousticDirichletTubeJet chart[r] U ∧
        (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ Metric.ball y R)).prod
            ((ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]),
          |z.2| < r / 2 →
          ∑ q, acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r c₀
            (fun q x ↦ graphTrialTimeLineCoefficient α δ γ ψ q x - c₀ q (x, 0)) q z *
            U (acousticTubeJetMultiIndex hm q) z =
            χ z.2 * acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
              (AcousticMultiIndex.zero m) z.1) ∧
        ‖U‖ ≤ C * ‖acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F‖) :
    ∃ u : AcousticSegmentJet (m + 1) univ (Metric.ball y R),
      IsAcousticDirichletJet u ∧ ‖u‖ ≤ C * ‖F‖ ∧
      (∀ᵐ z ∂volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R),
        ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
          u (acousticTubeJetMultiIndex hm q) z = F (AcousticMultiIndex.zero m) z) := by
  classical
  let c := graphTrialTimeLineCoefficient α δ γ ψ
  let μ := volume.restrict ((univ : Set ℝ) ×ˢ Metric.ball y R)
  let d₁ (q : Q) (z : ST) := c q z - c₀ q (z, 0)
  let g := acousticTubeCentralCoefficient hm (fun q (z : ST × ℝ) ↦ c q z.1)
  have hg (a : AcousticMultiIndex (m + 1)) : MemLp (g a) ∞ μ :=
    memLp_finsetSum _ (fun q _ ↦ hb q)
  let b (a : AcousticMultiIndex (m + 1)) := (hg a).toLp (g a)
  have hbg (a : AcousticMultiIndex (m + 1)) : (b a : ST → ℝ) =ᵐ[μ] g a :=
    MemLp.coeFn_toLp _
  have hcenter : ∀ a, (b a : ST → ℝ) =ᵐ[μ]
      acousticTubeCentralCoefficient hm (fun q z ↦ c₀ q z + d₁ q z.1) a := by
    intro a
    refine (hbg a).trans (.of_forall fun z ↦ ?_)
    simp only [g, acousticTubeCentralCoefficient, d₁, add_sub_cancel]
  obtain ⟨u, hu, hEq, hnorm⟩ := exists_acoustic_line_solution_of_continuous_weak_jacobian_tubes
    hv hirr he hm b F c₀ hc hc₀ d₁ hd hcenter hC hSolve
  refine ⟨u, hu, hnorm, ?_⟩
  have h := acousticSegmentOperator_eq_ordered_sum_ae hm c b hbg u
  rw [hEq] at h
  exact h.symm

/-- A bounded coefficient error on the support of the transverse bump gives
an `L²` error on any fixed lifted test. The bound contains no transverse
derivative of the cutoff. In the order-zero weak argument the test here may
be a base derivative of the original test function. -/
theorem exists_lp_transverse_test_error {I : Set ℝ} {B : Set Space} {ν : Measure ℝ}
    [SFinite ν] {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν) (hn : eLpNorm χ 2 ν = 1)
    (g : Lp ℝ 2 (volume.restrict (I ×ˢ B))) (p : ST × ℝ → ℝ)
    (hp : Measurable p) {η : ℝ} (hη : 0 ≤ η)
    (hErr : ∀ᵐ z ∂(volume.restrict (I ×ˢ B)).prod ν, χ z.2 ≠ 0 → |p z| ≤ η) :
    ∃ E : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod ν),
      (E : ST × ℝ → ℝ) =ᵐ[(volume.restrict (I ×ˢ B)).prod ν]
        (fun z ↦ p z * (χ z.2 * g z.1)) ∧ ‖E‖ ≤ η * ‖g‖ := by
  let G := transverseEmbedLp hχ hn g
  have hG := coe_transverseEmbedLp hχ hn g
  have hle : ∀ᵐ z ∂(volume.restrict (I ×ˢ B)).prod ν,
      ‖p z * G z‖ ≤ ‖η • G z‖ := by
    filter_upwards [hG, hErr] with z hz he
    by_cases hzero : χ z.2 = 0
    · have hz' : G z = 0 := by simpa [transverseEmbed, hzero] using hz
      simp [hz']
    · rw [norm_mul, norm_smul, Real.norm_eq_abs (p z), Real.norm_of_nonneg hη]
      exact mul_le_mul_of_nonneg_right (he hzero) (norm_nonneg _)
  have hm : MemLp (fun z ↦ p z * G z) 2 ((volume.restrict (I ×ˢ B)).prod ν) :=
    ((Lp.memLp G).const_smul η).mono (hp.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G)) hle
  let E := hm.toLp _
  refine ⟨E, (MemLp.coeFn_toLp hm).trans ?_, ?_⟩
  · filter_upwards [hG] with z hz
    rw [hz]
    rfl
  · have hnorm : ‖E‖ ≤ ‖η • G‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [MemLp.coeFn_toLp hm, Lp.coeFn_smul η G, hle] with z hz hsm hl
      change ‖(hm.toLp _) z‖ ≤ ‖(η • G) z‖
      simpa only [hz, hsm, Pi.smul_apply] using hl
    exact hnorm.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hη, norm_transverseEmbedLp])

private theorem inner_acousticTubeSourceJet_average {k : ℕ} {I : Set ℝ} {B : Set Space}
    {ν : Measure ℝ} [SFinite ν] {χ : ℝ → ℝ} (hχ : AEStronglyMeasurable χ ν)
    (hn : eLpNorm χ 2 ν = 1) (G : AcousticSegmentJet k I B) (U : AcousticWeakTubeJet k I B ν) :
    ⟪G, (WithLp.toLp 2 fun a ↦ transverseAverageLp hχ hn (U a) : AcousticSegmentJet k I B)⟫_ℝ =
      ⟪acousticTubeSourceJet hχ hn G, U⟫_ℝ := by
  simp only [PiLp.inner_apply, acousticTubeSourceJet]
  apply Finset.sum_congr rfl
  intro a _
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [integral_transverseAverageLp_mul hχ hn (U a) (Lp.memLp (G a))]
  apply integral_congr_ae
  filter_upwards [coe_transverseEmbedLp hχ hn (G a)] with z hz
  rw [hz]
  rfl

/-- Theorem 3(ii), restriction from tubes to the time line in the lowest norm, in weak form. A
first-order jet suffices when the second-order equation is paired with a test after one integration
by parts. `G` is the central test jet (including the coefficients); `E` is the error in its lift to
the perturbed tube. Only the error on each fixed test must go to zero. In particular there is no
`H²` assumption on the solutions in this order-zero argument. -/
theorem exists_acousticHOne_segment_solution_of_transverse_tests
    {I : Set ℝ} {B : Set Space} {Test : Type*} {J : ℕ → Set ℝ}
    (ν : ℕ → Measure ℝ) [∀ n, SFinite (ν n)] (χ : ℕ → ℝ → ℝ)
    (hχ : ∀ n, ContDiff ℝ ∞ (χ n)) (hc : ∀ n, HasCompactSupport (χ n))
    (hs : ∀ n, tsupport (χ n) ⊆ J n) (hn : ∀ n, eLpNorm (χ n) 2 (ν n) = 1)
    (G : Test → AcousticSegmentJet 1 I B) (rhs : Test → ℝ)
    (U : ∀ n, AcousticWeakTubeJet 1 I B (ν n))
    (hU : ∀ n, IsAcousticDirichletTubeJet (J n) (U n)) {M : ℝ}
    (hBound : ∀ n, ‖U n‖ ≤ M)
    (E : ∀ n, Test → AcousticWeakTubeJet 1 I B (ν n))
    (hE : ∀ t, Tendsto (fun n ↦ ‖E n t‖) atTop (𝓝 0))
    (hEq : ∀ n t, ⟪acousticTubeSourceJet (hχ n).continuous.aestronglyMeasurable (hn n) (G t)
        + E n t, U n⟫_ℝ = rhs t) :
    ∃ u : AcousticSegmentJet 1 I B, IsAcousticDirichletJet u ∧ ‖u‖ ≤ M ∧
      ∀ t, ⟪G t, u⟫_ℝ = rhs t := by
  let w (n : ℕ) : AcousticSegmentJet 1 I B := WithLp.toLp 2 fun a ↦
    transverseAverageLp (hχ n).continuous.aestronglyMeasurable (hn n) (U n a)
  have hw (n : ℕ) : ‖w n‖ ≤ M := (norm_transverseAverageLp_jet_le _ _ _).trans (hBound n)
  obtain ⟨l, u, hl, hlat, hu, hweak⟩ := exists_weak_limit_of_eventually_norm_le
    (Filter.Eventually.of_forall hw : ∀ᶠ n in atTop, ‖w n‖ ≤ M)
  have : l.NeBot := hl
  refine ⟨u, isAcousticDirichletJet_of_tendsto_weak hweak (.of_forall fun n ↦
    isAcousticDirichletJet_transverseAverageLp (hχ n) (hc n) (hs n) (hn n) (hU n)), hu, ?_⟩
  intro t
  have hsmall : Tendsto (fun n ↦ ⟪E n t, U n⟫_ℝ) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun n ↦ ‖E n t‖ * M)
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_) ?_
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound n) (norm_nonneg _))
    · simpa only [zero_mul] using ((hE t).mono_left hlat).mul_const M
  have ht := (tendsto_weakSpace_iff_inner.mp hweak (G t)).add hsmall
  rw [add_zero] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [inner_acousticTubeSourceJet_average (hχ n).continuous.aestronglyMeasurable (hn n)]
  rw [← inner_add_left]
  exact (hEq n t).symm

end NLW
