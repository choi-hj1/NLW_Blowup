module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.GraphCarrierRealizedPairing
import NLW.Acoustic.GraphBasicRealizedRamp
import all NLW.Acoustic.GraphJoinRealizedEndpoint
import all NLW.Acoustic.GraphJoinRealizedLarge

/-! # Closing the adjoint estimates with an enlarged coefficient plateau

Section 8.11. The radii of the test cylinders are kept fixed as the plateau of the coefficients
varies. The obstruction and signed extraction work for any `0 < q < r`, in particular throughout `[r
- (r - 1) / 8, r)`. In the enlarged endpoint, the time-line inverse supplies displacement decay at
the basic shift.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace ComplexOrder

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
  {p : ℕ} (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
  (base : Slow → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η q : ℝ}
  {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
  (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ)
  (hδ : 0 < δ) (hη : 0 < η) (hr : 1 < r) (hw : 0 < w) (hε : 0 < ε)
  (hq : 0 < q) (hqr : q < r)

set_option quotPrecheck false

local notation "ψ₀" => (fun (h : ℝ) (z : ST) ↦ graphTrialIndependentSmoothedGraph
  (graphTrialBallGraphChart eG) (trialBallCoefficientExtension eG 2060 R base)
  (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
  ((z.1 • rate, acousticScale h δ z.1), z))
local notation "Φ₀" => (fun h ↦ graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
  (P ∘ graphTrialBallFastAngle eW)
  (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
    graphTrialClock rate h δ)
local notation "B₀" => (fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ₀ h) z i)
local notation "d₀" => (fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ₀ h))
local notation "W₀" => (fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ₀ h) (Φ₀ h)
  (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s))))
local notation "V₀" => (fun θ ↦ (p : ℝ) * P θ ^ (p - 1))
local notation "F₀" => (fun h ↦ graphJoinFrozenProfiles δ h (B₀ h) (d₀ h) (W₀ h) V₀)
local notation "g₀" => (fun (h s a : ℝ) (i j : Fin 3) (y : Space) ↦ d₀ h i j (a + s, y))
local notation "a₁" => (t₀ + 2 * η)
local notation "o₁" => (1 + 9 * (r - 1) / 10)
local notation "c₀" => (graphTrialDensityRate p δ + 100 * δ)
local notation "c₁" i:max => (c₀ + (i + 1 : ℕ) * (δ / 32))
local notation "Phys" h:max c:max u:max => (physicalLevelOperator (B₀ h) (d₀ h)
  (graphJoinPhysicalPotential h δ (W₀ h) V₀) c u)
local notation "Ushift" h:max ρ:max => (weightedLevelCompactTests
  ((Ioi a₁ ×ˢ ball (0 : Space) o₁) ∩ {z : ST | carrierScale h δ z.1 < ρ}))

include hData hδ hη hw hε in
/-- Step 2 of the proof of Theorem 5: normalization, translation and freezing at a fixed shift, for
any positive coefficient plateau strictly inside the trial ball. -/
theorem exists_graph_join_plateau_large_fixed_shift_of_failure (i : ℕ) (hp : 7 ≤ p)
    (hfail : ¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ (c₁ i), ∀ u : Ushift h ρ,
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (N₂ (levelCoordinateTest (Phys h c u)) + adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) :
    ∃ cStar ∈ Icc c₀ (c₁ i), ∃ e > (0 : ℝ),
    ∃ (h s : ℕ → ℝ) (u : ℕ → weightedLevelCompactTests (Ioi a₁ ×ˢ ball (0 : Space) o₁)),
      let k n := carrierScale (h n) δ (s n)
      let v n := levelCoordinateTest (u n) ∘ adjointTimeRebase (s n)
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ 0 < k n ∧
        IsAdjointTest (graphJoinTestBall o₁) (v n) ∧
        adjointLargeNorm (carrierScale (k n) δ) (v n) = 1 ∧
        e ≤ adjointBracketNorm (v n) ∧ adjointBracketNorm (v n) ≤ 1) ∧
      Tendsto k atTop (𝓝 0) ∧ Tendsto (fun n ↦ N₂ (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N₂ ((F₀ (h n)).operator δ 0 1 (k n) 0 cStar (v n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ adjointLowNorm (carrierScale (k n) δ) (v n)) atTop (𝓝 0) := by
  have hc : 0 ≤ c₀ := by
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
    have hrate : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 :=
      (div_le_iff₀ (by linarith only [hp'])).2 (by linarith only [hp'])
    dsimp only [graphTrialDensityRate]
    nlinarith only [hrate, hδ.le, mul_nonneg (sub_nonneg.mpr hrate) hδ.le]
  obtain ⟨J, _, hF⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  have ha : 0 ≤ a₁ := add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)
  obtain ⟨h, c, s, u, hseq⟩ := exists_graph_join_large_counterexample_rebase hδ ha B₀ d₀ W₀ V₀
    (fun h hh ↦ (hF h hh).2.1) (fun h hh ↦ (hF h hh).2.2) hfail
  let k n := carrierScale (h n) δ (s n)
  have hk (n : ℕ) : 0 < k n := (hseq n).2.2.1
  have hk₀ : Tendsto k atTop (𝓝 0) := tendsto_zero_of_le (fun n ↦ (hk n).le)
    (fun n ↦ (hseq n).2.2.2.1.le) (by
      simpa only [mul_one_div, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
  obtain ⟨cStar, hcStar, e, he, σ, hσ, hmass, hzero, hres, hlow⟩ :=
    exists_graph_join_large_fixed_shift_obstruction hδ hc (F₀ ∘ h)
      (fun n ↦ (hF (h n) (hseq n).1).1) hk hk₀ (fun n ↦ (hseq n).2.1)
      (fun n ↦ (hseq n).2.2.2.2.1) (fun n ↦ (hseq n).2.2.2.2.2.1)
      (fun n ↦ (hseq n).2.2.2.2.2.2)
  exact ⟨cStar, hcStar, e, he, h ∘ σ, s ∘ σ, u ∘ σ, fun n ↦
    ⟨(hseq (σ n)).1, hk (σ n), (hseq (σ n)).2.2.2.2.1,
      (hseq (σ n)).2.2.2.2.2.1, (hmass n).1, (hmass n).2⟩,
    hk₀.comp hσ.tendsto_atTop, hzero, hres, hlow⟩

variable {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ}
  (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
  (hEllcomp : ∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))

local notation "ho₁" => (show 0 < o₁ by linarith only [hr])
local notation "Failure" i:max => (GraphJoinFailureSequence δ h₀ c₀ (c₁ i) a₁ o₁
  ho₁ rate L₁ L₂ Bcomp F₀ g₀)

include hData hδ hη hw hε hκcomp hBcomp hEllcomp in
/-- Step 2 of the proof of Theorem 5, with Lemma 8.5: failure for any interior plateau yields the
actual translated sequence with positive signed mass supported on the two faces. This is the
plateau-parametric signed face extraction in packaged form. -/
theorem GraphJoinFailureSequence.exists_of_plateau_failure (i : ℕ) (hp : 7 ≤ p)
    (hfail : ¬ ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ (c₁ i), ∀ u : Ushift h ρ,
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (N₂ (levelCoordinateTest (Phys h c u)) + adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) :
    Nonempty (Failure i) := by
  have hc : 0 ≤ c₀ := by
    have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
    have hrate : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 :=
      (div_le_iff₀ (by linarith only [hp'])).2 (by linarith only [hp'])
    dsimp only [graphTrialDensityRate]
    nlinarith only [hrate, hδ.le, mul_nonneg (sub_nonneg.mpr hrate) hδ.le]
  obtain ⟨c, hcm, e, he, h, s, u, hseq, hk, hm, hres, hlow⟩ :=
    exists_graph_join_plateau_large_fixed_shift_of_failure rate eG eW base hData hδ hη hw hε
      hq hqr i hp hfail
  obtain ⟨J, _, hF⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨κ, D, hκ, hD, hK, ⟨y₀, hy₀⟩, hmetric⟩ :=
    exists_graph_join_realized_rebased_metric_data rate eG eW base hData hη hq hqr hw hε
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hres.eventually (gt_mem_nhds zero_lt_one))
  let ι (n : ℕ) := n + n₀
  have hι : Tendsto ι atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_right n n₀) tendsto_id
  let k n := carrierScale (h (ι n)) δ (s (ι n))
  let v n := levelCoordinateTest (u (ι n)) ∘ adjointTimeRebase (s (ι n))
  have hg (n : ℕ) := hmetric (h (ι n)) (hseq (ι n)).1 (s (ι n))
  obtain ⟨σ, ν, E, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair⟩ :=
    exists_graph_join_realized_metric_signed_measure ho₁ hδ hc (fun n ↦ g₀ (h (ι n)) (s (ι n)))
      hK hy₀ hD hκ (fun n ↦ (hg n).1) (fun n ↦ (hg n).2.1)
      (fun n ↦ (hg n).2.2.1) (fun n ↦ (hg n).2.2.2.1)
      (fun n ↦ (hg n).2.2.2.2.1) (fun n ↦ (hg n).2.2.2.2.2)
      (fun n ↦ F₀ (h (ι n))) (fun n ↦ (hF _ (hseq (ι n)).1).1)
      hcm (fun n ↦ (hseq (ι n)).2.1) (hk.comp hι) (fun n ↦ (hseq (ι n)).2.2.1)
      (fun n ↦ (hseq (ι n)).2.2.2.1)
      (fun n ↦ (hn₀ (ι n) (Nat.le_add_left n₀ n)).le)
      (hm.comp hι) (hlow.comp hι) he (fun n ↦ (hseq (ι n)).2.2.2.2.1)
      hκcomp hBcomp hEllcomp rate L₁ L₂ (s ∘ ι)
  let : ∀ j, IsFiniteMeasure (ν j) := hf
  obtain ⟨μPlus, μMinus, hpfin, hmfin, hpEq, hsum, hmass, _, hcurrent⟩ :=
    exists_graph_join_metric_signed_trace_split ν hμ hE htrace
  have hlimit : GraphJoinMetricSignedLimit o₁ ho₁ Bcomp
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (s (ι n))) (fun n ↦ carrierScale (k n) δ)
      (fun n ↦ (graphJoinMetricSignedPair (g₀ (h (ι n)) (s (ι n))) (F₀ (h (ι n))) δ (k n) (v n)).1)
      (fun n ↦ (graphJoinSignedBracketPair (F₀ (h (ι n))) δ (k n) (v n)).2) :=
    ⟨σ, ν, E, μPlus, μMinus, hσ, hE, hf, hreg, hμ, htrace, hlim, hpair,
      hpfin, hmfin, hpEq, hsum, hmass, hcurrent⟩
  obtain ⟨τ, ν', E', μP, μM, hτ, hE', hfin, hreg', hpsd, htr, hnorm, hpair', hpf, hmf, hpl, hpm,
      hmass', hdiff, hsupp, hsupp'⟩ :=
    GraphJoinMetricSignedLimit.exists_two_scale_support (δ := δ) (k := k) (v := v)
      hδ.le (fun n ↦ (hseq (ι n)).2.1) (hk.comp hι) (fun n ↦ g₀ (h (ι n)) (s (ι n)))
      (fun n ↦ F₀ (h (ι n))) (fun n ↦ (hseq (ι n)).2.2.1) hlimit
  refine ⟨⟨c, h ∘ ι, s ∘ ι, u ∘ ι, τ, ν', E', μP, μM, hcm, fun n ↦ ?_, hk.comp hι,
    hm.comp hι, hres.comp hι, hlow.comp hι, ?_, hτ, hE', hfin, hreg', hpsd, htr, hnorm,
    hpair', hpf, hmf, hpl, hpm, hmass', hdiff, hsupp, hsupp'⟩⟩
  · exact ⟨(hseq (ι n)).1, (hseq (ι n)).2.1, (hseq (ι n)).2.2.1, (hseq (ι n)).2.2.2.1⟩
  · intro n a y i j
    exact graph_join_signed_metric_evaluated (hseq (ι n)).1.1 hδ
      (B₀ (h (ι n))) (d₀ (h (ι n))) (W₀ (h (ι n))) V₀ 0 1 0 a y i j

local notation "Ubasic" => (weightedLevelCompactTests
  (Ioi a₁ ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160)))
local notation "Res" h:max u:max => (N₂ (levelCoordinateTest (Phys h c₀ u)))

include hData hδ hη hw hε hr in
private theorem exists_plateau_basic_normalized_tests {cap : ℝ} (hcap : 0 < cap)
    (hfail : ¬ ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : Ubasic,
        adjointBracketNorm (levelCoordinateTest u) ≤ C * Res h u) :
    ∃ (h : ℕ → ℝ) (u : ℕ → Ubasic),
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
        IsAdjointTest (graphJoinTestBall o₁) (levelCoordinateTest (u n))) ∧
      Tendsto h atTop (𝓝 0) ∧ (∀ n, h n < cap) ∧
      (∀ n, Res (h n) (u n) < 1 / ((n : ℝ) + 1)) := by
  obtain ⟨_, _, hF⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨h, u, hs, ht⟩ := exists_graph_join_basic_real_counterexamples hcap B₀ d₀
    (fun h ↦ graphJoinPhysicalPotential h δ (W₀ h) V₀)
    (fun h hh ↦ (hF h hh).2.1) (fun h hh ↦ (hF h hh).2.2) hfail
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, ht₀, _⟩
    exact ht₀
  refine ⟨h, u, fun n ↦ ⟨(hs n).1, (hs n).2.2.1, ?_⟩, ht,
    fun n ↦ (hs n).2.1, fun n ↦ (hs n).2.2.2⟩
  have hv := levelCoordinateTest_regular_of_compactTest (u n)
  refine ⟨hv.1, hv.2.1, fun x hx ↦ ?_⟩
  have hz := (u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)
  refine ⟨(add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)).trans_lt hz.1, ?_⟩
  exact closedBall_subset_ball (by linarith only [hr]) hz.2

include hData hδ hη hw hε hr in
/-- Step 1 of the proof of Theorem 5, with Lemma 8.2: failure of the basic bracket estimate on the
fixed endpoint cylinder gives normalized tests reconstructed by the low carrier. The coefficient
radius may be any positive radius strictly below the trial radius. -/
theorem exists_graph_join_plateau_basic_carrier_obstruction (hp : 1 < p) (ho : Odd p)
    (hfail : ¬ ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : Ubasic,
        adjointBracketNorm (levelCoordinateTest u) ≤ C * Res h u) :
    ∃ (h : ℕ → ℝ) (u : ℕ → Ubasic) (χ : ℝ → ℝ) (D : ℝ),
      let image n := levelCoordinateTest (Phys (h n) c₀ (u n))
      let v n := levelCoordinateTest (u n)
      let H n := carrierScale (h n) δ
      let θ n := acousticFastPhase (h n) δ
      let b' n i := graphAdjointExtendedDrift t₀ hq hqr (ψ₀ (h n)) i ∘ levelPhysicalCoordinates
      let Ulow n := physicalCarrierLow χ (H n)
        (fun x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b' n) c₀ δ (v n) x).1)
      let E n := fun x : CT ↦ v n x - g (θ n x.1) • Ulow n x
      (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (v n) = 1 ∧
        IsAdjointTest (graphJoinTestBall o₁) (v n)) ∧
      Tendsto h atTop (𝓝 0) ∧ (∀ n, MemLp (image n) 2 volume) ∧
      Tendsto (fun n ↦ N₂ (image n)) atTop (𝓝 0) ∧
      ContDiff ℝ ∞ χ ∧ (∀ k ≤ 1, χ k = 1) ∧ (∀ k ≥ 2, χ k = 0) ∧ 0 < D ∧
      (∀ n, MemLp (E n) 2 volume ∧ N₂ (E n) ≤ D * h n ∧ adjointTruncatedTimeNorm (H n) (v n) ≤ D) := by
  obtain ⟨_, _, hcoeff⟩ := exists_graph_join_realized_large_family_energy
    rate eG eW base hData hδ hη hq hqr hw hε
  obtain ⟨_, _, hpot⟩ := exists_graph_join_realized_ramp_potential_lipschitz
    rate eG eW base hData hδ hη hq hqr hw hε
  have hdata := hData
  rcases hdata with ⟨_, _, hP₀, _, hP, hg, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, ht₀, hh₀, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  obtain ⟨χ, J, hχ, hJ, hχb, hχ₁, hχ₂, hχlog⟩ := graph_join_realized_carrier_cutoff
  obtain ⟨cap, hcap, C, hC, hcarrier⟩ := exists_graph_trial_uniform_physical_carrier_bounds
    rate (graphTrialBallGraphChart eG) (graphTrialBallWaveChart eW) hη hq hqr
    (half_pos hw) (half_pos hε) hh₀ hδ.le (fun h hh ↦ (hrealize h hh).2.1)
    hG103 hG103bd hU200 hU200bd hp ho hP hg hP₀.ne' hangle
    (K₀ := 1) le_rfl hχ hχb hχ₁ (by simpa using hχ₂) hJ hχlog c₀
  obtain ⟨h, u, hs, ht, hsmall, hrle⟩ :=
    exists_plateau_basic_normalized_tests rate eG eW base hData hδ hη hr hw hε hq hqr hcap hfail
  refine ⟨h, u, χ, 2 * C, hs, ht, ?_,
    tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) (fun n ↦ (hrle n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat,
    hχ, hχ₁, hχ₂, mul_pos zero_lt_two hC, fun n ↦ ?_⟩
  · intro n
    have hh := (hs n).1
    obtain ⟨hsmooth, hsupport⟩ := physicalLevelOperator_test (hcoeff _ hh).2.1
      (hcoeff _ hh).2.2 (hpot _ hh).1 c₀ (u n).property.1
    have hcont := Complex.ofRealCLM.continuous.comp (hsmooth.continuous.comp levelPhysicalCoordinates.continuous)
    exact hcont.memLp_of_hasCompactSupport (graph_join_large_levelCoordinateTest_compact
        ((u n).property.2.1.of_isClosed_subset (isClosed_tsupport _) hsupport))
  · have hh := (hs n).1
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, hΦ, _⟩ := hrealize (h n) hh
    let v := levelCoordinateTest (u n)
    have hsup (x : CT) (hx : x ∈ tsupport v) : a₁ < x.1 :=
      ((u n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (u n) hx)).1
    have himage := (graph_join_realized_carrier_image (c := c₀) hη hh.1 hδ.ne' hq hqr p
      (ψ₀ (h n)) (Φ₀ (h n)) P hsup).trans
      (graph_join_realized_coordinate_operator (hcoeff _ hh).2.1 (hcoeff _ hh).2.2 (u n).property.1 c₀)
    have hv := (hs n).2.2
    have hb := hcarrier (h n) ⟨hh.1, hsmall n⟩ graph hrad hmin.ge hgap.ge hψ hΦ v hv.1 hv.2.1
      (fun x hx ↦ ⟨(add_nonneg ht₀ (mul_nonneg zero_le_two hη.le)).trans (hsup x hx).le, hsup x hx⟩)
    dsimp only at hb
    rw [hψ, hΦ, himage, (hs n).2.1] at hb
    have hR : Res (h n) (u n) ≤ 1 := (hrle n).le.trans ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    have hbudget : 1 + Res (h n) (u n) ≤ 2 := by linarith only [hR]
    refine ⟨hb.1.1, hb.1.2.trans ?_, hb.2.2.1.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC.le hh.1.le)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hbudget hC.le).trans_eq (mul_comm _ _)

include hData hδ hη hw hε hκcomp hBcomp hEllcomp in
/-- Step 2 of the proof of Theorem 5: vanishing sign measures imply the uniform estimates in all
constant-shift windows, for every interior coefficient plateau. -/
theorem graph_join_plateau_large_shift_of_sign_measures_eq_zero (hp : 7 ≤ p)
    (hzero : ∀ (i : ℕ) (S : Failure i), S.μPlus = 0 ∧ S.μMinus = 0) :
    ∃ ρ Cshift : ℕ → ℝ, (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ (i : ℕ) (c : ℝ), c ∈ Icc c₀ (c₁ i) →
      ∀ u : Ushift h (ρ i), adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
        (N₂ (levelCoordinateTest (Phys h c u)) + adjointLowNorm (carrierScale h δ) (levelCoordinateTest u)) := by
  have key (i : ℕ) : ∃ ρ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ c ∈ Icc c₀ (c₁ i), ∀ u : Ushift h ρ,
        adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ C *
          (N₂ (levelCoordinateTest (Phys h c u)) + adjointLowNorm (carrierScale h δ) (levelCoordinateTest u)) := by
    by_contra hfail
    obtain ⟨S⟩ := GraphJoinFailureSequence.exists_of_plateau_failure rate eG eW base hData hδ hη
      hr hw hε hq hqr hκcomp hBcomp hEllcomp i hp hfail
    exact graph_join_signed_normalization_contradiction S.E_pos S.sign_mass (hzero i S)
  choose ρ hρ C hC hest using key
  exact ⟨ρ, C, hρ, hC, fun h hh i c hc u ↦ hest i h hh c hc u⟩

end Realized

/-- Section 8.11, Theorem 5: the first two clauses of `GraphJoinPlateauPhysicalEstimates` follow
from vanishing trace and sign limits. The time-line inverse supplies the compact-source pairing (via
the enlarged-plateau displacement theorem), with the smallness cap on `δ` chosen before the realized
trial data. -/
theorem graph_join_plateau_endpoint_clauses_of_limit_measures_eq_zero
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (ho : Odd p) (hp : 7 ≤ p) (rate : Angles) (eG : G ≃L[ℝ] Slow)
    (eW : Y ≃L[ℝ] Wave) {base : Slow → ℝ} {a₀ r R ε w M : ℝ}
    (hr : 1 < r) (hrR : r ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (θ : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      w ≤ phaseGraphSlope 1 (fun x : ST ↦ base (θ + (x.1 - z.1) • rate, x.2)) z ∧
      phaseGraphSlope 1 (fun x : ST ↦ base (θ + (x.1 - z.1) • rate, x.2)) z ≤ M)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun _ z ↦ base (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {L₁ L₂ t₀ h₀ b μ η : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P g corr wave t₀ h₀ b μ →
      0 < η → ∀ {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ},
      0 < κcomp → ContDiff ℝ ∞ Bcomp →
      (∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (trialBallCoefficientExtension eG 2060 R base)
        (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
        ((z.1 • rate, acousticScale h δ z.1), z)
      let Φ (h : ℝ) := graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
        (P ∘ graphTrialBallFastAngle eW)
        (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
          graphTrialClock rate h δ
      let q := 1 + 15 * (r - 1) / 16
      let hq : 0 < q := by dsimp only [q]; linarith only [hr]
      let hqr : q < r := by dsimp only [q]; linarith only [hr]
      let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h) z i
      let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h)
      let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h) (Φ h)
        (sourceScheduleScale h δ) (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
      let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
      let F := fun h ↦ graphJoinFrozenProfiles δ h (B h) (d h) (W h) V
      let gm (h s a : ℝ) (i j : Fin 3) (y : Space) := d h i j (a + s, y)
      let a := t₀ + 2 * η
      let outer := 1 + 9 * (r - 1) / 10
      let houter : 0 < outer := by dsimp only [outer]; linarith only [hr]
      let c := graphTrialDensityRate p δ + 100 * δ
      let U := weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
      let residual (h : ℝ) (u : U) := N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h)
        (graphJoinPhysicalPotential h δ (W h) V) c u))
      (∀ (h : ℕ → ℝ) (u : ℕ → U),
        (∀ n, h n ∈ Ioo (0 : ℝ) h₀ ∧ adjointBracketNorm (levelCoordinateTest (u n)) = 1 ∧
          IsAdjointTest (graphJoinTestBall outer) (levelCoordinateTest (u n))) →
        Tendsto h atTop (𝓝 0) → Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ N₂ (levelCoordinateTest (u n))) atTop (𝓝 0) →
        ∀ (σ : ℕ → ℕ) (ν : Fin 4 → Measure (Carrier outer)), StrictMono σ →
          (∀ j, IsFiniteMeasure (ν j)) →
          (∀ j {Q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ Q →
            Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) Bcomp
              (graphSourceCutoff houter (lt_add_one outer))
              (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) Q
              (graphJoinLargeRebasedPhase rate L₁ L₂ 0) (carrierScale (h (σ n)) δ)
              (fun a ↦ max 1 (Real.log (1 / carrierScale (h (σ n)) δ a)))
              (weylLpPolarization (fun z : ST ↦ scalarBracketFrequency z.2 •
                scalarSpatialFourier (levelCoordinateTest (u (σ n))) z) 0 j)) atTop
              (𝓝 (∫ x : Carrier outer, Q x ∂ν j))) → ν 0 + ν 1 = 0) →
      (∀ (i : ℕ) (S : GraphJoinFailureSequence δ h₀ c (c + (i + 1 : ℕ) * (δ / 32)) a outer
        houter rate L₁ L₂ Bcomp F gm), S.μPlus = 0 ∧ S.μMinus = 0) →
      ∃ (hBasic C : ℝ) (ρ Cshift : ℕ → ℝ), 0 < hBasic ∧ 0 ≤ C ∧
        (∀ i, 0 < ρ i) ∧ (∀ i, 0 < Cshift i) ∧
        (∀ h ∈ Ioo (0 : ℝ) h₀, h < hBasic → ∀ u : U,
          adjointBracketNorm (levelCoordinateTest u) ≤ C * residual h u) ∧
        (∀ h ∈ Ioo (0 : ℝ) h₀, ∀ i s, s ∈ Icc c (c + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : weightedLevelCompactTests
            ((Ioi a ×ˢ ball (0 : Space) outer) ∩ {z : ST | carrierScale h δ z.1 < ρ i}),
            adjointLargeNorm (carrierScale h δ) (levelCoordinateTest u) ≤ Cshift i *
              (N₂ (levelCoordinateTest (physicalLevelOperator (B h) (d h)
                (graphJoinPhysicalPotential h δ (W h) V) s u)) +
                adjointLowNorm (carrierScale h δ) (levelCoordinateTest u))) := by
  have hp' : 1 < p := by omega
  obtain ⟨δcap, hδcap, hdisp⟩ := exists_graph_join_realized_enlarged_displacement_of_timeLineRightInverse
    hp' ho rate eG eW hr hrR hε hw hbase hinv
  refine ⟨δcap, hδcap, ?_⟩
  intro δ hδ L₁ L₂ t₀ h₀ b μ η P g corr wave hData hη Bcomp κcomp hκcomp hBcomp hEllcomp
    ψ Φ q hq hqr B d W V F gm a outer houter c U residual hbasic hlarge
  obtain ⟨cap, hcap, hdisp⟩ := hdisp hδ hData
  have hBr : ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀,
      h < hBasic → ∀ u : U, adjointBracketNorm (levelCoordinateTest u) ≤ C * residual h u := by
    by_contra hfail
    obtain ⟨h, u, hs, ht, hsmall, hbound⟩ := exists_plateau_basic_normalized_tests
      rate eG eW base hData hδ.1 hη hr hw hε hq hqr hcap hfail
    have hres : Tendsto (fun n ↦ residual (h n) (u n)) atTop (𝓝 0) :=
      tendsto_zero_of_le (fun _ ↦ scalarL2Norm_nonneg _) (fun n ↦ (hbound n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hz := hdisp h (fun n ↦ ⟨(hs n).1.1, lt_min (hs n).1.2 (hsmall n)⟩) ht
      hη u (fun n ↦ (hs n).2.1) hres
    obtain ⟨σ, ν, hσ, hfin, _, _, htr, hlim⟩ :=
      exists_graph_join_basic_unit_trace_of_displacement houter (fun n ↦ (hs n).2.2)
        (fun n ↦ (hs n).2.1) hz (δ := δ) (fun n ↦ (hs n).1.1) rate L₁ L₂ hκcomp hBcomp hEllcomp
    have h0 := hbasic h u hs ht hres hz σ ν hσ hfin hlim
    let : ∀ j, IsFiniteMeasure (ν j) := hfin
    rw [trace_re_weylMatrixMeasure, h0, measureReal_zero_apply] at htr
    exact zero_ne_one htr
  obtain ⟨hB, hBpos, C, hCpos, hbas⟩ := hBr
  obtain ⟨ρ, Cs, hρ, hCs, hlg⟩ := graph_join_plateau_large_shift_of_sign_measures_eq_zero
    rate eG eW base hData hδ.1 hη hr hw hε hq hqr hκcomp hBcomp hEllcomp hp hlarge
  exact ⟨hB, C, ρ, Cs, hBpos, hCpos.le, hρ, hCs, hbas, hlg⟩

end NLW

end
