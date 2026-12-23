module

public import NLW.Acoustic.GraphJoinEllipticEndpoint
import all NLW.Acoustic.GraphCarrierRealizedPairing
import all NLW.Acoustic.GraphJoinPlateauClosing
import all NLW.Acoustic.GraphJoinSuppliedEndpoint
import Mathlib.Tactic.Linarith

/-! # A damping family of bases and a uniform `δ` cap

For a single base the cap `δcap` is produced from the time-line right inverse of
this base, while the base itself solves an equation containing `δ`; so a
compatible `δ` is not guaranteed. The cap comes from
`exists_graph_join_realized_enlarged_pairing_of_timeLineRightInverse`
(`GraphCarrierRealizedPairing.lean`), as `min δmax (γmax / 101)` from the
thresholds of `GraphCarrierTimeLineRightInverse` for the *constant* profile
`fun _ z ↦ base (z.1 • rate, z.2)`; it is then passed on by
`exists_graph_join_realized_enlarged_displacement_of_timeLineRightInverse` and
`graph_join_plateau_endpoint_clauses_of_limit_measures_eq_zero`
(`GraphJoinPlateauClosing.lean`).

Following Theorem 3(ii), the inverse is uniform in `0 ≤ δ ≤ δ*` and in all profiles `C⁴⁸`-close to
the reference. We therefore work with a family `base δ` converging in `C⁴⁸` to `base 0`
(`GraphJoinBaseFamilyC48Limit`): the inverse of `base 0` gives the inverse of the `δ`-dependent
profile `fun δ z ↦ base δ (z.1 • rate, z.2)`
(`graphCarrierTimeLineRightInverse_family_of_base_zero`), and the pairing, displacement and closing
arguments are carried out for that profile, so that the cap is chosen before `δ`, before the base
`base δ` and before its margins. The combined theorem is
`exists_finite_time_blowup_of_plateau_limit_measures_family`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Topology RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "E₀" => WithLp 2 ST
local notation "chart" => graphTrialProductChart.symm
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))
local notation "e" => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space)
local notation "liftST" => (ContinuousLinearEquiv.symm e)

/-- Theorem 2: the bases `base δ` converge to `base 0` in `C⁴⁸` on the cylinder `ℝ × B(0, r)`,
through the reference profiles `z ↦ base δ (z.1 • rate, z.2)`; all members near `0` are `C⁴⁸`. -/
@[expose] def GraphJoinBaseFamilyC48Limit (rate : Angles) (r : ℝ) (base : ℝ → Slow → ℝ) :
    Prop :=
  ContDiff ℝ (48 : ℕ) (base 0) ∧
  ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ContDiff ℝ (48 : ℕ) (base δ) ∧
    ∀ j ≤ (48 : ℕ), ∀ z ∈ (univ : Set ℝ) ×ˢ ball (0 : Space) r,
      ‖iteratedFDerivWithin ℝ j ((fun z : ST ↦ base δ (z.1 • rate, z.2)) -
        fun z : ST ↦ base 0 (z.1 • rate, z.2)) ((univ : Set ℝ) ×ˢ ball (0 : Space) r) z‖ ≤ τ

theorem contDiff_graphJoinBaseFamily_reference {rate : Angles} {f : Slow → ℝ}
    (hf : ContDiff ℝ (48 : ℕ) f) : ContDiff ℝ (48 : ℕ) (fun z : ST ↦ f (z.1 • rate, z.2)) :=
  hf.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)

/-- Theorem 3(ii): the time-line right inverse for the reference profile of `base 0` yields the
right inverse for the `δ`-dependent profile of the family, with thresholds depending only on those
of `base 0` and on the `C⁴⁸` convergence modulus at half the closeness threshold. -/
theorem graphCarrierTimeLineRightInverse_family_of_base_zero {α r : ℝ} {rate : Angles}
    {base : ℝ → Slow → ℝ} (hlim : GraphJoinBaseFamilyC48Limit rate r base)
    (hinv : GraphCarrierTimeLineRightInverse α r (fun _ z ↦ base 0 (z.1 • rate, z.2))) :
    GraphCarrierTimeLineRightInverse α r (fun δ z ↦ base δ (z.1 • rate, z.2)) := by
  obtain ⟨δmax, hδmax, γmax, hγmax, ε, hε, C, hC, hinv⟩ := hinv
  obtain ⟨hb₀, hconv⟩ := hlim
  obtain ⟨δ₀, hδ₀, hcl⟩ := hconv (ε / 2) (half_pos hε)
  refine ⟨min δmax δ₀, lt_min hδmax hδ₀, γmax, hγmax, ε / 2, half_pos hε, C, hC, ?_⟩
  intro δ hδ γ hγ ψ hψ hnear F hF
  refine hinv δ ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩ γ hγ ψ hψ ?_ F hF
  intro j hj z hz
  rcases hδ.1.eq_or_lt with h0 | hpos
  · subst h0
    exact (hnear j hj z hz).trans (half_le_self hε.le)
  · obtain ⟨hbδ, hc⟩ := hcl δ ⟨hpos, hδ.2.trans (min_le_right ..)⟩
    have hΩ : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ ball (0 : Space) r) :=
      (isOpen_univ.prod isOpen_ball).uniqueDiffOn
    have hj' : ((j : ℕ) : ℕ∞ω) ≤ ((48 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr hj
    have hrδ := contDiff_graphJoinBaseFamily_reference (rate := rate) hbδ
    have hr₀ := contDiff_graphJoinBaseFamily_reference (rate := rate) hb₀
    have h₁ : ContDiffWithinAt ℝ j (ψ - fun z : ST ↦ base δ (z.1 • rate, z.2))
        ((univ : Set ℝ) ×ˢ ball (0 : Space) r) z :=
      ((hψ.sub hrδ.contDiffOn).of_le hj') z hz
    have h₂ : ContDiffWithinAt ℝ j ((fun z : ST ↦ base δ (z.1 • rate, z.2)) -
        fun z : ST ↦ base 0 (z.1 • rate, z.2)) ((univ : Set ℝ) ×ˢ ball (0 : Space) r) z :=
      ((hrδ.sub hr₀).of_le hj').contDiffAt.contDiffWithinAt
    show ‖iteratedFDerivWithin ℝ j (ψ - fun z : ST ↦ base 0 (z.1 • rate, z.2))
      ((univ : Set ℝ) ×ˢ ball (0 : Space) r) z‖ ≤ ε
    rw [← sub_add_sub_cancel ψ (fun z : ST ↦ base δ (z.1 • rate, z.2)),
      iteratedFDerivWithin_add_apply h₁ h₂ hΩ hz]
    exact (norm_add_le _ _).trans ((add_le_add (hnear j hj z hz) (hc j hj z hz)).trans_eq
      (add_halves ε))

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- Theorem 3(ii) and Lemma 8.3: the realized enlarged pairing of
`exists_graph_join_realized_enlarged_pairing_of_timeLineRightInverse` for a family of bases. The cap
`δcap` depends only on the inverse of the `δ`-dependent reference profile, and is chosen before `δ`,
before the member `base δ` and before its margins `a₀, ε, w, M`. -/
theorem exists_graph_join_realized_enlarged_pairing_of_family_timeLineRightInverse
    {p : ℕ} (hp : 1 < p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : ℝ → Slow → ℝ} {r : ℝ} (hr : 1 < r)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun δ z ↦ base δ (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {a₀ R ε w M : ℝ}, r ≤ R → 0 < ε → 0 < w →
      (∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
        (let u := gradient (fun y ↦ base δ (η, y)) z.2
         ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
        w ≤ phaseGraphSlope 1 (fun q : ST ↦ base δ (η + (q.1 - z.1) • rate, q.2)) z ∧
        phaseGraphSlope 1 (fun q : ST ↦ base δ (η + (q.1 - z.1) • rate, q.2)) z ≤ M) →
      ∀ {L₁ L₂ t₀ h₀ b μ : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW (base δ) L₁ L₂ δ a₀ r R ε w M P g corr wave
        t₀ h₀ b μ →
      ∃ cap > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) cap,
        ∃ graph : RegularGraphTrial h δ t₀, graph.r = r ∧ graph.P = P ∧
          graph.ψ = (fun z : ST ↦ graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
            (trialBallCoefficientExtension eG 2060 R (base δ))
            (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
            ((z.1 • rate, acousticScale h δ z.1), z)) ∧
          graph.V = graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
            (P ∘ graphTrialBallFastAngle eW)
            (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
              graphTrialClock rate h δ ∧
          ∀ {η a : ℝ}, 0 < η → t₀ + 2 * η ≤ a →
            ∀ v : weightedLevelCompactTests (Ioi a ×ˢ Metric.closedBall (0 : Space)
              (graph.joinCoefficientRadius + graph.joinGeometry.r)),
            adjointBracketNorm (levelCoordinateTest v) = 1 →
            ∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
              ‖∫ x : E₀, inner ℂ (levelCoordinateTest v (cart x))
                  (g (acousticFastPhase h δ (WithLp.ofLp x).1) • F x)‖ ≤
                C * (scalarL2Norm (levelCoordinateTest (physicalLevelOperator
                  (fun i z ↦ graph.joinEnlargedDrift η z i) (graph.joinEnlargedMatrix η)
                  (graph.joinEnlargedPotential p η) (graphTrialDensityRate p δ + 100 * δ) v)) + h) *
                  ‖carrierSchwartzWeightedFourier F‖ := by
  have hr₀ := zero_lt_one.trans hr
  obtain ⟨δmax, hδmax, γmax, hγmax, τ, hτ, hsolve⟩ :=
    exists_graph_carrier_localized_sobolev_solution_of_timeLineRightInverse hr₀ hinv
  obtain ⟨δcap, hd, hsmall⟩ := exists_graph_carrier_timeLine_shift_cap hδmax hγmax
  refine ⟨δcap, hd, fun {δ} hδ {a₀ R ε w M} hrR hε hw hbase {L₁ L₂ t₀ h₀ b μ P g corr wave}
    hData ↦ ?_⟩
  obtain ⟨N, cap₁, hcap₁, hExt⟩ :=
    exists_realized_carrier_extension rate eG eW hδ.1.le hr₀ hrR hε hw hτ hbase hData
  obtain ⟨D, hD, hSolve⟩ := hsolve N (half_pos hw) (pow_pos (half_pos hε) 2)
  obtain ⟨cap₂, hcap₂, C, hC, hPair⟩ :=
    exists_graph_join_realized_level_plateau_pairing_of_sobolev_solution hp rate eG eW
      hδ.1 hr hrR hε hw hD hbase hData
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, C, hC, fun h hh ↦ ?_⟩
  obtain ⟨graph, hgr, hgp, hψ, hV, hpair⟩ := hPair h ⟨hh.1, hh.2.trans_le (min_le_right ..)⟩
  obtain ⟨Ψ, hΨ, hLate, hnear, hnorm, hgeo⟩ := hExt h ⟨hh.1, hh.2.trans_le (min_le_left ..)⟩
  refine ⟨graph, hgr, hgp, hψ, hV, fun {η a} hη ha v hv F hFc ↦ ?_⟩
  let f := levelCoordinateTest v
  have hf := levelCoordinateTest_regular_of_compactTest v
  have htime : t₀ < a := by linarith only [hη, ha]
  have hK : tsupport f ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :=
    hf.2.2.trans (preimage_mono (prod_mono (Ioi_subset_Ioi htime.le)
      (Metric.closedBall_subset_ball (graph.join_enlarged_radii.1.trans
        (graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2)))))
  have hloc (x : E₀) (hx : x ∈ cart ⁻¹' tsupport f) :
      e x ∈ univ ×ˢ Metric.ball (0 : Space) r ∧ graph.ψ =ᶠ[𝓝 (e x)] Ψ := by
    have h := hK hx
    change chart (graphTrialProductChart (x.ofLp)) ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r at h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    refine ⟨⟨mem_univ _, by rw [← hgr]; exact h.2⟩, ?_⟩
    have ht : x.ofLp.1 ∈ Ioi (0 : ℝ) := ht₀.trans_lt h.1
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds (show e x ∈ Ioi (0 : ℝ) ×ˢ univ from
      ⟨ht, mem_univ _⟩)] with z hz
    rw [hψ]
    exact (hLate ⟨hz.1.le, hz.2⟩).symm
  have hB := carrier_frozen_continuousOn (p := p) graph hK
  let hF := memLp_graph_carrier_localized_source F hf.2.1
  have hFe : (fun x : CT ↦ F (liftST (chart x))) ∘ cart = ⇑F := by
    funext x
    change F (liftST (chart (graphTrialProductChart x.ofLp))) = F x
    rw [ContinuousLinearEquiv.symm_apply_apply, show liftST x.ofLp = x from
      ContinuousLinearEquiv.symm_apply_apply e x]
  have hF' : MemLp ((cart ⁻¹' tsupport f).indicator F) 2 volume := by
    simpa only [hFe] using hF
  have hδ' := hsmall δ ⟨hδ.1.le, hδ.2⟩
  obtain ⟨u, hu, hbu, hEq⟩ := hSolve δ hδ'.1 (δ + 100 * δ) hδ'.2 Ψ hΨ.contDiffOn hnear
    hnorm hgeo graph.ψ hf.2.1 hloc hB F hF'
  obtain ⟨hB', hpair'⟩ := hpair true hη ha v F hFc u hu hbu
  have heq : (∑ j : Fin 3, carrierLocalizedApply volume (isCompact_carrier_fourier_support hf.2.1)
      (continuousOn_graphCarrierShiftedJetCoefficient p δ (δ + 100 * δ) graph.ψ hB' j)
      (carrierSobolevJet (show j.val ≤ 41 from (Nat.le_of_lt_succ j.isLt).trans (by decide))
        u hu)) = hF.toLp _ := by
    convert hEq using 1
    apply Lp.ext
    filter_upwards [hF.coeFn_toLp, hF'.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂, hFe]
  have hpot : graph.joinEnlargedPotential p η = graphJoinPhysicalPotential h δ
      (graph.joinEnlargedRemainder p η) (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1)) := by
    funext z
    rw [RegularGraphTrial.joinEnlargedPotential, graphJoinPhysicalPotential, zpow_neg, zpow_ofNat,
      inv_pow, add_comm]
    rfl
  simpa only [hv, mul_one, ← hgp, hpot, RegularGraphTrial.joinEnlargedRemainder,
    RegularGraphTrial.joinEnlargedDrift, RegularGraphTrial.joinEnlargedMatrix] using hpair' heq

/-- Corollary 8.4(i), for the sequences of Section 8.11: the enlarged displacement limit of
`exists_graph_join_realized_enlarged_displacement_of_timeLineRightInverse` for a family of bases,
with the cap chosen before `δ` and the member `base δ`. -/
theorem exists_graph_join_realized_enlarged_displacement_of_family_timeLineRightInverse
    {p : ℕ} (hp : 1 < p) (ho : Odd p) (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : Y ≃L[ℝ] Wave)
    {base : ℝ → Slow → ℝ} {r : ℝ} (hr : 1 < r)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun δ z ↦ base δ (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {a₀ R ε w M : ℝ}, r ≤ R → 0 < ε → 0 < w →
      (∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ Metric.ball (0 : Space) r →
        (let u := gradient (fun y ↦ base δ (η, y)) z.2
         ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
        w ≤ phaseGraphSlope 1 (fun q : ST ↦ base δ (η + (q.1 - z.1) • rate, q.2)) z ∧
        phaseGraphSlope 1 (fun q : ST ↦ base δ (η + (q.1 - z.1) • rate, q.2)) z ≤ M) →
      ∀ {L₁ L₂ t₀ h₀ b μ : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW (base δ) L₁ L₂ δ a₀ r R ε w M P g corr wave
        t₀ h₀ b μ →
      ∃ cap > (0 : ℝ), ∀ (h : ℕ → ℝ), (∀ n, h n ∈ Ioo (0 : ℝ) (min h₀ cap)) →
        Tendsto h atTop (𝓝 0) →
        let ψ (k : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph
          (graphTrialBallGraphChart eG)
          (trialBallCoefficientExtension eG 2060 R (base δ))
          (fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i))
          ((z.1 • rate, acousticScale k δ z.1), z)
        let V (k : ℝ) := graphTrialSmoothedProfile (graphTrialBallWaveChart eW)
          (P ∘ graphTrialBallFastAngle eW)
          (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)) ∘
            graphTrialClock rate k δ
        let ρ := r - (r - 1) / 8 + (r - 1) / 160
        let q := 1 + 15 * (r - 1) / 16
        let hq : 0 < q := by dsimp only [q]; linarith only [hr]
        let hqr : q < r := by dsimp only [q]; linarith only [hr]
        ∀ {η : ℝ}, 0 < η →
          ∀ v : ℕ → weightedLevelCompactTests
            (Ioi (t₀ + 2 * η) ×ˢ Metric.closedBall (0 : Space) ρ),
          (∀ n, adjointBracketNorm (levelCoordinateTest (v n)) = 1) →
          let B k i z := graphGlobalDrift t₀ η hq hqr (ψ k) z i
          let d' k := graphGlobalMatrix t₀ η hq hqr (ψ k)
          let W k := graphGlobalPotential t₀ η hq hqr p (ψ k) (V k) (sourceScheduleScale k δ)
            (fun s ↦ P (1 / (δ * sourceScheduleScale k δ s)))
          let U k := graphJoinPhysicalPotential k δ (W k) (fun θ ↦ (p : ℝ) * P θ ^ (p - 1))
          let c := graphTrialDensityRate p δ + 100 * δ
          Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (physicalLevelOperator
            (B (h n)) (d' (h n)) (U (h n)) c (v n)))) atTop (𝓝 0) →
          Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (v n))) atTop (𝓝 0) := by
  obtain ⟨δcap, hd, hmain⟩ :=
    exists_graph_join_realized_enlarged_pairing_of_family_timeLineRightInverse
      hp rate eG eW hr hinv
  refine ⟨δcap, hd, fun {δ} hδ {a₀ R ε w M} hrR hε hw hbase {L₁ L₂ t₀ h₀ b μ P g corr wave}
    hData ↦ ?_⟩
  obtain ⟨cap, hcap, C, hC, hpair⟩ := hmain hδ hrR hε hw hbase hData
  refine ⟨cap, hcap, ?_⟩
  intro h hh ht ψ V ρ q hq hqr η hη v hb B d' W U c hres
  have ht₀ : 0 ≤ t₀ := by
    rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ht₀, _⟩
    exact ht₀
  let outer := 1 + 9 * (r - 1) / 10
  have ho₀ : 0 < outer := by dsimp [outer]; linarith only [hr]
  have hor : outer < r := by dsimp [outer]; linarith only [hr]
  have hρo : ρ < outer := by dsimp [ρ, outer]; linarith only [hr]
  let f (n : ℕ) := levelCoordinateTest (v n)
  have hsup (n : ℕ) (x : CT) (hx : x ∈ tsupport (f n)) : t₀ + 2 * η < x.1 :=
    ((v n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (v n) hx)).1
  have htest (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (f n) := by
    have hf := levelCoordinateTest_regular_of_compactTest (v n)
    refine ⟨hf.1, hf.2.1, fun x hx ↦ ⟨(add_nonneg ht₀ (by positivity)).trans_lt (hsup n x hx), ?_⟩⟩
    change (levelPhysicalCoordinates x).2 ∈ Metric.ball (0 : Space) outer
    exact Metric.closedBall_subset_ball hρo
      ((v n).property.2.2 (levelCoordinateTest_tsupport_subset_preimage (v n) hx)).2
  have hresult (n : ℕ) :
      let A := graphBasicPhysicalOperator t₀ ho₀ hor p (ψ (h n)) (V (h n))
        (carrierScale (h n) δ) (P ∘ acousticFastPhase (h n) δ) c (f n)
      A = levelCoordinateTest (physicalLevelOperator (B (h n)) (d' (h n)) (U (h n)) c (v n)) ∧
      ∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
        ‖∫ x : E₀, inner ℂ (f n (cart x)) (g (acousticFastPhase (h n) δ x.ofLp.1) • F x)‖ ≤
          C * (scalarL2Norm A + h n) * ‖carrierSchwartzWeightedFourier F‖ := by
    intro A
    obtain ⟨graph, hgr, hgp, hψ, hV, hpair⟩ :=
      hpair (h n) ⟨(hh n).1, (hh n).2.trans_le (min_le_right ..)⟩
    have hrad : graph.joinCoefficientRadius + graph.joinGeometry.r = ρ := by
      rw [graph.joinGeometry_radii.2.2.1, RegularGraphTrial.joinCoefficientRadius, hgr]
    let v' : weightedLevelCompactTests (Ioi (t₀ + 2 * η) ×ˢ Metric.closedBall (0 : Space)
        (graph.joinCoefficientRadius + graph.joinGeometry.r)) :=
      ⟨v n, (v n).property.1, (v n).property.2.1, by rw [hrad]; exact (v n).property.2.2⟩
    let A' := levelCoordinateTest (physicalLevelOperator (fun i z ↦ graph.joinEnlargedDrift η z i)
      (graph.joinEnlargedMatrix η) (graph.joinEnlargedPotential p η) c v')
    have ha := graph.join_enlarged_level_operator_eq_carrier p hη le_rfl hδ.1.ne' c v'
    have hcoeff : (fun i z ↦ graph.joinEnlargedDrift η z i) = B (h n) ∧
        graph.joinEnlargedMatrix η = d' (h n) ∧ graph.joinEnlargedPotential p η = U (h n) := by
      have hqeq : graph.joinAgreementRadius = q := by
        rw [RegularGraphTrial.joinAgreementRadius, hgr]
      have hpot : graph.joinEnlargedPotential p η = graphJoinPhysicalPotential (h n) δ
          (graph.joinEnlargedRemainder p η) (fun θ ↦ (p : ℝ) * graph.P θ ^ (p - 1)) := by
        funext z
        rw [RegularGraphTrial.joinEnlargedPotential, graphJoinPhysicalPotential, zpow_neg,
          zpow_ofNat, inv_pow, add_comm]
        rfl
      have congrRad {F : Type} (T : ∀ {q r : ℝ}, 0 < q → q < r → F) :
          T graph.join_agreementRadius_pos graph.join_enlarged_radii.2.2 = T hq hqr :=
        carrier_pairing_congr_radii T _ _ _ _ hqeq hgr
      refine ⟨?_, ?_, ?_⟩
      · unfold RegularGraphTrial.joinEnlargedDrift B
        have hD := congrRad (F := ST → Space) (fun hs hsr ↦ graphGlobalDrift t₀ η hs hsr graph.ψ)
        rw [hD, hψ]
      · unfold RegularGraphTrial.joinEnlargedMatrix d'
        have hD := congrRad (F := Fin 3 → Fin 3 → ST → ℝ)
          (fun hs hsr ↦ graphGlobalMatrix t₀ η hs hsr graph.ψ)
        rw [hD, hψ]
      · have hW := congrRad (F := ST → ℝ) (fun hs hsr ↦
          graphGlobalPotential t₀ η hs hsr p graph.ψ graph.V (sourceScheduleScale (h n) δ)
            (fun a ↦ graph.P (1 / (δ * sourceScheduleScale (h n) δ a))))
        rw [hpot, RegularGraphTrial.joinEnlargedRemainder, hW, hψ, hV, hgp]
    have himage : A = A' := by
      have hs := (graph.join_level_test_domains true (t₀ + 2 * η)).1
      have hsr := graph.join_enlarged_radii.2.1.trans graph.join_enlarged_radii.2.2
      have houter : graph.joinCoercivityRadius = outer := by
        rw [RegularGraphTrial.joinCoercivityRadius, hgr]
      have hop : graphBasicPhysicalOperator t₀ hs hsr = graphBasicPhysicalOperator t₀ ho₀ hor :=
        carrier_pairing_congr_radii (fun hs hsr ↦ graphBasicPhysicalOperator t₀ hs hsr)
          hs hsr ho₀ hor houter hgr
      dsimp only at ha
      rw [hop, hψ, hV, hgp] at ha
      exact ha
    refine ⟨himage.trans ?_, fun F hFc ↦ ?_⟩
    · dsimp only [A']
      rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2]
    · rw [himage]
      exact hpair hη le_rfl v' (hb n) F hFc
  refine tendsto_graph_join_realized_basic_displacement (c := c) hp ho rate eG eW (base δ) hData
    hδ.1 hη ho₀ hor hw hε (fun n ↦ ⟨(hh n).1, (hh n).2.trans_le (min_le_left ..)⟩) ht
    htest hb hsup hC ?_ (fun n ↦ (hresult n).2)
  exact hres.congr (fun n ↦ (congrArg scalarL2Norm (hresult n).1).symm)

/-- Section 8.11, Theorem 5: the closing theorem
`graph_join_plateau_endpoint_clauses_of_limit_measures_eq_zero` for a family of bases. The cap
`δcap` comes from the inverse of the `δ`-dependent reference profile alone; it is chosen before `δ`,
the member `base δ`, its margins `a₀, ε, w` and its slope bound `M`. -/
theorem exists_graph_join_plateau_endpoint_clauses_of_family_inverse
    {p : ℕ} (ho : Odd p) (hp : 7 ≤ p) (rate : Angles) (eG : G ≃L[ℝ] Slow)
    (eW : Y ≃L[ℝ] Wave) {base : ℝ → Slow → ℝ} {r : ℝ} (hr : 1 < r)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) r
      (fun δ z ↦ base δ (z.1 • rate, z.2))) :
    ∃ δcap > (0 : ℝ), ∀ {δ : ℝ}, δ ∈ Ioc 0 δcap →
      ∀ {a₀ R ε w M : ℝ}, r ≤ R → 0 < ε → 0 < w →
      (∀ (θ : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
        (let u := gradient (fun y ↦ base δ (θ, y)) z.2
         ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
        w ≤ phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
        phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M) →
      ∀ {L₁ L₂ t₀ h₀ b μ η : ℝ} {P g : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ},
      GraphJoinRealizedTrialData p rate eG eW (base δ) L₁ L₂ δ a₀ r R ε w M P g corr wave
        t₀ h₀ b μ →
      0 < η → ∀ {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κcomp : ℝ},
      0 < κcomp → ContDiff ℝ ∞ Bcomp →
      (∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x)) →
      let ψ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph (graphTrialBallGraphChart eG)
        (trialBallCoefficientExtension eG 2060 R (base δ))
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
      let U := weightedLevelCompactTests
        (Ioi a ×ˢ closedBall (0 : Space) (r - (r - 1) / 8 + (r - 1) / 160))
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
  obtain ⟨δcap, hδcap, hdisp⟩ :=
    exists_graph_join_realized_enlarged_displacement_of_family_timeLineRightInverse
      hp' ho rate eG eW hr hinv
  refine ⟨δcap, hδcap, ?_⟩
  intro δ hδ a₀ R ε w M hrR hε hw hbase L₁ L₂ t₀ h₀ b μ η P g corr wave hData hη Bcomp κcomp
    hκcomp hBcomp hEllcomp ψ Φ q hq hqr B d W V F gm a outer houter c U residual hbasic hlarge
  obtain ⟨cap, hcap, hdisp⟩ := hdisp hδ hrR hε hw hbase hData
  have hBr : ∃ hBasic > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀,
      h < hBasic → ∀ u : U, adjointBracketNorm (levelCoordinateTest u) ≤ C * residual h u := by
    by_contra hfail
    obtain ⟨h, u, hs, ht, hsmall, hbound⟩ := exists_plateau_basic_normalized_tests
      rate eG eW (base δ) hData hδ.1 hη hr hw hε hq hqr hcap hfail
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
    rate eG eW (base δ) hData hδ.1 hη hr hw hε hq hqr hκcomp hBcomp hEllcomp hp hlarge
  exact ⟨hB, C, ρ, Cs, hBpos, hCpos.le, hρ, hCs, hbas, hlg⟩

end Realized

/-- **Finite-time blowup from a damping family of bases** (Theorem 3(ii), Theorem 5, Theorem 6 and
Proposition 2.2). A family `base δ` converging in `C⁴⁸` to `base 0` on the inner cylinder, one
time-line right inverse for the reference profile of `base 0`, and, for all small `δ > 0`, the base
inputs, shifted solves, vanishing limit measures and signed annular bounds for `base δ` (with common
periods `L₁, L₂`, radius `R` and margin `ε`) give the conclusion of `exists_finite_time_blowup`. The
cap on `δ` is chosen from `base 0` and the convergence modulus, before `δ`. -/
theorem exists_finite_time_blowup_of_plateau_limit_measures_family {p : ℕ} (ho : Odd p)
    (hp : conditionalEllipticPlateauBlowupThreshold ≤ p) (rate : Angles)
    {L₁ L₂ R ε η εwidth κcomp : ℝ} (base : ℝ → Slow → ℝ) (hR : 1 < R) (hη : 0 < η)
    (hεwidth : 0 < εwidth) {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hκcomp : 0 < κcomp) (hBcomp : ContDiff ℝ ∞ Bcomp)
    (hEllcomp : ∀ θ ∈ weylPhaseTorus, ∀ y x, κcomp * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (θ, y) x))
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hinv : GraphCarrierTimeLineRightInverse (2 / ((p : ℝ) - 1)) (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)))
    (hsmall : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁,
      GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ) ∧
      GraphJoinShiftedSolves p rate L₁ L₂ δ R (base δ) ∧
      GraphJoinPlateauLimitMeasuresVanish p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R ε (base δ)
        η Bcomp ∧
      GraphJoinPlateauAnnularBounds p rate conditionalBlowupSlowEquiv
        conditionalBlowupWaveEquiv L₁ L₂ δ (one_lt_conditionalBlowupRadius hR) R ε (base δ) η) :
    ∃ (p : ℕ) (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      Odd p ∧ 5 < p ∧
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Set.Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M δ : ℝ, 0 < δ →
        ∃ t ∈ Set.Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|) := by
  have hr := one_lt_conditionalBlowupRadius hR
  have hrR := conditionalBlowupRadius_lt hR
  have h7 : 7 ≤ p := seven_le_conditionalEllipticPlateauBlowupThreshold.trans hp
  obtain ⟨δcap, hδcap, hclose⟩ := exists_graph_join_plateau_endpoint_clauses_of_family_inverse
    ho h7 rate conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv hr
    (graphCarrierTimeLineRightInverse_family_of_base_zero hlim hinv)
  obtain ⟨δ₁, hδ₁, hall⟩ := hsmall
  obtain ⟨δ, hδ, hδ₁'⟩ : ∃ δ, δ ∈ Ioc 0 δcap ∧ δ ∈ Ioc 0 δ₁ :=
    ⟨min δcap δ₁, ⟨lt_min hδcap hδ₁, min_le_left ..⟩, ⟨lt_min hδcap hδ₁, min_le_right ..⟩⟩
  obtain ⟨hA, hB, hvan, hann⟩ := hall δ hδ₁'
  obtain ⟨h₁, h₂, hδ', _, hε, hb, hper, hmarg, heq⟩ := hA
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hb₁ : ContDiff ℝ 1 (base δ) :=
    hb.of_le (by exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3))
  obtain ⟨M, hM⟩ := exists_graph_join_base_slope_upper rate hb₁ h₁ h₂ hR₀
    (hper (L₁, 0) (by simp)) (hper (0, L₂) (by simp))
  have hbase (θ : Angles) (z : ST) (hz : z ∈ Ioi (0 : ℝ) ×ˢ ball (0 : Space)
      (conditionalBlowupRadius R)) :
      (let u := gradient (fun y ↦ base δ (θ, y)) z.2
       ‖u‖ + ε ≤ 1 - inner ℝ u z.2) ∧
      1 / 2 ≤ phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ∧
      phaseGraphSlope 1 (fun x : ST ↦ base δ (θ + (x.1 - z.1) • rate, x.2)) z ≤ M := by
    have hy := ball_subset_ball hrR.le hz.2
    rw [graph_join_centered_slope rate θ (base δ) (hb₁.differentiable one_ne_zero)]
    exact ⟨(hmarg θ z.2 hy).1, (hmarg θ z.2 hy).2, hM θ z.2 (ball_subset_closedBall hy)⟩
  have hAt : GraphJoinEllipticPlateauEstimatesAt p rate conditionalBlowupSlowEquiv
      conditionalBlowupWaveEquiv L₁ L₂ δ hr R ε (base δ) η εwidth M := by
    intro P v corr wave t₀ hTrial bTrial μ hData Bext Fext Uext L Q Pwave ψ Φ Vhill strip
      Rcoeff rKernel outer q hq hqr B d W b n wGap S cGap Mmetric hMm hup hlow hn hcGap hstrip
      hwGap hforms
    have hv := hvan M P v corr wave t₀ hTrial bTrial μ hData
    obtain ⟨hBasic, C, ρ, Cshift, hB0, hC0, hρ, hCs, hbas, hlg⟩ :=
      hclose hδ hrR.le hε (by norm_num : (0 : ℝ) < 1 / 2) hbase hData hη hκcomp hBcomp
        hEllcomp hv.1 hv.2
    refine ⟨hBasic, C, ρ, Cshift, hB0, hC0, hρ, hCs, hbas, hlg, ?_⟩
    intro Cb σ hCb hσ K width hK hsep _ h hh hh₁ _
    have hcert (i : ℕ) := And.intro (hforms i).1 (And.intro (hforms i).2.1 (hforms i).2.2.2)
    obtain ⟨y₀, hy₀, hred⟩ := graph_join_plateau_gap_clause_of_endpoint_annular_elliptic
      hData hδ.1 hη hr hε hh hh₁ hMm (hup h hh) (hlow h hh)
    exact hred n wGap S cGap strip hcGap hwGap hcert Cb σ εwidth hCb (fun i ↦ (hK i).2)
      (fun i j hij ↦ (hsep i j hij).2)
      (hann M P v corr wave t₀ hTrial bTrial μ hData h hh hh₁ Mmetric hMm (hup h hh)
        (hlow h hh) y₀ hy₀ n wGap S cGap hcGap hwGap hcert Cb σ hCb hσ (fun i ↦ (hK i).2)
        (fun i j hij ↦ (hsep i j hij).2))
  obtain ⟨u₀, u₁, T, u, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩ :=
    (Classical.choose_spec (exists_forward_blowup_of_periodic_graph_base_elliptic_punctured
      (G := EuclideanSpace ℝ (Fin 5)) (Y := EuclideanSpace ℝ (Fin 6)))).2 ho hp rate
      conditionalBlowupSlowEquiv conditionalBlowupWaveEquiv h₁ h₂ hδ' hr hrR hε (base δ) hb hper
      hmarg heq hB η εwidth M hη hεwidth hM hAt
  exact ⟨p, u₀, u₁, T, u, ho, by omega, hu₀, hc₀, hu₁, hc₁, hT, hsol, hmax, hblow⟩

end NLW

end
