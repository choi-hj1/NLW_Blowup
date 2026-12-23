module

public import NLW.Acoustic.TimeLineCoefficientLocalization
public import NLW.Acoustic.GraphCarrierPairingAssembly

import all NLW.Acoustic.GraphCarrierPairingAssembly
import all NLW.Acoustic.TimeLineTransference
import NLW.Radial.WeakPairing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Spatial exhaustion for the acoustic time-line equation

The jet entries are extended by zero into a common Hilbert space.
Interior integration by parts uses compactly supported tests that fit in
the exhaustion. The equation passes to the limit in the restricted
`L²` space of each fixed ball.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (Ω[B])
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

private theorem cylinder_subset_of_subset {B D : Set Space} (h : B ⊆ D) :
    Ω[B] ⊆ Ω[D] :=
  Set.prod_mono Subset.rfl h

private theorem exhaustionBall_subset {y : Space} {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Metric.ball y (timeLineExhaustionRadius R n) ⊆ Metric.ball y R :=
  Metric.ball_subset_ball (timeLineExhaustionRadius_lt hR n).le

private theorem ae_restrict_of_countable_cover {ν : Measure ST}
    {D : Set ST} {Dn : ℕ → Set ST} (hcover : (⋃ n, Dn n) = D) {P : ST → Prop}
    (h : ∀ n, ∀ᵐ z ∂ν.restrict (Dn n), P z) :
    ∀ᵐ z ∂ν.restrict D, P z := by
  rw [← hcover]
  exact (ae_restrict_iUnion_iff Dn P).mpr h

private theorem restrict_exhaustion_memLp {y : Space} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (f : Lp ℝ 2 (μ[Metric.ball y R])) :
    MemLp f 2 (μ[Metric.ball y (timeLineExhaustionRadius R n)]) :=
  (Lp.memLp f).mono_measure
    (Measure.restrict_mono_set _ (cylinder_subset_of_subset (exhaustionBall_subset hR n)))

/-- Restrict every entry of a source jet to the `n`th spatial exhaustion ball. -/
def timeLineExhaustionSourceJet {m : ℕ} {y : Space} {R : ℝ} (hR : 0 < R) (n : ℕ)
    (F : AcousticSegmentJet m univ (Metric.ball y R)) :
    AcousticSegmentJet m univ (Metric.ball y (timeLineExhaustionRadius R n)) :=
  WithLp.toLp 2 fun a ↦ (restrict_exhaustion_memLp hR n (F a)).toLp (F a)

/-- The spatial restriction preserves each representative almost everywhere. -/
theorem timeLineExhaustionSourceJet_apply_ae {m : ℕ} {y : Space} {R : ℝ}
    (hR : 0 < R) (n : ℕ) (F : AcousticSegmentJet m univ (Metric.ball y R))
    (a : AcousticMultiIndex m) :
    timeLineExhaustionSourceJet hR n F a =ᵐ[μ[Metric.ball y (timeLineExhaustionRadius R n)]]
      F a :=
  MemLp.coeFn_toLp (restrict_exhaustion_memLp hR n (F a))

/-- Spatial restriction is contractive in the square-sum jet norm. -/
theorem norm_timeLineExhaustionSourceJet_le {m : ℕ} {y : Space} {R : ℝ}
    (hR : 0 < R) (n : ℕ) (F : AcousticSegmentJet m univ (Metric.ball y R)) :
    ‖timeLineExhaustionSourceJet hR n F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun a _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  change ‖(restrict_exhaustion_memLp hR n (F a)).toLp (F a)‖ ≤ ‖F a‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (F a))
    (eLpNorm_mono_measure _
      (Measure.restrict_mono_set _ (cylinder_subset_of_subset (exhaustionBall_subset hR n))))

private theorem memLp_timeLineBallIndicator {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) (f : Lp ℝ 2 (μ[B])) :
    MemLp ((Ω[B]).indicator f) 2 (μ[D]) := by
  have hs : MeasurableSet (Ω[B]) := MeasurableSet.univ.prod hB
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet,
    Measure.restrict_restrict_of_subset (cylinder_subset_of_subset hBD)]
  exact Lp.memLp f

private def timeLineBallExtendLp {B D : Set Space} (hB : MeasurableSet B) (hBD : B ⊆ D)
    (f : Lp ℝ 2 (μ[B])) : Lp ℝ 2 (μ[D]) :=
  (memLp_timeLineBallIndicator hB hBD f).toLp ((Ω[B]).indicator f)

private theorem timeLineBallExtendLp_ae {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) (f : Lp ℝ 2 (μ[B])) :
    timeLineBallExtendLp hB hBD f =ᵐ[μ[D]] (Ω[B]).indicator f :=
  MemLp.coeFn_toLp (memLp_timeLineBallIndicator hB hBD f)

private def timeLineBallExtendJet {k : ℕ} {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) (u : AcousticSegmentJet k univ B) :
    AcousticSegmentJet k univ D :=
  WithLp.toLp 2 fun a ↦ timeLineBallExtendLp hB hBD (u a)

private theorem norm_timeLineBallExtendJet {k : ℕ} {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) (u : AcousticSegmentJet k univ B) :
    ‖timeLineBallExtendJet hB hBD u‖ = ‖u‖ := by
  have hs : MeasurableSet (Ω[B]) := MeasurableSet.univ.prod hB
  have he (a : AcousticMultiIndex k) : ‖timeLineBallExtendLp hB hBD (u a)‖ = ‖u a‖ := by
    rw [timeLineBallExtendLp, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (cylinder_subset_of_subset hBD), Lp.norm_def]
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (he a))

private theorem integral_timeLineBallExtendLp_mul {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) (f : Lp ℝ 2 (μ[B])) (φ : ST → ℝ) :
    (∫ z, timeLineBallExtendLp hB hBD f z * φ z ∂(μ[D])) =
      ∫ z, f z * φ z ∂(μ[B]) := by
  have hs : MeasurableSet (Ω[B]) := MeasurableSet.univ.prod hB
  calc
    _ = ∫ z, (Ω[B]).indicator (fun z ↦ f z * φ z) z ∂(μ[D]) := by
      apply integral_congr_ae
      filter_upwards [timeLineBallExtendLp_ae hB hBD f] with z hz
      rw [hz, Set.indicator_mul_left]
    _ = _ := by
      rw [integral_indicator hs,
        Measure.restrict_restrict_of_subset (cylinder_subset_of_subset hBD)]

private theorem acousticSegmentIBP_timeLineBallExtendLp {B D : Set Space}
    (hB : MeasurableSet B) (hBD : B ⊆ D) {T : Set ST} {i : Fin 4}
    {u w : Lp ℝ 2 (μ[B])} (h : AcousticSegmentIBP T i u w) :
    AcousticSegmentIBP T i (timeLineBallExtendLp hB hBD u)
      (timeLineBallExtendLp hB hBD w) := by
  intro φ hφ hc hs
  change (∫ z, timeLineBallExtendLp hB hBD u z * spacetimeBasisPartial i φ z ∂(μ[D])) =
    -∫ z, timeLineBallExtendLp hB hBD w z * φ z ∂(μ[D])
  rw [integral_timeLineBallExtendLp_mul, integral_timeLineBallExtendLp_mul]
  exact h φ hφ hc hs

/-- Theorem 3(ii). Uniform solutions on the exhausting spatial balls give a full-ball solution. The
interior derivative identities and the lateral Dirichlet identity pass to the limit with the
original bound. -/
theorem exists_timeLine_fullBall_solution_of_exhaustion
    {m : ℕ} (hm : 2 ≤ m + 1) {R : ℝ} (hR : 0 < R) {y : Space}
    (c : Q → ST → ℝ)
    (hc : ∀ q, MemLp (c q) ∞ (μ[Metric.ball y R]))
    (F : AcousticSegmentJet m univ (Metric.ball y R)) {C : ℝ} (hC : 0 ≤ C)
    (hsolutions : ∀ n, ∃ u : AcousticSegmentJet (m + 1) univ
        (Metric.ball y (timeLineExhaustionRadius R n)),
      IsAcousticDirichletJet u ∧ ‖u‖ ≤ C * ‖timeLineExhaustionSourceJet hR n F‖ ∧
      (∀ᵐ z ∂(μ[Metric.ball y (timeLineExhaustionRadius R n)]),
        ∑ q, c q z * u (acousticTubeJetMultiIndex hm q) z =
          timeLineExhaustionSourceJet hR n F (AcousticMultiIndex.zero m) z)) :
    ∃ x : AcousticSegmentJet (m + 1) univ (Metric.ball y R),
      IsAcousticDirichletJet x ∧ ‖x‖ ≤ C * ‖F‖ ∧
      (∀ᵐ z ∂(μ[Metric.ball y R]),
        ∑ q, c q z * x (acousticTubeJetMultiIndex hm q) z = F (AcousticMultiIndex.zero m) z) := by
  classical
  let B := Metric.ball y R
  let Bn := fun n ↦ Metric.ball y (timeLineExhaustionRadius R n)
  have hmono : Monotone (fun n ↦ Ω[Bn n]) := fun _ _ hjk ↦
    cylinder_subset_of_subset
      (Metric.ball_subset_ball ((strictMono_timeLineExhaustionRadius hR).monotone hjk))
  have hballs : (⋃ n, Bn n) = B := iUnion_ball_timeLineExhaustionRadius y hR
  have hcover : (⋃ n, Ω[Bn n]) = Ω[B] := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      have hzB : z.2 ∈ B := hballs ▸ Set.mem_iUnion.mpr ⟨n, hn.2⟩
      exact ⟨hn.1, hzB⟩
    · intro hz
      have hzB : z.2 ∈ ⋃ n, Bn n := hballs.symm ▸ hz.2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hzB
      exact Set.mem_iUnion.mpr ⟨n, ⟨hz.1, hn⟩⟩
  choose u hjet hnorm heq using hsolutions
  let U := fun n ↦ timeLineBallExtendJet Metric.isOpen_ball.measurableSet
    (exhaustionBall_subset hR n) (u n)
  have hU : ∀ᶠ n in atTop, ‖U n‖ ≤ C * ‖F‖ := Eventually.of_forall fun n ↦
    (norm_timeLineBallExtendJet Metric.isOpen_ball.measurableSet
      (exhaustionBall_subset hR n) (u n)).le.trans
      ((hnorm n).trans (mul_le_mul_of_nonneg_left (norm_timeLineExhaustionSourceJet_le hR n F) hC))
  obtain ⟨g, x, hg, hgTop, hx, hweak⟩ := exists_weak_limit_of_eventually_norm_le hU
  have : g.NeBot := hg
  refine ⟨x, ⟨?_, ?_⟩, hx, ?_⟩
  · intro a b i hab φ hφ hcompact hs
    have hsub : tsupport φ ⊆ ⋃ n, Ω[Bn n] := by
      rw [hcover]
      exact hs
    obtain ⟨j, hj⟩ := hcompact.elim_directed_cover (fun n ↦ Ω[Bn n])
      (fun _ ↦ isOpen_univ.prod Metric.isOpen_ball) hsub
      (fun a b ↦ ⟨max a b, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩)
    have hIBP : ∀ᶠ n in g, AcousticSegmentIBP (Ω[Bn j]) i (U n a) (U n b) := by
      filter_upwards [hgTop (eventually_ge_atTop j)] with n hn
      have hlocal : AcousticSegmentIBP (Ω[Bn j]) i (u n a) (u n b) :=
        fun ϕ hϕ hcϕ hsϕ ↦ (hjet n).1 a b i hab ϕ hϕ hcϕ (hsϕ.trans (hmono hn))
      exact acousticSegmentIBP_timeLineBallExtendLp Metric.isOpen_ball.measurableSet
        (exhaustionBall_subset hR n) hlocal
    exact acousticSegmentIBP_of_tendsto_weak hweak hIBP φ hφ hcompact hj
  · intro b i hi hab
    apply acousticSegmentIBP_of_tendsto_weak hweak
    exact Eventually.of_forall fun n ↦
      acousticSegmentIBP_timeLineBallExtendLp Metric.isOpen_ball.measurableSet
        (exhaustionBall_subset hR n) ((hjet n).2 b i hi hab)
  · let d := acousticTubeCentralCoefficient hm (fun q (z : ST × ℝ) ↦ c q z.1)
    have hd (a : AcousticMultiIndex (m + 1)) : MemLp (d a) ∞ (μ[B]) :=
      memLp_finsetSum _ (fun q _ ↦ hc q)
    let b (a : AcousticMultiIndex (m + 1)) := (hd a).toLp (d a)
    let A := acousticSegmentOperator b
    let f := F (AcousticMultiIndex.zero m)
    have hA (v : AcousticSegmentJet (m + 1) univ B) :
        (A v : ST → ℝ) =ᵐ[μ[B]] fun z ↦
          ∑ q, c q z * v (acousticTubeJetMultiIndex hm q) z :=
      acousticSegmentOperator_eq_ordered_sum_ae hm c b
        (fun a ↦ MemLp.coeFn_toLp (hd a)) v
    have hEq : (A x : ST → ℝ) =ᵐ[μ[B]] f := by
      refine ae_restrict_of_countable_cover (ν := volume) hcover
        (P := fun z ↦ A x z = f z) ?_
      intro j
      have hμj : (μ[B]).restrict (Ω[Bn j]) = μ[Bn j] :=
        Measure.restrict_restrict_of_subset (cylinder_subset_of_subset (exhaustionBall_subset hR j))
      let Res := LpToLpRestrictCLM ST ℝ ℝ (μ[B]) 2 (Ω[Bn j])
      have hRes (v : Lp ℝ 2 (μ[B])) :
          (Res v : ST → ℝ) =ᵐ[(μ[B]).restrict (Ω[Bn j])] v :=
        LpToLpRestrictCLM_coeFn ℝ _ _
      have hlocal (n : ℕ) (hn : j ≤ n) : Res (A (U n)) = Res f := by
        have hsub : μ[Bn j] ≤ μ[Bn n] := Measure.restrict_mono_set _ (hmono hn)
        have hsubB : μ[Bn j] ≤ μ[B] :=
          Measure.restrict_mono_set _ (cylinder_subset_of_subset (exhaustionBall_subset hR j))
        have hslots (a : AcousticMultiIndex (m + 1)) : U n a =ᵐ[μ[B]]
            (Ω[Bn n]).indicator (u n a) :=
          timeLineBallExtendLp_ae Metric.isOpen_ball.measurableSet
            (exhaustionBall_subset hR n) (u n a)
        have hmem : ∀ᵐ z ∂(μ[Bn j]), z ∈ Ω[Bn j] :=
          ae_restrict_mem (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)
        have hh : (A (U n) : ST → ℝ) =ᵐ[(μ[B]).restrict (Ω[Bn j])] f := by
          rw [hμj]
          filter_upwards [ae_mono hsubB (hA (U n)), ae_mono hsub (heq n),
            ae_mono hsub (timeLineExhaustionSourceJet_apply_ae hR n F (AcousticMultiIndex.zero m)),
            ae_all_iff.mpr (fun a ↦ ae_mono hsubB (hslots a)), hmem] with z hAz hez hfz huz hz
          rw [hAz, ← hfz, ← hez]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [huz (acousticTubeJetMultiIndex hm q), indicator_of_mem (hmono hn hz)]
        exact Lp.ext ((hRes _).trans (hh.trans (hRes _).symm))
      have hlim : Res (A x) = Res f := by
        apply ext_inner_left ℝ
        intro w
        refine tendsto_nhds_unique
          ((tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply (Res.comp A) hweak) w).congr' ?_)
          tendsto_const_nhds
        filter_upwards [hgTop (eventually_ge_atTop j)] with n hn
        exact congrArg (fun v ↦ ⟪w, v⟫_ℝ) (hlocal n hn)
      have hright : (Res (A x) : ST → ℝ) =ᵐ[(μ[B]).restrict (Ω[Bn j])] f := by
        rw [hlim]
        exact hRes f
      have hh := (hRes (A x)).symm.trans hright
      exact hμj ▸ hh
    exact (hA x).symm.trans hEq

/-- Theorem 3(ii), at order
40. The raw tube equations on the exhausting balls give the full-ball
graph carrier inverse with the same constant for every allowed perturbation. -/
theorem graphCarrierTimeLineRightInverse_of_uniform_ball_tube_solves
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} (hR : 0 < R) {profile : ℝ → ST → ℝ} {δmax γmax ε C : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C)
    (hSetup :
      let B := Metric.ball (0 : Space) R
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
        ContDiffOn ℝ (48 : ℕ) ψ (Ω[B]) →
        (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[B],
          ‖iteratedFDerivWithin ℝ j (ψ - profile δ) (Ω[B]) z‖ ≤ ε) →
        let c := graphTrialTimeLineCoefficient α δ γ ψ
        (∀ q, Measurable (c q)) ∧
        (∀ q, ContinuousOn (c q) (Ω[B])) ∧
        (∀ q, MemLp (c q) ∞ (μ[B])) ∧
        ∀ F : AcousticSegmentJet 40 univ B,
          (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
            AcousticSegmentIBP (Ω[B]) i (F a) (F b)) →
          ∀ (k n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
            InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
            ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
            eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
            let D := Metric.ball (0 : Space) (timeLineExhaustionRadius R k)
            let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
            let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet
              (timeLineExhaustionSourceJet hR k F)
            ∃ U : AcousticWeakTubeJet 41 I[n] D ν,
              IsAcousticDirichletTubeJet chart[r] U ∧
              (∀ᵐ z ∂(volume.restrict (I[n] ×ˢ D)).prod ν,
                |z.2| < r / 2 →
                ∑ q, torusCoefficientInsertion v e ((n : ℝ) + 1) r (c q)
                    (torusTube v e (z.1.1, z.2)) z.1.2 *
                    U (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) z =
                  χ z.2 * Fs (AcousticMultiIndex.zero 40) z.1) ∧
              ‖U‖ ≤ C * ‖Fs‖) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine ⟨δmax, hδ, γmax, hγ, ε, hε, C, hC, ?_⟩
  intro δ hδ' γ hγ' ψ hψ hclose F hF
  obtain ⟨hmeas, hcont, hbound, htube⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨x, hx, hnorm, heq⟩ := exists_timeLine_fullBall_solution_of_exhaustion
    (by decide : 2 ≤ 40 + 1) hR (graphTrialTimeLineCoefficient α δ γ ψ) hbound F hC
    (exists_graphTrial_timeLine_solution_on_exhaustion_balls hv hirr he hR
      (by decide : 2 ≤ 40 + 1) α δ γ ψ
      (fun k ↦ timeLineExhaustionSourceJet hR k F) hmeas hcont hbound hC (by
        intro k n r χ hr hi hχ hcompact hs hn
        obtain ⟨U, hU, hEq, hUnorm⟩ :=
          htube F hF k n r χ hr hi hχ hcompact hs hn
        refine ⟨U, hU, ?_, hUnorm⟩
        let D := Metric.ball (0 : Space) (timeLineExhaustionRadius R k)
        let ν := (ENNReal.ofReal |planarDet v e| • volume).restrict chart[r]
        have hmem : ∀ᵐ z ∂(volume.restrict (I[n] ×ˢ D)).prod ν, z.1 ∈ I[n] ×ˢ D :=
          Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet))
        filter_upwards [hEq, hmem] with z hz hzm
        intro hzη
        have ha : |z.1.1| ≤ (n : ℝ) + 1 := by
          have hat : z.1.1 ∈ I[n] := hzm.1
          exact (show |z.1.1| < (n : ℝ) + 1 from by
            simpa [Metric.mem_ball, Real.dist_eq] using hat).le
        rw [← hz hzη]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [acousticTubeCoefficientWithInsertion_timeLineLocalizedBaseZero_eq_baseZero
            (by positivity) hr hi (timeLineExhaustionRadius_lt hR k) _ q ha hzη.le hzm.2]))
  exact ⟨x, hx.1, heq, hnorm⟩

end NLW
