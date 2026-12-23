module

public import NLW.Acoustic.TimeLineCloseProfileBounds
public import NLW.Acoustic.TimeLineOutwardInverse
public import NLW.Acoustic.TimeLineOutwardInteriorCoefficient
public import NLW.Acoustic.TimeLineOutwardInteriorTransfer
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # The interior solve for the actual time-line coefficients

Theorem 3(ii). The actual linearization is solved on the cylinder over a ball of radius `r₁` without
imposing any condition on the sphere of radius `r₁`. As in Lemma 5.1, the reference interior
operator is extended beyond `r₁` to an operator with a homogeneous Dirichlet condition on a fixed
artificial sphere of radius `b`; the change of coefficients from the nearby graph and the shift is
extended by a cutoff, equal to one on the ball of radius `r₁`. The auxiliary Dirichlet solve on the
ball of radius `b` then solves the actual equation on the ball of radius `r₁`, where the two
operators agree.

The extended reference operator on the torus and its directional estimate (5.13) form the hypothesis
`TimeLineOutwardInteriorExtension`. It involves the reference graph alone, not the nearby graph or
the shift. The transverse averaging and exhaustion to the time line are proved in
`NLW.Acoustic.TimeLineOutwardInteriorTransfer`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Angles2" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- Theorem 3(ii) and (5.13): the directional estimate for the extended torus operator `A` on the
ball of radius `b`, stable under real-time changes of coefficients supported in the ball of radius
`r₂` and small in `C⁴⁴`. One constant serves all such changes and all tube charts. -/
@[expose] def TimeLineOutwardInteriorEstimate (v e : ℝ × ℝ) (b r₂ : ℝ)
    (A : Q → Angles2 × Space → ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ d : Q → ST → ℝ,
    (∀ q, ContDiff ℝ (44 : ℕ) (d q)) →
    (∀ q, ∀ z : ST, r₂ ≤ ‖z.2‖ → d q z = 0) →
    (∀ q, ∀ j ≤ (44 : ℕ), ∀ z, ‖iteratedFDeriv ℝ j (d q) z‖ ≤ η) →
    TimeLineOutwardInteriorTubeSolve v e b A d C

/-- Theorem 3(ii): an extension, on the torus, of the unshifted linearization at the reference graph
`φ` beyond the ball of radius `r₁`. There are radii `r₁ < r₂ < b ≤ R` and a continuous coefficient
family of the two time angles and the spatial point, whose values along the time line equal the
linearization at `φ` over the ball of radius `r₁`, and whose directional estimate on the ball of
radius `b` is stable under small real-time changes supported in the ball of radius `r₂`. The
directional estimate is the assumed order-40 tube solvability, not the a priori estimate (5.13) of
the paper. -/
@[expose] def TimeLineOutwardInteriorExtension (v e : ℝ × ℝ) (α r₁ R : ℝ) (φ : ST → ℝ) : Prop :=
  ∃ r₂ b : ℝ, r₁ < r₂ ∧ r₂ < b ∧ b ≤ R ∧ ∃ A : Q → Angles2 × Space → ℝ,
    (∀ q, Continuous (A q)) ∧
    (∀ q, ∀ z ∈ Ω[r₁],
      A q (torusTube v e (z.1, 0), z.2) = graphTrialTimeLineCoefficient α 0 0 φ q z) ∧
    TimeLineOutwardInteriorEstimate v e b r₂ A

/-- Theorem 3(ii), interior step for the actual coefficients. For a reference graph with bounded
derivatives through order `48` and nondegenerate slope and acoustic mass square on the cylinder, the
extension of the reference operator gives the interior solve on the ball of radius `r₁` for all
nearby graphs and small shifts. -/
theorem timeLineOutwardInteriorSolve_of_extension
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α r₁ R M m₁ m₂ : ℝ} (hr₁ : 0 < r₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {φ : ST → ℝ}
    (hφ : ContDiffOn ℝ (48 : ℕ) φ (Ω[R]))
    (hφM : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j φ z‖ ≤ M)
    (hslope : ∀ z ∈ Ω[R], m₁ ≤ |1 + fderiv ℝ φ z (spacetimeBasisDirection 0)|)
    (hmass : ∀ z ∈ Ω[R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ φ z (spacetimeBasisDirection i))|)
    (hext : TimeLineOutwardInteriorExtension v e α r₁ R φ) :
    TimeLineOutwardInteriorSolve α r₁ R (fun _ ↦ φ) := by
  classical
  obtain ⟨r₂, b, h12, h2b, hbR, A, hA, hAeq, η, hη, C, hC, hest⟩ := hext
  have h1b : r₁ ≤ b := h12.le.trans h2b.le
  have h2R : r₂ ≤ R := h2b.le.trans hbR
  let f : ContDiffBump (0 : Space) :=
    ⟨r₁, (r₁ + r₂) / 2, hr₁, by linarith⟩
  have hfr : ∀ y : Space, (r₁ + r₂) / 2 ≤ ‖y‖ → f y = 0 := fun y hy ↦
    f.zero_of_le_dist (by simpa [dist_zero_right] using hy)
  have hfbound : ∀ j : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ y : Space, ‖iteratedFDeriv ℝ j f y‖ ≤ c := by
    intro j
    have hcont : Continuous (iteratedFDeriv ℝ j f) :=
      (f.contDiff (n := (j : ℕ∞))).continuous_iteratedFDeriv le_rfl
    obtain ⟨c, hc⟩ := hcont.bounded_above_of_compact_support
      (f.hasCompactSupport.iteratedFDeriv j)
    exact ⟨max c 0, le_max_right _ _, fun y ↦ (hc y).trans (le_max_left _ _)⟩
  choose c hc0 hc using hfbound
  set Mχ : ℝ := ∑ j ∈ Finset.range 45, c j with hMχ
  have hMχ0 : 0 ≤ Mχ := Finset.sum_nonneg fun j _ ↦ hc0 j
  set η' : ℝ := η / (2 ^ 44 * (Mχ + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨ε, hε, hclose'⟩ := exists_timeLineOutwardInterior_coefficient_close α hm₁ hm₂
    hφ hφM hslope hmass hη'0
  refine ⟨1, one_pos, ε, hε, ε, hε, C, hC, fun δ _ γ hγ ψ hψ hclose F hF ↦ ?_⟩
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hclose₀ : ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[R],
      ‖iteratedFDeriv ℝ j (fun w ↦ ψ w - φ w) z‖ ≤ ε := by
    intro j hj z hz
    rw [← iteratedFDerivWithin_of_isOpen j hΩ hz]
    exact hclose j hj z hz
  have hcoef := hclose' δ γ hγ ψ hψ hclose₀
  set D : Q → ST → ℝ := fun q z ↦ graphTrialTimeLineCoefficient α δ γ ψ q z -
    graphTrialTimeLineCoefficient α 0 0 φ q z with hD
  set χ : ST → ℝ := fun z ↦ f z.2 with hχ
  have hχcd : ContDiff ℝ (44 : ℕ) χ := (f.contDiff (n := (44 : ℕ∞))).comp contDiff_snd
  have hχb : ∀ j ≤ (44 : ℕ), ∀ z : ST, ‖iteratedFDeriv ℝ j χ z‖ ≤ Mχ := by
    intro j hj z
    have hcomp : χ = f ∘ (ContinuousLinearMap.snd ℝ ℝ Space) := rfl
    rw [hcomp, (ContinuousLinearMap.snd ℝ ℝ Space).iteratedFDeriv_comp_right
      (f.contDiff (n := (44 : ℕ∞))) z (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : (∏ _i : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ Space‖) ≤ 1 := by
      rw [Finset.prod_const]
      refine pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun q ↦ ?_)
      change ‖q.2‖ ≤ 1 * ‖q‖
      rw [one_mul]
      exact norm_snd_le q
    refine (mul_le_mul (hc j _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (hc0 j)).trans ?_
    rw [mul_one]
    exact Finset.single_le_sum (f := c) (fun i _ ↦ hc0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  set d : Q → ST → ℝ := fun q z ↦ χ z * D q z with hd
  have hzero : ∀ q, ∀ z : ST, (r₁ + r₂) / 2 < ‖z.2‖ → d q =ᶠ[𝓝 z] fun _ ↦ 0 := by
    intro q z hz
    have ho : IsOpen {w : ST | (r₁ + r₂) / 2 < ‖w.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    filter_upwards [ho.mem_nhds hz] with w hw
    simp only [hd, hχ, hfr w.2 hw.le, zero_mul]
  have hout : ∀ z : ST, z ∉ Ω[R] → (r₁ + r₂) / 2 < ‖z.2‖ := by
    intro z hz
    have h : R ≤ ‖z.2‖ := by
      refine not_lt.mp fun h ↦ hz ⟨mem_univ _, ?_⟩
      simpa using h
    linarith
  have hdcd : ∀ q, ContDiff ℝ (44 : ℕ) (d q) := by
    intro q
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Ω[R]
    · exact hχcd.contDiffAt.mul ((hcoef q).1.contDiffAt (hΩ.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero q z (hout z hz))
  have hdsupp : ∀ q, ∀ z : ST, r₂ ≤ ‖z.2‖ → d q z = 0 := by
    intro q z hz
    have h : f z.2 = 0 := hfr _ (by linarith)
    simp only [hd, hχ, h, zero_mul]
  have hdb : ∀ q, ∀ j ≤ (44 : ℕ), ∀ z, ‖iteratedFDeriv ℝ j (d q) z‖ ≤ η := by
    intro q j hj z
    by_cases hz : z ∈ Ω[R]
    · have hj' : (j : WithTop ℕ∞) ≤ ((44 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
      have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (f := χ) (g := D q) (s := Ω[R])
        (x := z) (n := j) (N := ((44 : ℕ) : WithTop ℕ∞)) hχcd.contDiffOn (hcoef q).1
        hΩ.uniqueDiffOn hz hj'
      rw [iteratedFDerivWithin_of_isOpen j hΩ hz] at h
      refine h.trans ?_
      calc (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i χ (Ω[R]) z‖ *
              ‖iteratedFDerivWithin ℝ (j - i) (D q) (Ω[R]) z‖)
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Mχ * η') := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [iteratedFDerivWithin_of_isOpen i hΩ hz,
              iteratedFDerivWithin_of_isOpen (j - i) hΩ hz, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hχb i (hi'.trans hj) z)
              ((hcoef q).2 (j - i) ((Nat.sub_le _ _).trans hj) z hz) (norm_nonneg _) hMχ0)
              (Nat.cast_nonneg _)
        _ = 2 ^ j * (Mχ * η') := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ 2 ^ 44 * ((Mχ + 1) * η') := by
            gcongr
            · norm_num
            · linarith
        _ = η := by
            rw [hη']
            field_simp
    · rw [((hzero q z (hout z hz)).iteratedFDeriv ℝ j).eq_of_nhds]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [norm_iteratedFDeriv_zero, norm_zero]; exact hη.le
      · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj0), Pi.zero_apply, norm_zero]
        exact hη.le
  have hsolve := hest d hdcd hdsupp hdb
  have hsubR : Metric.ball (0 : Space) b ⊆ Metric.ball (0 : Space) R :=
    Metric.ball_subset_ball hbR
  have hsub : Metric.ball (0 : Space) r₁ ⊆ Metric.ball (0 : Space) b :=
    Metric.ball_subset_ball h1b
  have hdbound : ∀ q, ∃ M', ∀ z, ‖d q z‖ ≤ M' := fun q ↦
    ⟨η, fun z ↦ by simpa using hdb q 0 (Nat.zero_le _) z⟩
  let F₁ := timeLineOutwardRestrictJet hsubR F
  have hF₁ : ∀ (a a' : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor a' i →
      AcousticSegmentIBP (Ω[b]) i (F₁ a) (F₁ a') :=
    fun a a' i hab ↦ acousticSegmentIBP_timeLineOutwardRestrictJet
      Metric.isOpen_ball.measurableSet hsubR F (hF a a' i hab)
  obtain ⟨u, hu, hueq, hunorm⟩ := exists_timeLineOutwardInterior_solution_of_tubeSolve
    hv hirr he hC A hA d (fun q ↦ (hdcd q).continuous) hdbound hsolve F₁ hF₁
  let U := timeLineOutwardRestrictJet hsub u
  have hΩsub : Ω[r₁] ⊆ Ω[b] := prod_mono Subset.rfl hsub
  have hle : volume.restrict (Ω[r₁]) ≤ volume.restrict (Ω[b]) :=
    Measure.restrict_mono_set _ hΩsub
  refine ⟨U, fun a a' i hab ↦ acousticSegmentIBP_timeLineOutwardRestrictJet
    Metric.isOpen_ball.measurableSet hsub u (hu a a' i hab), ?_, ?_⟩
  · have hall : ∀ᵐ z ∂volume.restrict (Ω[r₁]), ∀ q : Q,
        U (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
          u (acousticTubeJetMultiIndex (k := 41) (by decide) q) z :=
      ae_all_iff.mpr fun q ↦ timeLineOutwardRestrictJet_apply_ae hsub u _
    have hF₁ae : (F₁ (AcousticMultiIndex.zero 40) : ST → ℝ)
        =ᵐ[volume.restrict (Ω[b])] F (AcousticMultiIndex.zero 40) :=
      timeLineOutwardRestrictJet_apply_ae hsubR F _
    filter_upwards [hall, ae_mono hle hueq, ae_mono hle hF₁ae,
      ae_restrict_mem (MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet)]
      with z hz hz' hzF hzm
    rw [← hzF, ← hz']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hz q]
    congr 1
    have hχ1 : χ z = 1 :=
      f.one_of_mem_closedBall (Metric.ball_subset_closedBall hzm.2)
    simp only [hd, hD, hχ1, one_mul, hAeq q z hzm]
    ring
  · exact ((norm_timeLineOutwardRestrictJet_le hsub u).trans hunorm).trans
      (mul_le_mul_of_nonneg_left (norm_timeLineOutwardRestrictJet_le hsubR F) hC)

/-- Theorem 3(ii): uniform bounds through order `48` for the undamped reference profile, from the
`C⁴⁸` limit of the base family and the periodicity in Group (A) at small positive damping. -/
theorem exists_timeLineOutwardInterior_baseZero_bounds {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε : ℝ} {base : ℝ → Slow → ℝ}
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ)) :
    ∃ M : ℝ, ∀ j ≤ (48 : ℕ), ∀ z ∈ Ω[conditionalBlowupRadius R],
      ‖iteratedFDeriv ℝ j (fun z : ST ↦ base 0 (z.1 • rate, z.2)) z‖ ≤ M := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  obtain ⟨hb0, hconv⟩ := hlim
  obtain ⟨δ₀, hδ₀, hcl⟩ := hconv 1 one_pos
  set δ : ℝ := min δ₁ δ₀
  have hδpos : 0 < δ := lt_min hδ₁ hδ₀
  obtain ⟨hbδ, hclose⟩ := hcl δ ⟨hδpos, min_le_right _ _⟩
  obtain ⟨hL₁, hL₂, -, -, -, -, hper, -, -⟩ := hin δ ⟨hδpos, min_le_left _ _⟩
  have h₁ : Function.Periodic (base δ) (((L₁, 0) : Angles), (0 : Space)) := hper _ (by simp)
  have h₂ : Function.Periodic (base δ) (((0, L₂) : Angles), (0 : Space)) := hper _ (by simp)
  set ψ : ST → ℝ := fun z ↦ base 0 (z.1 • rate, z.2) with hψdef
  set ψδ : ST → ℝ := fun z ↦ base δ (z.1 • rate, z.2) with hψδdef
  have hψ : ContDiff ℝ (48 : ℕ) ψ := contDiff_graphJoinBaseFamily_reference hb0
  have hψδ : ContDiff ℝ (48 : ℕ) ψδ := contDiff_graphJoinBaseFamily_reference hbδ
  have hbd : ∀ j : ℕ, ∃ Mj, 0 ≤ Mj ∧ (j ≤ 48 → ∀ z : ST,
      ‖z.2‖ ≤ conditionalBlowupRadius R → ‖iteratedFDeriv ℝ j ψδ z‖ ≤ Mj) := by
    intro j
    by_cases hj : j ≤ 48
    · obtain ⟨Mj, hM0, hM⟩ := exists_bound_iteratedFDeriv_slowOrbit hbδ hL₁ hL₂ h₁ h₂ rate
        (conditionalBlowupRadius R) hj
      exact ⟨Mj, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun h ↦ (hj h).elim⟩
  choose Mj hMj0 hMj using hbd
  refine ⟨(∑ j ∈ Finset.range 49, Mj j) + 1, fun j hj z hz ↦ ?_⟩
  have hΩ : IsOpen (Ω[conditionalBlowupRadius R]) := isOpen_univ.prod Metric.isOpen_ball
  have hy : ‖z.2‖ ≤ conditionalBlowupRadius R := by
    have h : ‖z.2‖ < conditionalBlowupRadius R := by simpa using hz.2
    exact h.le
  have hd : ‖iteratedFDeriv ℝ j (ψδ - ψ) z‖ ≤ 1 := by
    rw [← iteratedFDerivWithin_of_isOpen j hΩ hz]
    exact hclose j hj z hz
  have hj' : (j : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
  have hsplit : iteratedFDeriv ℝ j ψ z =
      iteratedFDeriv ℝ j ψδ z - iteratedFDeriv ℝ j (ψδ - ψ) z := by
    rw [iteratedFDeriv_sub_apply ((hψδ.of_le hj').contDiffAt) ((hψ.of_le hj').contDiffAt)]
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ((hMj j hj z hy).trans ?_) hd)
  exact Finset.single_le_sum (f := Mj) (fun i _ ↦ hMj0 i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Theorem 3(ii), interior step for the undamped reference profile of the base family. -/
theorem timeLineOutwardInteriorSolve_baseZero_of_extension {p : ℕ} {rate : Angles}
    {L₁ L₂ R ε r₁ : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R) (hr₁ : 0 < r₁)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    (α : ℝ)
    (hext : TimeLineOutwardInteriorExtension v e α r₁ (conditionalBlowupRadius R)
      (fun z ↦ base 0 (z.1 • rate, z.2))) :
    TimeLineOutwardInteriorSolve α r₁ (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨M, hM⟩ := exists_timeLineOutwardInterior_baseZero_bounds hlim hbase
  obtain ⟨P₁, P₂, m₂, hm₂, hψ, hb⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  exact timeLineOutwardInteriorSolve_of_extension hv hirr he hr₁ (by norm_num : (0 : ℝ) < 1 / 4)
    hm₂ hψ.contDiffOn hM (fun z hz ↦ (hb z hz).2.2.1)
    (fun z hz ↦ by
      rw [unitAcousticMassSq_eq, graphWaveTrace_unitVelocity_sq]
      exact (hb z hz).2.2.2.trans (le_abs_self _))
    hext

end NLW
