module

public import NLW.Acoustic.TimeLineOutwardContForward
public import NLW.Acoustic.TimeLineClosePerturbed
public import NLW.Acoustic.TimeLineCloseProfileBounds
import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Tactic.FunProp

/-! # Derivative bounds of the time-line coefficients

Theorem 3(ii): the time and space derivatives of the coefficients through the required orders are
bounded uniformly on the whole time line. The coefficients of the time-line operator depend smoothly
on the spatial point and on the first and second derivatives of the graph, so for graphs close in
`C⁴⁸` to a nondegenerate profile with bounded derivatives they are bounded with their derivatives
through order 40, uniformly on the cylinder.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

private def timeLineOutwardContFirst : (ST →L[ℝ] ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection i)

private def timeLineOutwardContSecond :
    (ST →L[ℝ] (Fin 4 → ℝ)) →L[ℝ] (Fin 4 → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) (spacetimeBasisDirection i)

/-- The first derivatives of a graph as a function of the point. -/
private def timeLineOutwardContGradient (f : ST → ℝ) (z : ST) : Fin 4 → ℝ :=
  timeLineOutwardContFirst (fderiv ℝ f z)

private def timeLineOutwardContPoint : ST →L[ℝ] UnitJet :=
  (ContinuousLinearMap.inl ℝ Space _).comp (ContinuousLinearMap.snd ℝ ℝ Space)

private def timeLineOutwardContSlot₁ : (ST →L[ℝ] ℝ) →L[ℝ] UnitJet :=
  (ContinuousLinearMap.inr ℝ Space _).comp
    ((ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) _).comp timeLineOutwardContFirst)

private def timeLineOutwardContEmbed₂ : (Fin 4 → Fin 4 → ℝ) →L[ℝ] UnitJet :=
  (ContinuousLinearMap.inr ℝ Space _).comp (ContinuousLinearMap.inr ℝ (Fin 4 → ℝ) _)

/-- The scale-free jet written through the first and second derivatives. -/
private def timeLineOutwardContJet (f : ST → ℝ) (z : ST) : UnitJet :=
  timeLineOutwardContPoint z + timeLineOutwardContSlot₁ (fderiv ℝ f z) +
    timeLineOutwardContEmbed₂ (timeLineOutwardContSecond (fderiv ℝ (timeLineOutwardContGradient f) z))

private theorem timeLineUnitJet_eq_outwardContJet (δ : ℝ) {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ 2 f z) :
    timeLineUnitJet δ f z = timeLineOutwardContJet f z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right_succ (n := 1)).differentiableAt_one
  have h : timeLineOutwardContJet f z = (z.2, timeLineOutwardContFirst (fderiv ℝ f z),
      timeLineOutwardContSecond (fderiv ℝ (timeLineOutwardContGradient f) z)) := by
    simp [timeLineOutwardContJet, timeLineOutwardContPoint, timeLineOutwardContSlot₁,
      timeLineOutwardContEmbed₂]
  rw [h]
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · change (trialDegreeJet δ (fun i ↦ Prod.fst (spacetimeBasisDirection i))
      trialChartDirection 0 f z).2.1 i = fderiv ℝ f z (spacetimeBasisDirection i)
    exact trialDegreeJet_zero_fst_eq_fderiv δ f z i
  · change (trialDegreeJet δ (fun i ↦ Prod.fst (spacetimeBasisDirection i))
      trialChartDirection 0 f z).2.2 i j =
      fderiv ℝ (timeLineOutwardContGradient f) z (spacetimeBasisDirection i) j
    have hG : fderiv ℝ (timeLineOutwardContGradient f) z =
        timeLineOutwardContFirst.comp (fderiv ℝ (fderiv ℝ f) z) :=
      (timeLineOutwardContFirst.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    rw [trialDegreeJet_zero_snd_eq_fderiv,
      fderiv_clm_apply hd (differentiableAt_const _), hG]
    simp [timeLineOutwardContFirst]

private theorem contDiffAt_outwardCont_derivatives {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ (48 : ℕ) f z) :
    ContDiffAt ℝ (41 : ℕ) (fderiv ℝ f) z ∧
      ContDiffAt ℝ (41 : ℕ) (fderiv ℝ (timeLineOutwardContGradient f)) z := by
  have h1 : ContDiffAt ℝ (47 : ℕ) (fderiv ℝ f) z :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  have hG : ContDiffAt ℝ (47 : ℕ) (timeLineOutwardContGradient f) z :=
    timeLineOutwardContFirst.contDiff.contDiffAt.comp z h1
  have h2 : ContDiffAt ℝ (46 : ℕ) (fderiv ℝ (timeLineOutwardContGradient f)) z :=
    hG.fderiv_right (by exact_mod_cast le_rfl)
  exact ⟨h1.of_le (by exact_mod_cast (show 41 ≤ 47 by omega)),
    h2.of_le (by exact_mod_cast (show 41 ≤ 46 by omega))⟩

private theorem contDiffAt_outwardContJet {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ (48 : ℕ) f z) :
    ContDiffAt ℝ (41 : ℕ) (timeLineOutwardContJet f) z := by
  obtain ⟨h1, h2⟩ := contDiffAt_outwardCont_derivatives hf
  exact (timeLineOutwardContPoint.contDiff.contDiffAt.add
    (timeLineOutwardContSlot₁.contDiff.contDiffAt.comp z h1)).add
    (timeLineOutwardContEmbed₂.contDiff.contDiffAt.comp z
      (timeLineOutwardContSecond.contDiff.contDiffAt.comp z h2))

private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (z : E)
    {j : ℕ} (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j L z‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h : fderiv ℝ L = fun _ ↦ L := funext fun w ↦ L.fderiv
  rw [← norm_iteratedFDeriv_fderiv, h]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hj0), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- The derivatives of the scale-free jet are bounded by the derivatives of
the graph two orders higher. -/
private theorem norm_iteratedFDeriv_outwardContJet_le {f : ST → ℝ} {z : ST}
    (hf : ContDiffAt ℝ (48 : ℕ) f z) {P : ℝ}
    (hP : ∀ j, 1 ≤ j → j ≤ 43 → ‖iteratedFDeriv ℝ j f z‖ ≤ P) {j : ℕ} (hj : 1 ≤ j)
    (hj' : j ≤ 41) :
    ‖iteratedFDeriv ℝ j (timeLineOutwardContJet f) z‖ ≤
      ‖timeLineOutwardContPoint‖ + ‖timeLineOutwardContSlot₁‖ * P +
        ‖timeLineOutwardContEmbed₂‖ *
          (‖timeLineOutwardContSecond‖ * (‖timeLineOutwardContFirst‖ * P)) := by
  obtain ⟨h1, h2⟩ := contDiffAt_outwardCont_derivatives hf
  have hjc : (j : WithTop ℕ∞) ≤ ((41 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj'
  have h1' : ContDiffAt ℝ j (fderiv ℝ f) z := h1.of_le hjc
  have h2' : ContDiffAt ℝ j (fderiv ℝ (timeLineOutwardContGradient f)) z := h2.of_le hjc
  have hE : ContDiffAt ℝ j timeLineOutwardContPoint z :=
    timeLineOutwardContPoint.contDiff.contDiffAt
  have hA : ContDiffAt ℝ j (timeLineOutwardContSlot₁ ∘ fderiv ℝ f) z :=
    timeLineOutwardContSlot₁.contDiff.contDiffAt.comp z h1'
  have hB₀ : ContDiffAt ℝ j (timeLineOutwardContSecond ∘ fderiv ℝ (timeLineOutwardContGradient f)) z :=
    timeLineOutwardContSecond.contDiff.contDiffAt.comp z h2'
  have hB : ContDiffAt ℝ j
      (timeLineOutwardContEmbed₂ ∘ (timeLineOutwardContSecond ∘ fderiv ℝ (timeLineOutwardContGradient f))) z :=
    timeLineOutwardContEmbed₂.contDiff.contDiffAt.comp z hB₀
  have hsum : timeLineOutwardContJet f = (⇑timeLineOutwardContPoint +
      (timeLineOutwardContSlot₁ ∘ fderiv ℝ f)) +
      (timeLineOutwardContEmbed₂ ∘ (timeLineOutwardContSecond ∘ fderiv ℝ (timeLineOutwardContGradient f))) :=
    rfl
  have hEA : ContDiffAt ℝ j
      (⇑timeLineOutwardContPoint + (timeLineOutwardContSlot₁ ∘ fderiv ℝ f)) z := hE.add hA
  rw [hsum, iteratedFDeriv_add_apply hEA hB, iteratedFDeriv_add_apply hE hA]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact norm_iteratedFDeriv_clm_le _ z hj
  · refine (timeLineOutwardContSlot₁.norm_iteratedFDeriv_comp_left h1' le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_iteratedFDeriv_fderiv]
    exact hP _ (by omega) (by omega)
  · refine (timeLineOutwardContEmbed₂.norm_iteratedFDeriv_comp_left hB₀ le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (timeLineOutwardContSecond.norm_iteratedFDeriv_comp_left h2' le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_iteratedFDeriv_fderiv]
    have h47 : ContDiffAt ℝ (47 : ℕ) (fderiv ℝ f) z :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have h3 : ContDiffAt ℝ (j + 1 : ℕ) (fderiv ℝ f) z :=
      h47.of_le (by exact_mod_cast (show j + 1 ≤ 47 by omega))
    refine (timeLineOutwardContFirst.norm_iteratedFDeriv_comp_left h3 le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_iteratedFDeriv_fderiv]
    exact hP _ (by omega) (by omega)

private theorem continuous_timeLineOutwardContDirection (q : Q) :
    Continuous fun γ : ℝ ↦ timeLineUnitDirection γ q := by
  rcases q with _ | k | ⟨k, l⟩
  all_goals
    refine continuous_const.prodMk (Continuous.prodMk ?_ ?_)
    all_goals
      simp only [shiftedAcousticTubeJetBasis]
      refine continuous_pi fun i ↦ ?_
      try refine continuous_pi fun j ↦ ?_
      fun_prop

private theorem exists_bound_timeLineOutwardContDirection :
    ∃ W ≥ (0 : ℝ), ∀ q : Q, ∀ γ : ℝ, |γ| ≤ 1 → ‖timeLineUnitDirection γ q‖ ≤ W := by
  have h (q : Q) : ∃ W, ∀ γ ∈ Icc (-1 : ℝ) 1, ‖timeLineUnitDirection γ q‖ ≤ W :=
    isCompact_Icc.exists_bound_of_continuousOn
      (continuous_timeLineOutwardContDirection q).continuousOn
  choose W hW using h
  refine ⟨∑ q, |W q|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun q γ hγ ↦ ?_⟩
  refine (hW q γ (abs_le.mp hγ)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun q : Q ↦ |W q|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ q)

/-- The compact set of nondegenerate scale-free jets. -/
private theorem isCompact_timeLineOutwardContJets (R P m₁ m₂ : ℝ) (hm₁ : 0 < m₁) :
    IsCompact {x : UnitJet | (x.1 ∈ Metric.closedBall (0 : Space) R ∧
      x.2.1 ∈ Metric.closedBall (0 : Fin 4 → ℝ) P ∧
      x.2.2 ∈ Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) P) ∧
      m₁ ≤ |1 + x.2.1 0| ∧ m₂ ≤ |unitAcousticMassSq (x.1, x.2.1)|} := by
  set K₁ : Set UnitJet :=
    (Metric.closedBall (0 : Space) R ×ˢ
      Metric.closedBall (0 : Fin 4 → ℝ) P ×ˢ
      Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) P) ∩ {x | m₁ ≤ |1 + x.2.1 0|} with hK₁
  have hK₁c : IsCompact K₁ :=
    ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right
      (isClosed_le continuous_const (continuous_abs.comp (continuous_const.add
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))))
  have hne : ∀ x ∈ K₁, 1 + x.2.1 0 ≠ 0 := by
    intro x hx h0
    have h : m₁ ≤ |1 + x.2.1 0| := hx.2
    rw [h0, abs_zero] at h
    linarith
  have hmc : ContinuousOn (fun x : UnitJet ↦ unitAcousticMassSq (x.1, x.2.1)) K₁ := fun x hx ↦
    ((continuousAt_unitAcousticMassSq (yp := (x.1, x.2.1)) (hne x hx)).comp
      (f := fun y : UnitJet ↦ (y.1, y.2.1))
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt).continuousWithinAt
  have h := hK₁c.of_isClosed_subset
    (hmc.preimage_isClosed_of_isClosed hK₁c.isClosed
      (isClosed_le continuous_const continuous_abs : IsClosed {y : ℝ | m₂ ≤ |y|}))
    inter_subset_left
  convert h using 1
  ext x
  simp only [hK₁, mem_inter_iff, mem_prod, mem_preimage, mem_ofPred_eq]
  tauto

/-- Theorem 3(ii): the coefficients of the time-line operator of graphs close in `C⁴⁸` to a
nondegenerate profile with bounded derivatives have bounded derivatives through order 40, uniformly
on the cylinder. -/
theorem timeLineOutwardContCoefficientBounds_of_profile {α R δmax P m₁ m₂ : ℝ}
    (hδ : 0 < δmax) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {profile : ℝ → ST → ℝ}
    (hreg : ∀ δ ∈ Icc 0 δmax, ContDiffOn ℝ (48 : ℕ) (profile δ) (Ω[R]))
    (hbd : ∀ δ ∈ Icc 0 δmax, ∀ j, 1 ≤ j → j ≤ 43 → ∀ z ∈ Ω[R],
      ‖iteratedFDeriv ℝ j (profile δ) z‖ ≤ P)
    (hslope : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₁ ≤ |1 + fderiv ℝ (profile δ) z (spacetimeBasisDirection 0)|)
    (hmass : ∀ δ ∈ Icc 0 δmax, ∀ z ∈ Ω[R],
      m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ (profile δ) z (spacetimeBasisDirection i))|) :
    TimeLineOutwardContCoefficientBounds α R profile := by
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have h2le : ((2 : ℕ) : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show 2 ≤ 48 by norm_num)
  obtain ⟨ε₀, hε₀, hper⟩ := exists_eps_perturbed_timeLine_coefficient_bounds
    (α := α) (R := R) (δmax := δmax) (γmax := 1) (profile := profile) (P₁ := P) (P₂ := P)
    hm₁ hm₂ (fun δ hδ' ↦ (hreg δ hδ').of_le h2le)
    (fun δ hδ' z hz ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact hbd δ hδ' 1 le_rfl (by norm_num) z hz)
    (fun δ hδ' z hz ↦ hbd δ hδ' 2 (by norm_num) (by norm_num) z hz) hslope hmass
  obtain ⟨W, hW0, hW⟩ := exists_bound_timeLineOutwardContDirection
  -- the outer map and its derivative bounds on the compact set of jets
  set Φ : UnitJet → ℝ := unitAcousticJetMap α 0 with hΦ
  set t : Set UnitJet := {x | AnalyticAt ℝ Φ x} with ht
  have hto : IsOpen t := isOpen_analyticAt ℝ Φ
  set g := fderiv ℝ Φ with hg
  have hgat : ∀ x ∈ t, ContDiffAt ℝ (41 : ℕ) g x := fun x hx ↦
    (AnalyticAt.fderiv hx).contDiffAt
  have hgon : ContDiffOn ℝ (41 : ℕ) g t := fun x hx ↦ (hgat x hx).contDiffWithinAt
  set K : Set UnitJet := {x | (x.1 ∈ Metric.closedBall (0 : Space) R ∧
      x.2.1 ∈ Metric.closedBall (0 : Fin 4 → ℝ) (P + 1) ∧
      x.2.2 ∈ Metric.closedBall (0 : Fin 4 → Fin 4 → ℝ) (P + 1)) ∧
      m₁ / 2 ≤ |1 + x.2.1 0| ∧ m₂ / 2 ≤ |unitAcousticMassSq (x.1, x.2.1)|} with hK
  have hKc : IsCompact K := isCompact_timeLineOutwardContJets R (P + 1) (m₁ / 2) (m₂ / 2)
    (by positivity)
  have hKt : K ⊆ t := by
    intro x hx
    refine analyticAt_unitAcousticJetMap α 0 (fun h0 ↦ ?_) (fun h0 ↦ ?_)
    · have h := hx.2.1
      rw [h0, abs_zero] at h
      linarith
    · have h := hx.2.2
      rw [h0, abs_zero] at h
      linarith
  have hgb : ∀ i : ℕ, ∃ C, i ≤ 40 → ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ C := by
    intro i
    by_cases hi : i ≤ 40
    · have hc : ContinuousOn (iteratedFDeriv ℝ i g) K := fun x hx ↦
        (((hgat x (hKt hx)).iteratedFDeriv_right (i := i) (m := 0)
          (by exact_mod_cast (show 0 + i ≤ 41 by omega))).continuousAt).continuousWithinAt
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Cg hCg using hgb
  set CG : ℝ := ∑ i ∈ Finset.range 41, |Cg i| with hCG
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCGb : ∀ i ≤ 40, ∀ x ∈ K, ‖iteratedFDeriv ℝ i g x‖ ≤ CG := fun i hi x hx ↦
    (hCg i hi x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i : ℕ ↦ |Cg i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (by omega))))
  set D : ℝ := max 1 (‖timeLineOutwardContPoint‖ + ‖timeLineOutwardContSlot₁‖ * (P + 1) +
    ‖timeLineOutwardContEmbed₂‖ *
      (‖timeLineOutwardContSecond‖ * (‖timeLineOutwardContFirst‖ * (P + 1)))) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  refine ⟨δmax, hδ, 1, one_pos, min (ε₀ / 2) 1, lt_min (by positivity) one_pos,
    W * ((40 : ℕ).factorial * CG * D ^ 40), by positivity, ?_⟩
  intro δ hδ' γ hγ ψ hψ hclose q
  have hεb : min (ε₀ / 2) 1 ∈ Ioo 0 ε₀ :=
    ⟨lt_min (by positivity) one_pos, (min_le_left _ _).trans_lt (by linarith)⟩
  have hnd := (hper _ hεb δ hδ' γ hγ ψ hψ hclose).2.2.2.2.2
  have hψat : ∀ z ∈ Ω[R], ContDiffAt ℝ (48 : ℕ) ψ z := fun z hz ↦
    hψ.contDiffAt (hΩ.mem_nhds hz)
  have hψd : ∀ j, 1 ≤ j → j ≤ 43 → ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j ψ z‖ ≤ P + 1 := by
    intro j hj1 hj z hz
    have hj48 : ((j : ℕ) : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show j ≤ 48 by omega)
    have hdiff := (hclose j (by omega) z hz).trans (min_le_right _ _)
    have hp : ContDiffAt ℝ j (-profile δ) z :=
      (((hreg δ hδ').contDiffAt (hΩ.mem_nhds hz)).of_le hj48).neg
    rw [iteratedFDerivWithin_of_isOpen j hΩ hz, sub_eq_add_neg,
      iteratedFDeriv_add_apply ((hψat z hz).of_le hj48) hp,
      iteratedFDeriv_neg_apply, ← sub_eq_add_neg] at hdiff
    have h := norm_le_norm_sub_add (iteratedFDeriv ℝ j ψ z) (iteratedFDeriv ℝ j (profile δ) z)
    linarith [hbd δ hδ' j hj1 hj z hz]
  have hjet : ∀ z ∈ Ω[R], timeLineUnitJet δ ψ z = timeLineOutwardContJet ψ z := fun z hz ↦
    timeLineUnitJet_eq_outwardContJet δ ((hψat z hz).of_le h2le)
  have hmem : ∀ z ∈ Ω[R], timeLineOutwardContJet ψ z ∈ K := by
    intro z hz
    have h1 : ‖fderiv ℝ ψ z‖ ≤ P + 1 := by
      rw [← norm_iteratedFDeriv_one]; exact hψd 1 le_rfl (by norm_num) z hz
    have h2 : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ P + 1 := hψd 2 (by norm_num) (by norm_num) z hz
    rw [← hjet z hz]
    exact ⟨⟨Metric.ball_subset_closedBall hz.2,
      mem_closedBall_zero_iff.mpr ((norm_trialDegreeJet_fst_le δ ψ z).trans h1),
      mem_closedBall_zero_iff.mpr
        ((norm_trialDegreeJet_snd_le δ ((hψat z hz).of_le h2le)).trans h2)⟩,
      (hnd z hz).1, (hnd z hz).2⟩
  have hJon : ContDiffOn ℝ (41 : ℕ) (timeLineOutwardContJet ψ) (Ω[R]) := fun z hz ↦
    (contDiffAt_outwardContJet (hψat z hz)).contDiffWithinAt
  have hJt : MapsTo (timeLineOutwardContJet ψ) (Ω[R]) t := fun z hz ↦ hKt (hmem z hz)
  set h := g ∘ timeLineOutwardContJet ψ with hh
  have hhon : ContDiffOn ℝ (41 : ℕ) h (Ω[R]) := hgon.comp hJon hJt
  set w := timeLineUnitDirection γ q with hw
  set A : (UnitJet →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w with hA
  have hAn : ‖A‖ ≤ W := by
    refine ContinuousLinearMap.opNorm_le_bound _ hW0 fun L ↦ ?_
    refine (L.le_opNorm w).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hW q γ hγ) (norm_nonneg _)
  have heq : EqOn (graphTrialTimeLineCoefficient α δ γ ψ q) (A ∘ h) (Ω[R]) := by
    intro z hz
    have hs : 1 + (trialDegreeJet δ (fun i ↦ Prod.fst (spacetimeBasisDirection i))
        trialChartDirection 0 ψ z).2.1 0 ≠ 0 := by
      intro h0
      have h' := (hnd z hz).1
      rw [h0, abs_zero] at h'
      linarith
    have hm : unitAcousticMassSq (z.2, (trialDegreeJet δ
        (fun i ↦ Prod.fst (spacetimeBasisDirection i)) trialChartDirection 0 ψ z).2.1) ≠ 0 := by
      intro h0
      have h' := (hnd z hz).2
      rw [h0, abs_zero] at h'
      linarith
    have hshift : unitAcousticJetMap α δ = fun y ↦ Φ y + (1 + 2 * α) * δ := by
      funext y
      simp only [hΦ, unitAcousticJetMap, mul_zero, add_zero]
    rw [graphTrialTimeLineCoefficient_eq_unit α δ γ ψ q z hs hm, hshift, fderiv_add_const,
      hjet z hz]
    rfl
  refine ⟨(A.contDiff.comp_contDiffOn hhon).congr heq, fun j hj z hz ↦ ?_⟩
  have hev : graphTrialTimeLineCoefficient α δ γ ψ q =ᶠ[𝓝 z] A ∘ h :=
    eventually_of_mem (hΩ.mem_nhds hz) heq
  have hjc : ((j : ℕ) : WithTop ℕ∞) ≤ ((41 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show j ≤ 41 by omega)
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  refine (A.norm_iteratedFDeriv_comp_left (hhon.contDiffAt (hΩ.mem_nhds hz)) hjc).trans ?_
  have hcomp : ‖iteratedFDeriv ℝ j h z‖ ≤ j.factorial * CG * D ^ j := by
    rw [← iteratedFDerivWithin_of_isOpen j hΩ hz]
    refine norm_iteratedFDerivWithin_comp_le hgon hJon hjc hto.uniqueDiffOn hΩ.uniqueDiffOn
      hJt hz (fun i hi ↦ ?_) (fun i hi1 hi ↦ ?_)
    · rw [iteratedFDerivWithin_of_isOpen i hto (hJt hz)]
      exact hCGb i (hi.trans hj) _ (hmem z hz)
    · rw [iteratedFDerivWithin_of_isOpen i hΩ hz]
      refine (norm_iteratedFDeriv_outwardContJet_le (hψat z hz)
        (fun n hn hn' ↦ hψd n hn hn' z hz) hi1 (by omega)).trans ?_
      exact (le_max_right _ _).trans (le_self_pow₀ hD1 (by omega))
  have hmono : (j.factorial : ℝ) * CG * D ^ j ≤ (40 : ℕ).factorial * CG * D ^ 40 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hCG0) (pow_le_pow_right₀ hD1 hj)
      (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le hj
  exact mul_le_mul hAn (hcomp.trans hmono) (norm_nonneg _) hW0

/-- Theorem 3(ii): the coefficient bounds hold at the undamped reference profile of the base family.
-/
theorem timeLineOutwardContCoefficientBounds_baseZero {p : ℕ} {rate : ℝ × ℝ}
    {L₁ L₂ R ε α : ℝ} {base : ℝ → (ℝ × ℝ) × Space → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ)) :
    TimeLineOutwardContCoefficientBounds α (conditionalBlowupRadius R)
      (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  obtain ⟨P₁, P₂, m₂, hm₂, hreg, hb⟩ := exists_baseZero_timeLine_profile_bounds hR hlim hbase
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  obtain ⟨hb0, hconv⟩ := hlim
  obtain ⟨δ₀, hδ₀, hcl⟩ := hconv 1 one_pos
  set δ : ℝ := min δ₁ δ₀ with hδdef
  have hδpos : 0 < δ := lt_min hδ₁ hδ₀
  obtain ⟨hbδ, hclose⟩ := hcl δ ⟨hδpos, min_le_right _ _⟩
  obtain ⟨hL₁, hL₂, -, -, -, -, hper, -, -⟩ := hin δ ⟨hδpos, min_le_left _ _⟩
  have h₁ : Function.Periodic (base δ) (((L₁, 0) : ℝ × ℝ), (0 : Space)) := hper _ (by simp)
  have h₂ : Function.Periodic (base δ) (((0, L₂) : ℝ × ℝ), (0 : Space)) := hper _ (by simp)
  set ψ : ST → ℝ := fun z ↦ base 0 (z.1 • rate, z.2) with hψdef
  set ψδ : ST → ℝ := fun z ↦ base δ (z.1 • rate, z.2) with hψδdef
  have hψδ : ContDiff ℝ (48 : ℕ) ψδ := contDiff_graphJoinBaseFamily_reference hbδ
  have hbj : ∀ j : ℕ, ∃ M, j ≤ 43 → ∀ z ∈ Ω[conditionalBlowupRadius R],
      ‖iteratedFDeriv ℝ j ψδ z‖ ≤ M := by
    intro j
    by_cases hj : j ≤ 43
    · obtain ⟨M, -, hM⟩ := exists_bound_iteratedFDeriv_slowOrbit hbδ hL₁ hL₂ h₁ h₂ rate
        (conditionalBlowupRadius R) (j := j) (by omega)
      exact ⟨M, fun _ z hz ↦ hM z (le_of_lt (mem_ball_zero_iff.mp hz.2))⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose N hN using hbj
  set P : ℝ := (∑ j ∈ Finset.range 44, |N j|) + 1 with hP
  have hΩ : IsOpen (Ω[conditionalBlowupRadius R]) := isOpen_univ.prod Metric.isOpen_ball
  have hPb : ∀ j, j ≤ 43 → ∀ z ∈ Ω[conditionalBlowupRadius R],
      ‖iteratedFDeriv ℝ j ψ z‖ ≤ P := by
    intro j hj z hz
    have hj48 : ((j : ℕ) : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show j ≤ 48 by omega)
    have hd : ‖iteratedFDeriv ℝ j (ψδ - ψ) z‖ ≤ 1 := by
      rw [← iteratedFDerivWithin_of_isOpen j hΩ hz]
      exact hclose j (by omega) z hz
    have hp : ContDiffAt ℝ j (-ψ) z := (hreg.of_le hj48).contDiffAt.neg
    rw [sub_eq_add_neg, iteratedFDeriv_add_apply (hψδ.of_le hj48).contDiffAt hp,
      iteratedFDeriv_neg_apply, ← sub_eq_add_neg, norm_sub_rev] at hd
    have h := norm_le_norm_sub_add (iteratedFDeriv ℝ j ψ z) (iteratedFDeriv ℝ j ψδ z)
    have hN' : ‖iteratedFDeriv ℝ j ψδ z‖ ≤ ∑ j ∈ Finset.range 44, |N j| :=
      (hN j hj z hz).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j : ℕ ↦ |N j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega))))
    linarith
  refine timeLineOutwardContCoefficientBounds_of_profile (δmax := 1) (P := P) (m₁ := 1 / 4)
    (m₂ := m₂) one_pos (by norm_num) hm₂ (fun _ _ ↦ hreg.contDiffOn)
    (fun _ _ j _ hj z hz ↦ hPb j hj z hz) (fun _ _ z hz ↦ (hb z hz).2.2.1) (fun _ _ z hz ↦ ?_)
  have h := (hb z hz).2.2.2
  have hmass : unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i)) =
      ((1 - ∑ j : Fin 3, z.2 j * fderiv ℝ ψ z (spacetimeBasisDirection j.succ)) ^ 2 -
          ∑ j : Fin 3, fderiv ℝ ψ z (spacetimeBasisDirection j.succ) ^ 2) /
        (1 + fderiv ℝ ψ z (spacetimeBasisDirection 0)) ^ 2 := by
    rw [unitAcousticMassSq_eq]
    exact graphWaveTrace_unitVelocity_sq _ _
  change m₂ ≤ |unitAcousticMassSq (z.2, fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i))|
  rw [hmass]
  exact h.trans (le_abs_self _)

end NLW
