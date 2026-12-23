module

public import NLW.Acoustic.PlateauZeroSheetLaw
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith

/-! # Smooth localization of the signed zero-magnitude transport tests

The two compactified scale coordinates give a polynomial localization to their
common zero set. This localization preserves uniform bounds on the carrier and
allows the fixed-probe signed radian limits to be taken before the face limit.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Ray" => ResolvedRayPhase Space

/-- A continuous test on the resolved zero-magnitude states has smooth,
uniformly bounded carrier probes converging to its zero-face localization
at every carrier point with unit direction. -/
theorem exists_smooth_graphJoinZeroMagnitude_probes {outer : ℝ} {G : Ray → ℝ}
    (hG : ContinuousOn G (graphJoinZeroMagnitudeStates outer)) :
    ∃ (q : ℕ → WeylTestAmbient → ℝ) (C : ℝ),
      (∀ J, ContDiff ℝ ∞ (q J)) ∧
      (∀ J (x : ↥(Carrier outer)), ‖q J x.val‖ ≤ C) ∧
      ∀ x : ↥(Carrier outer), ‖x.val.2.2.1‖ = 1 →
        Tendsto (fun J ↦ q J x.val) atTop
          (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator
            (fun y : ↥(Carrier outer) ↦ G (graphJoinCarrierChart y.val)) x)) := by
  let K := graphJoinZeroMagnitudeStates outer
  let G₀ : C(K, ℝ) := ⟨fun r ↦ G r, hG.domRestrict⟩
  obtain ⟨H, hH⟩ := G₀.exists_restrict_eq (isCompact_graphJoinZeroMagnitudeStates outer).isClosed
  have he (r : Ray) (hr : r ∈ K) : H r = G r := by
    exact congrArg (fun U : C(K, ℝ) ↦ U ⟨r, hr⟩) hH
  let τ (J : ℕ) : ℝ := 1 / ((J : ℝ) + 1)
  have hτpos (J : ℕ) : 0 < τ J :=
    div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg J) zero_lt_one)
  have hτle (J : ℕ) : τ J ≤ 1 :=
    (div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg J) zero_lt_one)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg J))
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP hdist _ using fun J : ℕ ↦
    H.continuous.exists_contDiff_approx ⊤ (ε := fun _ ↦ τ J)
      continuous_const (fun _ ↦ hτpos J)
  have hlim (r : Ray) : Tendsto (fun J ↦ P J r) atTop (𝓝 (H r)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun J ↦ (hdist J r).le) hτ
  let b (x : WeylTestAmbient) : ℝ := 1 - (x.2.2.2.1 + x.2.2.2.2) / 2
  have hbSmooth : ContDiff ℝ ∞ b :=
    contDiff_const.sub ((contDiff_snd.snd.snd.fst.add contDiff_snd.snd.snd.snd).div_const 2)
  have hcoords (x : ↥(Carrier outer)) :
      x.val.2.2.2.1 ∈ Icc (0 : ℝ) 1 ∧ x.val.2.2.2.2 ∈ Icc (0 : ℝ) 1 :=
    x.property.2.2.2
  have hb (x : ↥(Carrier outer)) : 0 ≤ b x.val ∧ b x.val ≤ 1 := by
    obtain ⟨⟨hu₀, hu₁⟩, ⟨hl₀, hl₁⟩⟩ := hcoords x
    change 0 ≤ 1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 ∧
      1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 ≤ 1
    exact ⟨by linarith only [hu₁, hl₁], by linarith only [hu₀, hl₀]⟩
  let q (J : ℕ) (x : WeylTestAmbient) : ℝ := b x ^ J * P J (graphJoinCarrierChart x)
  have hCarrier : IsCompact (Carrier outer) :=
    isCompact_weylPolynomialTestSet (outer + 1) (isCompact_closedBall (0 : Space) 1)
  have hComp : Continuous (fun x : WeylTestAmbient ↦ H (graphJoinCarrierChart x)) :=
    H.continuous.comp graphJoinCarrierChart.continuous
  obtain ⟨C, hC⟩ := hCarrier.exists_bound_of_continuousOn hComp.continuousOn
  refine ⟨q, C + 1, fun J ↦ (hbSmooth.pow J).mul ((hP J).comp graphJoinCarrierChart.contDiff),
    ?_, ?_⟩
  · intro J x
    let r := graphJoinCarrierChart x.val
    have hnear : ‖P J r - H r‖ ≤ 1 := by
      simpa only [dist_eq_norm] using (hdist J r).le.trans (hτle J)
    have hPJ : ‖P J r‖ ≤ C + 1 := by
      calc
        ‖P J r‖ ≤ ‖P J r - H r‖ + ‖H r‖ := by
          simpa only [sub_add_cancel] using norm_add_le (P J r - H r) (H r)
        _ ≤ 1 + C := add_le_add hnear (hC x.val x.property)
        _ = C + 1 := add_comm _ _
    change ‖b x.val ^ J * P J r‖ ≤ C + 1
    rw [norm_mul, Real.norm_eq_abs (b x.val ^ J), abs_of_nonneg (pow_nonneg (hb x).1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hb x).1 (hb x).2)).trans hPJ
  · intro x hdir
    by_cases hx : x ∈ graphJoinZeroMagnitudeFace outer
    · have hb₁ : b x.val = 1 := by
        change 1 - (x.val.2.2.2.1 + x.val.2.2.2.2) / 2 = 1
        rw [hx.1, hx.2, add_zero, zero_div, sub_zero]
      have hxK : graphJoinCarrierChart x.val ∈ K := by
        change graphJoinCarrierChart x.val ∈ graphJoinZeroMagnitudeStates outer
        rw [graphJoinCarrierChart_apply]
        exact ⟨graph_join_carrier_chart_phase_mem x, x.property.2.1,
          mem_singleton_iff.mpr hx.1, mem_sphere_zero_iff_norm.mpr hdir⟩
      rw [indicator_of_mem hx, ← he _ hxK]
      simpa only [q, hb₁, one_pow, one_mul] using hlim (graphJoinCarrierChart x.val)
    · have hsum : 0 < x.val.2.2.2.1 + x.val.2.2.2.2 := by
        obtain ⟨⟨hu, _⟩, ⟨hl, _⟩⟩ := hcoords x
        by_contra! h
        exact hx ⟨by linarith only [h, hu, hl], by linarith only [h, hu, hl]⟩
      have hb₁ : b x.val < 1 := sub_lt_self _ (div_pos hsum zero_lt_two)
      rw [indicator_of_notMem hx]
      simpa only [q, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hb x).1 hb₁).mul
          (hlim (graphJoinCarrierChart x.val))

/-- Compactness gives the absolute expansion-error bound on the retained
unit directions of the zero-magnitude face. -/
theorem exists_resolvedRayError_bound_on_graphJoinZeroMagnitudeStates
    {outer : ℝ} {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ)
    (hk : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hp : ∀ q ∈ graphJoinZeroMagnitudeStates outer, 0 < k (resolvedRayUnit q)) :
    ∃ D : ℝ, ∀ q ∈ graphJoinZeroMagnitudeStates outer, |resolvedRayError k m Ω q| ≤ D := by
  have he : ContinuousOn (resolvedRayError k m Ω) (graphJoinZeroMagnitudeStates outer) :=
    fun q hq ↦ (contDiffAt_resolved_rayError (n := 1) Ω (hk q hq) (hm q hq)
      (hp q hq)).continuousAt.continuousWithinAt
  have hK := isCompact_graphJoinZeroMagnitudeStates outer
  simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn he

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Step 3 of the proof of Lemma 8.11, at `k = 0`. For the actual signed radian pairings, the inner
limits of the smooth localized transport probes converge to the resolved zero-magnitude sheet
integral in the outer limit. -/
theorem exists_zeroMagnitudeSheet_transport_probe_limits
    {c : ℝ} (hc : 0 < c)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, c * ‖x‖ ^ 2 ≤ ⟪x, Bcomp (p, y) x⟫_ℝ)
    (hB : ContDiff ℝ ∞ Bcomp)
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {w : ℝ}
    (hk : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ graphJoinZeroMagnitudeStates outer, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hp : ∀ q ∈ graphJoinZeroMagnitudeStates outer, 0 < k (resolvedRayUnit q))
    (s : Bool) (f : Ray → ℝ) (hf : ContDiff ℝ ∞ f) :
    let X n := (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n)))
      (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).1
    let Y n := (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ
      (S.k (S.σ n)) (S.v (S.σ n))).2
    let phase n := graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n))
    let H n := carrierScale (S.k (S.σ n)) δ
    let N n t := max 1 (Real.log (1 / H n t))
    let χ := graphSourceCutoff houter (lt_add_one outer)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let sheet n := fun x ↦ if s then highSignPlus (X n x) (Y n x) else highSignMinus (X n x) (Y n x)
    let μ := if s then S.μPlus else S.μMinus
    let σ := if s then w else -w
    let G (r : Ray) := fderiv ℝ f r (resolvedRayVelocity k m Ω δ r σ) +
      ((2 * S.cStar + resolvedRayError k m Ω r) * σ) * f r
    (∀ n, Measurable (X n) ∧ MemLp (X n) 2 ((volume : Measure ℝ).prod volume)) →
    (∀ n, Measurable (Y n) ∧ MemLp (Y n) 2 ((volume : Measure ℝ).prod volume)) →
    ∃ (q : ℕ → WeylTestAmbient → ℝ) (C : ℝ),
      (∀ J, ContDiff ℝ ∞ (q J)) ∧
      (∀ J (x : ↥(Carrier outer)), ‖q J x.val‖ ≤ C) ∧
      (∀ J, Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ (q J)
        (phase n) (H n) (N n) (sheet n)) atTop
        (𝓝 (∫ x : ↥(Carrier outer), q J x.val ∂μ))) ∧
      Tendsto (fun J ↦ ∫ x : ↥(Carrier outer), q J x.val ∂μ) atTop
        (𝓝 (∫ r, G r ∂S.zeroMagnitudeSheetMeasure s)) := by
  intro X Y phase H N χ ρ sheet μ σ G hX hY
  let K := graphJoinZeroMagnitudeStates outer
  have hK := isCompact_graphJoinZeroMagnitudeStates outer
  have hG : ContinuousOn G K := by
    intro r hr
    have hvel := (contDiffAt_resolved_rayVelocity (n := 1) Ω δ (p := (r, σ))
      (hk r hr) (hm r hr)).comp r (contDiffAt_id.prodMk (contDiffAt_const (c := σ)))
    have herr := contDiffAt_resolved_rayError (n := 1) Ω (hk r hr) (hm r hr) (hp r hr)
    have hdf := (hf.continuous_fderiv (by simp)).continuousAt.clm_apply hvel.continuousAt
    exact (hdf.add (((continuousAt_const.add herr.continuousAt).mul continuousAt_const).mul
      hf.continuous.continuousAt)).continuousWithinAt
  obtain ⟨q, C, hq, hb, hlim⟩ := exists_smooth_graphJoinZeroMagnitude_probes hG
  refine ⟨q, C, hq, hb, ?_, ?_⟩
  · intro J
    have hpair := S.tendsto_radian_sign_pairings hc hell hB hX hY (hq J)
    cases s
    · exact hpair.2
    · exact hpair.1
  · let instPlateauZeroMagnitudeOrientationSign : IsFiniteMeasure μ := by
      cases s
      · exact S.isFiniteMeasure_minus
      · exact S.isFiniteMeasure_plus
    obtain ⟨hplus, hminus⟩ := ae_add_measure_iff.mp S.ae_unit_direction_sign
    have hdir : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1 := by
      cases s
      · exact hminus
      · exact hplus
    let G₀ : C(K, ℝ) := ⟨fun r ↦ G r, hG.domRestrict⟩
    obtain ⟨Gext, hGext⟩ := G₀.exists_restrict_eq hK.isClosed
    have he (r : Ray) (hr : r ∈ K) : Gext r = G r := by
      exact congrArg (fun U : C(K, ℝ) ↦ U ⟨r, hr⟩) hGext
    have hconv : ∀ᵐ x ∂μ, Tendsto (fun J ↦ q J x.val) atTop
        (𝓝 ((graphJoinZeroMagnitudeFace outer).indicator
          (fun y : ↥(Carrier outer) ↦ Gext (graphJoinCarrierChart y.val)) x)) := by
      filter_upwards [hdir] with x hx
      have hxlim := hlim x hx
      by_cases hz : x ∈ graphJoinZeroMagnitudeFace outer
      · have hxK : graphJoinCarrierChart x.val ∈ K := by
          change graphJoinCarrierChart x.val ∈ graphJoinZeroMagnitudeStates outer
          rw [graphJoinCarrierChart_apply]
          exact ⟨graph_join_carrier_chart_phase_mem x, x.property.2.1,
            mem_singleton_iff.mpr hz.1, mem_sphere_zero_iff_norm.mpr hx⟩
        simpa only [indicator_of_mem hz, he _ hxK] using hxlim
      · simpa only [indicator_of_notMem hz] using hxlim
    have hout := S.tendsto_zeroMagnitudeSheetMeasure_integral s Gext.continuous hq
      (M := fun _ ↦ C) (integrable_const C)
      (fun J ↦ Filter.Eventually.of_forall (hb J)) hconv
    have heq : (∫ r, Gext r ∂S.zeroMagnitudeSheetMeasure s) =
        ∫ r, G r ∂S.zeroMagnitudeSheetMeasure s :=
      integral_congr_ae ((S.ae_mem_zeroMagnitudeSheetMeasure s).mono fun r hr ↦ he r hr)
    rw [heq] at hout
    exact hout

end GraphJoinFailureSequence

end NLW
