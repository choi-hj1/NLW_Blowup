module

public import NLW.Angular.InwardRoundSmall

import NLW.Angular.InwardResidualHeat
import NLW.Angular.InwardVaryInduction
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Round corrections for inward histories with varying starts

A uniform spherical jet budget gives uniform bounds for the joint residual
on the closed packet cores. The physical radius then makes this contribution
smaller than every fixed power of the small parameter.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Pointwise Topology

namespace NLW

noncomputable section

private theorem continuous_inward_frameChartPlanarNorm : Continuous frameChartPlanarNorm := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hp : Continuous (fun w : ℝ × ℝ ↦ (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2))) :=
    e.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  exact hp.norm

private theorem uniqueDiffOn_inward_planar_closedDisk {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ {w : ℝ × ℝ | frameChartPlanarNorm w ≤ r} := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have he (w : ℝ × ℝ) : e w = !₂[w.1, w.2] := by
    ext i
    fin_cases i <;> rfl
  have hset : {w : ℝ × ℝ | frameChartPlanarNorm w ≤ r} =
      e ⁻¹' Metric.closedBall 0 r := by
    ext w
    change frameChartPlanarNorm w ≤ r ↔ e w ∈ Metric.closedBall 0 r
    rw [Metric.mem_closedBall, dist_zero_right, he]
  rw [hset, e.uniqueDiffOn_preimage_iff]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ hr.ne']
  exact Metric.nonempty_ball.mpr hr

private theorem inward_chart_chord_mono (p : UnitSphere) {J : ℝ} (hJ : 0 < J)
    {v w : ℝ × ℝ} (hv : frameChartPlanarNorm v ≤ frameChartPlanarNorm w)
    (hw : frameChartPlanarNorm w ≤ J) :
    ‖frameChart p J v - J • (p : Space)‖ ≤ ‖frameChart p J w - J • (p : Space)‖ := by
  have hheight : projectionChartHeight J !₂[w.1, w.2] ≤ projectionChartHeight J !₂[v.1, v.2] := by
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) _
  have hsq (u : ℝ × ℝ) (hu : frameChartPlanarNorm u ≤ J) :
      ‖frameChart p J u - J • (p : Space)‖ ^ 2 =
        2 * J * (J - projectionChartHeight J !₂[u.1, u.2]) := by
    rw [norm_frameChart_sub_center_sq]
    nlinarith only [projection_chart_sphere_identity hu]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [hsq v (hv.trans hw), hsq w hw]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hheight J) (by positivity)

private theorem inward_planar_norm_le (w : ℝ × ℝ) : ‖w‖ ≤ frameChartPlanarNorm w := by
  rw [Prod.norm_def]
  exact max_le (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 0)
    (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 1)

private theorem inward_frame_core {J r : ℝ} (hJ : 0 < J) (hr : r < J)
    (p y : UnitSphere) (hy : dist y p ≤ r / J) :
    let w := frameProjection p (J • (y : Space))
    frameChart p J w = J • (y : Space) ∧ frameChartPlanarNorm w ≤ r := by
  intro w
  have hd := dist_sphereDilation hJ y p
  have hshort : J * dist y p ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp hy
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    (hd ▸ hshort.trans_lt hr)
  have hframe : frameChart p J w = J • (y : Space) := frameChart_frameProjection hhem
  refine ⟨hframe, ?_⟩
  have h := frameChart_planarNorm_le_chord p J w
  rw [hframe, ← dist_eq_norm] at h
  exact h.trans (hd.trans_le hshort)

private theorem inward_chart_round_eq_at_core {a J B C : ℝ}
    (G : InwardSmoothBackground a) (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (t : Ici a) (w : ℝ × ℝ)
    (hw : frameChartPlanarNorm w < B) :
    let V := inwardChartSlowPotential p J hB hBC (fun x ↦ (G.value x : ℂ))
    inwardChartRoundResidual a J V (t, w) =
      (2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun q ↦ (G.value (t, J⁻¹ • frameChart p J q) : ℂ)) w := by
  intro V
  have hV := contDiffOn_inwardChartSlowPotential p hB hBC hCJ
    (Complex.ofRealCLM.contDiff.comp_contDiffOn G.smooth)
  rw [inwardChartRoundResidual_eq_spatial (V := V) hV t.property]
  have he : (fun q ↦ V (t, q)) =ᶠ[𝓝 w] fun q ↦
      (G.value (t, J⁻¹ • frameChart p J q) : ℂ) := by
    filter_upwards [(isOpen_lt continuous_inward_frameChartPlanarNorm continuous_const).mem_nhds hw]
      with q hq
    have hb : inwardPlanarBump hB hBC !₂[q.1, q.2] = 1 :=
      (inwardPlanarBump hB hBC).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (show frameChartPlanarNorm q < B from hq).le)
    simp only [V, inwardChartSlowPotential, hb, Complex.ofReal_one, one_mul]
  rw [roundHeatDefect, roundHeatDefect, he.fderiv_eq,
    (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

/-- Equality of a smooth coefficient with the round correction on a spherical
core determines all its within-slab jets on that core, including its boundary. -/
theorem iteratedFDerivWithin_eq_inwardChartRoundResidual_on_core
    {a J r : ℝ} {R V : ProfilePoint → ℂ}
    (p y : UnitSphere) (hJ : 0 < J) (hr₀ : 0 < r) (hr : r < J) (t : Ici a)
    (hy : dist y p ≤ r / J) (j : ℕ)
    (hR : ContDiffOn ℝ ∞ R (profileDomain a))
    (hV : ContDiffOn ℝ ∞ V (profileDomain a))
    (he : ∀ (u : Ici a) (x : UnitSphere), dist x p ≤ r / J →
      let q := frameProjection p (J • (x : Space))
      R (u, q) = inwardChartRoundResidual a J V (u, q)) :
    iteratedFDerivWithin ℝ j R (profileDomain a) (t, frameProjection p (J • (y : Space))) =
      iteratedFDerivWithin ℝ j (inwardChartRoundResidual a J V) (profileDomain a)
        (t, frameProjection p (J • (y : Space))) := by
  let w := frameProjection p (J • (y : Space))
  let z : ProfilePoint := (t, w)
  obtain ⟨hlift, hw⟩ := inward_frame_core hJ hr p y hy
  let ρ := max (frameChartPlanarNorm w) (r / 2)
  have hρ₀ : 0 < ρ := (half_pos hr₀).trans_le (le_max_right _ _)
  have hρ : ρ ≤ r := max_le hw (by linarith only [hr₀])
  let U := Ici a ×ˢ {q : ℝ × ℝ | frameChartPlanarNorm q ≤ ρ}
  have hUsub : U ⊆ profileDomain a := fun _ h ↦ ⟨h.1, mem_univ _⟩
  have hU : UniqueDiffOn ℝ U :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici a) (uniqueDiffOn_inward_planar_closedDisk hρ₀)
  have hzU : z ∈ U := by
    refine ⟨t.property, ?_⟩
    change frameChartPlanarNorm w ≤ ρ
    exact le_max_left _ _
  have hQ : ContDiffOn ℝ ∞ (inwardChartRoundResidual a J V) (profileDomain a) := by
    let s := profileDomain a
    have hs := uniqueDiffOn_profile_domain a
    have hA := (contDiffOn_infty_iff_fderivWithin hs).mp hV |>.2
    have hH := (contDiffOn_infty_iff_fderivWithin hs).mp hA |>.2
    have hL : ContDiffOn ℝ ∞ (fun x : ProfilePoint ↦ ((0 : ℝ), x.2)) s :=
      (contDiff_const.prodMk contDiff_snd).contDiffOn
    exact (((hH.clm_apply hL).clm_apply hL).add
      ((hA.clm_apply hL).const_smul (2 : ℝ))).const_smul _
  have heq : EqOn R (inwardChartRoundResidual a J V) U := by
    intro q hq
    have hqρ : frameChartPlanarNorm q.2 ≤ ρ := hq.2
    have hqJ := (hqρ.trans hρ).trans hr.le
    have hchord : ‖frameChart p J q.2 - J • (p : Space)‖ ≤ r := by
      rcases le_max_iff.mp hqρ with hqw | hqr
      · refine (inward_chart_chord_mono p hJ hqw (hw.trans hr.le)).trans ?_
        rw [hlift, ← smul_sub, norm_smul, Real.norm_of_nonneg hJ.le, ← dist_eq_norm, mul_comm]
        exact (le_div_iff₀ hJ).mp hy
      · have hsqrt : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc
          _ ≤ Real.sqrt 2 * frameChartPlanarNorm q.2 := norm_frameChart_sub_center_le p hqJ
          _ ≤ 2 * (r / 2) :=
            mul_le_mul hsqrt hqr (norm_nonneg _) (by norm_num)
          _ = r := by ring
    let x := sphereNormalize (frameChart p J q.2)
    have hx := coe_sphereNormalize_frameChart p hJ hqJ
    have hxlift : J • (x : Space) = frameChart p J q.2 := by
      rw [hx, smul_inv_smul₀ hJ.ne']
    have hxdist : dist x p ≤ r / J := by
      apply (le_div_iff₀ hJ).mpr
      change dist (x : Space) (p : Space) * J ≤ r
      rw [mul_comm, dist_eq_norm, ← Real.norm_of_nonneg hJ.le, ← norm_smul, smul_sub, hxlift]
      exact hchord
    have h := he ⟨q.1, hq.1⟩ x hxdist
    rw [hxlift, frameProjection_frameChart] at h
    exact h
  calc
    _ = iteratedFDerivWithin ℝ j R U z :=
      (iteratedFDerivWithin_subset hUsub hU (uniqueDiffOn_profile_domain a)
        (hR.of_le (by simp)) hzU).symm
    _ = iteratedFDerivWithin ℝ j (inwardChartRoundResidual a J V) U z :=
      iteratedFDerivWithin_congr heq hzU j
    _ = _ := iteratedFDerivWithin_subset hUsub hU (uniqueDiffOn_profile_domain a)
      (hQ.of_le (by simp)) hzU

namespace InwardSequenceStage

open SlowProfile

/-- The joint-label representative at residual order `n + 2` in a singleton
packet chart. The order is indexed by the slow coefficient `n`. -/
@[expose] def jointResidualRepresentative
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (k : Fin P.count)
    (n : ℕ) (z : ProfilePoint) : ℂ :=
  let A := incidentLabels hN hΛ
  let V := fun l ↦ (T.slow () l).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside
  let O := inwardProfileOperators a A.P A.d Λ
  (profileResidualCoeff O (kappa a) (ell a ℓ) (n + 2) (T.fast () k) V
    (radialPotentialCoeff a c ℓ)).representative z 0

/-- Each joint residual coefficient is smooth within its closed time slab. -/
theorem contDiffOn_jointResidualRepresentative
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (k : Fin P.count) (n : ℕ) :
    ContDiffOn ℝ ∞ (jointResidualRepresentative P hN hΛ c ℓ T k n) (profileDomain a) := by
  let A := incidentLabels hN hΛ
  let V := fun l ↦ (T.slow () l).chart (P.centers k) P.chart_pos P.chart_lt P.chart_inside
  let O := inwardProfileOperators a A.P A.d Λ
  exact (profileResidualCoeff O (kappa a) (ell a ℓ) (n + 2) (T.fast () k) V
    (radialPotentialCoeff a c ℓ)).locallyRapid_representative.contDiffOn 0

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

include hist hc hrec hforcing hJ hinit hfirst hdiag hD₁ in
/-- The uniform spherical slow-jet bound from varying-start induction controls
the actual joint residual on every closed packet core, including the first
time slice. The bound retains the inverse-square sphere radius. -/
theorem History.exists_norm_joint_residual_jet_le_round_scale_of_uniform_slow_jets (j : ℕ)
    (hslow : ∃ C ≥ (0 : ℝ),
      ∀ r ≤ M, ∀ u n, n ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ j + 2 →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () n).value (s, x)) (Ici (a u)) t) y| ≤
            C * D₁ u ^ (8 * n + 2) / (1 + t / D₁ u ^ 2) ^ (0 : ℕ)) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ n ≤ r, ∀ u k (t : Ici (a u)) (y : UnitSphere),
      dist y ((P u).centers k) ≤ 3 * D u / J u →
      ‖iteratedFDerivWithin ℝ j (jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k n)
        (profileDomain (a u)) (t, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤
        C * (D₁ u ^ (8 * n + 2) * D u ^ 2 / (4 * J u ^ 2)) := by
  obtain ⟨C, hC, hslow⟩ := hslow
  obtain ⟨E, hE, htransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let L := ∑ i ∈ Finset.range (j + 3), E i
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ ↦ hE i
  let K : ℝ := 2 * 2 ^ j * (9 * 2 ^ j + 6)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * (L * C), by positivity, ?_⟩
  intro r hr n hn u k t y hy
  let G := (S u r).slow () n
  let q := (P u).centers k
  let V := inwardChartSlowPotential q (J u) (P u).chart_pos (P u).chart_lt
    (fun x ↦ (G.value x : ℂ))
  let R := jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k n
  have hV : ContDiffOn ℝ ∞ V (profileDomain (a u)) :=
    contDiffOn_inwardChartSlowPotential q (P u).chart_pos (P u).chart_lt
      (P u).chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn G.smooth)
  have hR : ContDiffOn ℝ ∞ R (profileDomain (a u)) :=
    contDiffOn_jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k n
  have hJ₀ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have hcoreJ : 3 * D u < J u := by linarith only [hD u, hJ u]
  have he (v : Ici (a u)) (x : UnitSphere) (hx : dist x q ≤ 3 * D u / J u) :
      let w := frameProjection q (J u • (x : Space))
      R (v, w) = inwardChartRoundResidual (a u) (J u) V (v, w) := by
    intro w
    have hw := (inward_frame_core hJ₀ hcoreJ q x hx).2
    rw [inward_chart_round_eq_at_core G q (P u).chart_pos (P u).chart_lt (P u).chart_inside v w
      (hw.trans_lt (by linarith only [hD u]))]
    unfold R jointResidualRepresentative
    rw [SlowProfile.representative_apply _ ⟨(v, w), v.property, mem_univ _⟩ 0]
    exact (hist u).residual_joint_eq_round_correction (fun _ : Unit ↦ P u)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1)
      hc hrec (fun _ ↦ hforcing u) (fun _ ↦ hquarter u) (fun _ ↦ hD u) (fun _ ↦ hJ u)
      (fun _ ↦ H₀ u) (by
        obtain ⟨hR, hS⟩ := hinit u
        exact ⟨fun _ ↦ hR, hS⟩)
      (fun _ ↦ hfirst u) (fun _ ↦ hdiag u) hn hr () k v x hx
  let z : profileDomain (a u) := ⟨(t, frameProjection q (J u • (y : Space))), t.property, mem_univ _⟩
  have hjets (i : ℕ) (hi : i ≤ j + 2) :
      ‖iteratedFDerivWithin ℝ i V (profileDomain (a u)) z‖ ≤ L * (C * D₁ u ^ (8 * n + 2)) := by
    have hscale : 0 ≤ C * D₁ u ^ (8 * n + 2) :=
      mul_nonneg hC (pow_nonneg (zero_le_one.trans (hD₁ u)) _)
    have h := htransfer (hD u) (hJ u) q G.smooth (fun _ _ _ ↦ rfl)
      (fun _ ↦ C * D₁ u ^ (8 * n + 2)) (fun _ _ ↦ hscale) i 0
      (fun l w hl v hv x ↦ by
        simpa only [pow_zero, div_one] using hslow r hr u n hn l w (hl.trans hi) v hv x) z
    change (zeroMode V hV).jetSeminorm i 0 z ≤ _ at h
    rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ hE i) (Finset.mem_range.mpr (by omega))) hscale)
  change ‖iteratedFDerivWithin ℝ j R (profileDomain (a u)) z‖ ≤ _
  rw [iteratedFDerivWithin_eq_inwardChartRoundResidual_on_core q y hJ₀
    (by positivity [hD u]) hcoreJ t hy j hR hV he]
  have hw := (inward_frame_core hJ₀ hcoreJ q y hy).2
  exact (norm_iteratedFDerivWithin_inwardChartRoundResidual_le
    z.property hV (hD u) ((inward_planar_norm_le _).trans hw) hjets).trans_eq
    (by dsimp only [K]; ring)

include hist hc hrec hforcing hJ hinit hfirst hdiag hD₁ hB hfast₀ hslow₀ in
/-- A common constant controls the joint residual jets on the packet cores
at every completed coefficient of every stage. The seed estimates are those
of the varying-start induction with distance measured from the envelope support. -/
theorem History.exists_norm_joint_residual_jet_le_round_scale_of_varying_starts (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ n ≤ r, ∀ u k (t : Ici (a u)) (y : UnitSphere),
      dist y ((P u).centers k) ≤ 3 * D u / J u →
      ‖iteratedFDerivWithin ℝ j (jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k n)
        (profileDomain (a u)) (t, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤
        C * (D₁ u ^ (8 * n + 2) * D u ^ 2 / (4 * J u ^ 2)) := by
  obtain ⟨C, hC, _, hslow⟩ := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ B hB (fun u k ↦ tsupport ((P u).envelope k)) hfast₀ hslow₀
    (j + 2) 0 0 0
  exact History.exists_norm_joint_residual_jet_le_round_scale_of_uniform_slow_jets
    P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag j ⟨C, hC, hslow⟩

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

include hist hc hrec hforcing hJ hinit hfirst hdiag hD₁
  hℓ hchartScale hheatScale hradius in
/-- At the physical scales, every fixed within-slab jet of the actual joint
metric error is bounded by any prescribed power of epsilon. The same estimate
controls the finite physical expansion, in which coefficient `n + 2` is
multiplied by `ε ^ (n + 2)`. The constant and threshold work for every stage. -/
theorem History.exists_norm_joint_residual_jet_le_pow_of_varying_starts (j m : ℕ)
    (hslow : ∃ C ≥ (0 : ℝ),
      ∀ r ≤ M, ∀ u n, n ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ j + 2 →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () n).value (s, x)) (Ici (a u)) t) y| ≤
            C * D₁ u ^ (8 * n + 2) / (1 + t / D₁ u ^ 2) ^ (0 : ℕ)) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u,
      ε u ∈ Ioo 0 η → 0 < α u →
      |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
      ∀ r ≤ M, ∀ k (t : Ici (a u)) (y : UnitSphere),
      dist y ((P u).centers k) ≤ 3 * D u / J u →
      let z : ProfilePoint := (t, frameProjection ((P u).centers k) (J u • (y : Space)))
      let R := jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k
      (∀ n ≤ r, ‖iteratedFDerivWithin ℝ j (R n) (profileDomain (a u)) z‖ ≤ C * ε u ^ m) ∧
      ‖iteratedFDerivWithin ℝ j
        (fun x ↦ ∑ n ∈ Finset.range (r + 1), (ε u ^ (n + 2) : ℝ) • R n x)
        (profileDomain (a u)) z‖ ≤ (M + 1 : ℝ) * C * ε u ^ (m + 2) := by
  obtain ⟨C, hC, hbound⟩ := History.exists_norm_joint_residual_jet_le_round_scale_of_uniform_slow_jets
    P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag j hslow
  obtain ⟨η, hη, hscale⟩ := exists_inward_round_scale_le_pow hℓ M m
  refine ⟨C, hC, min η 1, lt_min hη zero_lt_one, ?_⟩
  intro u hε hα hround r hr k t y hy z R
  have hε₁ : ε u ≤ 1 := hε.2.le.trans (min_le_right _ _)
  have hcoef (n : ℕ) (hn : n ≤ r) :
      ‖iteratedFDerivWithin ℝ j (R n) (profileDomain (a u)) z‖ ≤ C * ε u ^ m := by
    refine (hbound r hr n hn u k t y hy).trans ?_
    rw [hchartScale u, hheatScale u, hradius u]
    exact mul_le_mul_of_nonneg_left
      (hscale (ε u) ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ (α u) hα hround n (hn.trans hr)) hC
  refine ⟨hcoef, ?_⟩
  have hz : z ∈ profileDomain (a u) := ⟨t.property, mem_univ _⟩
  have hs := uniqueDiffOn_profile_domain (a u)
  have hR (n : ℕ) : ContDiffWithinAt ℝ (j : ℕ∞ω) (R n) (profileDomain (a u)) z :=
    ((contDiffOn_jointResidualRepresentative (P u) hN hΛ c ℓ (S u r) k n) z hz).of_le (by simp)
  rw [iteratedFDerivWithin_fun_sum_apply hs hz
    (fun n _ ↦ (hR n).const_smul (ε u ^ (n + 2)))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range (r + 1), C * ε u ^ (m + 2) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      change ‖iteratedFDerivWithin ℝ j ((ε u ^ (n + 2) : ℝ) • R n) (profileDomain (a u)) z‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply (hR n) hs hz, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hε.1.le _)]
      calc
        _ ≤ ε u ^ (n + 2) * (C * ε u ^ m) :=
          mul_le_mul_of_nonneg_left (hcoef n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
            (pow_nonneg hε.1.le _)
        _ ≤ ε u ^ 2 * (C * ε u ^ m) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hε.1.le hε₁ (Nat.le_add_left 2 n))
            (mul_nonneg hC (pow_nonneg hε.1.le _))
        _ = C * ε u ^ (m + 2) := by rw [pow_add]; ring
    _ = (r + 1 : ℝ) * (C * ε u ^ (m + 2)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ (M + 1 : ℝ) * C * ε u ^ (m + 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr hr) 1) (mul_nonneg hC (pow_nonneg hε.1.le _))

end InwardSequenceStage

end

end NLW
