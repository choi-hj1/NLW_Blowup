module

public import NLW.Angular.DefectIteration
public import NLW.Angular.HeatCausality
public import NLW.Angular.BackgroundProfile

import NLW.Angular.ResonantDefect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! # Adaptive inward iteration in finitely many packet charts

The spherical forcing at each step is evaluated with the current chart stages.
The new real spherical coefficient is restricted to each chart before the
axial, resonant transport, and principal corrections are made.
-/

public section

open Filter Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

open SlowProfile

noncomputable section

/-- A real ambient representative on the closed inward time slab. -/
structure InwardSmoothBackground (a : ℝ) where
  /-- The ambient representative. -/
  value : ℝ × Space → ℝ
  /-- Joint smoothness up to the base time. -/
  smooth : ContDiffOn ℝ ∞ value (Ici a ×ˢ (univ : Set Space))

namespace InwardSmoothBackground

/-- The joint slow profile obtained by lifting and cutting off the ambient representative. -/
@[expose] def chart {a J B C : ℝ} (G : InwardSmoothBackground a) (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) : SlowProfile a :=
  inwardBackgroundProfile p hB hBC hCJ G.value G.smooth

/-- The packet forcing evaluated with the real ambient representatives and all
current normalized chart profiles. -/
@[expose] def packetSource {ι : Type*} [Fintype ι] {a J r R B C : ℝ}
    (H : ℕ → InwardSmoothBackground a) (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) (t : Ici a) (y : UnitSphere) : ℂ :=
  inwardPacketHeatSource P d Λ c ℓ (fun j w ↦ (H j).value w)
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    F p hr hrR hB hBC hCJ i t y

/-- Only the earlier slow coefficients and the completed oscillations enter
the packet forcing. -/
theorem packetSource_eq_of_agree_below {ι : Type*} [Fintype ι] {a J r R B C : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    {H H' : ℕ → InwardSmoothBackground a} {F F' : ι → ℕ → SlowProfile a}
    (p : ι → UnitSphere) (hr : 0 < r) (hrR : r < R)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) {i : ℕ}
    (t : Ici a) (y : UnitSphere)
    (hF : ∀ k j, j < i - 1 → F k j = F' k j)
    (hH : ∀ j < i - 2, H j = H' j) :
    packetSource H P d Λ c ℓ F p hr hrR hB hBC hCJ i t y =
      packetSource H' P d Λ c ℓ F' p hr hrR hB hBC hCJ i t y := by
  unfold packetSource
  exact inward_packet_heat_source_eq_of_agree_below P d Λ c ℓ
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H' j).smooth)
    p hr hrR hB hBC hCJ t y hF (fun j hj w _ ↦ by rw [hH j hj])


/-- The patched spherical source agrees with the radially subtracted chart
source at each projected core point. -/
theorem packetSource_eq_on_projected_core {ι : Type*} [Fintype ι] {a J r R B C : ℝ}
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → InwardSmoothBackground a)
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hrB : J * r ≤ B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (p k) (p l))
    (i : ℕ) (t : Ici a) (k : ι) (y : UnitSphere) (hy : dist y (p k) ≤ r) :
    let z : profileDomain a :=
      ⟨(t, frameProjection (p k) (J • (y : Space))), t.property, mem_univ _⟩
    let D := inwardProfileOperators a P d Λ
    let Gb := radialPotentialCoeff a c ℓ
    packetSource H P d Λ c ℓ F p hr hrR hB hBC hCJ i t y =
      inwardJointHeatSource i
        (profileVelocity D (F k) (fun j ↦ (H j).chart (p k) hB hBC hCJ) Gb)
        (profileVelocity D 0 0 Gb) z := by
  exact global_inward_heat_source_eq_on_projected_packet_core P d Λ c ℓ
    (fun j w ↦ ((H j).value w : ℂ))
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth) F p
    ((hB.trans hBC).trans hCJ) hr hrR hB hBC hCJ hrB hsep i t k hy

/-- A real spherical heat solution inserted into a chart has precisely the
round metric correction in its flat heat operator on the open cutoff core. -/
theorem chart_heat_operator_eq_of_spherical_heat {a J B C : ℝ}
    (G : InwardSmoothBackground a) (p y : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (hy : J * dist y p < B)
    (t : Ici a) (f : ℝ)
    (hheat : HasDerivWithinAt (fun u : ℝ ↦ G.value (u, y))
      (f + (1 / (2 * J)) ^ 2 * sphereLaplacian (fun x ↦ G.value (t, x)) y) (Ici a) t) :
    let w := frameProjection p (J • (y : Space))
    let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    let v := fun q ↦ (G.value (t, J⁻¹ • frameChart p J q) : ℂ)
    inwardChartHeatOperator (fun x ↦ (G.chart p hB hBC hCJ).representative x 0) z =
      (f : ℂ) - (1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w)) := by
  intro w z v
  have hJ : 0 < J := (hB.trans hBC).trans hCJ
  have hd := dist_sphereDilation hJ y p
  have hshort := hy.trans (hBC.trans hCJ)
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y) (hd ▸ hshort)
  have hframe : frameChart p J w = J • (y : Space) := frameChart_frameProjection hhem
  have hnorm := frameChart_planarNorm_le_chord p J w
  rw [hframe, ← dist_eq_norm] at hnorm
  have hw : frameChartPlanarNorm w < B := hnorm.trans_lt (hd ▸ hy)
  have hlift : J⁻¹ • frameChart p J w = (y : Space) := by
    rw [hframe, inv_smul_smul₀ hJ.ne']
  let U := G.chart p hB hBC hCJ
  let g : ProfilePoint → ℂ := fun x ↦ U.representative x 0
  have hg := U.locallyRapid_representative.contDiffOn 0
  have hplane : Continuous (fun q : ℝ × ℝ ↦ (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))) := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    exact e.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  let O := {q : ℝ × ℝ | frameChartPlanarNorm q < B}
  have hO : IsOpen O := isOpen_lt hplane.norm continuous_const
  have hwO : w ∈ O := hw
  have hloc (u : ℝ) (hu : u ∈ Ici a) (q : ℝ × ℝ) (hq : q ∈ O) :
      g (u, q) = (G.value (u, J⁻¹ • frameChart p J q) : ℂ) := by
    let x : profileDomain a := ⟨(u, q), hu, mem_univ _⟩
    exact (U.representative_apply x 0).trans
      (inwardBackgroundProfile_apply_zero_on_core p hB hBC hCJ G.smooth x
        (le_of_lt (show frameChartPlanarNorm q < B from hq)))
  have htime : EqOn (fun u ↦ g (u, w)) (fun u ↦ (G.value (u, y) : ℂ)) (Ici a) :=
    fun u hu ↦ (hloc u hu w hwO).trans (by rw [hlift])
  have hspace : (fun q ↦ g (t, q)) =ᶠ[𝓝 w] v := by
    filter_upwards [hO.mem_nhds hwO] with q hq
    exact hloc t t.property q hq
  have hcast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) hheat
  have hderiv := hcast.derivWithin (uniqueDiffOn_Ici a t t.property)
  change derivWithin (fun u ↦ (G.value (u, y) : ℂ)) (Ici a) t = _ at hderiv
  have hsm : ContDiff ℝ ∞ (fun x : Space ↦ (G.value (t, x) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn G.smooth).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨t.property, mem_univ _⟩)
  have hlap : complexSphereLaplacian (fun x ↦ (G.value (t, x) : ℂ)) y =
      (sphereLaplacian (fun x ↦ G.value (t, x)) y : ℂ) := by
    apply Complex.ext
    · simp only [complexSphereLaplacian, Complex.equivRealProdCLM_symm_apply_re,
        Complex.ofReal_re]
    · simp [complexSphereLaplacian, sphereLaplacian, sphereAngularDerivative]
  have hdiff := complex_sphere_heat_diffusion_eq_frame_chart hsm p y hJ hshort
  dsimp only at hdiff
  rw [hlap] at hdiff
  change inwardChartHeatOperator g z = _
  rw [inward_chart_heat_operator_eq_spatial_hessian z (hO.mem_nhds hwO)
      (fun q _ ↦ hg _ ⟨t.property, mem_univ q⟩),
    derivWithin_congr htime (htime t.property),
    (hspace.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds, hderiv]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul]
  rw [← Complex.real_smul, hdiff]
  rw [smul_sub]
  abel


/-- A smooth ambient representative of the real heat inverse satisfies the
round heat equation along each time line on the sphere. -/
theorem hasDerivWithinAt_of_heat_inverse {a J b s : ℝ}
    (G : InwardSmoothBackground a) {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hdec : HasScaledSphereSourceDecay J a s f)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hG : ∀ t ≥ a, ∀ y : UnitSphere, G.value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y)
    (t : Ici a) (y : UnitSphere) :
    HasDerivWithinAt (fun u : ℝ ↦ G.value (u, y))
      (f t y + (1 / (2 * J)) ^ 2 * sphereLaplacian (fun x ↦ G.value (t, x)) y) (Ici a) t := by
  rw [funext (hG t t.property)]
  exact ((angularHeatInverse_spec_of_scaledSphereSourceDecay hf hJ ha hb hs hsb hdec).1
    t t.property y).congr (fun u hu ↦ hG u hu y) (hG t t.property y)

end InwardSmoothBackground

/-- At stage `n` the charts have been resolved through residual order `n + 1`
and all ambient coefficients outside the computed prefix are zero. -/
structure InwardAdaptiveStage {ι : Type*} {N Λ : ℕ} {a J B C : ℝ}
    {A : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ}
    (p : ∀ k, InitialProfile a A (lam k)) (centers : ι → UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (ℓ : ℝ) (Gb : ℕ → SlowProfile a)
    (n : ℕ) where
  /-- All normalized oscillatory stages at this order. -/
  F : ι → ℕ → SlowProfile a
  /-- The already constructed real ambient coefficients. -/
  H : ℕ → InwardSmoothBackground a
  /-- Every ambient coefficient outside the computed prefix is zero. -/
  slow_tail_zero : ∀ j ≥ n, (H j).value = 0
  /-- The chart restrictions of the earlier ambient coefficients have polynomial time growth. -/
  slow_growth : ∀ k j, j < n →
    HasPolynomialTimeGrowth ((H j).chart (centers k) hB hBC hCJ)
  /-- The normalized profile and residual properties in each chart. -/
  defect : ∀ k, InwardDefectStage (p k) ℓ (F k)
    (fun j ↦ (H j).chart (centers k) hB hBC hCJ) Gb (n + 1)

section Iteration

variable {ι : Type*} [Fintype ι] {N Λ : ℕ} {a J b s r R B C : ℝ}
variable {lam : ι → ℝ × ℝ → ℝ} {ℓ : ℝ} {c : ℕ → ℝ}
variable (hN : 0 < N) (hΛ : 4 ≤ Λ)
variable (p : ∀ k, InitialProfile a (incidentLabels hN hΛ) (lam k))
variable (centers : ι → UnitSphere)
variable (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)

local notation "A" => incidentLabels hN hΛ
local notation "D" => inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ
local notation "Gb" => radialPotentialCoeff a c ℓ
local notation "Stage" => InwardAdaptiveStage p centers hB hBC hCJ ℓ Gb
local notation "K" => fun (H : ℕ → InwardSmoothBackground a) k j ↦
  InwardSmoothBackground.chart (H j) (centers k) hB hBC hCJ
local notation "Source" => fun (H : ℕ → InwardSmoothBackground a) F ↦
  InwardSmoothBackground.packetSource H (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ
    F centers hr hrR hB hBC hCJ

section Step

variable {p centers hB hBC hCJ}

/-- The passage between consecutive adaptive stages records the spherical
source computed before insertion and the normalized chart updates after it. -/
structure InwardAdaptiveStep {n : ℕ} (S : Stage n) (T : Stage (n + 1)) where
  /-- A real smooth decaying extension of the source at this step, whose heat
  inverse gives the newly inserted ambient coefficient on the sphere. -/
  heat : ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
    HasScaledSphereSourceDecay J a s f ∧
    (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source S.H S.F (n + 2) t y) ∧
    ∀ t ≥ a, ∀ y : UnitSphere,
      (T.H n).value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y
  /-- Inserting the new slow coefficient preserves the earlier ambient coefficients. -/
  slow : ∀ j < n, T.H j = S.H j
  /-- The previous completed oscillatory coefficients are preserved. -/
  oscillatory : ∀ k j, j ≤ n → T.F k j = S.F k j
  /-- Each chart uses the normalized axial, transport, and principal corrections. -/
  transition : ∀ k, inward_joint_transition A (tsupport (lam k)) ℓ (n + 2)
    (S.F k) (T.F k) (K T.H k) Gb
  /-- Earlier chart residuals and velocities survive both the slow insertion
  and the oscillatory update. -/
  residual_velocity : ∀ k j, j ≤ n + 1 →
    profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
      profileVelocity D (T.F k) (K T.H k) Gb j =
        profileVelocity D (S.F k) (K S.H k) Gb j

end Step

private theorem regular_zero (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (0 : SlowProfile a).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric ((0 : SlowProfile a) z) := by
  refine ⟨(RapidProfile.zero a S).congr ?_, fun z q ↦ ?_⟩
  · intro z hz
    funext q
    rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]
  · simp only [SlowProfile.zero_apply, map_zero]

omit [Fintype ι] in
private theorem exists_adaptive_stage_zero
    (hbase : ∀ k, resonantModes (A).P (A).d Λ
      (firstInwardForcing (A).P (A).d Λ (p k).F0 (p k).qIn) = 0) :
    Nonempty (Stage 0) := by
  let H : ℕ → InwardSmoothBackground a := fun _ ↦ ⟨0, contDiffOn_const⟩
  choose F hF using fun k ↦ (p k).inward_joint_stage_one (hbase k) ℓ (K H k) Gb
  exact ⟨⟨F, H, fun _ _ ↦ rfl, fun _ j hj ↦ (Nat.not_lt_zero j hj).elim,
    fun k ↦ (hF k).to_defect_stage⟩⟩

private theorem exists_adaptive_successor
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hquarter : ∀ k (m : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N m * incidentAmplitude N Λ (lam k) y *
        burgIntegral (angularDamping N Λ m) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {n : ℕ} (S : Stage n) (f : ℝ → Space → ℝ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hdec : HasScaledSphereSourceDecay J a s f)
    (hsource : ∀ (t : Ici a) (y : UnitSphere),
      (f t y : ℂ) = Source S.H S.F (n + 2) t y)
    (G : InwardSmoothBackground a)
    (hG : ∀ t ≥ a, ∀ y : UnitSphere, G.value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y)
    (hgrowth : ∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) :
    ∃ T : Stage (n + 1), InwardAdaptiveStep hN hΛ hr hrR (b := b) (s := s) S T := by
  let H := Function.update S.H n G
  have hH (j : ℕ) (hj : j < n) : H j = S.H j := Function.update_of_ne hj.ne _ _
  have hK (k : ι) (j : ℕ) (hj : j < n) : K H k j = K S.H k j :=
    congrArg (fun V : InwardSmoothBackground a ↦ V.chart (centers k) hB hBC hCJ) (hH j hj)
  have hbound (k : ι) (j : ℕ) (hj : j < n + 1) : HasPolynomialTimeGrowth (K H k j) := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · simpa only [H, Function.update_self] using hgrowth k
    · rw [hK k j hj']
      exact S.slow_growth k j hj'
  have hpreslow (k : ι) (j : ℕ) (hj : j < n + 2) :
      profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K H k) Gb =
          profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
        profileVelocity D (S.F k) (K H k) Gb j =
          profileVelocity D (S.F k) (K S.H k) Gb j := by
    have h : ∀ m < (n + 2) - 2, K H k m = K S.H k m := hK k
    exact ⟨profileResidualCoeff_eq_of_slow_agree_below D _ _ (S.F k) Gb hj h,
      profileVelocity_eq_of_slow_agree_below D (S.F k) Gb hj h⟩
  have hchart (k : ι) : ∃ F' : ℕ → SlowProfile a,
      InwardDefectStage (p k) ℓ F' (K H k) Gb (n + 2) ∧
      inward_joint_transition A (tsupport (lam k)) ℓ (n + 2) (S.F k) F' (K H k) Gb ∧
      (∀ j ≤ n, F' j = S.F k j) ∧
      ∀ j ≤ n + 1,
        profileResidualCoeff D (kappa a) (ell a ℓ) j F' (K H k) Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
          profileVelocity D F' (K H k) Gb j =
            profileVelocity D (S.F k) (K S.H k) Gb j := by
    have hF := S.defect k
    obtain ⟨F', U, hupdate, hcancel, hpreserve, hagree, hU, hUreal, hUinit,
        hregular, htop, hjoint, htransport⟩ :=
      (p k).inward_joint_successor_with_defect hN hΛ (hlam k) (hcompact k)
        (hquarter k) ha ℓ hc hrec (S.F k) (K H k) (i := n + 2) (by omega)
        hF.leading (fun j _ ↦ hF.joint_zero j)
        (fun j _ ↦ (hF.regular j).1) (fun j _ ↦ (hF.regular j).2)
        (fun j _ z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero
          (centers k) hB hBC hCJ (H j).smooth z hq)
        (fun j hj ↦ hbound k j (by omega))
        (fun j _ z ↦ inwardBackgroundProfile_conj_apply
          (centers k) hB hBC hCJ (H j).smooth z 0)
    have hearly (j : ℕ) (hj : j ≤ n) : F' j = S.F k j := hagree j (by omega) (by omega)
    have htail (j : ℕ) (hj : n + 2 < j) : F' j = 0 :=
      (hagree j (by omega) (by omega)).trans (hF.tail_zero j (by omega))
    have hrv (j : ℕ) (hj : j ≤ n + 1) := And.intro
      ((hpreserve j (by omega)).1.trans (hpreslow k j (by omega)).1)
      ((hpreserve j (by omega)).2.trans (hpreslow k j (by omega)).2)
    refine ⟨F', ⟨(hearly 0 (Nat.zero_le _)).trans hF.leading, ?_, ?_, ?_, ?_, htop, htail⟩,
      ⟨U, hupdate, hU, hUreal, hUinit, htransport⟩, hearly, hrv⟩
    · intro j z
      rcases eq_or_ne j (n + 2) with rfl | hj
      · exact htop z 0 (by simp [latticeInwardSymbol, planarNormSq, quadValue])
      · exact (hjoint j hj z).trans (hF.joint_zero j z)
    · intro j
      by_cases hj : j ≤ n + 2
      · exact hregular j hj
      · rw [htail j (by omega)]
        exact regular_zero _ _
    · intro j _ hj
      exact (hrv j (by omega)).1.trans (hF.residual_low_zero j (by omega) hj)
    · intro j hj z q hq
      rcases eq_or_lt_of_le hj with rfl | hj'
      · simpa only [ite_eq_right hq] using hcancel z q
      · rw [(hrv j (by omega)).1]
        exact hF.residual_off_joint_zero j (by omega) z q hq
  choose F' hF' htransition hearly hrv using hchart
  refine ⟨⟨F', H, ?_, hbound, hF'⟩, ⟨⟨f, hf, hdec, hsource, ?_⟩, hH, hearly, htransition, hrv⟩⟩
  · intro j hj
    rw [show H j = S.H j from Function.update_of_ne (by omega) _ _]
    exact S.slow_tail_zero j (by omega)
  · simpa only [H, Function.update_self] using hG


/-- For every completed heat order, evaluate the spherical forcing from the
actual current normalized charts, insert its real heat solution, and perform
the next normalized inward update in every chart. All previous sources,
completed oscillatory coefficients, residuals, and velocities are preserved.
The only possible final residuals are the stated flat chart heat discrepancies
at the joint Fourier label. -/
theorem exists_inward_adaptive_iteration {M : ℕ}
    (hlam : ∀ k, ContDiff ℝ ∞ (lam k)) (hcompact : ∀ k, HasCompactSupport (lam k))
    (hquarter : ∀ k (m : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N m * incidentAmplitude N Λ (lam k) y *
        burgIntegral (angularDamping N Λ m) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hbase : ∀ k, resonantModes (A).P (A).d Λ
      (firstInwardForcing (A).P (A).d Λ (p k).F0 (p k).qIn) = 0)
    (build : ∀ n < M, ∀ S : Stage n,
      ∃ (f : ℝ → Space → ℝ) (G : InwardSmoothBackground a),
        ContDiff ℝ ∞ (Function.uncurry f) ∧ HasScaledSphereSourceDecay J a s f ∧
        (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source S.H S.F (n + 2) t y) ∧
        (∀ t ≥ a, ∀ y : UnitSphere, G.value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y) ∧
        ∀ k, HasPolynomialTimeGrowth (G.chart (centers k) hB hBC hCJ)) :
    ∃ stages : ∀ n, n ≤ M → Stage n,
      (∀ n (hn : n < M), InwardAdaptiveStep hN hΛ hr hrR (b := b) (s := s)
        (stages n hn.le) (stages (n + 1) (Nat.succ_le_of_lt hn))) ∧
      (∀ n m (hnm : n ≤ m) (hm : m ≤ M),
        let S := stages n (hnm.trans hm)
        let T := stages m hm
        (∀ j < n, T.H j = S.H j) ∧ (∀ k j, j ≤ n → T.F k j = S.F k j) ∧
        ∀ k j, j ≤ n + 1 →
          profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
              profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
            profileVelocity D (T.F k) (K T.H k) Gb j =
              profileVelocity D (S.F k) (K S.H k) Gb j) ∧
      (∀ n (hn : n < M), ∀ (t : Ici a) (y : UnitSphere),
        let S := stages n hn.le
        let T := stages M le_rfl
        Source S.H S.F (n + 2) t y = Source T.H T.F (n + 2) t y) ∧
      (∀ n < M,
        let T := stages M le_rfl
        ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (Function.uncurry f) ∧
          HasScaledSphereSourceDecay J a s f ∧
          (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source T.H T.F (n + 2) t y) ∧
          ∀ t ≥ a, ∀ y : UnitSphere,
            (T.H n).value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y) ∧
      (∀ k j, j ≤ 1 →
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb = 0) ∧
      ∀ k n, n < M → ∀ (z : profileDomain a) (q : WaveLattice),
        let T := stages M le_rfl
        profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (T.F k) (K T.H k) Gb z q =
          if q = 0 then
            2 * (inwardJointHeatSource (n + 2) (profileVelocity D (T.F k) (K T.H k) Gb)
              (profileVelocity D 0 0 Gb) z -
              inwardChartHeatOperator (fun w ↦ (K T.H k n).representative w 0) z)
          else 0 := by
  have hzero : Nonempty (Stage 0) := exists_adaptive_stage_zero hN hΛ p centers hB hBC hCJ hbase
  have hnext (n : ℕ) (hn : n < M) (S : Stage n) :
      ∃ T, InwardAdaptiveStep hN hΛ hr hrR (b := b) (s := s) S T := by
    obtain ⟨f, G, hf, hdec, hsource, hG, hgrowth⟩ := build n hn S
    exact exists_adaptive_successor hN hΛ p centers hr hrR hB hBC hCJ hlam hcompact
      hquarter ha hc hrec S f hf hdec hsource G hG hgrowth
  let stages (n : ℕ) : n ≤ M → Stage n :=
    Nat.rec (motive := fun m ↦ m ≤ M → Stage m)
      (fun _ ↦ Classical.choice hzero)
      (fun m prev hm ↦ Classical.choose (hnext m (Nat.lt_of_succ_le hm)
        (prev (Nat.le_of_succ_le hm)))) n
  have hstep (n : ℕ) (hn : n < M) :
      InwardAdaptiveStep hN hΛ hr hrR (b := b) (s := s)
        (stages n hn.le) (stages (n + 1) (Nat.succ_le_of_lt hn)) :=
    Classical.choose_spec (hnext n hn (stages n hn.le))
  have hstable (n m : ℕ) (hnm : n ≤ m) (hm : m ≤ M) :
      let S := stages n (hnm.trans hm)
      let T := stages m hm
      (∀ j < n, T.H j = S.H j) ∧ (∀ k j, j ≤ n → T.F k j = S.F k j) ∧
      ∀ k j, j ≤ n + 1 →
        profileResidualCoeff D (kappa a) (ell a ℓ) j (T.F k) (K T.H k) Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (S.F k) (K S.H k) Gb ∧
          profileVelocity D (T.F k) (K T.H k) Gb j =
            profileVelocity D (S.F k) (K S.H k) Gb j := by
    induction m with
    | zero =>
        obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
        exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ m ih =>
        rcases eq_or_lt_of_le hnm with rfl | hnm'
        · exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
        · obtain ⟨hslow, hosc, hrv⟩ := ih (Nat.le_of_lt_succ hnm') (Nat.le_of_succ_le hm)
          have h := hstep m (Nat.lt_of_succ_le hm)
          refine ⟨fun j hj ↦ (h.slow j (by omega)).trans (hslow j hj),
            fun k j hj ↦ (h.oscillatory k j (by omega)).trans (hosc k j hj), ?_⟩
          intro k j hj
          obtain ⟨hres, hvel⟩ := h.residual_velocity k j (by omega)
          exact ⟨hres.trans (hrv k j hj).1, hvel.trans (hrv k j hj).2⟩
  have hsource (n : ℕ) (hn : n < M) (t : Ici a) (y : UnitSphere) :
      Source (stages n hn.le).H (stages n hn.le).F (n + 2) t y =
        Source (stages M le_rfl).H (stages M le_rfl).F (n + 2) t y := by
    obtain ⟨hslow, hosc, _⟩ := hstable n M hn.le le_rfl
    exact InwardSmoothBackground.packetSource_eq_of_agree_below (A).P (A).d Λ c ℓ
      centers hr hrR hB hBC hCJ t y
      (fun k j hj ↦ (hosc k j (by omega)).symm)
      (fun j hj ↦ (hslow j (by omega)).symm)
  refine ⟨stages, hstep, hstable, hsource, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f, hf, hdec, hmatch, hheat⟩ := (hstep n hn).heat
    obtain ⟨hslow, _, _⟩ := hstable (n + 1) M (Nat.succ_le_of_lt hn) le_rfl
    exact ⟨f, hf, hdec, fun t y ↦ (hmatch t y).trans (hsource n hn t y),
      fun t ht y ↦ by rw [hslow n (Nat.lt_succ_self n), hheat t ht y]⟩
  · intro k j hj
    exact ((stages M le_rfl).defect k).residual_low_zero j (by omega) hj
  · intro k n hn z q T
    have hT := T.defect k
    by_cases hq : q = 0
    · subst q
      rw [ite_eq_left rfl]
      exact inward_residual_joint_eq_heat_defect (A).P (A).d Λ ℓ hc hrec
        (T.F k) (K T.H k) (i := n + 2) (by omega) (fun j _ ↦ hT.joint_zero j) z
    · rw [ite_eq_right hq]
      exact hT.residual_off_joint_zero (n + 2) (by omega) z q hq


/-- On the projected packet core, the joint residual of a completed order is
twice the round-to-flat metric correction. The strict core margin puts the
projection inside the region where the background cutoff is identically one. -/
theorem InwardAdaptiveStage.residual_joint_eq_round_correction {m n : ℕ}
    (T : Stage m) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hs : 0 < s) (hsb : s ≤ b)
    (hrB : J * r < B) (hsep : Pairwise fun k l ↦ r + R ≤ dist (centers k) (centers l))
    {f : ℝ → Space → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hdec : HasScaledSphereSourceDecay J a s f)
    (hsource : ∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) = Source T.H T.F (n + 2) t y)
    (hheat : ∀ t ≥ a, ∀ y : UnitSphere,
      (T.H n).value (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y)
    (t : Ici a) (k : ι) (y : UnitSphere) (hy : dist y (centers k) ≤ r) :
    let w := frameProjection (centers k) (J • (y : Space))
    let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    let v := fun q ↦ ((T.H n).value (t, J⁻¹ • frameChart (centers k) J q) : ℂ)
    profileResidualCoeff D (kappa a) (ell a ℓ) (n + 2) (T.F k) (K T.H k) Gb z 0 =
      2 * ((1 / 4 : ℝ) • ((J ^ 2)⁻¹ •
        (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w))) := by
  intro w z v
  have hJ : 0 < J := (hB.trans hBC).trans hCJ
  have hround := (T.H n).hasDerivWithinAt_of_heat_inverse hf hdec hJ ha hb hs hsb hheat t y
  have hchart := (T.H n).chart_heat_operator_eq_of_spherical_heat (centers k) y hB hBC hCJ
    ((mul_le_mul_of_nonneg_left hy hJ.le).trans_lt hrB) t (f t y) hround
  have hcore := InwardSmoothBackground.packetSource_eq_on_projected_core (A).P (A).d Λ c ℓ
    T.H T.F centers hr hrR hB hBC hCJ hrB.le hsep (n + 2) t k y hy
  have hres := inward_residual_joint_eq_heat_defect (A).P (A).d Λ ℓ hc hrec
    (T.F k) (K T.H k) (i := n + 2) (by omega) (fun j _ ↦ (T.defect k).joint_zero j) z
  change _ = 2 * (inwardJointHeatSource (n + 2) (profileVelocity D (T.F k) (K T.H k) Gb)
    (profileVelocity D 0 0 Gb) z -
      inwardChartHeatOperator (fun x ↦ (K T.H k n).representative x 0) z) at hres
  change inwardChartHeatOperator (fun x ↦ (K T.H k n).representative x 0) z = _ at hchart
  have hmatch := hsource t y
  dsimp only at hmatch
  rw [hres, hchart, ← hcore, ← hmatch, sub_sub_cancel]

end Iteration

end

end NLW
