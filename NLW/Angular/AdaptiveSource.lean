module

public import NLW.Angular.AdaptiveIteration
public import NLW.Angular.HigherDecay

import NLW.Angular.JointReality
import NLW.Angular.SphereExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Rapid real sources for adaptive inward stages

The lower slow potentials and the stage's regular oscillatory profiles control
the next heat source. Radial normalization near the unit sphere preserves the
trace while allowing the smooth extension to inherit joint ambient jet bounds.
-/

public section

open Filter Function Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace NLW

open SlowProfile

private abbrev sourceSlab (a : ℝ) (E : Type*) := Ici a ×ˢ (univ : Set E)

private theorem uniqueDiffOn_sourceSlab {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) :
    UniqueDiffOn ℝ (sourceSlab a E) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem rapidTimeJets_add {a : ℝ} {S : Set Space} {f g : ℝ × Space → ℂ}
    (hf : HasRapidTimeJets a S f) (hg : HasRapidTimeJets a S g) :
    HasRapidTimeJets a S (fun z ↦ f z + g z) := by
  intro b
  obtain ⟨hfs, hf⟩ := hf b
  obtain ⟨hgs, hg⟩ := hg b
  refine ⟨hfs.add hgs, fun n ↦ ?_⟩
  obtain ⟨A, hA, hf⟩ := hf n
  obtain ⟨B, hB, hg⟩ := hg n
  refine ⟨A + B, add_nonneg hA hB, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ sourceSlab a Space := ⟨ht, mem_univ _⟩
  rw [fun_iteratedFDerivWithin_add_apply ((hfs _ hz).of_le (by simp))
    ((hgs _ hz).of_le (by simp)) (uniqueDiffOn_sourceSlab a) hz, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf t ht x hx) (hg t ht x hx))

private theorem rapidTimeJets_finset_sum {ι : Type*} {a : ℝ} {S : Set Space}
    (I : Finset ι) {f : ι → ℝ × Space → ℂ}
    (hf : ∀ k ∈ I, HasRapidTimeJets a S (f k)) :
    HasRapidTimeJets a S (fun z ↦ ∑ k ∈ I, f k z) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ ↦ ⟨contDiffOn_const, fun n ↦ ⟨0, le_rfl, by simp⟩⟩
  | insert k I hk ih =>
    simp only [Finset.sum_insert hk]
    exact rapidTimeJets_add (hf k (Finset.mem_insert_self ..))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem rapidTimeJets_clm {a : ℝ} {S : Set Space} {f : ℝ × Space → ℂ}
    (hf : HasRapidTimeJets a S f) (L : ℂ →L[ℝ] ℂ) :
    HasRapidTimeJets a S (L ∘ f) := by
  intro b
  obtain ⟨hfs, hf⟩ := hf b
  refine ⟨L.contDiff.comp_contDiffOn hfs, fun n ↦ ?_⟩
  obtain ⟨M, hM, hf⟩ := hf n
  refine ⟨‖L‖ * M, mul_nonneg (norm_nonneg _) hM, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ sourceSlab a Space := ⟨ht, mem_univ _⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDerivWithin_comp_left (hfs _ hz) (uniqueDiffOn_sourceSlab a) hz
    (by simp)).trans (mul_le_mul_of_nonneg_left (hf t ht x hx) (norm_nonneg _))

private noncomputable def sourceCoreBump : ContDiffBump (0 : Space) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def sourceNormalization (x : Space) : Space :=
  (1 - sourceCoreBump x) • (sphereNormalize x : Space)

private theorem sourceNormalization_eq {x : Space} (hx : 1 / 2 < ‖x‖) :
    sourceNormalization x = (sphereNormalize x : Space) := by
  have h : sourceCoreBump.rOut ≤ dist x 0 := by
    rw [dist_zero_right]
    exact hx.le
  rw [sourceNormalization, sourceCoreBump.zero_of_le_dist h, sub_zero, one_smul]

private theorem contDiff_sourceNormalization : ContDiff ℝ ∞ sourceNormalization := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_const (c := (0 : Space)) |>.congr_of_eventuallyEq
    filter_upwards [sourceCoreBump.eventuallyEq_one] with y hy
    change sourceCoreBump y = 1 at hy
    rw [sourceNormalization, hy, sub_self, zero_smul]
  · exact (contDiffAt_const.sub sourceCoreBump.contDiff.contDiffAt).smul
      (contDiffAt_sphereNormalize hx)

/-- A complex slab function with rapid joint jets on the sphere has a globally
smooth real extension of its real trace, with rapid joint jets after casting
back to complex values. Near the sphere the extension is constant along
radial rays, so trace equality suffices to transfer every slab derivative. -/
theorem HasRapidTimeJets.exists_contDiff_real_sphere_extension
    {a : ℝ} {G : ℝ × Space → ℂ} (hG : HasRapidTimeJets a (sphere 0 1) G) :
    ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (uncurry f) ∧
      (∀ (t : Ici a) (y : UnitSphere), f t y = (G (t, y)).re) ∧
      HasRapidTimeJets a (sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)) := by
  obtain ⟨g, hg, hgEq⟩ := exists_contDiff_eqOn_timeSlab_unitSphere (hG 0).1
  let f : ℝ → Space → ℝ := fun t x ↦ (g (t, sourceNormalization x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp
    (hg.comp (contDiff_fst.prodMk (contDiff_sourceNormalization.comp contDiff_snd)))
  have htrace : ∀ (t : Ici a) (y : UnitSphere), f t y = (G (t, y)).re := by
    intro t y
    have hy : 1 / 2 < ‖(y : Space)‖ := by
      rw [mem_sphere_zero_iff_norm.mp y.property]
      norm_num
    change (g (t, sourceNormalization y)).re = _
    rw [sourceNormalization_eq hy, sphereNormalize_coe, hgEq t y]
  have hcomp : HasRapidTimeJets a (sphere 0 1)
      (fun z ↦ G (z.1, sourceNormalization z.2)) := by
    simpa only [one_mul] using hG.taper_comp_space
      contDiff_sourceNormalization (χ := fun _ ↦ (1 : ℂ)) contDiff_const
      (isCompact_sphere _ _) (fun x hx ↦ by
        rw [sourceNormalization_eq (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)]
        exact (sphereNormalize x).property)
  let L := Complex.ofRealCLM.comp Complex.reCLM
  have hcast := rapidTimeJets_clm hcomp L
  refine ⟨f, hf, htrace, fun b ↦ ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hf.contDiffOn,
    fun n ↦ ?_⟩⟩
  obtain ⟨M, hM, hbound⟩ := (hcast b).2 n
  refine ⟨M, hM, fun t ht x hx ↦ ?_⟩
  have hy : 1 / 2 < ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num
  have heq : (fun z : ℝ × Space ↦ (f z.1 z.2 : ℂ)) =ᶠ[𝓝[sourceSlab a Space] (t, x)]
      (L ∘ fun z ↦ G (z.1, sourceNormalization z.2)) := by
    have hopen : IsOpen {z : ℝ × Space | 1 / 2 < ‖z.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hy), self_mem_nhdsWithin]
      with z hz hza
    change 1 / 2 < ‖z.2‖ at hz
    change (↑(g (z.1, sourceNormalization z.2)).re : ℂ) =
      ↑(G (z.1, sourceNormalization z.2)).re
    rw [sourceNormalization_eq hz, hgEq ⟨z.1, hza.1⟩ (sphereNormalize z.2)]
  rw [heq.iteratedFDerivWithin_eq (heq.eq_of_nhdsWithin ⟨ht, mem_univ _⟩)]
  exact hbound t ht x hx

/-- The actual packet source at order `n + 2` of an adaptive stage has a
globally smooth real extension. Its scaled intrinsic source bounds and all
joint slab jet bounds on the sphere follow from rapidity of the earlier slow
coefficients and the oscillatory regularity recorded by the stage. -/
theorem InwardAdaptiveStage.exists_real_packet_source
    {ι : Type*} [Fintype ι] {N Λ n : ℕ} {a J s r R B C ℓ : ℝ}
    {A : IncidentLabels N Λ} {lam : ι → ℝ × ℝ → ℝ} {c : ℕ → ℝ}
    {p : ∀ k, InitialProfile a A (lam k)} {centers : ι → UnitSphere}
    {hB : 0 < B} {hBC : B < C} {hCJ : C < J} {Gb : ℕ → SlowProfile a}
    (S : InwardAdaptiveStage p centers hB hBC hCJ ℓ Gb n)
    (ha : 0 ≤ a) (hs : 0 < s) (hr : 0 < r) (hrR : r < R)
    (hslow : ∀ j < n, HasRapidTimeJets a (sphere 0 1) (fun z ↦ ((S.H j).value z : ℂ))) :
    ∃ f : ℝ → Space → ℝ, ContDiff ℝ ∞ (uncurry f) ∧
      HasScaledSphereSourceDecay J a s f ∧
      (∀ (t : Ici a) (y : UnitSphere), (f t y : ℂ) =
        InwardSmoothBackground.packetSource S.H A.P A.d Λ c ℓ S.F centers
          hr hrR hB hBC hCJ (n + 2) t y) ∧
      HasRapidTimeJets a (sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)) := by
  let H : ℕ → ℝ × Space → ℂ := fun j z ↦ (S.H j).value z
  have hH (j : ℕ) : ContDiffOn ℝ ∞ (H j) (sourceSlab a Space) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (S.H j).smooth
  let K := fun k j ↦ inwardChartSlowPotential (centers k) J hB hBC (H j)
  have hK (k : ι) (j : ℕ) : ContDiffOn ℝ ∞ (K k j) (profileDomain a) :=
    contDiffOn_inwardChartSlowPotential (centers k) hB hBC hCJ (hH j)
  let project := fun k (x : Space) ↦ frameProjection (centers k) (J • x)
  let taper := fun k (x : Space) ↦ radialCutoff hr hrR (x - (centers k : Space))
  let G := globalInwardHeatSourceAmbient A.P A.d Λ c ℓ H S.F K hK project taper (n + 2)
  have hF (k : ι) (j : ℕ) : RapidProfile a (∅ : Set (ℝ × ℝ)) (S.F k j).representative := by
    have h := ((S.defect k).regular j).1
    refine ⟨h.1, fun m d b _ ↦ ?_⟩
    simpa only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, pow_zero, mul_one]
      using h.2 m d b 0
  have hpacket (k : ι) : HasRapidTimeJets a (sphere 0 1) (fun z ↦
      (taper k z.2 : ℂ) *
        inwardOscillatoryHeatSourceAmbient A.P A.d Λ c ℓ (S.F k) (K k) (hK k) (n + 2)
          (z.1, project k z.2)) :=
    (hasRapidTimeJets_inwardOscillatoryHeatSourceAmbient A.P A.d Λ c ℓ (S.F k) (K k) (hK k)
      (n + 2) (fun j hj ↦
        (hslow j (by omega)).inwardChartSlowPotential (centers k) hB hBC hCJ)
      (fun j _ ↦ hF k j)).taper_comp_space
        ((contDiff_frameProjection (centers k)).comp (contDiff_id.const_smul J))
        (Complex.ofRealCLM.contDiff.comp
          ((contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)))
        (isCompact_sphere _ _) (fun _ _ ↦ mem_univ _)
  have hG : HasRapidTimeJets a (sphere 0 1) G := by
    unfold G globalInwardHeatSourceAmbient
    exact rapidTimeJets_add
      (hasRapidTimeJets_inwardSlowHeatSource c ℓ (n + 2) (fun j hj ↦ hslow j (by omega)))
      (rapidTimeJets_finset_sum Finset.univ (fun k _ ↦ hpacket k))
  have hsource (t : Ici a) (y : UnitSphere) :
      G (t, y) = InwardSmoothBackground.packetSource S.H A.P A.d Λ c ℓ S.F centers
        hr hrR hB hBC hCJ (n + 2) t y := by
    change G (t, y) = inwardPacketHeatSource A.P A.d Λ c ℓ H hH S.F centers
      hr hrR hB hBC hCJ (n + 2) t y
    rw [show G (t, y) = _ from globalInwardHeatSourceAmbient_apply
      A.P A.d Λ c ℓ H S.F K hK project taper (n + 2) t (y : Space),
      inwardPacketHeatSource, globalInwardHeatSource, globalInwardHeatSource,
      inward_slow_heat_source_comp_chart a c ℓ H (fun z : UnitSphere ↦ (z : Space))]
    rfl
  have him (t : Ici a) (y : UnitSphere) : (G (t, y)).im = 0 := by
    rw [hsource]
    change (inwardPacketHeatSource A.P A.d Λ c ℓ H hH S.F centers
      hr hrR hB hBC hCJ (n + 2) t y).im = 0
    rw [← inwardPacketHeatSourceAmbient_restrict A.P A.d Λ c ℓ H hH S.F centers
      hr hrR hB hBC hCJ (n + 2) t y]
    exact im_inward_packet_heat_source_ambient_eq_zero A.P A.d Λ c ℓ H hH S.F centers
      hr hrR hB hBC hCJ (n + 2) (fun _ _ _ _ _ ↦ Complex.conj_ofReal _)
      (fun k j _ ↦ ((S.defect k).regular j).2) t.property y
  obtain ⟨f, hf, htrace, hrapid⟩ := hG.exists_contDiff_real_sphere_extension
  refine ⟨f, hf, ?_, fun t y ↦ ?_, hrapid⟩
  · simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      hrapid.hasScaledSphereSourceDecay ((hB.trans hBC).trans hCJ) ha hs Complex.reCLM
  · rw [← hsource t y]
    exact Complex.ext (by rw [Complex.ofReal_re, htrace t y]) (by rw [Complex.ofReal_im, him t y])

end NLW
