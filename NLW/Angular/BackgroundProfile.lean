module

public import NLW.Angular.HeatRegularity
public import NLW.Angular.HigherPatching
public import NLW.Angular.ResonantRapidity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real joint background profiles in projection charts

The slow spherical potential is pulled back to the plane and multiplied by
the same Euclidean bump used in the construction of the patched heat source.
-/

public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace NLW

open SlowProfile

noncomputable section

private theorem contDiff_backgroundPlanarCoordinates :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2))) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  refine e.contDiff.comp (contDiff_pi.mpr ?_)
  intro j
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd

private theorem continuous_backgroundPlanarNorm : Continuous frameChartPlanarNorm :=
  contDiff_backgroundPlanarCoordinates.continuous.norm

private theorem continuous_backgroundRadius :
    Continuous (fun z : ProfilePoint ↦ frameChartPlanarNorm z.2) :=
  continuous_backgroundPlanarNorm.comp continuous_snd

/-- The real ambient background, lifted into the joint Fourier mode of a
projection chart. Taking the two cutoff radii to be `5 * D` and `6 * D`
gives the cutoff used for the inward profiles. -/
@[expose] def inwardBackgroundProfile {a J B C : ℝ} (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (G : ℝ × Space → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))) : SlowProfile a :=
  zeroMode (inwardChartSlowPotential p J hB hBC (fun w ↦ (G w : ℂ)))
    (contDiffOn_inwardChartSlowPotential p hB hBC hCJ (Complex.ofRealCLM.contDiff.comp_contDiffOn hG))

/-- Every slice of the background lies in the joint frequency. Its joint
coefficient is the cutoff pullback of the real ambient function. -/
theorem inwardBackgroundProfile_apply {a J B C : ℝ} (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (G : ℝ × Space → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (z : profileDomain a) (q : WaveLattice) :
    inwardBackgroundProfile (J := J) p hB hBC hCJ G hG z q =
      ((inwardPlanarBump hB hBC !₂[z.val.2.1, z.val.2.2] *
        G (z.val.1, J⁻¹ • frameChart p J z.val.2) : ℝ) : ℂ) * latticeDelta q := by
  rw [inwardBackgroundProfile, zeroMode_apply, inwardChartSlowPotential, Complex.ofReal_mul]

variable {a J B C : ℝ} (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
  {G : ℝ × Space → ℝ} (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))

/-- The background vanishes at every nonzero pair. -/
theorem inwardBackgroundProfile_apply_of_ne_zero (z : profileDomain a) {q : WaveLattice}
    (hq : q ≠ 0) : inwardBackgroundProfile p hB hBC hCJ G hG z q = 0 := by
  rw [inwardBackgroundProfile_apply, latticeDelta, ite_eq_right hq, mul_zero]

/-- Every background coefficient is fixed by complex conjugation. -/
theorem inwardBackgroundProfile_conj_apply (z : profileDomain a) (q : WaveLattice) :
    conj (inwardBackgroundProfile p hB hBC hCJ G hG z q) =
      inwardBackgroundProfile p hB hBC hCJ G hG z q := by
  by_cases hq : q = 0
  · subst q
    rw [inwardBackgroundProfile_apply]
    simp only [latticeDelta, ite_true, mul_one, Complex.conj_ofReal]
  · rw [inwardBackgroundProfile_apply_of_ne_zero p hB hBC hCJ hG z hq, map_zero]

/-- The real background has conjugate-symmetric Fourier slices. -/
theorem inwardBackgroundProfile_conjSymmetric (z : profileDomain a) :
    LatticeConjSymmetric (inwardBackgroundProfile p hB hBC hCJ G hG z) := by
  intro q
  rw [inwardBackgroundProfile_conj_apply]
  by_cases hq : q = 0
  · rw [hq, neg_zero]
  · rw [inwardBackgroundProfile_apply_of_ne_zero p hB hBC hCJ hG z hq,
      inwardBackgroundProfile_apply_of_ne_zero p hB hBC hCJ hG z (neg_ne_zero.mpr hq)]

/-- The coefficient is zero outside the open outer disk, including its boundary. -/
theorem inwardBackgroundProfile_apply_of_radius_le (z : profileDomain a) (q : WaveLattice)
    (hz : C ≤ frameChartPlanarNorm z.val.2) :
    inwardBackgroundProfile p hB hBC hCJ G hG z q = 0 := by
  rw [inwardBackgroundProfile_apply, (inwardPlanarBump hB hBC).zero_of_le_dist
    (by simpa only [inwardPlanarBump, dist_zero_right] using hz),
    zero_mul, Complex.ofReal_zero, zero_mul]

/-- On the closed inner disk the joint value is the uncut pullback. -/
theorem inwardBackgroundProfile_apply_zero_on_core (z : profileDomain a)
    (hz : frameChartPlanarNorm z.val.2 ≤ B) :
    inwardBackgroundProfile p hB hBC hCJ G hG z 0 =
      (G (z.val.1, J⁻¹ • frameChart p J z.val.2) : ℂ) := by
  rw [inwardBackgroundProfile_apply, (inwardPlanarBump hB hBC).one_of_mem_closedBall
    (by simpa only [inwardPlanarBump, mem_closedBall, dist_zero_right] using hz),
    one_mul]
  simp only [latticeDelta, ite_true, mul_one]

/-- The representative agrees locally within the time slab with the uncut
pullback on the open inner disk. This includes the base time. -/
theorem inwardBackgroundProfile_eventuallyEq_on_core (z : profileDomain a)
    (hz : frameChartPlanarNorm z.val.2 < B) :
    (fun w ↦ (inwardBackgroundProfile p hB hBC hCJ G hG).representative w 0)
      =ᶠ[𝓝[profileDomain a] z.val]
      (fun w : ProfilePoint ↦ (G (w.1, J⁻¹ • frameChart p J w.2) : ℂ)) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_backgroundRadius continuous_const).mem_nhds hz)] with w hw hcore
  exact ((inwardBackgroundProfile p hB hBC hCJ G hG).representative_apply ⟨w, hw⟩ 0).trans
    (inwardBackgroundProfile_apply_zero_on_core p hB hBC hCJ hG ⟨w, hw⟩ (le_of_lt hcore))

/-- Every slow within-jet of the joint coefficient agrees with the
corresponding uncut jet on the open inner disk. -/
theorem inwardBackgroundProfile_iteratedFDerivWithin_on_core (n : ℕ) (z : profileDomain a)
    (hz : frameChartPlanarNorm z.val.2 < B) :
    iteratedFDerivWithin ℝ n
      (fun w ↦ (inwardBackgroundProfile p hB hBC hCJ G hG).representative w 0)
        (profileDomain a) z.val =
    iteratedFDerivWithin ℝ n (fun w : ProfilePoint ↦ (G (w.1, J⁻¹ • frameChart p J w.2) : ℂ))
      (profileDomain a) z.val :=
  ((inwardBackgroundProfile_eventuallyEq_on_core p hB hBC hCJ hG z hz).iteratedFDerivWithin
    (𝕜 := ℝ) n).eq_of_nhdsWithin z.property

/-- The closed planar disk contains the spatial support, relative to the
closed time slab, of every coefficient of the cutoff profile. -/
theorem tsupport_inwardBackgroundProfile_subset (q : WaveLattice) :
    tsupport (fun z : profileDomain a ↦ inwardBackgroundProfile p hB hBC hCJ G hG z q) ⊆
      {z | frameChartPlanarNorm z.val.2 ≤ C} := by
  apply closure_minimal
  · intro z hz
    exact le_of_not_gt fun h ↦ hz
      (inwardBackgroundProfile_apply_of_radius_le p hB hBC hCJ hG z q h.le)
  · exact isClosed_le (continuous_backgroundRadius.comp continuous_subtypeVal) continuous_const

private theorem isCompact_backgroundDisk (R : ℝ) :
    IsCompact {y : ℝ × ℝ | frameChartPlanarNorm y ≤ R} := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) R).of_isClosed_subset
    (isClosed_le continuous_backgroundPlanarNorm continuous_const) ?_
  intro y hy
  change frameChartPlanarNorm y ≤ R at hy
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  apply (max_le ?_ ?_).trans hy
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, frameChart_pair_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, frameChart_pair_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem exists_background_chart_jet_bounds (hCJ : C < J) (n : ℕ) (hn : 1 ≤ n) :
    ∃ K ≥ (0 : ℝ), ∀ z : ProfilePoint, frameChartPlanarNorm z.2 ≤ C →
      ‖iteratedFDeriv ℝ n (fun w : ProfilePoint ↦ (w.1, J⁻¹ • frameChart p J w.2)) z‖ ≤ K := by
  let F : ProfilePoint → ℝ × Space := fun w ↦ (w.1, J⁻¹ • frameChart p J w.2)
  let O : Set ProfilePoint := {z | frameChartPlanarNorm z.2 < J}
  have hO : IsOpen O := isOpen_lt continuous_backgroundRadius continuous_const
  have hF : ContDiffOn ℝ ∞ F O := by
    intro w hw
    exact (contDiff_fst.contDiffAt.prodMk
      (((contDiffAt_frameChart p hw).comp w contDiff_snd.contDiffAt).const_smul _)).contDiffWithinAt
  have hcont : ContinuousOn (iteratedFDeriv ℝ n F) O :=
    ((hF.continuousOn_iteratedFDerivWithin (by simp) hO.uniqueDiffOn).congr
      fun w hw ↦ (iteratedFDerivWithin_of_isOpen n hO hw).symm)
  obtain ⟨K, hK⟩ := (isCompact_backgroundDisk C).bddAbove_image
    (hcont.norm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h ↦ show frameChartPlanarNorm _ < J from lt_of_le_of_lt h hCJ))
  refine ⟨max 0 K, le_max_left _ _, fun z hz ↦ ?_⟩
  have hbound : ‖iteratedFDeriv ℝ n F (0, z.2)‖ ≤ K := hK (mem_image_of_mem _ hz)
  have hshift : (fun w : ProfilePoint ↦ F (w + (z.1, 0))) = fun w ↦ F w + (z.1, 0) := by
    funext w
    simp only [F, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero]
  have heq := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) n (z.1, 0) (0, z.2)
  rw [hshift, iteratedFDeriv_add_const_apply hn] at heq
  simp only [Prod.mk_add_mk, zero_add, add_zero] at heq
  change ‖iteratedFDeriv ℝ n F z‖ ≤ _
  rw [← heq]
  exact hbound.trans (le_max_right 0 K)

private theorem exists_background_bump_jet_bounds (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ z : ProfilePoint, frameChartPlanarNorm z.2 ≤ C →
      ‖iteratedFDeriv ℝ n (fun w : ProfilePoint ↦
        inwardPlanarBump hB hBC !₂[w.2.1, w.2.2]) z‖ ≤ K := by
  let b : ProfilePoint → ℝ := fun w ↦ inwardPlanarBump hB hBC !₂[w.2.1, w.2.2]
  have hb : ContDiff ℝ ∞ b :=
    (inwardPlanarBump hB hBC).contDiff.comp (contDiff_backgroundPlanarCoordinates.comp contDiff_snd)
  have hcont := (hb.continuous_iteratedFDeriv (m := n) (by simp)).norm
  obtain ⟨K, hK⟩ := (isCompact_backgroundDisk C).bddAbove_image
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine ⟨max 0 K, le_max_left _ _, fun z hz ↦ ?_⟩
  have hbound : ‖iteratedFDeriv ℝ n b (0, z.2)‖ ≤ K := hK (mem_image_of_mem _ hz)
  have hshift : (fun w : ProfilePoint ↦ b (w + (z.1, 0))) = b := by
    funext w
    simp only [b, Prod.snd_add, add_zero]
  have heq := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := b) n (z.1, 0) (0, z.2)
  rw [hshift] at heq
  simp only [Prod.mk_add_mk, zero_add, add_zero] at heq
  change ‖iteratedFDeriv ℝ n b z‖ ≤ _
  rw [← heq]
  exact hbound.trans (le_max_right 0 K)

/-- The cutoff preserves any nonnegative time majorant for the ambient jets
on the lifted closed outer disk. Its constant depends on the chart, bump,
and derivative order. -/
theorem exists_norm_inwardBackgroundProfile_jet_le (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ W : ℝ → ℝ, (∀ t ≥ a, 0 ≤ W t) →
    (∀ i ≤ n, ∀ (z : profileDomain a), frameChartPlanarNorm z.val.2 ≤ C →
      ‖iteratedFDerivWithin ℝ i G (Ici a ×ˢ (univ : Set Space))
        (z.val.1, J⁻¹ • frameChart p J z.val.2)‖ ≤ W z.val.1) →
    ∀ (z : profileDomain a) (q : WaveLattice) (j : ℕ),
      latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n
          (fun w ↦ (inwardBackgroundProfile p hB hBC hCJ G hG).representative w q)
          (profileDomain a) z.val‖ ≤ K * W z.val.1 := by
  let O : Set ProfilePoint := {z | frameChartPlanarNorm z.2 < J}
  let s : Set ProfilePoint := Ici a ×ˢ frameChartDisk J
  let T : Set (ℝ × Space) := Ici a ×ˢ univ
  let F : ProfilePoint → ℝ × Space := fun w ↦ (w.1, J⁻¹ • frameChart p J w.2)
  let b : ProfilePoint → ℝ := fun w ↦ inwardPlanarBump hB hBC !₂[w.2.1, w.2.2]
  have hO : IsOpen O := isOpen_lt continuous_backgroundRadius continuous_const
  have hdisk : IsOpen (frameChartDisk J) := isOpen_lt continuous_backgroundPlanarNorm continuous_const
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod hdisk.uniqueDiffOn
  have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hs_eq : s = profileDomain a ∩ O := by
    ext w
    simp only [s, profileDomain, O, mem_inter_iff, mem_prod, mem_univ, and_true,
      frameChartDisk, mem_ofPred_eq]
  have hF : ContDiffOn ℝ ∞ F s := by
    intro w hw
    exact (contDiff_fst.contDiffAt.prodMk (((contDiffAt_frameChart p hw.2).comp w
      contDiff_snd.contDiffAt).const_smul _)).contDiffWithinAt
  have hb : ContDiff ℝ ∞ b :=
    (inwardPlanarBump hB hBC).contDiff.comp (contDiff_backgroundPlanarCoordinates.comp contDiff_snd)
  have hmap : MapsTo F s T := fun w hw ↦ ⟨hw.1, mem_univ _⟩
  have hchart (i : ℕ) :
      ∃ K ≥ (0 : ℝ), ∀ z : ProfilePoint, frameChartPlanarNorm z.2 ≤ C → 1 ≤ i →
      ‖iteratedFDeriv ℝ i F z‖ ≤ K := by
    by_cases hi : 1 ≤ i
    · obtain ⟨K, hK, hbnd⟩ := exists_background_chart_jet_bounds p hCJ i hi
      exact ⟨K, hK, fun z hz _ ↦ hbnd z hz⟩
    · exact ⟨0, le_rfl, fun _ _ h ↦ (hi h).elim⟩
  choose L hL hchart using hchart
  choose M hM hbump using exists_background_bump_jet_bounds hB hBC
  let R : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), L i
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hL i)
  let K : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * M i * ((n - i).factorial * R ^ (n - i))
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ ↦ by have := hM i; positivity)
  refine ⟨K, hK, ?_⟩
  intro W hW hGbound z q j
  rw [(inwardBackgroundProfile p hB hBC hCJ G hG).iteratedFDerivWithin_representative_eq
    (fun w m ↦ ((b w * G (F w) : ℝ) : ℂ) * latticeDelta m)
    (fun w m ↦ (inwardBackgroundProfile_apply p hB hBC hCJ G hG w m).symm) n z q]
  by_cases hq : q = 0
  · subst q
    have hw₀ : latticeWeight 0 = 1 := by norm_num [latticeWeight, quadHeight]
    simp only [hw₀, one_pow, one_mul, latticeDelta, ite_true, mul_one]
    by_cases hz : frameChartPlanarNorm z.val.2 ≤ C
    · have hzO : z.val ∈ O := hz.trans_lt hCJ
      have hzn := hO.mem_nhds hzO
      have hzs : z.val ∈ s := ⟨z.property.1, hzO⟩
      rw [← iteratedFDerivWithin_inter (f := fun w ↦ ((b w * G (F w) : ℝ) : ℂ)) hzn,
        ← hs_eq]
      have hprod : ContDiffOn ℝ ∞ (fun w ↦ b w * G (F w)) s :=
        hb.contDiffOn.mul (hG.comp hF hmap)
      rw [show (fun w ↦ ((b w * G (F w) : ℝ) : ℂ)) =
        Complex.ofRealLI ∘ (fun w ↦ b w * G (F w)) from rfl,
        Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hprod _ hzs) hs hzs (by simp)]
      have hcomp (m : ℕ) (hm : m ≤ n) :
          ‖iteratedFDerivWithin ℝ m (G ∘ F) s z.val‖ ≤
            (m.factorial : ℝ) * W z.val.1 * R ^ m := by
        apply norm_iteratedFDerivWithin_comp_le hG hF (by simp) hT hs hmap hzs
          (fun i hi ↦ hGbound i (hi.trans hm) z hz)
        intro i hi him
        have hFat : ContDiffAt ℝ ∞ F z.val :=
          contDiff_fst.contDiffAt.prodMk (((contDiffAt_frameChart p hzO).comp z.val
            contDiff_snd.contDiffAt).const_smul _)
        have hle : ‖iteratedFDerivWithin ℝ i F s z.val‖ ≤ L i := by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hFat.of_le (by simp)) hzs]
          exact hchart i z.val hz hi
        exact hle.trans ((Finset.single_le_sum (fun k _ ↦ hL k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (him.trans hm)))).trans
          ((le_add_of_nonneg_left zero_le_one).trans (by
            simpa only [pow_one] using pow_le_pow_right₀ hR hi)))
      have hbnd (i : ℕ) : ‖iteratedFDerivWithin ℝ i b s z.val‖ ≤ M i := by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hb.contDiffAt.of_le (by simp)) hzs]
        exact hbump i z.val hz
      refine (norm_iteratedFDerivWithin_mul_le hb.contDiffOn (hG.comp hF hmap)
        hs hzs (n := n) (by simp)).trans ?_
      rw [show K * W z.val.1 = ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * M i * ((n - i).factorial * R ^ (n - i))) * W z.val.1
        from Finset.sum_mul _ _ _]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ (n.choose i : ℝ) * M i * ((n - i).factorial * W z.val.1 * R ^ (n - i)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hbnd i) (Nat.cast_nonneg _))
            (hcomp _ (Nat.sub_le ..)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hM i))
        _ = _ := by ring
    · have he : (fun w ↦ ((b w * G (F w) : ℝ) : ℂ)) =ᶠ[𝓝[profileDomain a] z.val]
          (fun _ ↦ (0 : ℂ)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_backgroundRadius).mem_nhds (lt_of_not_ge hz))]
          with w hw
        have hw' : C < frameChartPlanarNorm w.2 := hw
        rw [show b w = 0 from (inwardPlanarBump hB hBC).zero_of_le_dist
          (by simpa only [dist_zero_right, inwardPlanarBump] using hw'.le),
          zero_mul, Complex.ofReal_zero]
      rw [(he.iteratedFDerivWithin (𝕜 := ℝ) n).eq_of_nhdsWithin z.property,
        iteratedFDerivWithin_fun_zero, norm_zero]
      exact mul_nonneg hK (hW _ z.property.1)
  · simp only [latticeDelta, ite_eq_right hq, mul_zero, iteratedFDerivWithin_fun_zero,
      norm_zero, mul_zero]
    exact mul_nonneg hK (hW _ z.property.1)

/-- Polynomial time bounds for the ambient solution on the lifted outer disk
imply the polynomial growth condition used by the inward successor. Uniform
bounds or decay give the special case of time exponent zero. -/
theorem hasPolynomialTimeGrowth_inwardBackgroundProfile
    (hbound : ∀ n : ℕ, ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
      ∀ i ≤ n, ∀ z : profileDomain a, frameChartPlanarNorm z.val.2 ≤ C →
        ‖iteratedFDerivWithin ℝ i G (Ici a ×ˢ (univ : Set Space))
          (z.val.1, J⁻¹ • frameChart p J z.val.2)‖ ≤ A * (1 + |z.val.1|) ^ k) :
    HasPolynomialTimeGrowth (inwardBackgroundProfile p hB hBC hCJ G hG) := by
  intro n j
  obtain ⟨A, k, hA, hbound⟩ := hbound n
  choose K hK hcut using fun i ↦ exists_norm_inwardBackgroundProfile_jet_le p hB hBC hCJ hG i
  let M := ∑ i ∈ Finset.range (n + 1), K i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ hK i
  refine ⟨M * A, k, mul_nonneg hM hA, fun i hi z hz q ↦ ?_⟩
  have hA' (t : ℝ) : 0 ≤ A * (1 + |t|) ^ k :=
    mul_nonneg hA (pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _)
  refine (hcut i (fun t ↦ A * (1 + |t|) ^ k) (fun t _ ↦ hA' t)
    (fun m hm ↦ hbound m (hm.trans hi)) ⟨z, hz⟩ q j).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun m _ ↦ hK m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (hA' z.1)

/-- Uniform bounds for the ambient jets on the lifted disk, in particular
bounds with a decaying time weight on a nonnegative slab, give exponent zero
in the successor's time-growth condition. -/
theorem hasPolynomialTimeGrowth_inwardBackgroundProfile_of_decay {b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (hbound : ∀ n : ℕ, ∃ A ≥ (0 : ℝ),
      ∀ i ≤ n, ∀ z : profileDomain a, frameChartPlanarNorm z.val.2 ≤ C →
        ‖iteratedFDerivWithin ℝ i G (Ici a ×ˢ (univ : Set Space))
          (z.val.1, J⁻¹ • frameChart p J z.val.2)‖ ≤ A * (1 + z.val.1 / b)⁻¹) :
    HasPolynomialTimeGrowth (inwardBackgroundProfile p hB hBC hCJ G hG) := by
  apply hasPolynomialTimeGrowth_inwardBackgroundProfile p hB hBC hCJ hG
  intro n
  obtain ⟨A, hA, hjet⟩ := hbound n
  refine ⟨A, 0, hA, fun i hi z hz ↦ ?_⟩
  have hden : 1 ≤ 1 + z.val.1 / b :=
    le_add_of_nonneg_right (div_nonneg (ha.trans z.property.1) hb.le)
  have hinv : (1 + z.val.1 / b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  simpa only [pow_zero] using
    (hjet i hi z hz).trans (mul_le_mul_of_nonneg_left hinv hA)

/-- The joint coefficient recovers the spherical value at projection points
within the physical chord core. This applies to an ambient extension of a
real spherical heat solution. -/
theorem inwardBackgroundProfile_apply_zero_at_projection (t : Ici a) (y : UnitSphere)
    (hy : J * dist y p ≤ B) :
    inwardBackgroundProfile p hB hBC hCJ G hG
      ⟨(t, frameProjection p (J • (y : Space))), t.property, mem_univ _⟩ 0 =
      (G (t, y) : ℂ) := by
  rw [inwardBackgroundProfile, zeroMode_apply]
  simp only [latticeDelta, ite_true, mul_one]
  exact inward_chart_slow_potential_eq p y ((hB.trans hBC).trans hCJ) hB hBC hCJ
    (fun w ↦ (G w : ℂ)) t hy

/-- Complexifying the real extension gives exactly the chart zero mode used
in the patched higher spherical heat source. -/
theorem inwardBackgroundProfile_eq_zeroMode :
    inwardBackgroundProfile p hB hBC hCJ G hG =
      zeroMode (inwardChartSlowPotential p J hB hBC (fun w ↦ (G w : ℂ)))
        (contDiffOn_inwardChartSlowPotential p hB hBC hCJ
          (Complex.ofRealCLM.contDiff.comp_contDiffOn hG)) := rfl

/-- The cutoff profile depends only on the values on the spherical
time slab. Different smooth ambient extensions give the same slow profile. -/
theorem inwardBackgroundProfile_congr_sphere {V : ℝ × Space → ℝ}
    (hV : ContDiffOn ℝ ∞ V (Ici a ×ˢ (univ : Set Space)))
    (hGV : ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = V (t, y)) :
    inwardBackgroundProfile p hB hBC hCJ G hG = inwardBackgroundProfile p hB hBC hCJ V hV := by
  apply SlowProfile.ext
  intro z q
  by_cases hz : C ≤ frameChartPlanarNorm z.val.2
  · rw [inwardBackgroundProfile_apply_of_radius_le p hB hBC hCJ hG z q hz,
      inwardBackgroundProfile_apply_of_radius_le p hB hBC hCJ hV z q hz]
  · have hJ : 0 < J := (hB.trans hBC).trans hCJ
    have hlift : ‖J⁻¹ • frameChart p J z.val.2‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJ),
        norm_frameChart p ((lt_of_not_ge hz).trans hCJ).le, inv_mul_cancel₀ hJ.ne']
    let y : UnitSphere := ⟨_, mem_sphere_zero_iff_norm.mpr hlift⟩
    rw [inwardBackgroundProfile_apply, inwardBackgroundProfile_apply,
      show G (z.val.1, J⁻¹ • frameChart p J z.val.2) =
        V (z.val.1, J⁻¹ • frameChart p J z.val.2) from hGV z.val.1 z.property.1 y]

/-- The real inhomogeneous spherical inverse gives a cutoff joint profile.
On the physical chord core its joint value is the heat solution itself. -/
theorem exists_inwardBackgroundProfile_angularHeatInverse
    {a J b c B C : ℝ} {f : ℝ → Space → ℝ} (p : UnitSphere)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hdec : HasScaledSphereSourceDecay J a c f) :
    ∃ (G : ℝ × Space → ℝ)
      (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))),
      (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y) ∧
      ∀ (t : Ici a) (y : UnitSphere), J * dist y p ≤ B →
        inwardBackgroundProfile p hB hBC hCJ G hG
          ⟨(t, frameProjection p (J • (y : Space))), t.property, mem_univ _⟩ 0 =
          (angularHeatInverse (1 / (2 * J)) b a f t y : ℂ) := by
  obtain ⟨G, hG, hU⟩ := exists_contDiffOn_angularHeatInverse_joint_extension hf
    ((hB.trans hBC).trans hCJ) ha hb hc hcb hdec
  refine ⟨G, hG, hU, fun t y hy ↦ ?_⟩
  rw [inwardBackgroundProfile_apply_zero_at_projection p hB hBC hCJ hG t y hy, hU t t.property y]

/-- The cutoff of the slow functions in Section 3.5 equals one through planar radius `5 * D` and
vanishes from radius `6 * D` onward. -/
@[expose] def inwardBackgroundProfileFiveSix {a J D : ℝ} (p : UnitSphere)
    (hD : 0 < D) (hDJ : 6 * D < J) (G : ℝ × Space → ℝ)
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))) : SlowProfile a :=
  inwardBackgroundProfile p (B := 5 * D) (C := 6 * D) (by positivity) (by linarith) hDJ G hG

/-- All joint within-jets on the closed radius-`3 * D` packet core are the
uncut chart jets, including at the initial time. -/
theorem inwardBackgroundProfileFiveSix_iteratedFDerivWithin_on_packet_core {a J D : ℝ}
    (p : UnitSphere) (hD : 0 < D) (hDJ : 6 * D < J) {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (n : ℕ) (z : profileDomain a) (hz : frameChartPlanarNorm z.val.2 ≤ 3 * D) :
    iteratedFDerivWithin ℝ n
      (fun w ↦ (inwardBackgroundProfileFiveSix p hD hDJ G hG).representative w 0)
      (profileDomain a) z.val =
    iteratedFDerivWithin ℝ n (fun w : ProfilePoint ↦ (G (w.1, J⁻¹ • frameChart p J w.2) : ℂ))
      (profileDomain a) z.val := by
  unfold inwardBackgroundProfileFiveSix
  exact inwardBackgroundProfile_iteratedFDerivWithin_on_core p _ _ hDJ hG n z
    (hz.trans_lt (by linarith))

/-- The real cutoff at radii `5 * D` and `6 * D` satisfies the three
background premises of the joint inward successor. -/
theorem inwardBackgroundProfileFiveSix_successor_conditions {a J D : ℝ}
    (p : UnitSphere) (hD : 0 < D) (hDJ : 6 * D < J) {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
    (hbound : ∀ n : ℕ, ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
      ∀ i ≤ n, ∀ z : profileDomain a, frameChartPlanarNorm z.val.2 ≤ 6 * D →
        ‖iteratedFDerivWithin ℝ i G (Ici a ×ˢ (univ : Set Space))
          (z.val.1, J⁻¹ • frameChart p J z.val.2)‖ ≤ A * (1 + |z.val.1|) ^ k) :
    let H := inwardBackgroundProfileFiveSix p hD hDJ G hG
    (∀ (z : profileDomain a) q, q ≠ 0 → H z q = 0) ∧
      HasPolynomialTimeGrowth H ∧
      (∀ z : profileDomain a, conj (H z 0) = H z 0) := by
  unfold inwardBackgroundProfileFiveSix
  exact ⟨fun z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero p _ _ hDJ hG z hq,
    hasPolynomialTimeGrowth_inwardBackgroundProfile p _ _ hDJ hG hbound,
    fun z ↦ inwardBackgroundProfile_conj_apply p _ _ hDJ hG z 0⟩

end

end NLW
