module

public import NLW.Scalar.LevelGapOrderedSplits

import all NLW.Scalar.LevelGapUniformCosts
import all NLW.Scalar.LevelLowerTimeJetEnvelopes
import all NLW.Scalar.LevelGapUniformSymbol
import NLW.Scalar.LevelGapSymbolCurves
import all NLW.Scalar.LevelScheduleBadOutput
import all NLW.Scalar.LevelGapNeighborCost
import NLW.Scalar.LevelGapHillMoments
import all NLW.Scalar.LevelGapPrincipalSynthesis
import NLW.Scalar.LevelGapPrincipalMoments
import all NLW.Scalar.LevelGapRealizedRows
import all NLW.Scalar.LevelGapRealizedBudget
import all NLW.Scalar.LevelGapDisplacementEstimate
import NLW.Scalar.LevelGapDriftPairing
import all NLW.Scalar.LevelGapCommutatorDecomposition

/-! # Physical slice data for the level-gap reconstruction

Section 9.2, Lemma 9.4: cutoff covector jets and the radial insertion have scale-uniform moment
constants from normalized spatial jets. The principal rows are identified with the physical free
rows, and the cutoff and Poisson bounds supply the corresponding analytic data for Weyl synthesis.

Time jets are taken at fixed physical frequency. Only afterwards do we
freeze the scale and change covectors in the slice.
-/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "Σ" => (volume + Measure.dirac (0 : Space))

local notation "metricJet" => fun (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (x : Space) (i : Fin 3) ↦
  iteratedDeriv (i : ℕ) (fun t ↦ levelScheduleMetric g t x) a

private theorem smooth_scaled_complement_slice
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ i l, ContDiff ℝ ∞ (g i l))
    (lo hi h δ a : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun q : Space × Space ↦ levelPhysicalTimeJet j
      (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi)
      ((a, q.1), (sourceScheduleScale h δ a)⁻¹ • q.2)) :=
  (contDiff_levelPhysicalTimeJet
    (contDiff_physicalLevelMetricComplement (schedule_scale_smooth h δ) hg lo hi) j).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_snd.const_smul _))

/-- Section 9.2, Lemma 9.4: the spatial Fourier envelope of a cutoff time jet controls every list of
 `k` unit scaled-covector derivatives, including the anchor atom. The moment constants are chosen
 before the metric, reference scale, slice and delays. They depend on `δ`, which is a theorem
 argument, but for fixed `δ` they are uniform in the metric `g`, `h`, `a` and the slices. -/
theorem exists_uniform_gap_complement_covector_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {lo hi c R J₀ J : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hJ₀ : 1 ≤ J₀) (hJ : 1 ≤ J)
    (δ : ℝ) (m k : ℕ) (j : Fin 3) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧
    ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i l, ContDiff ℝ ∞ (g i l)) →
      (∀ t x, x ∉ S → ∀ i l, g i l (t, x) = g i l (t, y₀)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ a
      ContDiff ℝ ∞ (metricJet g a) →
      (∀ i ≤ 10 + k, ∀ x, ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J₀ ^ i * J₀) →
      (∀ i ≤ 2 * (m + 5) + k, ∀ x,
        ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J ^ i * J / Real.sqrt H ^ i) →
      let p := fun q : Space × Space ↦ levelPhysicalTimeJet j
        (physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi) ((a, q.1), H⁻¹ • q.2)
      let f := fun (vs : List Space) (x ξ : Space) ↦ (levelCutoffCovectorJet vs p (x, H • ξ) : ℂ)
      (∀ vs, Measurable (uncurry (levelGapShiftAmplitude (f vs) (f vs y₀)))) ∧
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ vs, vs.length = k → (∀ v ∈ vs, ‖v‖ ≤ 1) →
          ∀ z ξ, ‖levelGapShiftAmplitude (f vs) (f vs y₀) z ξ‖ ≤ E z) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  choose C₀ hC₀ hl using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad hJ₀ δ n k j
  choose C₁ hC₁ hh' using fun n ↦ exists_levelPhysicalTimeJet_covector_spatial_bounds
    hlo hhi hc hR hrad hJ δ n k j
  let ι := {vs : List Space | vs.length = k ∧ ∀ v ∈ vs, ‖v‖ ≤ 1}
  obtain ⟨L, D, hL, hD, hb⟩ := uniform_gap_spatial_envelope (ι := ι) hS y₀ m hC₀ hC₁
  refine ⟨L, D, hL, hD, ?_⟩
  intro g h a hh hsmall hg hout htime hell H hjet hlo' hhi' p f
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hp : ContDiff ℝ ∞ p := smooth_scaled_complement_slice hg lo hi h δ a j
  have hfe (x ξ : Space) (hx : x ∉ S) : p (x, ξ) = p (y₀, ξ) := by
    dsimp only [p]
    rw [levelPhysicalTimeJet_eq_iteratedDeriv, levelPhysicalTimeJet_eq_iteratedDeriv]
    congr 1
    funext t
    simp only [physicalLevelMetricComplement, hout t x hx]
  have hf (vs : List Space) : ContDiff ℝ ∞ (uncurry (f vs)) :=
    Complex.ofRealCLM.contDiff.comp ((smooth_levelCutoffCovectorJet hp vs).comp
      (contDiff_fst.prodMk (contDiff_snd.const_smul _)))
  refine ⟨fun vs ↦ measurable_levelGapShiftAmplitude (hf vs).continuous.measurable
    (((hf vs).comp (contDiff_const.prodMk contDiff_id)).continuous.measurable), ?_⟩
  obtain ⟨E, hm, hn, hE, hi₀, hb₀, hi₁, hb₁⟩ := hb hH hsmall (fun vs : ι ↦ f vs)
    (fun vs ξ ↦ (hf vs).comp (contDiff_id.prodMk contDiff_const))
    (fun vs ξ ↦ closure_minimal (fun x hx ↦ by
      by_contra ho
      exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal
        (level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hy₀ hp hfe vs x (H • ξ) ho))))
      hS.isClosed)
    (fun vs n hn x ξ ↦ by
      simpa only [one_pow, div_one] using hl n g h a 1 hh one_pos hg htime hell hjet
        (fun i hi y ↦ by
          simpa only [one_pow, div_one] using hlo' i (hi.trans (Nat.add_le_add_right hn k)) y)
        vs vs.property.1 vs.property.2 x (H • ξ))
    (fun vs n hn x ξ ↦ hh' n g h a (Real.sqrt H) hh (Real.sqrt_pos.mpr hH) hg htime hell hjet
      (fun i hi ↦ hhi' i (hi.trans (Nat.add_le_add_right hn k)))
      vs vs.property.1 vs.property.2 x (H • ξ))
  exact ⟨E, hm, hn, fun vs hvs hv ↦ hE ⟨vs, hvs, hv⟩, hi₀, hb₀, hi₁, hb₁⟩

private theorem fderiv_gap_shift_scaled_apply
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} {p : Space × Space → ℝ}
    (hp : ContDiff ℝ ∞ p) (hext : ∀ x ξ, x ∉ S → p (x, ξ) = p (y₀, ξ))
    {H : ℝ} (hH : 0 < H) (z ξ v : Space) :
    let f (x η : Space) : ℂ := p (x, H • η)
    let d (x η : Space) : ℂ := levelCutoffCovectorJet [v] p (x, H • η)
    fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ v =
      H • levelGapShiftAmplitude d (d y₀) z ξ := by
  intro f d
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.ofRealCLM.contDiff.comp
    (hp.comp (contDiff_fst.prodMk (contDiff_snd.const_smul H)))
  have he : ContDiff ℝ ∞ (f y₀) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hx : ∀ x ν, x ∉ S → f x ν = f y₀ ν := fun x ν hx ↦ congrArg Complex.ofReal (hext x _ hx)
  have hs : ∀ ν, tsupport (fun x ↦ f x ν - f y₀ ν) ⊆ S := fun ν ↦
    closure_minimal (fun x hx' ↦ by
      by_contra ho
      exact hx' (sub_eq_zero.mpr (hx x ν ho))) hS.isClosed
  have hd (x η : Space) : fderiv ℝ (f x) η (H⁻¹ • v) = d x η := by
    let B : Space →L[ℝ] Space := H • ContinuousLinearMap.id ℝ Space
    have ha := ((hp.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable (by simp) (H • η))
    have h := (((Complex.ofRealCLM.hasFDerivAt).comp (H • η) ha.hasFDerivAt).comp η
      B.hasFDerivAt).fderiv
    change fderiv ℝ (f x) η = _ at h
    rw [h]
    change (Complex.ofRealCLM.comp (fderiv ℝ (fun u ↦ p (x, u)) (H • η)))
      (H • (H⁻¹ • v)) = _
    rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
    have hbase := ((Complex.ofRealCLM.hasFDerivAt).comp (H • η) ha.hasFDerivAt).fderiv
    exact (congrArg (fun A : Space →L[ℝ] ℂ ↦ A v) hbase).symm.trans
      (fderiv_level_gap_ofReal_slice_apply hp x (H • η) v)
  have hline := hasDerivAt_levelGapShiftAmplitude_frequency hS hf he hx H z ξ v
  simp only [hd] at hline
  have ht : HasDerivAt (fun s : ℝ ↦ ξ + (s * H⁻¹) • v) (H⁻¹ • v) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const H⁻¹).smul_const v).const_add ξ
  have hcomp := ((hasFDerivAt_levelGapShiftAmplitude hS hf he hs z ξ).differentiableAt.hasFDerivAt)
  have hc : HasFDerivAt (levelGapShiftAmplitude f (f y₀) z)
      (fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ) (ξ + (0 * H⁻¹) • v) := by
    simpa only [zero_mul, zero_smul, add_zero] using hcomp
  have hd' := hc.comp_hasDerivAt 0 ht
  rw [map_smul] at hd'
  have heq := hd'.unique hline
  rw [← heq, smul_smul, mul_inv_cancel₀ hH.ne', one_smul]

private theorem gap_clm_eq_sum (L : Space →L[ℝ] ℂ) :
    L = ∑ i : Fin 3, ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).toContinuousLinearMap
      (L (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  ext v
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v]
  change _ = ContinuousLinearMap.apply ℝ ℂ v (∑ i : Fin 3,
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).toContinuousLinearMap
      (L (EuclideanSpace.basisFun (Fin 3) ℝ i)))
  simp only [map_sum, map_smul, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smulRightL_apply_apply]
  rfl

private theorem contDiff_gap_shift_scaled
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {H : ℝ} (hH : 0 < H) (z : Space) (n : ℕ) :
    ∀ {p : Space × Space → ℝ}, ContDiff ℝ ∞ p →
      (∀ x ξ, x ∉ S → p (x, ξ) = p (y₀, ξ)) →
      let f (x η : Space) : ℂ := p (x, H • η)
      ContDiff ℝ n (levelGapShiftAmplitude f (f y₀) z) := by
  induction n with
  | zero =>
    intro p hp hext f
    have hf : ContDiff ℝ ∞ (uncurry f) := Complex.ofRealCLM.contDiff.comp
      (hp.comp (contDiff_fst.prodMk (contDiff_snd.const_smul H)))
    have hs : ∀ ν, tsupport (fun x ↦ f x ν - f y₀ ν) ⊆ S := fun ν ↦
      closure_minimal (fun x hx ↦ by
        by_contra ho
        exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal (hext x _ ho)))) hS.isClosed
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun ξ ↦
      (hasFDerivAt_levelGapShiftAmplitude hS hf (hf.comp (contDiff_const.prodMk contDiff_id))
        hs z ξ).continuousAt)
  | succ n ih =>
    intro p hp hext f
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun ξ ↦ ?_, fun h ↦ False.elim (by exact_mod_cast WithTop.coe_ne_top h), ?_⟩
    · have hf : ContDiff ℝ ∞ (uncurry f) := Complex.ofRealCLM.contDiff.comp
        (hp.comp (contDiff_fst.prodMk (contDiff_snd.const_smul H)))
      have hs : ∀ ν, tsupport (fun x ↦ f x ν - f y₀ ν) ⊆ S := fun ν ↦
        closure_minimal (fun x hx ↦ by
          by_contra ho
          exact hx (sub_eq_zero.mpr (congrArg Complex.ofReal (hext x _ ho)))) hS.isClosed
      exact (hasFDerivAt_levelGapShiftAmplitude hS hf (hf.comp (contDiff_const.prodMk contDiff_id))
        hs z ξ).differentiableAt
    · rw [funext fun ξ ↦ gap_clm_eq_sum (fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ)]
      apply ContDiff.sum
      intro i _
      let v := EuclideanSpace.basisFun (Fin 3) ℝ i
      change ContDiff ℝ n (fun ξ ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).toContinuousLinearMap
        (fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ v))
      let d (x η : Space) : ℂ := levelCutoffCovectorJet [v] p (x, H • η)
      have hd : (fun ξ ↦ fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ v) =
          fun ξ ↦ H • levelGapShiftAmplitude d (d y₀) z ξ :=
        funext fun ξ ↦ fderiv_gap_shift_scaled_apply hS hp hext hH z ξ v
      have hcd : ContDiff ℝ n (fun ξ ↦ fderiv ℝ (levelGapShiftAmplitude f (f y₀) z) ξ v) := by
        rw [hd]
        exact (ih (smooth_levelCutoffCovectorJet hp [v]) (fun x ξ hx ↦
            level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hy₀ hp hext [v] x ξ hx)).const_smul H
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).toContinuousLinearMap).contDiff).comp hcd

private theorem iteratedFDeriv_gap_shift_scaled_apply
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {p : Space × Space → ℝ} (hp : ContDiff ℝ ∞ p)
    (hext : ∀ x ξ, x ∉ S → p (x, ξ) = p (y₀, ξ)) {H : ℝ} (hH : 0 < H)
    (z : Space) (n : ℕ) (v : Fin n → Space) (ξ : Space) :
    let f (x η : Space) : ℂ := p (x, H • η)
    let d (x η : Space) : ℂ := levelCutoffCovectorJet (List.ofFn v) p (x, H • η)
    iteratedFDeriv ℝ n (levelGapShiftAmplitude f (f y₀) z) ξ v =
      H ^ n • levelGapShiftAmplitude d (d y₀) z ξ := by
  intro f d
  induction n generalizing ξ with
  | zero => simp [iteratedFDeriv_zero_apply, d, f, levelCutoffCovectorJet]
  | succ n ih =>
    let u := List.ofFn (Fin.tail v)
    let q := levelCutoffCovectorJet u p
    let F (x η : Space) : ℂ := q (x, H • η)
    have hq := smooth_levelCutoffCovectorJet hp u
    have hqt := fun x ξ hx ↦ level_cutoff_covector_jet_eq_exterior_anchor hS.isClosed hy₀ hp hext u x ξ hx
    have hD : DifferentiableAt ℝ (iteratedFDeriv ℝ n (levelGapShiftAmplitude f (f y₀) z)) ξ :=
      ((contDiff_gap_shift_scaled hS hy₀ hH z (n + 1) hp hext).iteratedFDeriv_right
        (m := 1) (by rw [Nat.cast_add]; exact add_comm _ _ |>.le)).differentiable (by simp) ξ
    rw [hD.iteratedFDeriv_succ_apply_left']
    rw [funext fun w ↦ ih (Fin.tail v) w]
    have hdiff := (contDiff_gap_shift_scaled hS hy₀ hH z 1 hq hqt).differentiable (by simp) ξ
    change (fderiv ℝ (H ^ n • levelGapShiftAmplitude F (F y₀) z) ξ) (v 0) = _
    rw [(hdiff.hasFDerivAt.const_smul (H ^ n)).fderiv]
    change H ^ n • fderiv ℝ (levelGapShiftAmplitude F (F y₀) z) ξ (v 0) = _
    rw [fderiv_gap_shift_scaled_apply hS hq hqt hH, smul_smul, ← pow_succ]
    have hlist : List.ofFn v = v 0 :: u := List.ofFn_succ
    simp only [d, hlist, levelCutoffCovectorJet]

private theorem norm_gap_multilinear_le_of_unit {n : ℕ} (L : Space [×n]→L[ℝ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v : Fin n → Space, (∀ i, ‖v i‖ ≤ 1) → ‖L v‖ ≤ C) :
    ‖L‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [L.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · let u (i : Fin n) := ‖v i‖⁻¹ • v i
    have hv (i : Fin n) : ‖v i‖ ≠ 0 := fun he ↦ hz ⟨i, norm_eq_zero.mp he⟩
    have hu (i : Fin n) : ‖u i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hv i)]
    have hrep : (fun i ↦ ‖v i‖ • u i) = v := funext fun i ↦ by
      rw [show u i = ‖v i‖⁻¹ • v i from rfl, smul_smul, mul_inv_cancel₀ (hv i), one_smul]
    calc
      ‖L v‖ = ‖L (fun i ↦ ‖v i‖ • u i)‖ := congrArg (fun w ↦ ‖L w‖) hrep.symm
      _ ≤ _ := ?_
    rw [L.map_smul_univ, norm_smul]
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb u hu) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private theorem gap_shift_scaled_jet_data
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {p : Space × Space → ℝ} (hp : ContDiff ℝ ∞ p)
    (hext : ∀ x ξ, x ∉ S → p (x, ξ) = p (y₀, ξ)) {H : ℝ} (hH : 0 < H)
    (N : ℕ) {E : Space → ℝ} (hE : ∀ z, 0 ≤ E z)
    (hb : ∀ vs : List Space, vs.length ≤ N → (∀ v ∈ vs, ‖v‖ ≤ 1) → ∀ z ξ,
      let d (x η : Space) : ℂ := levelCutoffCovectorJet vs p (x, H • η)
      ‖levelGapShiftAmplitude d (d y₀) z ξ‖ ≤ E z) :
    let f (x η : Space) : ℂ := p (x, H • η)
    let q := levelGapShiftAmplitude f (f y₀)
    Measurable (uncurry q) ∧ Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) ∧
    (∀ z, ContDiff ℝ N (q z)) ∧
    ∀ z ξ n, n ≤ N → ‖iteratedFDeriv ℝ n (q z) ξ‖ ≤ E z * H ^ n := by
  intro f q
  have hf (vs : List Space) : ContDiff ℝ ∞ (uncurry
      (fun x η ↦ (levelCutoffCovectorJet vs p (x, H • η) : ℂ))) := Complex.ofRealCLM.contDiff.comp
        ((smooth_levelCutoffCovectorJet hp vs).comp (contDiff_fst.prodMk (contDiff_snd.const_smul H)))
  have hm (vs : List Space) := measurable_levelGapShiftAmplitude (hf vs).continuous.measurable
    (((hf vs).comp ((contDiff_const (c := y₀)).prodMk contDiff_id)).continuous.measurable)
  refine ⟨hm [], ?_, fun z ↦ contDiff_gap_shift_scaled hS hy₀ hH z N hp hext, ?_⟩
  · rw [funext fun w : Space × Space ↦ gap_clm_eq_sum (fderiv ℝ (q w.1) w.2)]
    apply Finset.measurable_sum
    intro i _
    let v := EuclideanSpace.basisFun (Fin 3) ℝ i
    let d (x η : Space) : ℂ := levelCutoffCovectorJet [v] p (x, H • η)
    have hd : (fun w : Space × Space ↦ fderiv ℝ (q w.1) w.2 v) =
        fun w ↦ H • levelGapShiftAmplitude d (d y₀) w.1 w.2 :=
      funext fun w ↦ fderiv_gap_shift_scaled_apply hS hp hext hH w.1 w.2 v
    have hv : Measurable (fun w : Space × Space ↦ fderiv ℝ (q w.1) w.2 v) := by
      rw [hd]
      exact (hm [v]).const_smul H
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space ℂ
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.coord i).toContinuousLinearMap).continuous.measurable).comp hv
  · intro z ξ n hn
    apply norm_gap_multilinear_le_of_unit _ (mul_nonneg (hE z) (pow_nonneg hH.le _))
    intro v hv
    rw [iteratedFDeriv_gap_shift_scaled_apply hS hy₀ hp hext hH, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hH.le _), mul_comm (E z)]
    exact mul_le_mul_of_nonneg_left (hb (List.ofFn v) (by simpa only [List.length_ofFn] using hn)
      (fun w hw ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; exact hv i) z ξ)
      (pow_nonneg hH.le _)

private theorem gap_weighted_sum_moment {ι : Type*} [Fintype ι]
    (A : ι → Space → ℝ) (w : Space → ℝ) (C : ι → ℝ)
    (hi : ∀ i, Integrable (fun z ↦ A i z * w z) Σ)
    (hb : ∀ i, (∫ z, A i z * w z ∂Σ) ≤ C i) :
    Integrable (fun z ↦ (∑ i, A i z) * w z) Σ ∧
      (∫ z, (∑ i, A i z) * w z ∂Σ) ≤ ∑ i, C i := by
  simp only [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_le_sum fun i _ ↦ hb i

/-- Section 9.2, Lemma 9.4: supply the cutoff-side data of the five ordered splits for the actual
physical complement, including joint measurability of the covector derivative and all covector jets
through order three. The same envelope dominates the second time jet. For fixed `δ`, the constants
`L` and `D` are chosen after `δ` but before the metric `g`, `h`, `a` and the slices, so they are
uniform in those. -/
theorem exists_uniform_gap_complement_slice_data
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {lo hi c R J₀ J : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hJ₀ : 1 ≤ J₀) (hJ : 1 ≤ J)
    (δ : ℝ) (m : ℕ) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧
    ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i l, ContDiff ℝ ∞ (g i l)) →
      (∀ t x, x ∉ S → ∀ i l, g i l (t, x) = g i l (t, y₀)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ
      ContDiff ℝ ∞ (metricJet g a) →
      (∀ i ≤ 13, ∀ x, ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J₀ ^ i * J₀) →
      (∀ i ≤ 2 * (m + 5) + 3, ∀ x,
        ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J ^ i * J / Real.sqrt (H a) ^ i) →
      let q (j : Fin 3) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧ Integrable E Σ ∧
        (∀ j, Measurable (uncurry (q j))) ∧
        (∀ j, Measurable (fun p : Space × Space ↦ fderiv ℝ (q j p.1) p.2)) ∧
        (∀ j z, ContDiff ℝ 3 (q j z)) ∧
        (∀ j z ξ n, n ≤ 3 → ‖iteratedFDeriv ℝ n (q j z) ξ‖ ≤ E z * H a ^ n) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * (H a)⁻¹ ^ (m + 5) := by
  let I := Fin 3 × Fin 4
  choose L D hL hD hdata using fun i : I ↦ exists_uniform_gap_complement_covector_moments
    hS hy₀ hlo hhi hc hR hrad hJ₀ hJ δ m i.2 i.1
  refine ⟨∑ i, L i, ∑ i, D i, Finset.sum_nonneg (fun i _ ↦ hL i),
    Finset.sum_nonneg (fun i _ ↦ hD i), ?_⟩
  intro g h a hh hsmall hg hout htime hell H hjet hlow hhigh q
  have hHa : 0 < H a := mul_pos hh (Real.exp_pos _)
  have ha (i : I) := (hdata i g h a hh hsmall hg hout htime hell hjet
    (fun n hn ↦ hlow n (by have := i.2.isLt; omega))
    (fun n hn ↦ hhigh n (by have := i.2.isLt; omega))).2
  choose E hEm hEn hEb hEi₀ hE₀ hEi₁ hE₁ using ha
  let M (z : Space) := ∑ i, E i z
  have hMm : Measurable M := Finset.measurable_sum _ (fun i _ ↦ hEm i)
  have hMn (z : Space) : 0 ≤ M z := Finset.sum_nonneg (fun i _ ↦ hEn i z)
  have hle (i : I) (z : Space) : E i z ≤ M z :=
    Finset.single_le_sum (fun l _ ↦ hEn l z) (Finset.mem_univ i)
  have hM₀ := gap_weighted_sum_moment E (fun z ↦ (1 + ‖z‖) ^ 5) L hEi₀ hE₀
  have hM₁ := gap_weighted_sum_moment E (fun z ↦ (1 + ‖z‖) ^ (2 * m + 5))
    (fun i ↦ D i * (H a)⁻¹ ^ (m + 5)) hEi₁ hE₁
  have hMi : Integrable M Σ := hM₀.1.mono' hMm.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (hMn z)]
    exact le_mul_of_one_le_right (hMn z) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  have hj (j : Fin 3) : Measurable (uncurry (q j)) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (q j p.1) p.2) ∧
      (∀ z, ContDiff ℝ 3 (q j z)) ∧
      ∀ z ξ n, n ≤ 3 → ‖iteratedFDeriv ℝ n (q j z) ξ‖ ≤ M z * H a ^ n := by
    let p (w : Space × Space) := levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
      ((a, w.1), (H a)⁻¹ • w.2)
    have hp : ContDiff ℝ ∞ p := smooth_scaled_complement_slice hg lo hi h δ a j
    have he (x ξ : Space) (hx : x ∉ S) : p (x, ξ) = p (y₀, ξ) := by
      dsimp only [p]
      rw [levelPhysicalTimeJet_eq_iteratedDeriv, levelPhysicalTimeJet_eq_iteratedDeriv]
      congr 1
      funext t
      simp only [physicalLevelMetricComplement, hout t x hx]
    have heq (x ξ : Space) : p (x, H a • ξ) =
        iteratedDeriv (j : ℕ) (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x), ξ)) a := by
      dsimp only [p]
      rw [smul_smul, inv_mul_cancel₀ hHa.ne', one_smul, levelPhysicalTimeJet_eq_iteratedDeriv]
    have hq : levelGapShiftAmplitude (fun x ξ ↦ (p (x, H a • ξ) : ℂ))
        (fun ξ ↦ (p (y₀, H a • ξ) : ℂ)) = q j := by
      unfold q levelMetricComplementTimeJetAmplitude
      simp only [heq]
    rw [← hq]
    refine gap_shift_scaled_jet_data hS hy₀ hp he hHa 3 hMn ?_
    intro vs hvs hv z ξ
    let k : Fin 4 := ⟨vs.length, by omega⟩
    exact (hEb (j, k) vs rfl hv z ξ).trans (hle (j, k) z)
  refine ⟨M, hMm, hMn, hMi, fun j ↦ (hj j).1, fun j ↦ (hj j).2.1,
    fun j ↦ (hj j).2.2.1, fun j ↦ (hj j).2.2.2, hM₀.1, hM₀.2, hM₁.1, ?_⟩
  rw [Finset.sum_mul]
  exact hM₁.2

private theorem contDiff_gap_radial_squared {k r : ℝ} (hr : 0 < r) (hrk : r < k) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ levelGapRadialCutoff k r ((2 * Real.pi) * Real.sqrt x.1)) := by
  let V : ℝ → ℝ := 0
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := 0
  let χ := levelGapRadialCutoff k r
  have hs : ContDiff ℝ ∞ (levelGapProfiles V M χ 1) := by
    change ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ χ x.1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    exact ((contDiff_levelGapRadialCutoff k r).comp contDiff_fst).smul contDiff_const
  have hz (u : ℝ) (hu : u < k - r) (θ : ℝ) : levelGapProfiles V M χ 1 (u, θ) = 0 := by
    change χ u • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0
    have hχ : χ u = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦
      (not_le_of_gt hu) ((tsupport_levelGapRadialCutoff_subset hr h).1))
    rw [hχ, zero_smul]
  have hh := contDiff_levelGapProfiles_sqrt (sub_pos.mpr hrk) hs hz
  have hi := (contDiff_pi.mp (contDiff_pi.mp hh 0) 0)
  change ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ (χ ((2 * Real.pi) * Real.sqrt x.1) •
    (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) at hi
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hi

private theorem uniform_gap_insertion_moments_of_squared_profile
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hper : ∀ v : ℝ, Periodic (fun θ ↦ P (v, θ)) Real.pi)
    {u c J₀ J : ℝ} (hz : ∀ v > u, ∀ θ, P (v, θ) = 0) (hc : 0 < c)
    (hJ₀ : 1 ≤ J₀) (hJ : 1 ≤ J) (m : ℕ) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      ∀ (g : Space → LevelMetric), ContDiff ℝ ∞ g →
      (∀ x ∉ S, g x = g y₀) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (g x) ξ) →
      (∀ j ≤ 11, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ J₀ ^ j * J₀) →
      (∀ j ≤ 2 * (m + 5) + 1, ∀ x,
        ‖iteratedFDeriv ℝ j g x‖ ≤ J ^ j * J / Real.sqrt H ^ j) →
      let χ (x ξ : Space) : ℂ := P (levelMetricSq (g x) (H • ξ), 0)
      let q := levelGapShiftAmplitude χ (χ y₀)
      Measurable (uncurry q) ∧ ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧
        (∀ z ξ η, ‖q z η - q z ξ‖ ≤ H * E z * ‖η - ξ‖) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  obtain ⟨L₀, D₀, hL₀, hD₀, hd₀⟩ := exists_uniform_level_gap_hill_covector_moments
    hP hper hz hc hJ₀ hJ hS hy₀ 0 m
  obtain ⟨L₁, D₁, hL₁, hD₁, hd₁⟩ := exists_uniform_level_gap_hill_covector_moments
    hP hper hz hc hJ₀ hJ hS hy₀ 1 m
  refine ⟨L₀ + L₁, D₀ + D₁, add_nonneg hL₀ hL₁, add_nonneg hD₀ hD₁, ?_⟩
  intro H hH hH₁ g hg hout hell hlo hhi χ q
  let p (x : Space × Space) := P (levelMetricSq (g x.1) x.2, 0)
  have hp : ContDiff ℝ ∞ p := hP.comp ((contDiff_levelMetricSq.comp
    ((hg.comp contDiff_fst).prodMk contDiff_snd)).prodMk contDiff_const)
  have he (x ξ : Space) (hx : x ∉ S) : p (x, ξ) = p (y₀, ξ) := by
    dsimp only [p]; rw [hout x hx]
  have hcomp : ContDiff ℝ ∞ (fun x : Space × Space ↦ p (x.1, H • x.2)) :=
    hp.comp (contDiff_fst.prodMk (contDiff_snd.const_smul H))
  have hcχ : ContDiff ℝ ∞ (uncurry χ) := by
    change ContDiff ℝ ∞ (fun x : Space × Space ↦ (p (x.1, H • x.2) : ℂ))
    exact Complex.ofRealCLM.contDiff.comp hcomp
  have hanchor : ContDiff ℝ ∞ (χ y₀) := hcχ.comp
    ((contDiff_const (c := y₀)).prodMk contDiff_id)
  refine ⟨measurable_levelGapShiftAmplitude hcχ.continuous.measurable hanchor.continuous.measurable, ?_⟩
  obtain ⟨E₀, hm₀, hn₀, hb₀, hi₀, hl₀, hj₀, hh₀⟩ := hd₀ hH hH₁ g 0 hg hout hell
    (fun j hj ↦ hlo j (by omega)) (fun j hj ↦ hhi j (by omega))
  obtain ⟨E₁, hm₁, hn₁, hb₁, hi₁, hl₁, hj₁, hh₁⟩ := hd₁ hH hH₁ g 0 hg hout hell hlo hhi
  let M (z : Space) := E₀ z + E₁ z
  have hadd (n : ℕ) : (fun z ↦ M z * (1 + ‖z‖) ^ n) =
      (fun z ↦ E₀ z * (1 + ‖z‖) ^ n) + (fun z ↦ E₁ z * (1 + ‖z‖) ^ n) :=
    funext fun z ↦ add_mul _ _ _
  refine ⟨M, hm₀.add hm₁, fun z ↦ add_nonneg (hn₀ z) (hn₁ z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z ξ
    exact (hb₀ [] rfl (by simp) z ξ).trans (le_add_of_nonneg_right (hn₁ z))
  · intro z ξ η
    refine norm_level_gap_scaled_real_shift_amplitude_sub_le hS hp y₀ he hH M ?_ z ξ η
    intro v hv w μ
    have hv' : ∀ x ∈ [v], ‖x‖ ≤ 1 := fun x hx ↦ (List.mem_singleton.mp hx).symm ▸ hv
    exact (hb₁ [v] rfl hv' w μ).trans (le_add_of_nonneg_left (hn₀ w))
  · rw [hadd]; exact hi₀.add hi₁
  · rw [hadd, integral_add' hi₀ hi₁]; exact add_le_add hl₀ hl₁
  · rw [hadd]; exact hj₀.add hj₁
  · rw [hadd, integral_add' hj₀ hj₁, add_mul]; exact add_le_add hh₀ hh₁

/-- Section 9.2, Lemma 9.4: the actual identity-square Hill insertion has a measurable shift
amplitude, a uniform fifth moment and a stretched higher moment. Its physical frequency increment
gains one factor of `H`. The constants are independent of the phase, reference scale and delays. -/
theorem exists_uniform_gap_radial_insertion_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {k r c J₀ J : ℝ} (hr : 0 < r) (hrk : r < k) (hc : 0 < c)
    (hJ₀ : 1 ≤ J₀) (hJ : 1 ≤ J) (m : ℕ) :
    ∃ L D : ℝ, 0 ≤ L ∧ 0 ≤ D ∧ ∀ {H : ℝ}, 0 < H → H ≤ 1 →
      ∀ (g : Space → LevelMetric), ContDiff ℝ ∞ g →
      (∀ x ∉ S, g x = g y₀) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (g x) ξ) →
      (∀ j ≤ 11, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ J₀ ^ j * J₀) →
      (∀ j ≤ 2 * (m + 5) + 1, ∀ x,
        ‖iteratedFDeriv ℝ j g x‖ ≤ J ^ j * J / Real.sqrt H ^ j) →
      let χ (x ξ : Space) : ℂ := levelGapRadialCutoff k r (levelGapAngularRadius (g x) H ξ)
      let q := levelGapShiftAmplitude χ (χ y₀)
      Measurable (uncurry q) ∧ ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ z ξ, ‖q z ξ‖ ≤ E z) ∧
        (∀ z ξ η, ‖q z η - q z ξ‖ ≤ H * E z * ‖η - ξ‖) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * m + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * m + 5) ∂Σ) ≤ D * H⁻¹ ^ (m + 5) := by
  let κ := 2 * Real.pi
  have hκ : 0 < κ := mul_pos two_pos Real.pi_pos
  let P (x : ℝ × ℝ) := levelGapRadialCutoff k r (κ * Real.sqrt x.1)
  have hP : ContDiff ℝ ∞ P := contDiff_gap_radial_squared hr hrk
  have hz (v : ℝ) (hv : ((k + r) / κ) ^ 2 < v) (θ : ℝ) : P (v, θ) = 0 := by
    have hkr : 0 < k + r := add_pos (hr.trans hrk) hr
    have hs := (Real.lt_sqrt (div_nonneg hkr.le hκ.le)).mpr hv
    have hlt : k + r < κ * Real.sqrt v :=
      ((div_lt_iff₀ hκ).mp hs).trans_eq (mul_comm _ _)
    exact image_eq_zero_of_notMem_tsupport (f := levelGapRadialCutoff k r) (fun h ↦
      (not_le_of_gt hlt) ((tsupport_levelGapRadialCutoff_subset hr h).2))
  have hper (v : ℝ) : Periodic (fun θ ↦ P (v, θ)) Real.pi := fun _ ↦ rfl
  simp only [levelGapAngularRadius]
  exact uniform_gap_insertion_moments_of_squared_profile hS hy₀ hP hper hz hc hJ₀ hJ m

private theorem gap_normalized_compact_amplitude_bounds
    {q : Space → Space → ℂ} (hqm : Measurable (uncurry q)) (hq : ∀ z, ContDiff ℝ 2 (q z))
    {H R : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (hR : 0 ≤ R)
    (hs : ∀ z ξ, R < ‖H • ξ‖ → q z ξ = 0)
    {E J : Space → ℝ} (hJm : Measurable J) (hJ : ∀ z, 0 < J z) (hE : ∀ z, E z ≤ J z)
    (hb : ∀ z ξ n, n ≤ 2 → ‖iteratedFDeriv ℝ n (q z) ξ‖ ≤ E z * H ^ n) :
    Nonempty (WeylAmplitudeBounds (fun z ξ ↦ q z ξ / (J z : ℂ)) 0) := by
  let A (z ξ : Space) := q z ξ / (J z : ℂ)
  have hA (z : Space) : A z = (J z : ℂ)⁻¹ • q z := by
    funext ξ
    simp only [A, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hAf (z : Space) : ContDiff ℝ 2 (A z) := by rw [hA]; exact (hq z).const_smul (J z : ℂ)⁻¹
  have hAb (z ξ : Space) (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (A z) ξ‖ ≤ H ^ n := by
    have hqs : ContDiff ℝ n (q z) := (hq z).of_le (by exact_mod_cast hn)
    rw [hA, iteratedFDeriv_const_smul_apply hqs.contDiffAt, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (hJ z).le]
    calc
      _ ≤ (J z)⁻¹ * (E z * H ^ n) := mul_le_mul_of_nonneg_left (hb z ξ n hn)
        (inv_nonneg.mpr (hJ z).le)
      _ ≤ (J z)⁻¹ * (J z * H ^ n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hE z) (pow_nonneg hH.1.le _)) (inv_nonneg.mpr (hJ z).le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hJ z).ne', one_mul]
  have hdec (z ξ : Space) (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDeriv ℝ n (A z) ξ‖ ≤ (1 + R) ^ n * japaneseBracket ξ ^ (-(n : ℝ)) := by
    by_cases hv : R < ‖H • ξ‖
    · have he : A z =ᶠ[nhds ξ] (0 : Space → ℂ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp
          (continuous_id.const_smul H))).mem_nhds hv] with η hη
        simp only [A, hs z η hη, zero_div, Pi.zero_apply]
      have hz : ‖iteratedFDeriv ℝ n (A z) ξ‖ = 0 := by
        rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
        cases n with
        | zero => simp only [norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        | succ n =>
          change ‖iteratedFDeriv ℝ (n+1) (fun _ : Space ↦ (0 : ℂ)) ξ‖ = 0
          rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      rw [hz]
      exact mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg (japaneseBracket_pos _).le _)
    · have hj : H * japaneseBracket ξ ≤ 1 + R := by
        have hh : H * ‖ξ‖ ≤ R := by
          simpa only [norm_smul, Real.norm_of_nonneg hH.1.le] using le_of_not_gt hv
        have hbr : japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
          rw [japaneseBracket, Real.sqrt_le_left (by positivity)]
          nlinarith only [norm_nonneg ξ]
        calc
          _ ≤ H * (1 + ‖ξ‖) := mul_le_mul_of_nonneg_left hbr hH.1.le
          _ = H + H * ‖ξ‖ := by rw [mul_add, mul_one]
          _ ≤ _ := add_le_add hH.2 hh
      refine (hAb z ξ n hn).trans ?_
      rw [Real.rpow_neg (japaneseBracket_pos ξ).le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ hH.1.le ((le_div_iff₀ (japaneseBracket_pos ξ)).2 hj) _
  refine ⟨⟨hqm.div (Complex.continuous_ofReal.measurable.comp (hJm.comp measurable_fst)),
    hAf, 1, 1 + R, (1 + R) ^ 2, ?_, ?_, ?_⟩⟩
  · intro z ξ
    simpa only [norm_iteratedFDeriv_zero, pow_zero, Nat.cast_zero, neg_zero] using hdec z ξ 0 (by decide)
  · intro z ξ
    simpa only [norm_iteratedFDeriv_one, pow_one, Nat.cast_one, zero_sub] using hdec z ξ 1 (by decide)
  · intro z ξ
    let L := fderiv ℝ (fderiv ℝ (A z)) ξ
    have hL : ‖L‖ ≤ ‖iteratedFDeriv ℝ 2 (A z) ξ‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro u
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro v
      have h := (iteratedFDeriv ℝ 2 (A z) ξ).le_opNorm ![u, v]
      simpa only [L, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        iteratedFDeriv_two_apply, mul_assoc] using h
    apply hL.trans
    simpa only [Nat.cast_ofNat, zero_sub] using hdec z ξ 2 (by decide)

private theorem gap_complement_amplitude_eq_zero_of_scaled_radius
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c R : ℝ}
    (hH : 0 < H a) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (y₀ z ξ : Space) (hξ : R < ‖H a • ξ‖) :
    levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ = 0 := by
  have hs : ∀ y, physicalLevelMetricComplement H g lo hi ((a, y), ξ) = 0 := by
    intro y
    apply physicalLevelMetricComplement_eq_zero hlo hhi
    have hh := mul_le_mul_of_nonneg_left (hell y ξ) (sq_nonneg (H a))
    rw [levelScheduleMetric_sq] at hh
    refine (hrad.trans ?_).trans hh
    calc
      _ ≤ c * ‖H a • ξ‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hξ.le _) hc.le
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hH.le, mul_pow]; ring
  rw [levelMetricComplementWeylAmplitude_eq_of_constant hs]
  exact ite_self _

/-- Section 9.2, Lemma 9.4: the zeroth complement jet supplies both an integrable dominator and the
normalized order-zero Weyl bounds of the neighbor-cost Hill data. The positive density also has the
first shift moment needed for Weyl synthesis. -/
theorem exists_normalized_gap_complement_data
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c R : ℝ}
    (hH : H a ∈ Ioc (0 : ℝ) 1) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (y₀ : Space) :
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    Measurable (uncurry q) → (∀ z, ContDiff ℝ 2 (q z)) →
    ∀ {E : Space → ℝ}, Measurable E → (∀ z, 0 ≤ E z) →
    Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ →
    (∀ z ξ n, n ≤ 2 → ‖iteratedFDeriv ℝ n (q z) ξ‖ ≤ E z * H a ^ n) →
    LevelGapNeighborCostDominated Σ q ∧ ∃ J : Space → ℝ,
      Measurable J ∧ (∀ z, 0 < J z) ∧ Integrable J Σ ∧
      Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (J z)) ∧
      Nonempty (WeylAmplitudeBounds (fun z ξ ↦ q z ξ / (J z : ℂ)) 0) := by
  intro q hqm hq E hEm hE hEi hb
  have hpos : 0 ≤ ∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ :=
    integral_nonneg fun z ↦ mul_nonneg (hE z) (pow_nonneg (by positivity) _)
  have hI : 1 ≤ (H a)⁻¹ ^ (0 + 5 : ℕ) := one_le_pow₀ ((one_le_inv₀ hH.1).2 hH.2)
  obtain ⟨J, hJm, hJ, hEJ, hJi, _, _⟩ := exists_level_gap_positive_hill_density hEm hE hH 0 hEi hEi
    le_rfl (le_mul_of_one_le_right hpos hI)
  have hEbound (z ξ : Space) : ‖q z ξ‖ ≤ E z := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hb z ξ 0 (by decide)
  have hJfirst : Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (J z)) := by
    apply (integrable_withDensity_iff_integrable_smul' hJm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    have he (z : Space) : (ENNReal.ofReal (J z)).toReal • ‖z‖ = J z * ‖z‖ := by
      rw [ENNReal.toReal_ofReal (hJ z).le, smul_eq_mul]
    simp only [he]
    apply hJi.mono' (hJm.mul continuous_norm.measurable).aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    change ‖J z * ‖z‖‖ ≤ J z * (1 + ‖z‖) ^ 5
    rw [Real.norm_of_nonneg (mul_nonneg (hJ z).le (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hJ z).le
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide))
  refine ⟨?_, ?_⟩
  · unfold LevelGapNeighborCostDominated
    exact ⟨hqm, E, hEm, (integrable_of_gap_fifth_moment hE hEm hEi).1, hEbound⟩
  exact ⟨J, hJm, hJ, (integrable_of_gap_fifth_moment (fun z ↦ (hJ z).le) hJm hJi).1, hJfirst,
    gap_normalized_compact_amplitude_bounds hqm hq hH hR
      (gap_complement_amplitude_eq_zero_of_scaled_radius hH.1 hlo hhi hc hR hrad hell y₀)
      hJm hJ hEJ hb⟩

local notation "Sc" => 𝓢(Space, ℂ)

/-- Section 9.2, Lemma 9.4: the two synthesized neighbor rows on a physical slice are the free
principal rows. Both rows have measurable Fourier shifts, compactly supported anchor differences,
and a common fifth-moment budget on the tail, with a separate budget for each reserve.
-/
theorem exists_physical_neighbor_principal_envelopes
    {s₀ b h δ lo hi c : ℝ} (hh : 0 < h) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hH : ∀ a > s₀, sourceScheduleScale h δ a ≤ 1)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ a > s₀, ∀ x ξ : Space, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (hBl : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (B i)))
    (hgl : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (graphAdjointTimeJet j (g i k)))
    (hWl : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 100 W)
    (hBh : ∀ j ≤ 1, ∀ i, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (B i)))
    (hgh : ∀ (j : Fin 3) i k, GraphAdjointGlobalJets s₀
      (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (graphAdjointTimeJet j (g i k)))
    (hWh : GraphAdjointGlobalJets s₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ W)
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S) {g₀ : Fin 3 → Fin 3 → ℝ}
    (hBo : ∀ a x, x ∉ S → ∀ i, B i (a, x) = 0)
    (hgo : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g₀ i j)
    (hWo : ∀ a x, x ∉ S → W (a, x) = 0) :
    let H := sourceScheduleScale h δ
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧
      ∀ a > s₀, ∀ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) = ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) →
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) →
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) →
      ∀ (isDisp : Bool),
      let row (x ξ : Space) := let s := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀ x ξ
        if isDisp then s.2 else s.1
      let f := levelGapShiftAmplitude row (row y₀)
      Measurable (uncurry f) ∧
      (∀ ξ, ContDiff ℝ 8 (fun x ↦ row x ξ - row y₀ ξ) ∧
        HasCompactSupport (fun x ↦ row x ξ - row y₀ ξ)) ∧
      ∀ n : ℕ, ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧
        (∀ z ξ, ‖f z ξ‖ ≤ E z) ∧ (∀ z ξ η, ‖f z ξ - f z η‖ ≤ H a * E z * ‖ξ - η‖) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D n * (H a)⁻¹ ^ (2 * n + 25 + 6) := by
  intro H
  choose L D hL hD he using fun d : Bool ↦ exists_realized_principal_row_fixed_local_moment
    (b := b) hh hlo hhi hc hH hB hg hell hBl hgl hWl hBh hgh hWh hS hy₀ hBo hgo hWo d
  refine ⟨L false + L true, fun n ↦ D false n + D true n, add_nonneg (hL _) (hL _),
    fun n ↦ add_nonneg (hD _ n) (hD _ n), ?_⟩
  intro a ha q₂ q₁ q₀ h₂ h₁ h₀ d row f
  have hBj (i : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (B i) := by
    simpa only [graphAdjointTimeJet, ite_true] using hBl 0 (Nat.zero_le 1) i
  have hgj (i j : Fin 3) : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 99 (g i j) := by
    simpa only [graphAdjointTimeJet, ite_true] using hgl 0 i j
  let bs (i : Fin 3) : Sc :=
    (HasCompactSupport.intro (f := fun x ↦ (B i (a, x) : ℂ)) hS
      (fun x hx ↦ by rw [hBo a x hx i, Complex.ofReal_zero])).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((hB i).comp (contDiff_const.prodMk contDiff_id)))
  have hb (i : Fin 3) (x : Space) : bs i x = (B i (a, x) : ℂ) := rfl
  obtain ⟨hF, hG⟩ := contDiff_scheduled_principal_synthesis_of_jets ha hB hg
    (fun i ↦ jets_lower (hBj i) (by decide)) (fun i ↦ jets_lower (hBl 1 le_rfl i) (by decide))
    (fun i j ↦ jets_lower (hgj i j) (by decide)) (jets_lower hWl (by decide)) bs hb q₂ q₁ q₀ h₂ h₁ h₀
  have hrow (x ξ : Space) : row x ξ =
      let s := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, H a • ξ)
      if d then s.2 else s.1 := by
    have hx := level_gap_scheduled_principal_rows_eq_physical (δ := δ) (lo := lo) (hi := hi) hh hB hg
      bs hb q₂ q₁ q₀ h₂ h₁ h₀ (hF.differentiable (by simp)) (hG.differentiable (by simp)) x ξ
    simp only [row, levelGapNeighborCostRows, weyl_shift_symbol_gap_const_mul, H, hx]
  obtain ⟨hlow, _⟩ := principalJetBound_scheduled_free_rows_low_high (b := b)
    hh hlo hhi hc hH hB hg hell hBl hgl hWl hBh hgh hWh d 0
  have hs : ContDiff ℝ ∞ (fun p : Space × Space ↦ row p.1 p.2) := by
    let p (v : Space × Space) : ℂ :=
      let s := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a v
      if d then s.2 else s.1
    have hp' : ContDiff ℝ ∞ (p ∘ levelJetStretch 1) := by
      change ContDiff ℝ ∞ (fun v ↦ p (levelJetStretch 1 v))
      simpa only [p, one_mul] using hlow.1 ⟨a, ha⟩
    have h := contDiff_of_principal_jet_stretch (f := p) one_pos hp'
    simp only [hrow]
    exact h.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (H a)))
  have hp := principalJetBound_scheduled_displacement_polynomial
    (b := b) (H := H) (N := 0) (n := 0) (r := fun _ ↦ 1) (R := 0)
    le_rfl (fun _ _ ↦ one_pos) (fun _ _ ↦ le_rfl) (by decide)
    (fun t ht ↦ ⟨(mul_pos hh (Real.exp_pos _) : 0 < H t).le, hH t ht⟩) hB hg
    (fun i ↦ by simpa only [inv_one] using jets_lower (hBj i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (fun i ↦ by simpa only [inv_one] using jets_lower (hBl 1 le_rfl i) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (fun i j ↦ by simpa only [inv_one] using jets_lower (hgj i j) (by decide : (0 : WithTop ℕ) + 1 + 2 ≤ 99))
    (by simpa only [inv_one] using jets_lower hWl (by decide : (0 : WithTop ℕ) + 1 ≤ 100))
  have hps := contDiff_of_principal_jet_stretch
    (f := levelGapScaledDisplacementPolynomial H B g W b a) one_pos (hp.1 ⟨a, ha⟩)
  refine ⟨measurable_levelGapShiftAmplitude hs.continuous.measurable
    (hs.comp (contDiff_const.prodMk contDiff_id)).continuous.measurable, fun ξ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact ((hs.comp (contDiff_id.prodMk (contDiff_const (c := ξ)))).sub contDiff_const).of_le (by simp)
  · apply HasCompactSupport.intro hS
    intro x hx
    simp only [hrow, levelGapScaledPhysicalFreeRows_eq_exterior hS.isClosed hy₀ hg hBo hgo hWo
      h δ lo hi b a hps x (H a • ξ) hx, sub_self]
  · intro n
    obtain ⟨E, hm, hn, hEb, hEl, hEi, hE₀, hEj, hE₁⟩ := he d a ha n
    have hL' : L d ≤ L false + L true := by cases d <;> linarith [hL false, hL true]
    have hD' : D d n ≤ D false n + D true n := by cases d <;> linarith [hD false n, hD true n]
    have hf : f = levelGapShiftAmplitude
        (fun x ξ ↦ let s := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (x, H a • ξ)
                    if d then s.2 else s.1)
        (fun ξ ↦ let s := levelGapScaledPhysicalFreeRows h δ B g W b lo hi a (y₀, H a • ξ)
                  if d then s.2 else s.1) := by
      exact congrArg (fun q ↦ levelGapShiftAmplitude q (q y₀)) (funext fun x ↦ funext (hrow x))
    rw [hf]
    exact ⟨E, hm, hn, hEb, hEl, hEi, hE₀.trans hL', hEj,
      hE₁.trans (mul_le_mul_of_nonneg_right hD'
        (pow_nonneg (inv_nonneg.mpr (mul_pos hh (Real.exp_pos _) : 0 < H a).le) _))⟩

local notation "κ" => (2 * Real.pi)

private theorem contDiff_gap_radial_slice
    {g : Space → LevelMetric} (hg : ContDiff ℝ ∞ g) {k r : ℝ} (hr : 0 < r) (hrk : r < k)
    (H : ℝ) : ContDiff ℝ ∞ (fun p : Space × Space ↦
      (levelGapRadialCutoff k r (levelGapAngularRadius (g p.1) H p.2) : ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_gap_radial_squared hr hrk).comp
    ((contDiff_levelMetricSq.comp ((hg.comp contDiff_fst).prodMk
      (contDiff_snd.const_smul H))).prodMk (contDiff_const (c := (0 : ℝ)))))

/-- Section 9.2, Lemma 9.4: the radial insertion on a physical slice has a smooth, compactly
supported difference from its exterior anchor. This is the regularity input to pointwise Fourier
synthesis. -/
theorem physical_gap_radial_slice_anchor
    {S : Set Space} (hS : IsCompact S) {y₀ : Space}
    {g : Space → LevelMetric} (hg : ContDiff ℝ ∞ g) (he : ∀ x ∉ S, g x = g y₀)
    {k r : ℝ} (hr : 0 < r) (hrk : r < k) (H : ℝ) (ξ : Space) :
    let χ (x : Space) := (levelGapRadialCutoff k r (levelGapAngularRadius (g x) H ξ) : ℂ)
    ContDiff ℝ 8 (fun x ↦ χ x - χ y₀) ∧ HasCompactSupport (fun x ↦ χ x - χ y₀) := by
  intro χ
  refine ⟨(((contDiff_gap_radial_slice hg hr hrk H).comp
    (contDiff_id.prodMk (contDiff_const (c := ξ)))).sub contDiff_const).of_le (by simp), ?_⟩
  apply HasCompactSupport.intro hS
  intro x hx
  simp only [χ, he x hx, sub_self]

/-- Section 9.2, Lemma 9.4: upgrade the physical cutoff jets to unshifted anchor data, domination of
the first two time jets, and a positive normalizing density for the order-zero complement. The time
jets here are at fixed physical frequency, not at fixed scaled frequency. -/
theorem physical_gap_complement_hill_slice_data
    {S : Set Space} (hS : IsCompact S) {y₀ : Space}
    {H : ℝ → ℝ} (hHs : ContDiff ℝ ∞ H) {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (he : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g i j (t, y₀))
    {lo hi a c R b : ℝ} (hH : H a ∈ Ioc (0 : ℝ) 1) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hc : 0 < c) (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    {E : Space → ℝ} (hEm : Measurable E) (hE : ∀ z, 0 ≤ E z)
    (hEi : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ)
    (hq : ∀ j : Fin 3, ∀ z, ContDiff ℝ 3 (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z))
    (hb : ∀ (j : Fin 3) z ξ n, n ≤ 3 → ‖iteratedFDeriv ℝ n
      (levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j z) ξ‖ ≤ E z * H a ^ n) :
    let q (j : ℕ) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
    let jphys (j : ℕ) (x ξ : Space) := ((iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x), ξ)) a : ℝ) : ℂ)
    (∀ j ≤ 2, ∀ ξ, ContDiff ℝ 8 (fun x ↦ jphys j x ξ - jphys j y₀ ξ) ∧
      HasCompactSupport (fun x ↦ jphys j x ξ - jphys j y₀ ξ)) ∧
    LevelGapNeighborCostDominated Σ (q 0) ∧ LevelGapNeighborCostDominated Σ (q 1) ∧
    Measurable (uncurry (q 2)) ∧ Integrable E Σ ∧
    (∀ j ≤ 2, ∀ z ξ, ‖q j z ξ‖ ≤ E z) ∧
    LevelGapNeighborCostDominated Σ (fun z ξ ↦ -(H a : ℂ) * q 2 z ξ -
      ((H a : ℂ) * (2 * (b : ℂ))) * q 1 z ξ) ∧
    ∃ J : Space → ℝ, Measurable J ∧ (∀ z, 0 < J z) ∧ Integrable J Σ ∧
      Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (J z)) ∧
      Nonempty (WeylAmplitudeBounds (fun z ξ ↦ q 0 z ξ / (J z : ℂ)) 0) := by
  intro q jphys
  have hj (j : ℕ) (hj : j ≤ 2) : ContDiff ℝ ∞ (uncurry (jphys j)) := by
    let k : Fin 3 := ⟨j, by omega⟩
    have hs := (contDiff_levelPhysicalTimeJet (contDiff_physicalLevelMetricComplement hHs hg lo hi) k).comp
      (((contDiff_const (c := a)).prodMk contDiff_fst).prodMk contDiff_snd)
    exact Complex.ofRealCLM.contDiff.comp (by
      change ContDiff ℝ ∞ (fun p : Space × Space ↦ iteratedDeriv j
        (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, p.1), p.2)) a)
      have hs' : ContDiff ℝ ∞ (fun p : Space × Space ↦ levelPhysicalTimeJet k
          (physicalLevelMetricComplement H g lo hi) ((a, p.1), p.2)) := hs
      simpa only [levelPhysicalTimeJet_eq_iteratedDeriv] using hs')
  have hx (j : ℕ) (x ξ : Space) (hx : x ∉ S) : jphys j x ξ = jphys j y₀ ξ := by
    apply congrArg Complex.ofReal
    apply congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv j f a)
    funext t
    simp only [physicalLevelMetricComplement, he t x hx]
  have hm (j : ℕ) (h : j ≤ 2) : Measurable (uncurry (q j)) :=
    measurable_levelGapShiftAmplitude (hj j h).continuous.measurable
      ((hj j h).comp (contDiff_const.prodMk contDiff_id)).continuous.measurable
  have hI := (integrable_of_gap_fifth_moment hE hEm hEi).1
  have hbd (j : ℕ) (hj : j ≤ 2) (z ξ : Space) : ‖q j z ξ‖ ≤ E z := by
    let k : Fin 3 := ⟨j, by omega⟩
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hb k z ξ 0 (by decide)
  have hzero : q 0 = levelMetricComplementWeylAmplitude H g lo hi a y₀ :=
    funext fun z ↦ funext fun ξ ↦ levelMetricComplementTimeJetAmplitude_zero H g lo hi a y₀ z ξ
  have hnorm := exists_normalized_gap_complement_data hH hlo hhi hc hR hrad hell y₀
    (hzero ▸ hm 0 (by decide)) (fun z ↦ hzero ▸ (hq 0 z).of_le (by decide)) hEm hE hEi
    (fun z ξ n hn ↦ hzero ▸ hb 0 z ξ n (hn.trans (by decide)))
  rw [← hzero] at hnorm
  refine ⟨fun j hj' ξ ↦ ⟨?_, HasCompactSupport.intro hS (fun x hx' ↦ by rw [hx j x ξ hx', sub_self])⟩,
    hnorm.1, ?_, hm 2 le_rfl, hI, hbd, ?_, hnorm.2⟩
  · exact ((((hj j hj').comp (contDiff_id.prodMk (contDiff_const (c := ξ)))).sub
      contDiff_const).of_le (by simp))
  · exact ⟨hm 1 (by decide), E, hEm, hI, hbd 1 (by decide)⟩
  · let u : ℂ := -(H a : ℂ)
    let v : ℂ := (H a : ℂ) * (2 * (b : ℂ))
    refine ⟨(measurable_const.mul (hm 2 le_rfl)).sub (measurable_const.mul (hm 1 (by decide))),
      fun z ↦ (‖u‖ + ‖v‖) * E z, measurable_const.mul hEm, hI.const_mul _, fun z ξ ↦ ?_⟩
    apply (norm_sub_le _ _).trans
    change ‖u * q 2 z ξ‖ + ‖v * q 1 z ξ‖ ≤ (‖u‖ + ‖v‖) * E z
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hbd 2 le_rfl z ξ) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hbd 1 (by decide) z ξ) (norm_nonneg _))

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- Section 9.2, Lemma 9.4: insert the physical identity-square cutoff into both principal rows.
Common metric-jet bounds give the radial budgets before the reference scale or delays are chosen.
The principal bounds in this interface are those of `exists_physical_neighbor_principal_envelopes`.
-/
theorem exists_uniform_physical_gap_principal_insertion_of_row_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {c C Cb J₀ : ℝ} {K width J : ℕ → ℝ} (i : ℕ)
    (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb) (hK : 0 < K i)
    (hw : 0 < width i) (hwK : width i < K i) (hJ₀ : 1 ≤ J₀) (hJ : ∀ n, 1 ≤ J n)
    (hout : 0 < 2 * Cb * K i - 1)
    (hin : C * (K i / (2 * Cb)) ^ 2 < (levelTransitionLo K width i) ^ 2)
    (hup : (levelTransitionHi K width i) ^ 2 < c * (2 * Cb * K i - 1) ^ 2)
    {L₁ : ℝ} (D₁ : ℕ → ℝ) (hL₁ : 0 ≤ L₁) (hD₁ : ∀ n, 0 ≤ D₁ n) :
    ∃ L ≥ (0 : ℝ), ∃ Ext : ℕ → ℝ, (∀ n, 0 ≤ Ext n) ∧
    ∀ {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
    Continuous H → (∀ j k, Continuous (g j k)) → ∀ a, H a ∈ Ioc (0 : ℝ) 1 →
    (∀ y ξ : Space,
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
        (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ C * ‖ξ‖ ^ 2) →
    let G := levelScheduleMetric g a
    ContDiff ℝ ∞ G → (∀ x ∉ S, G x = G y₀) →
    (∀ j ≤ 11, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ J₀ ^ j * J₀) →
    ∀ n : ℕ,
    (∀ j ≤ 2 * (2 * n + 25 + 5) + 1, ∀ x,
      ‖iteratedFDeriv ℝ j G x‖ ≤ J n ^ j * J n / Real.sqrt (H a) ^ j) →
    ∀ (B : Fin 3 → ST → ℝ) (b : ℝ) (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc)
      (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ),
    let rows := levelGapNeighborCostRows H B g (levelTransitionLo K width i)
      (levelTransitionHi K width i) a b q₂ q₁ q₀ g₀
    let row (k : Fin 2) := fun x ξ ↦ if k = 0 then (rows x ξ).2 else (rows x ξ).1
    let f := fun k ↦ levelGapShiftAmplitude (row k) (row k y₀)
    let χ := fun y ξ ↦ (levelGapRadialCutoff (κ * K i) (κ * width i)
      (levelGapAngularRadius (G y) (H a) ξ) : ℂ)
    let q := levelGapShiftAmplitude χ (χ y₀)
    (∀ k, Measurable (uncurry (f k))) →
    (∀ k ξ, ContDiff ℝ 8 (fun y ↦ row k y ξ - row k y₀ ξ) ∧
      HasCompactSupport (fun y ↦ row k y ξ - row k y₀ ξ)) →
    (∀ k : Fin 2, ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ z ξ, ‖f k z ξ‖ ≤ A z) ∧ (∀ z ξ η, ‖f k z ξ - f k z η‖ ≤ H a * A z * ‖ξ - η‖) ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁ ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₁ n * (H a)⁻¹ ^ (2 * n + 25 + 6)) →
    ∃ P R E : Fin 2 → L² →L[ℂ] L²,
      (∀ k, ‖P k‖ ≤ L₁) ∧ (∀ k, ‖R k‖ ≤ H a * L) ∧
      (∀ k, ‖E k‖ ≤ Ext n * H a ^ (2 * n + 20)) ∧
      ∀ k (v : Sc) (u z p : L²), u =ᵐ[volume] (v : Space → ℂ) →
        z =ᵐ[volume] weylFourierOp Σ q v →
        p =ᵐ[volume] (enlargedAnnularBand (H a) (K i) Cb).indicator (⇑u) →
        weylFourierOp Σ (f k) v =ᵐ[volume] (P k z - (R k p + E k u) : L²) := by
  have hκ : 0 < κ := mul_pos two_pos Real.pi_pos
  have hr := mul_pos hκ hw
  have hrk := mul_lt_mul_of_pos_left hwK hκ
  obtain ⟨L₀, D₀, hL₀, hD₀, hlo⟩ := exists_uniform_gap_radial_insertion_moments hS hy₀
    hr hrk hc hJ₀ hJ₀ 0
  choose U D hU hD hhi using fun n ↦ exists_uniform_gap_radial_insertion_moments hS hy₀
    hr hrk hc hJ₀ (hJ n) (2 * n + 25)
  let C₀ := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) ∂Σ
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ ↦ zpow_nonneg (japaneseBracket_pos _).le _
  obtain ⟨Ext, hExt, hins⟩ := exists_uniform_gap_neighbor_principal_insertion i hc hC hCb hK hw
    hout hin hup D₁ (fun n ↦ D n + C₀) hL₁ (add_nonneg hL₀ hC₀) hD₁ (fun n ↦ add_nonneg (hD n) hC₀)
  refine ⟨L₁ * (L₀ + C₀), mul_nonneg hL₁ (add_nonneg hL₀ hC₀), Ext, hExt, ?_⟩
  intro H g hH hg a hHa hell G hG he hGl n hGh B b q₂ q₁ q₀ g₀ rows row f χ q hfm hrs henv
  have hEll (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (G x) ξ := by
    rw [show G = levelScheduleMetric g a from rfl, levelScheduleMetric_sq]
    exact (hell x ξ).1
  obtain ⟨hqm, E₀, hm₀, hn₀, hb₀, hl₀, hi₀, hLb, _, _⟩ := hlo hHa.1 hHa.2 G hG he hEll hGl
    (fun j hj x ↦ (hGl j (by omega) x).trans (le_div_self
      (mul_nonneg (pow_nonneg (zero_le_one.trans hJ₀) _) (zero_le_one.trans hJ₀))
      (pow_pos (Real.sqrt_pos.mpr hHa.1) _) (pow_le_one₀ (Real.sqrt_nonneg _)
        ((Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hHa.2⟩))))
  obtain ⟨_, E₁, hm₁, hn₁, hb₁, hl₁, _, _, hi₁, hDb⟩ := hhi n hHa.1 hHa.2 G hG he hEll hGl hGh
  let V (z : Space) := min (E₀ z) (E₁ z)
  have hVm : Measurable V := hm₀.min hm₁
  have hV (z : Space) : 0 ≤ V z := le_min (hn₀ z) (hn₁ z)
  have hvb (z ξ : Space) : ‖q z ξ‖ ≤ V z := le_min (hb₀ z ξ) (hb₁ z ξ)
  have hvl (z ξ η : Space) : ‖q z η - q z ξ‖ ≤ H a * V z * ‖η - ξ‖ := by
    by_cases hp : E₀ z ≤ E₁ z
    · simpa only [V, min_eq_left hp] using hl₀ z ξ η
    · simpa only [V, min_eq_right (le_of_not_ge hp)] using hl₁ z ξ η
  obtain ⟨hVi, hVb⟩ := integrable_gap_min_moment hm₀ hm₁ hn₀ hn₁ 5 hi₀
  obtain ⟨hVj, hVc⟩ := integrable_gap_min_moment hm₁ hm₀ hn₁ hn₀ _ hi₁
  obtain ⟨N, hNm, hN, hVN, hNi, hNb, hNj, hNc⟩ := exists_level_gap_positive_hill_density hVm hV hHa
    (2 * n + 25) hVi (by simpa only [V, min_comm] using hVj) (hVb.trans hLb)
    (by simpa only [V, min_comm] using hVc.trans hDb)
  choose A hAm hA hAb hAl hAi hAL hAj hAD using henv
  refine hins hH hg a hHa hell B b y₀ q₂ q₁ q₀ g₀ hfm hqm hrs
    (physical_gap_radial_slice_anchor hS hG he hr hrk (H a)) n N A hNm hN hAm hA
    (fun z ξ ↦ (hvb z ξ).trans (hVN z)) hAb (fun z ξ η ↦ ?_) hAl hNi hAi hNj hAj hNb hAL hNc hAD
  change ‖q z ξ - q z η‖ ≤ H a * N z * ‖ξ - η‖
  exact (hvl z η ξ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hVN z) hHa.1.le) (norm_nonneg _))

private theorem gap_poisson_window_domination
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {H R : ℝ} (hH : H ∈ Ioc (0 : ℝ) 1) (hR : 0 ≤ R)
    {q f : Space → Space → ℂ} {A F : Space → ℝ}
    (hAm : Measurable A) (hFm : Measurable F) (hA : ∀ z, 0 ≤ A z) (hF : ∀ z, 0 ≤ F z)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) μ)
    (hFi : Integrable (fun z ↦ F z * (1 + ‖z‖) ^ 5) ν)
    (hqm : Measurable (uncurry q)) (hfm : Measurable (uncurry f))
    (hqd : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2))
    (hfd : Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2))
    (hqs : ∀ z ξ, R < H * ‖ξ‖ → q z ξ = 0)
    (hqb : ∀ z ξ n, n ≤ 1 → ‖iteratedFDeriv ℝ n (q z) ξ‖ ≤ A z * H ^ n)
    (hfb : ∀ z ξ n, n ≤ 1 → ‖iteratedFDeriv ℝ n (f z) ξ‖ ≤
      F z * H ^ n * (1 + H * ‖ξ‖ + H * ‖z‖) ^ 2) :
    let B (p : Space × Space) := (1 + R) ^ 2 *
      ((A p.1 * (1 + ‖p.1‖) ^ 5) * (F p.2 * (1 + ‖p.2‖) ^ 5))
    Measurable (uncurry (levelScaledWeylPoissonAmplitude H q f)) ∧ Measurable B ∧
      (∀ p, 0 ≤ B p) ∧ Integrable B (μ.prod ν) ∧
      (∀ p ξ, ‖levelScaledWeylPoissonAmplitude H q f p ξ‖ ≤ B p) := by
  intro B
  have h₁ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h₂ : Measurable (fun z : (Space × Space) × Space ↦ (z.1.2, z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have happ : Measurable (fun a : (Space →L[ℝ] ℂ) × Space ↦ a.1 a.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hq' := happ.comp ((hqd.comp h₁).prodMk measurable_fst.snd)
  have hf' := happ.comp ((hfd.comp h₂).prodMk measurable_fst.fst)
  have hm : Measurable (uncurry (levelScaledWeylPoissonAmplitude H q f)) :=
    measurable_const.mul (((hq'.mul (measurable_const.mul (hfm.comp h₂))).sub
      ((measurable_const.mul (hqm.comp h₁)).mul hf')).div_const _)
  have hW : Measurable (fun z : Space ↦ (1 + ‖z‖) ^ (5 : ℕ)) :=
    (measurable_const.add continuous_norm.measurable).pow_const _
  have hB (p : Space × Space) : 0 ≤ B p := by
    have h₀ := hA p.1
    have h₁ := hF p.2
    dsimp only [B]
    positivity
  refine ⟨hm, measurable_const.mul (((hAm.mul hW).comp measurable_fst).mul
    ((hFm.mul hW).comp measurable_snd)), hB, (hAi.mul_prod hFi).const_mul _, ?_⟩
  intro p ξ
  let U := (1 + R) * (1 + ‖p.2‖)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have huf (x : Space) (hx : H * ‖x‖ ≤ R) : 1 + H * ‖x‖ + H * ‖p.2‖ ≤ U := by
    have hs := mul_le_of_le_one_left (norm_nonneg p.2) hH.2
    dsimp only [U]
    nlinarith only [hx, hs, mul_nonneg hR (norm_nonneg p.2)]
  have hfB (x : Space) (hx : H * ‖x‖ ≤ R) (n : ℕ) (hn : n ≤ 1) :
      ‖iteratedFDeriv ℝ n (f p.2) x‖ ≤ F p.2 * U ^ 2 * H ^ n := by
    refine (hfb p.2 x n hn).trans ?_
    calc
      _ ≤ F p.2 * H ^ n * U ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := hH.1.le; positivity) (huf x hx) _)
        (mul_nonneg (hF p.2) (pow_nonneg hH.1.le _))
      _ = _ := by ring
  -- Freeze the two shifts in the frequency-window bound.
  have hb' : ‖levelScaledWeylPoissonAmplitude H q f p ξ‖ ≤ A p.1 * (F p.2 * U ^ 2) * (‖p.1‖ + ‖p.2‖) := by
    let q' (_ : Space) := q p.1
    let f' (_ : Space) := f p.2
    change ‖levelScaledWeylPoissonAmplitude H q' f' p ξ‖ ≤ _
    exact norm_levelScaledWeylPoissonAmplitude_le_of_frequency_window hH.1 (hA p.1)
      (mul_nonneg (hF p.2) (sq_nonneg U)) (fun _ ↦ hqs p.1)
      (fun _ x ↦ by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hqb p.1 x 0 (by decide))
      (fun _ x ↦ by simpa only [norm_iteratedFDeriv_one, pow_one] using hqb p.1 x 1 le_rfl)
      (fun _ x hx ↦ by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hfB x hx 0 (by decide))
      (fun _ x hx ↦ by simpa only [norm_iteratedFDeriv_one, pow_one] using hfB x hx 1 le_rfl) p ξ
  refine hb'.trans ?_
  have hsz : ‖p.1‖ + ‖p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := by
    nlinarith only [mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
  calc
    _ ≤ A p.1 * (F p.2 * U ^ 2) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
      exact mul_le_mul_of_nonneg_left hsz (mul_nonneg (hA p.1) (mul_nonneg (hF p.2) (sq_nonneg U)))
    _ = (1 + R) ^ 2 * ((A p.1 * (1 + ‖p.1‖) ^ 1) * (F p.2 * (1 + ‖p.2‖) ^ 3)) := by
      dsimp only [U]; ring
    _ ≤ B p := mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg p.1)) (by decide : (1 : ℕ) ≤ 5)) (hA p.1))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg p.2)) (by decide : (3 : ℕ) ≤ 5)) (hF p.2))
      (mul_nonneg (hF p.2) (by positivity)) (mul_nonneg (hA p.1) (by positivity))) (sq_nonneg _)

private theorem gap_poisson_zero_off_window {H R : ℝ} {q d : Space → Space → ℂ}
    (hqs : ∀ z ξ, R < H * ‖ξ‖ → q z ξ = 0) (p : Space × Space) (ξ : Space)
    (hx : R < H * ‖ξ‖) : levelScaledWeylPoissonAmplitude H q d p ξ = 0 := by
  have he : q p.1 =ᶠ[nhds ξ] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_norm)).mem_nhds hx] with x hx'
    exact hqs p.1 x hx'
  rw [levelScaledWeylPoissonAmplitude, weylPairPoissonAmplitude, he.fderiv_eq,
    (hasFDerivAt_const (𝕜 := ℝ) (x := ξ) (0 : ℂ)).fderiv, hqs _ _ hx]
  have hz : (0 : Space →L[ℝ] ℂ) p.2 = 0 := rfl
  simp only [hz, zero_mul, mul_zero, sub_self, zero_div]

private theorem gap_ordered_poisson_drift_dominated
    {pD : (Space × Space) → Space → ℂ} {d : Space → Space → ℂ}
    {H R : ℝ} (hR : 0 ≤ R) (hPm : Measurable (uncurry pD)) (hdm : Measurable (uncurry d))
    (hPs : ∀ p ξ, R < H * ‖ξ‖ → pD p ξ = 0)
    {E : (Space × Space) → ℝ} (hEm : Measurable E) (hE : ∀ p, 0 ≤ E p)
    (hEi : Integrable E (Σ.prod volume)) (hEb : ∀ p ξ, ‖pD p ξ‖ ≤ E p)
    {D : Space → ℝ} (hDm : Measurable D) (hD : ∀ z, 0 ≤ D z) (hDi : Integrable D volume)
    (hDb : ∀ z ξ, H * ‖ξ‖ ≤ R → ‖d z ξ‖ ≤ (1 + R) * D z) :
    LevelGapNeighborCostDominated ((Σ.prod volume).prod volume)
      (fun (p : (Space × Space) × Space) ξ ↦ (-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)) := by
  refine ⟨measurable_const.mul ((hPm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hdm.comp (measurable_fst.snd.prodMk measurable_snd))),
    fun p ↦ (2 * (1 + R)) * (E p.1 * D p.2),
    measurable_const.mul ((hEm.comp measurable_fst).mul (hDm.comp measurable_snd)),
    (hEi.mul_prod hDi).const_mul _, ?_⟩
  intro p ξ
  change ‖(-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)‖ ≤ _
  by_cases hx : H * ‖ξ‖ ≤ R
  · rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hEb p.1 ξ) (hDb p.2 ξ hx)
      (norm_nonneg _) (hE p.1)) two_pos.le).trans_eq (by ring)
  · rw [hPs _ _ (lt_of_not_ge hx), zero_mul, mul_zero, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hE _) (hD _))

/-- Section 9.2, Lemma 9.4: the actual drift Poisson factor, its ordered product with the drift, and
the displacement Poisson factor have measurable integrable bounds on the required shift measures. -/
theorem physical_gap_poisson_hill_domination
    {H : ℝ → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c R b : ℝ}
    (hH : H a ∈ Ioc (0 : ℝ) 1) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (y₀ : Space) (bs : Fin 3 → Sc) (hbs : ∀ i x, bs i x = (B i (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ)
    {A : Space → ℝ} (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z)
    (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ) :
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
    let pD := levelScaledWeylPoissonAmplitude (H a) q d
    let pF := levelScaledWeylPoissonAmplitude (H a) q f
    Measurable (uncurry q) → Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) →
    (∀ z ξ n, n ≤ 1 → ‖iteratedFDeriv ℝ n (q z) ξ‖ ≤ A z * H a ^ n) →
    LevelGapNeighborCostDominated (Σ.prod volume) pD ∧
    LevelGapNeighborCostDominated ((Σ.prod volume).prod volume)
      (fun (p : (Space × Space) × Space) ξ ↦ (-2 : ℂ) * (pD p.1 ξ * d p.2 ξ)) ∧
    LevelGapNeighborCostDominated (Σ.prod Σ) pF := by
  intro q d f pD pF hqm hqd hqb
  have hqs (z ξ : Space) (hξ : R < H a * ‖ξ‖) : q z ξ = 0 :=
    gap_complement_amplitude_eq_zero_of_scaled_radius hH.1 hlo hhi hc hR hrad hell y₀ z ξ
      (by simpa only [norm_smul, Real.norm_of_nonneg hH.1.le] using hξ)
  let F := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
  let D := levelGapDriftDensity B a
  obtain ⟨hfm, hfd⟩ := measurable_level_gap_displacement_synthesis_covector q₂ q₁ q₀ g₀ b (H a)
  have hfb := (level_gap_displacement_synthesis_covector_jets q₂ q₁ q₀ g₀ b hH.1.le hH.2).2
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := H a) bs hbs
  obtain ⟨hdd, _, hdb⟩ := realized_gap_drift_covector_jet hH.1.le bs hbs
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hW (n : ℕ) (z ξ : Space) (hn : n ≤ 1) : ‖iteratedFDeriv ℝ n (d z) ξ‖ ≤
      D z * H a ^ n * (1 + H a * ‖ξ‖ + H a * ‖z‖) ^ 2 := by
    have hs : 1 ≤ 1 + H a * ‖ξ‖ + H a * ‖z‖ :=
      (le_add_of_nonneg_right (mul_nonneg hH.1.le (norm_nonneg ξ))).trans
        (le_add_of_nonneg_right (mul_nonneg hH.1.le (norm_nonneg z)))
    exact (hdb z ξ n (hn.trans (by decide))).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hs (by decide : (2 : ℕ) ≠ 0)) (mul_nonneg (hD z) (pow_nonneg hH.1.le _)))
  obtain ⟨hPm, hEm, hE, hEi, hEb⟩ := gap_poisson_window_domination (μ := Σ) (ν := volume)
    hH hR hAm hDm hA hD hAi (integrable_levelGapDriftDensity_one_add_pow bs hbs 5)
    hqm hdm hqd hdd hqs hqb (fun z ξ n hn ↦ hW n z ξ hn)
  obtain ⟨hGm, hTm, _, hTi, hTb⟩ := gap_poisson_window_domination (μ := Σ) (ν := Σ) (F := F)
    hH hR hAm (measurable_levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) hA
    (levelGapDisplacementShiftDensity_nonneg q₂ q₁ q₀ g₀ b) hAi
    (integrable_levelGapDisplacementShiftDensity_moment q₂ q₁ q₀ g₀ b 5)
    hqm hfm hqd hfd hqs hqb (fun z ξ n hn ↦ hfb z ξ n (hn.trans (by decide)))
  refine ⟨⟨hPm, _, hEm, hEi, hEb⟩, ?_, ⟨hGm, _, hTm, hTi, hTb⟩⟩
  have hDi : Integrable D volume := by
    simpa only [pow_zero, mul_one] using integrable_levelGapDriftDensity_one_add_pow bs hbs 0
  apply gap_ordered_poisson_drift_dominated hR hPm hdm (gap_poisson_zero_off_window hqs) hEm hE hEi hEb hDm hD hDi
  intro z ξ hx
  have hd₀ : d z 0 = 0 := by
    simp [d, levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude, adjointAngularFrequency_apply]
  have hb := norm_levelScaledGraphDriftAmplitude_sub_le B a hH.1.le z ξ 0
  change ‖d z ξ - d z 0‖ ≤ H a * D z * ‖ξ - 0‖ at hb
  rw [hd₀, sub_zero, sub_zero, mul_comm (H a), mul_assoc] at hb
  have hR' : H a * ‖ξ‖ ≤ 1 + R := hx.trans (le_add_of_nonneg_left zero_le_one)
  exact (hb.trans (mul_le_mul_of_nonneg_left hR' (hD z))).trans_eq (mul_comm _ _)

private theorem integrable_gap_first_density_moment {N : Space → ℝ} (hm : Measurable N)
    (hp : ∀ z, 0 ≤ N z) (hi : Integrable (fun z ↦ N z * (1 + ‖z‖) ^ 5) Σ) :
    Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (N z)) := by
  apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
  have he (z : Space) : (ENNReal.ofReal (N z)).toReal • ‖z‖ = N z * ‖z‖ := by
    rw [ENNReal.toReal_ofReal (hp z), smul_eq_mul]
  simp only [he]
  apply hi.mono' (hm.mul continuous_norm.measurable).aestronglyMeasurable
  refine .of_forall fun z ↦ ?_
  change ‖N z * ‖z‖‖ ≤ N z * (1 + ‖z‖) ^ 5
  rw [Real.norm_of_nonneg (mul_nonneg (hp z) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg z)) (by decide))) (hp z)

/-- Section 9.2, Lemma 9.4: the unscaled velocity polynomial admits an order-one normalization with
a positive density and finite first shift moment. An extra nonnegative fifth-moment envelope can be
included in the same density, without changing the order-one estimates.
-/
theorem exists_normalized_gap_velocity_data
    {B : Fin 3 → ST → ℝ} {a b : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i x, bs i x = (B i (a, x) : ℂ)) {A : Space → ℝ}
    (hAm : Measurable A) (hA : ∀ z, 0 ≤ A z) (hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ) :
    ∃ N : Space → ℝ, Measurable N ∧ (∀ z, 0 < N z) ∧ (∀ z, A z ≤ N z) ∧ Integrable N Σ ∧
      Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (N z)) ∧
      Nonempty (WeylAmplitudeBounds (fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ / (N z : ℂ)) 1) := by
  let D := levelGapDriftDensity B a
  let d := levelScaledGraphDriftAmplitude B a 1
  let M (z : Space) := if z = 0 then |b| else D z
  let E (z : Space) := A z + M z
  obtain ⟨hdm, hDm⟩ := measurable_level_gap_physical_drift (H := 1) bs hbs
  have hD (z : Space) : 0 ≤ D z := by dsimp only [D, levelGapDriftDensity]; positivity
  have hM (z : Space) : 0 ≤ M z := by
    by_cases hz : z = 0
    · simp only [M, ite_eq_left hz, abs_nonneg]
    · simpa only [M, ite_eq_right hz] using hD z
  have hMm : Measurable M := measurable_const.ite (measurableSet_singleton _) hDm
  have hMi : Integrable (fun z ↦ M z * (1 + ‖z‖) ^ 5) Σ := by
    have hi := integrable_levelGapDriftDensity_one_add_pow bs hbs 5
    exact (hi.congr ((Measure.ae_ne volume (0 : Space)).mono fun z hz ↦ by
      simp only [M, ite_eq_right hz, D])).add_measure (integrable_dirac eNorm_lt_top)
  have hEi : Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ := by
    simp only [E, add_mul]
    exact hAi.add hMi
  obtain ⟨N, hNm, hNp, hEN, hNi, _, _⟩ := exists_level_gap_positive_hill_density (hAm.add hMm)
    (fun z ↦ add_nonneg (hA z) (hM z)) (show (1 : ℝ) ∈ Ioc 0 1 from ⟨one_pos, le_rfl⟩) 0
    hEi hEi le_rfl (by simp only [inv_one, one_pow, mul_one]; exact le_rfl)
  have hMN (z : Space) : M z ≤ N z := (le_add_of_nonneg_left (hA z)).trans (hEN z)
  refine ⟨N, hNm, hNp, fun z ↦ (le_add_of_nonneg_right (hM z)).trans (hEN z),
    (integrable_of_gap_fifth_moment (fun z ↦ (hNp z).le) hNm hNi).1,
    integrable_gap_first_density_moment hNm (fun z ↦ (hNp z).le) hNi, ?_⟩
  let v (z ξ : Space) := 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ / (N z : ℂ)
  have hvm : Measurable (uncurry v) := by
    refine (measurable_const.mul ?_).div (Complex.continuous_ofReal.measurable.comp (hNm.comp measurable_fst))
    exact measurable_const.ite (measurable_fst (measurableSet_singleton (0 : Space))) hdm
  let L (z : Space) : Space →L[ℝ] ℂ := ∑ j : Fin 3,
    (((𝓕 (bs j) : Sc) z) * Complex.I) • (Complex.ofRealCLM.comp
      ((EuclideanSpace.proj j).comp (κ • ContinuousLinearMap.id ℝ Space)))
  have hL (z ξ : Space) : L z ξ = d z ξ := by
    change (ContinuousLinearMap.apply ℝ ℂ ξ) (L z) = d z ξ
    simp only [L, d, levelScaledGraphDriftAmplitude_eq_sum, Complex.ofReal_one, one_mul, map_sum,
      ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
      adjointAngularFrequency_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [SchwartzMap.fourier_coe, funext (hbs j)]
    change _ * Complex.I * (((κ • ξ : Space) j : ℝ) : ℂ) = _
    ring
  have hLn (z ξ : Space) : ‖L z ξ‖ ≤ D z * ‖ξ‖ := by
    have hh := norm_levelScaledGraphDriftAmplitude_sub_le B a (show 0 ≤ (1 : ℝ) from zero_le_one) z ξ 0
    change ‖d z ξ - d z 0‖ ≤ 1 * D z * ‖ξ - 0‖ at hh
    rw [← hL, ← hL, map_zero, sub_zero, sub_zero, one_mul] at hh
    exact hh
  let U (z : Space) : Space →L[ℝ] ℂ := (2 / (N z : ℂ)) • L z
  have hU (z ξ : Space) (hz : z ≠ 0) : v z ξ = U z ξ := by
    change v z ξ = (2 / (N z : ℂ)) * L z ξ
    simp only [v, levelGapDriftSynthesisAmplitude, ite_eq_right hz, hL, div_eq_mul_inv]
    change 2 * d z ξ * (N z : ℂ)⁻¹ = _
    ring
  have hUb (z ξ : Space) (hz : z ≠ 0) : ‖U z ξ‖ ≤ 2 * ‖ξ‖ := by
    change ‖(2 / (N z : ℂ)) * L z ξ‖ ≤ _
    rw [norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (hNp z).le, Complex.norm_ofNat]
    have hzN : D z ≤ N z := by simpa only [M, ite_eq_right hz] using hMN z
    calc
      _ ≤ (2 / N z) * (D z * ‖ξ‖) := mul_le_mul_of_nonneg_left (hLn z ξ) (div_nonneg two_pos.le (hNp z).le)
      _ ≤ (2 / N z) * (N z * ‖ξ‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hzN (norm_nonneg ξ)) (div_nonneg two_pos.le (hNp z).le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (hNp z).ne']
  have hconst : v 0 = fun _ ↦ 2 * (b : ℂ) / (N 0 : ℂ) := by
    funext ξ
    simp only [v, levelGapDriftSynthesisAmplitude, eq_self, ite_true, Complex.ofReal_one, one_mul]
  change Nonempty (WeylAmplitudeBounds v 1)
  refine ⟨⟨hvm, fun z ↦ ?_, 2, 2, 0, ?_, ?_, ?_⟩⟩
  · by_cases hz : z = 0
    · rw [hz, hconst]; exact contDiff_const
    · rw [funext fun ξ ↦ hU z ξ hz]; exact (U z).contDiff
  · intro z ξ
    rw [Real.rpow_one]
    by_cases hz : z = 0
    · rw [hz, hconst, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs b, Real.norm_of_nonneg (hNp 0).le]
      have hbN : |b| ≤ N 0 := by simpa only [M, ite_eq_left (show (0 : Space) = 0 from rfl)] using hMN 0
      exact ((div_le_iff₀ (hNp 0)).2 (by linarith only [hbN]) : 2 * |b| / N 0 ≤ 2).trans
        (le_mul_of_one_le_right two_pos.le (one_le_japaneseBracket ξ))
    · exact ((congrArg norm (hU z ξ hz)).le.trans (hUb z ξ hz)).trans
        (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) two_pos.le)
  · intro z ξ
    simp only [sub_self, Real.rpow_zero, mul_one]
    by_cases hz : z = 0
    · rw [hz, hconst, (hasFDerivAt_const (𝕜 := ℝ) (x := ξ) (2 * (b : ℂ) / (N 0 : ℂ))).fderiv, norm_zero]
      exact two_pos.le
    · rw [funext fun x ↦ hU z x hz, (U z).fderiv]
      exact (U z).opNorm_le_bound two_pos.le (fun x ↦ hUb z x hz)
  · intro z ξ
    have hde : ∃ C : Space →L[ℝ] ℂ, fderiv ℝ (v z) = fun _ ↦ C := by
      by_cases hz : z = 0
      · refine ⟨0, funext fun x ↦ ?_⟩
        rw [hz, hconst, (hasFDerivAt_const (𝕜 := ℝ) (x := x) (2 * (b : ℂ) / (N 0 : ℂ))).fderiv]
      · exact ⟨U z, funext fun x ↦ by rw [funext fun t ↦ hU z t hz, (U z).fderiv]⟩
    obtain ⟨C, hC⟩ := hde
    rw [hC, (hasFDerivAt_const (𝕜 := ℝ) (x := ξ) C).fderiv, zero_mul]
    change ‖(0 : Space →L[ℝ] (Space →L[ℝ] ℂ))‖ ≤ 0
    exact (norm_zero (E := Space →L[ℝ] (Space →L[ℝ] ℂ))).le

/-- Section 9.2, Lemma 9.4: one fifth-moment constant works for all active-count reserves of the
cutoff. Higher spatial jets are only needed at the chosen reserve. Both constants are selected
before the scale and the delay schedule. -/
theorem exists_uniform_gap_complement_stage_moments
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {lo hi c R J₀ : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2) (hJ₀ : 1 ≤ J₀)
    (δ : ℝ) {J : ℕ → ℝ} (hJ : ∀ n, 1 ≤ J n) :
    ∃ L : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L ∧ (∀ n, 0 ≤ D n) ∧
    ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h a : ℝ), 0 < h → sourceScheduleScale h δ a ≤ 1 →
      (∀ i l, ContDiff ℝ ∞ (g i l)) →
      (∀ t x, x ∉ S → ∀ i l, g i l (t, x) = g i l (t, y₀)) →
      (∀ x, ContDiff ℝ 2 (fun t ↦ levelScheduleMetric g t x)) →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ) →
      let H := sourceScheduleScale h δ
      ContDiff ℝ ∞ (metricJet g a) →
      (∀ i ≤ 13, ∀ x, ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J₀ ^ i * J₀) →
      ∀ n : ℕ,
      (∀ i ≤ 2 * (2 * n + 25 + 5) + 3, ∀ x,
        ‖iteratedFDeriv ℝ i (metricJet g a) x‖ ≤ J n ^ i * J n / Real.sqrt (H a) ^ i) →
      let q (j : Fin 3) := levelMetricComplementTimeJetAmplitude H g lo hi a y₀ j
      ∃ E : Space → ℝ, Measurable E ∧ (∀ z, 0 ≤ E z) ∧ Integrable E Σ ∧
        (∀ j, Measurable (uncurry (q j))) ∧
        (∀ j, Measurable (fun p : Space × Space ↦ fderiv ℝ (q j p.1) p.2)) ∧
        (∀ j z, ContDiff ℝ 3 (q j z)) ∧
        (∀ j z ξ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (q j z) ξ‖ ≤ E z * H a ^ k) ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ 5) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L ∧
        Integrable (fun z ↦ E z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ ∧
        (∫ z, E z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D n * (H a)⁻¹ ^ (2 * n + 25 + 5) := by
  obtain ⟨L, _, hL, _, hlo'⟩ := exists_uniform_gap_complement_slice_data hS hy₀
    hlo hhi hc hR hrad hJ₀ hJ₀ δ 0
  choose L' D hL' hD hhi' using fun n ↦ exists_uniform_gap_complement_slice_data hS hy₀
    hlo hhi hc hR hrad hJ₀ (hJ n) δ (2 * n + 25)
  refine ⟨L, D, hL, hD, ?_⟩
  intro g h a hh hsmall hg hout htime hell H hj hlow n hhigh q
  have hHa : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hsq : Real.sqrt (H a) ≤ 1 := (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hsmall⟩
  obtain ⟨E₀, hm₀, hn₀, _, hqm, hqd, hq, hb₀, hi₀, hL₀, _, _⟩ := hlo' g h a hh hsmall hg hout htime
    hell hj hlow (fun i hi x ↦ (hlow i hi x).trans (le_div_self
      (mul_nonneg (pow_nonneg (zero_le_one.trans hJ₀) _) (zero_le_one.trans hJ₀))
      (pow_pos (Real.sqrt_pos.mpr hHa) _) (pow_le_one₀ (Real.sqrt_nonneg _) hsq)))
  obtain ⟨E₁, hm₁, hn₁, _, _, _, _, hb₁, _, _, hi₁, hD₁⟩ := hhi' n g h a hh hsmall hg hout htime
    hell hj hlow hhigh
  let E (z : Space) := min (E₀ z) (E₁ z)
  have hm : Measurable E := hm₀.min hm₁
  have hn (z : Space) : 0 ≤ E z := le_min (hn₀ z) (hn₁ z)
  obtain ⟨hi, hIb⟩ := integrable_gap_min_moment hm₀ hm₁ hn₀ hn₁ 5 hi₀
  obtain ⟨hi', hIb'⟩ := integrable_gap_min_moment hm₁ hm₀ hn₁ hn₀ _ hi₁
  refine ⟨E, hm, hn, (integrable_of_gap_fifth_moment hn hm hi).1, hqm, hqd, hq, ?_,
    hi, hIb.trans hL₀, by simpa only [E, min_comm] using hi',
    by simpa only [E, min_comm] using hIb'.trans hD₁⟩
  intro j z ξ k hk
  by_cases he : E₀ z ≤ E₁ z
  · simpa only [E, min_eq_left he] using hb₀ j z ξ k hk
  · simpa only [E, min_eq_right (le_of_not_ge he)] using hb₁ j z ξ k hk

private theorem gap_covector_affine_sharp (i : Fin 3) (z ξ : Space) (n : ℕ) :
    let c (x : Space) := (2 * (Real.pi : ℂ) * Complex.I) * ((x - (1 / 2 : ℝ) • z) i : ℂ)
    ‖iteratedFDeriv ℝ n c ξ‖ ≤ if n ≤ 1 then κ * (1 + ‖ξ‖ + ‖z‖) ^ (1 - n) else 0 := by
  intro c
  let L : Space →L[ℝ] ℂ := (2 * (Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i))
  have hc : c = fun x ↦ L x - L ((1 / 2 : ℝ) • z) := by
    funext x
    rw [← map_sub]
    rfl
  have hd (x : Space) : fderiv ℝ c x = L := by rw [hc, fderiv_sub_const, L.fderiv]
  obtain rfl | n := n
  · have h := displacement_covector_affine_jet i z (H := 1) zero_le_one ξ 0
    simpa only [Complex.ofReal_one, one_pow, one_mul, mul_one, Nat.zero_le, ite_true, tsub_zero, pow_one] using h
  obtain rfl | n := n
  · change ‖iteratedFDeriv ℝ 1 c ξ‖ ≤ _
    simp only [norm_iteratedFDeriv_one, hd, le_refl, ite_true, tsub_self, pow_zero, mul_one]
    apply L.opNorm_le_bound (by positivity)
    intro x
    change ‖(2 * (Real.pi : ℂ) * Complex.I) * (x i : ℂ)‖ ≤ κ * ‖x‖
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (by positivity)
  rw [← norm_iteratedFDeriv_fderiv, funext hd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  have hn : ¬ n.succ.succ ≤ 1 := by omega
  simp only [Pi.zero_apply, norm_zero, hn, ite_false, le_refl]

private theorem gap_covector_affine_product_sharp (i j : Fin 3) (z ξ : Space) {n : ℕ} (hn : n ≤ 2) :
    let c (l : Fin 3) (x : Space) := (2 * (Real.pi : ℂ) * Complex.I) * ((x - (1 / 2 : ℝ) • z) l : ℂ)
    ‖iteratedFDeriv ℝ n (fun x ↦ c i x * c j x) ξ‖ ≤ 8 * κ ^ 2 * (1 + ‖ξ‖ + ‖z‖) ^ (2 - n) := by
  intro c
  let W := 1 + ‖ξ‖ + ‖z‖
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hκ : 0 ≤ κ := by positivity
  have hs (l : Fin 3) : ContDiff ℝ ∞ (c l) := contDiff_const.mul
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj l)).contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hC (l : Fin 3) (m : ℕ) : ‖iteratedFDeriv ℝ m (c l) ξ‖ ≤
      if m ≤ 1 then κ * W ^ (1 - m) else 0 := gap_covector_affine_sharp l z ξ m
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_iteratedFDeriv_mul_le (hs i) (hs j) ξ (n := n) (by simp)).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (κ ^ 2 * W ^ (2 - n)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h₁ : k ≤ 1
      · by_cases h₂ : n - k ≤ 1
        · have hi := hC i k
          have hj := hC j (n - k)
          rw [ite_eq_left h₁] at hi
          rw [ite_eq_left h₂] at hj
          have hpow : 1 - k + (1 - (n - k)) = 2 - n := by omega
          exact (mul_le_mul hi hj (norm_nonneg _) (mul_nonneg hκ (pow_nonneg hW _))).trans_eq
            (by rw [mul_mul_mul_comm, ← pow_two, ← pow_add, hpow])
        · have h := (hC j (n - k)).trans_eq (ite_eq_right h₂)
          rw [le_antisymm h (norm_nonneg _), mul_zero]
          exact mul_nonneg (sq_nonneg κ) (pow_nonneg hW _)
      · have h := (hC i k).trans_eq (ite_eq_right h₁)
        rw [le_antisymm h (norm_nonneg _), zero_mul]
        exact mul_nonneg (sq_nonneg κ) (pow_nonneg hW _)
    _ = (2 : ℝ) ^ n * (κ ^ 2 * W ^ (2 - n)) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 8 * κ ^ 2 * W ^ (2 - n) := by
      rw [mul_assoc 8]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans (by norm_num))
        (mul_nonneg (sq_nonneg κ) (pow_nonneg hW _))

private theorem gap_displacement_sharp_jets
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ)
    (b : ℝ) (z ξ : Space) {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z) ξ‖ ≤
      levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b z * (1 + ‖ξ‖ + ‖z‖) ^ (2 - n) := by
  let c (i : Fin 3) (x : Space) := (2 * (Real.pi : ℂ) * Complex.I) * ((x - (1 / 2 : ℝ) • z) i : ℂ)
  let e₂ (i j : Fin 3) := if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z
  let e₁ (i : Fin 3) := if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z
  let e₀ := if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z
  let f₂ (i j : Fin 3) (x : Space) := e₂ i j * (c i x * c j x)
  let f₁ (i : Fin 3) (x : Space) := e₁ i * c i x
  let f₀ (_ : Space) := e₀
  let W := 1 + ‖ξ‖ + ‖z‖
  have hW : 1 ≤ W := (le_add_of_nonneg_right (norm_nonneg ξ)).trans
    (le_add_of_nonneg_right (norm_nonneg z))
  have hc (l : Fin 3) : ContDiff ℝ ∞ (c l) := contDiff_const.mul
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj l)).contDiff.comp (contDiff_id.sub contDiff_const))
  have hs₂ (i j : Fin 3) : ContDiff ℝ ∞ (f₂ i j) := contDiff_const.mul ((hc i).mul (hc j))
  have hs₁ (i : Fin 3) : ContDiff ℝ ∞ (f₁ i) := contDiff_const.mul (hc i)
  have hs₀ : ContDiff ℝ ∞ f₀ := contDiff_const
  have h₂ (i j : Fin 3) : ‖iteratedFDeriv ℝ n (f₂ i j) ξ‖ ≤ (8 * κ ^ 2 * ‖e₂ i j‖) * W ^ (2 - n) := by
    rw [show f₂ i j = (fun x ↦ e₂ i j * (c i x * c j x)) from rfl,
      iteratedFDeriv_complex_const_mul (((hc i).mul (hc j)).of_le (by simp)).contDiffAt, norm_smul]
    exact (mul_le_mul_of_nonneg_left (gap_covector_affine_product_sharp i j z ξ hn) (norm_nonneg _)).trans_eq
      (by dsimp only [W]; ring)
  have h₁ (i : Fin 3) : ‖iteratedFDeriv ℝ n (f₁ i) ξ‖ ≤ (κ * ‖e₁ i‖) * W ^ (2 - n) := by
    rw [show f₁ i = (fun x ↦ e₁ i * c i x) from rfl,
      iteratedFDeriv_complex_const_mul ((hc i).of_le (by simp)).contDiffAt, norm_smul]
    have h := gap_covector_affine_sharp i z ξ n
    change ‖iteratedFDeriv ℝ n (c i) ξ‖ ≤ if n ≤ 1 then κ * W ^ (1 - n) else 0 at h
    have h' : ‖iteratedFDeriv ℝ n (c i) ξ‖ ≤ κ * W ^ (2 - n) := by
      refine h.trans ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW (by omega)) (by positivity)
      · exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hW) _)
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by ring)
  have h₀ : ‖iteratedFDeriv ℝ n f₀ ξ‖ ≤ ‖e₀‖ * W ^ (2 - n) := by
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero]; exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hW)
    | succ n =>
      change ‖iteratedFDeriv ℝ (n + 1) (fun _ : Space ↦ e₀) ξ‖ ≤ _
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hW) _)
  have he : levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z =
      fun x ↦ (∑ i, ∑ j, f₂ i j x) + (∑ i, f₁ i x) + f₀ x := by
    funext x
    simp only [f₂, f₁, f₀, e₂, e₁, e₀, c, levelGapDisplacementSynthesisAmplitude,
      levelGapMonomialShift, levelDifferentialWeylAmplitude, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Complex.ofReal_one, one_mul, one_pow]
  rw [he]
  have hs : ContDiff ℝ ∞ (fun x ↦ ∑ i, ∑ j, f₂ i j x) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hs₂ i j
  exact displacement_covector_jet_add (hs.add (ContDiff.sum fun i _ ↦ hs₁ i)) hs₀
    (displacement_covector_jet_add hs (ContDiff.sum fun i _ ↦ hs₁ i)
      (displacement_covector_jet_sum (fun i ↦ ContDiff.sum fun j _ ↦ hs₂ i j)
        (fun i ↦ displacement_covector_jet_sum (hs₂ i) (h₂ i)))
      (displacement_covector_jet_sum hs₁ h₁)) h₀

/-- Section 9.2, Lemma 9.4: the drift and displacement amplitudes have their respective order-one
and order-two bounds with the same positive density, including the exterior atom. -/
theorem exists_normalized_gap_differential_data
    {B : Fin 3 → ST → ℝ} {a b : ℝ} (bs : Fin 3 → Sc)
    (hbs : ∀ i x, bs i x = (B i (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ) :
    ∃ N : Space → ℝ, Measurable N ∧ (∀ z, 0 < N z) ∧ Integrable N Σ ∧
      Integrable (fun z : Space ↦ ‖z‖) (Σ.withDensity fun z ↦ ENNReal.ofReal (N z)) ∧
      Nonempty (WeylAmplitudeBounds (fun z ξ ↦ 2 * levelGapDriftSynthesisAmplitude B a 1 b z ξ / (N z : ℂ)) 1) ∧
      Nonempty (WeylAmplitudeBounds (fun z ξ ↦ levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z ξ / (N z : ℂ)) 2) := by
  let D := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
  let A (z : Space) := D z * (1 + ‖z‖) ^ 2
  have hD := levelGapDisplacementShiftDensity_nonneg q₂ q₁ q₀ g₀ b
  have hAm : Measurable A := (measurable_levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b).mul
    ((measurable_const.add continuous_norm.measurable).pow_const _)
  have hA (z : Space) : 0 ≤ A z := mul_nonneg (hD z) (sq_nonneg _)
  have hAi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ := by
    simpa only [A, mul_assoc, ← pow_add] using integrable_levelGapDisplacementShiftDensity_moment q₂ q₁ q₀ g₀ b 7
  obtain ⟨N, hNm, hNp, hAN, hNi, hN₁, hv⟩ := exists_normalized_gap_velocity_data bs hbs hAm hA hAi
  refine ⟨N, hNm, hNp, hNi, hN₁, hv, ?_⟩
  let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1
  let v (z ξ : Space) := f z ξ / (N z : ℂ)
  have hfs := (level_gap_displacement_synthesis_covector_jets q₂ q₁ q₀ g₀ b zero_le_one le_rfl).1
  have hvf (z : Space) : v z = (N z : ℂ)⁻¹ • f z := by
    funext x
    simp only [v, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hvB (z ξ : Space) (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n (v z) ξ‖ ≤
      4 * japaneseBracket ξ ^ (2 - n : ℕ) := by
    have h := gap_displacement_sharp_jets q₂ q₁ q₀ g₀ b z ξ hn
    have hn' : ContDiff ℝ n (f z) := (hfs z).of_le (by simp)
    rw [hvf, iteratedFDeriv_const_smul_apply hn'.contDiffAt, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hNp z).le]
    let Z := 1 + ‖z‖
    let X := japaneseBracket ξ
    have hZ : 1 ≤ Z := le_add_of_nonneg_right (norm_nonneg _)
    have hX := one_le_japaneseBracket ξ
    have hW : 1 + ‖ξ‖ + ‖z‖ ≤ 2 * X * Z := by
      have hx := norm_le_japaneseBracket ξ
      have hzx : 0 ≤ (X - 1) * ‖z‖ := mul_nonneg (sub_nonneg.mpr hX) (norm_nonneg _)
      dsimp only [X, Z] at *
      nlinarith only [hx, hX, hzx, norm_nonneg z]
    have hN := (hNp z).le
    have hi := inv_nonneg.mpr hN
    have hD' := hD z
    calc
      _ ≤ (N z)⁻¹ * (D z * (1 + ‖ξ‖ + ‖z‖) ^ (2 - n)) := mul_le_mul_of_nonneg_left h hi
      _ ≤ (N z)⁻¹ * (D z * (2 * X * Z) ^ (2 - n)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW _) hD') hi
      _ = (N z)⁻¹ * ((D z * Z ^ (2 - n)) * ((2 : ℝ) ^ (2 - n) * X ^ (2 - n))) := by
        rw [mul_pow, mul_pow]; ring
      _ ≤ (N z)⁻¹ * ((N z) * (4 * X ^ (2 - n))) := by
        have h₀ : D z * Z ^ (2 - n) ≤ N z :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by omega)) hD').trans (hAN z)
        have h₂ : (2 : ℝ) ^ (2 - n) ≤ 4 :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 - n ≤ 2 by omega)).trans_eq (by norm_num)
        exact mul_le_mul_of_nonneg_left (mul_le_mul h₀
          (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (zero_le_one.trans hX) _)) (by positivity) hN) hi
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hNp z).ne', one_mul]
  have hfm := (measurable_level_gap_displacement_synthesis_covector q₂ q₁ q₀ g₀ b 1).1
  change Nonempty (WeylAmplitudeBounds v 2)
  refine ⟨⟨hfm.div (Complex.continuous_ofReal.measurable.comp (hNm.comp measurable_fst)),
    fun z ↦ ?_, 4, 4, 4, ?_, ?_, ?_⟩⟩
  · rw [hvf]
    have hs : ContDiff ℝ 2 (f z) := (hfs z).of_le (by simp)
    exact hs.const_smul ((N z : ℂ)⁻¹)
  · intro z ξ
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    simpa only [norm_iteratedFDeriv_zero, tsub_zero] using hvB z ξ 0 (by decide)
  · intro z ξ
    simpa only [norm_iteratedFDeriv_one, show (2 : ℕ) - 1 = 1 by decide,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, pow_one] using hvB z ξ 1 (by decide)
  · intro z ξ
    let L := fderiv ℝ (fderiv ℝ (v z)) ξ
    have hL : ‖L‖ ≤ ‖iteratedFDeriv ℝ 2 (v z) ξ‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro u
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro w
      simpa only [L, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        iteratedFDeriv_two_apply, mul_assoc] using (iteratedFDeriv ℝ 2 (v z) ξ).le_opNorm ![u, w]
    simpa only [L, tsub_self, sub_self, pow_zero, Real.rpow_zero] using hL.trans (hvB z ξ 2 le_rfl)

/-- Section 9.2, Lemma 9.4: assemble the analytic Hill data for the two physical neighbor rows. No
principal operator equality is assumed. The cutoff hypotheses come from
`exists_uniform_gap_complement_stage_moments`; regularity and domination of the synthesized rows
come from `exists_physical_neighbor_principal_envelopes`. -/
theorem exists_physical_gap_neighbor_cost_hill_data
    {s₀ a h δ lo hi c R b : ℝ} (ha : s₀ < a)
    {S : Set Space} (hS : IsCompact S) (y₀ : Space)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (he : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g i j (t, y₀))
    (hBj : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (B i))
    (hBt : ∀ i, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B i)))
    (hgj : ∀ i j, GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 3 (g i j))
    (hWj : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) 1 W)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hR : 0 ≤ R) (hrad : hi ^ 2 ≤ c * R ^ 2)
    (hell : ∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ)
    (bs : Fin 3 → Sc) (hbs : ∀ i x, bs i x = (B i (a, x) : ℂ))
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc) (g₀ : Fin 3 → Fin 3 → ℝ)
    (hq₂ : ∀ i j x, q₂ i j x - (g₀ i j : ℂ) = ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ))
    (hq₁ : ∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ))
    (hq₀ : ∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) :
    let H := sourceScheduleScale h δ
    let q := levelMetricComplementTimeJetAmplitude H g lo hi a y₀
    let rows := levelGapNeighborCostRows H B g lo hi a b q₂ q₁ q₀ g₀
    let row (d : Bool) (x ξ : Space) := if d then (rows x ξ).2 else (rows x ξ).1
    H a ∈ Ioc (0 : ℝ) 1 →
    (∀ d ξ, ContDiff ℝ 8 (fun x ↦ row d x ξ - row d y₀ ξ) ∧
      HasCompactSupport (fun x ↦ row d x ξ - row d y₀ ξ)) →
    (∀ d, LevelGapNeighborCostDominated Σ (levelGapShiftAmplitude (row d) (row d y₀))) →
    ∀ {A : Space → ℝ}, Measurable A → (∀ z, 0 ≤ A z) →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (q 0 p.1) p.2) →
    (∀ (j : Fin 3) z, ContDiff ℝ 3 (q j z)) →
    (∀ (j : Fin 3) z ξ k, k ≤ 3 → ‖iteratedFDeriv ℝ k (q j z) ξ‖ ≤ A z * H a ^ k) →
    (∃ E : Space → ℝ, Integrable E Σ ∧ ∀ z ξ, ‖levelMetricComplementWeylAmplitude H g lo hi a y₀ z ξ‖ ≤ E z) ∧
    ∃ J N : Space → ℝ, Measurable J ∧ Measurable N ∧ (∀ z, 0 < J z) ∧ (∀ z, 0 < N z) ∧
      Integrable J Σ ∧ Integrable N Σ ∧ LevelGapNeighborCostHillData H B g lo hi a b y₀ q₂ q₁ q₀ g₀ J N := by
  intro H q rows row hH hrow hdom A hAm hA hAi hqd hq hqb
  obtain ⟨hj, hq₀d, hq₁d, hq₂m, hI, hbound, ha₀, J, hJm, hJp, hJi, hJ₁, hqnorm⟩ :=
    physical_gap_complement_hill_slice_data (b := b) (y₀ := y₀) hS (schedule_scale_smooth h δ) hg he
      hH hlo hhi hc hR hrad hell hAm hA hAi hq hqb
  obtain ⟨N, hNm, hNp, hNi, hN₁, hvnorm, hknorm⟩ := exists_normalized_gap_differential_data
    (b := b) bs hbs q₂ q₁ q₀ g₀
  have hzero : q 0 = levelMetricComplementWeylAmplitude H g lo hi a y₀ :=
    funext fun z ↦ funext fun ξ ↦ levelMetricComplementTimeJetAmplitude_zero H g lo hi a y₀ z ξ
  obtain ⟨hpd, ha₁, hpf⟩ := physical_gap_poisson_hill_domination hH hlo hhi hc hR hrad hell
    y₀ bs hbs q₂ q₁ q₀ g₀ hAm hA hAi (hzero ▸ hq₀d.1) (hzero ▸ hqd)
    (fun z ξ n hn ↦ hzero ▸ hqb 0 z ξ n (hn.trans (by decide)))
  rw [← hzero] at hpd ha₁ hpf
  obtain ⟨hF, hG⟩ := contDiff_scheduled_principal_synthesis_of_jets ha hB hg hBj hBt hgj hWj
    bs hbs q₂ q₁ q₀ hq₂ hq₁ hq₀
  refine ⟨⟨A, hI, fun z ξ ↦ hzero ▸ hbound 0 (by decide) z ξ⟩,
    J, N, hJm, hNm, hJp, hNp, hJi, hNi, ?_⟩
  unfold LevelGapNeighborCostHillData
  dsimp only
  refine ⟨?_, hG.differentiable (by simp), hqnorm, hvnorm, hknorm, hJ₁, hN₁,
    hj, hrow false, hrow true, hq₁d, hpd, hdom false, hq₂m,
    ⟨A, hI, hbound 1 (by decide), hbound 2 le_rfl⟩, ha₀, ha₁, hpf, hdom true⟩
  simp only [weyl_shift_symbol_gap_const_mul]
  exact hF.differentiable (by simp)

/-- Section 9.2, Lemma 9.4: a compact coefficient with a common unscaled low jet bound and a
half-scale high jet bound has the precise Fourier reserves used in the five differential splits.
This includes a prescribed exterior atom for the displacement coefficients. -/
theorem exists_uniform_gap_coefficient_shift_moments
    {S : Set Space} (hS : IsCompact S) {L : ℝ} (hL : 0 ≤ L) (J : ℕ → ℝ) (c₀ : ℂ) :
    ∃ L' : ℝ, ∃ D : ℕ → ℝ, 0 ≤ L' ∧ (∀ n, 0 ≤ D n) ∧
      ∀ {H : ℝ}, H ∈ Ioc (0 : ℝ) 1 → ∀ (v : Sc), tsupport (v : Space → ℂ) ⊆ S →
      (∀ x, ‖v x‖ ≤ L) → (∀ x, ‖iteratedFDeriv ℝ 7 (v : Space → ℂ) x‖ ≤ L) →
      let F (z : Space) := ‖if z = 0 then c₀ else (𝓕 v : Sc) z‖
      (∫ z, F z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L' ∧
      ∀ n : ℕ,
        let m := 2 * (2 * n + 25) + 5
        (∀ x, ‖iteratedFDeriv ℝ (m + 2) (v : Space → ℂ) x‖ ≤
          J n * H ^ (-((m + 2 : ℕ) : ℝ) / 2)) →
        (∫ z, F z * (1 + ‖z‖) ^ m ∂Σ) ≤ D n * H⁻¹ ^ (2 * n + 25 + 5) := by
  let C (m : ℕ) := (2 : ℝ) ^ m * gapFourierMomentConstant S m
  have hC (m : ℕ) : 0 ≤ C m := mul_nonneg (by positivity) (gapFourierMomentConstant_nonneg S m)
  refine ⟨C 5 * L + ‖c₀‖, fun n ↦ C (2 * (2 * n + 25) + 5) * max L (J n) + ‖c₀‖,
    add_nonneg (mul_nonneg (hC _) hL) (norm_nonneg _),
    fun n ↦ add_nonneg (mul_nonneg (hC _) (hL.trans (le_max_left _ _))) (norm_nonneg _), ?_⟩
  intro H hH v hs hv hl F
  have haux (m : ℕ) (T : ℝ) (hT : 0 ≤ T) (h₀ : ∀ x, ‖v x‖ ≤ T)
      (hd : ∀ x, ‖iteratedFDeriv ℝ (m + 2) (v : Space → ℂ) x‖ ≤ T) :
      (∫ z, F z * (1 + ‖z‖) ^ m ∂Σ) ≤ C m * T + ‖c₀‖ := by
    obtain ⟨hi, hb⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset m
      (v.smooth ⊤) hS hs hT h₀ hd
    let G (z : Space) := (2 : ℝ) ^ m * (japaneseBracket z ^ m * ‖𝓕 (v : Space → ℂ) z‖)
    have hle (z : Space) (hz : z ≠ 0) : F z * (1 + ‖z‖) ^ m ≤ G z := by
      have hx : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
        linarith only [norm_le_japaneseBracket z, one_le_japaneseBracket z]
      simp only [F, ite_eq_right hz, SchwartzMap.fourier_coe, G]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (norm_nonneg _)).trans_eq
        (by rw [mul_pow]; ring)
    have hi' : Integrable (fun z ↦ F z * (1 + ‖z‖) ^ m) volume :=
      (integrable_displacement_coefficient_moment v c₀ m).left_of_add_measure
    have hint : (∫ z, F z * (1 + ‖z‖) ^ m) ≤ C m * T := by
      refine (integral_mono_ae hi' (hi.const_mul _) ((Measure.ae_ne volume (0 : Space)).mono hle)).trans ?_
      rw [show (∫ z, G z) = (2 : ℝ) ^ m * ∫ z, japaneseBracket z ^ m * ‖𝓕 (v : Space → ℂ) z‖ from
        integral_const_mul _ _]
      change (2 : ℝ) ^ m * (∫ z, japaneseBracket z ^ m * ‖𝓕 (v : Space → ℂ) z‖) ≤
        ((2 : ℝ) ^ m * gapFourierMomentConstant S m) * T
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    rw [integral_add_measure hi' (integrable_dirac eNorm_lt_top), integral_dirac]
    exact add_le_add hint (le_of_eq (by simp only [F, eq_self, ite_true, norm_zero, add_zero, one_pow, mul_one]))
  refine ⟨haux 5 L hL hv hl, ?_⟩
  intro n m hj
  let Y := H⁻¹ ^ (2 * n + 25 + 5)
  have hY : 1 ≤ Y := one_le_pow₀ ((one_le_inv₀ hH.1).2 hH.2)
  have hpow : H ^ (-((m + 2 : ℕ) : ℝ) / 2) ≤ Y := by
    dsimp only [Y]
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hH.1.le]
    apply Real.rpow_le_rpow_of_exponent_ge hH.1 hH.2
    dsimp only [m]
    push_cast
    linarith
  have hmax : 0 ≤ max L (J n) := hL.trans (le_max_left _ _)
  refine (haux m (max L (J n) * Y) (mul_nonneg hmax (zero_le_one.trans hY))
    (fun x ↦ (hv x).trans ((le_max_left _ _).trans (le_mul_of_one_le_right hmax hY)))
    (fun x ↦ (hj x).trans (mul_le_mul (le_max_right _ _) hpow
      (Real.rpow_nonneg hH.1.le _) hmax))).trans ?_
  rw [← mul_assoc, add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) hY)

end NLW
