module

public import NLW.Angular.LayerProfileRadial
public import NLW.Angular.ProfileSeminorm
public import Mathlib.Analysis.Complex.Exponential

import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform left-tail bounds for the layer radial primitive

The radial segment keeps the spatial arguments fixed. Its affine dependence on the joint
slow variables gives a jet bound before summation over the angular–axial modes.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW.SlowProfile

variable {a : ℝ}

private def segment (a : ℝ) (z : ProfilePoint) (s : ℝ) : ProfilePoint :=
  (a + (z.1 - a) * s, z.2)

private theorem segment_mem {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : segment a z s ∈ profileDomain a :=
  ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz.1) hs.1), mem_univ _⟩

private theorem segment_le {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (segment a z s).1 ≤ z.1 :=
  calc
    a + (z.1 - a) * s ≤ a + (z.1 - a) * 1 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hz.1)) a
    _ = z.1 := by rw [mul_one, add_sub_cancel]

private theorem contDiff_segment : ContDiff ℝ ∞ (uncurry (segment a)) := by
  change ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦ (a + (p.1.1 - a) * p.2, p.1.2))
  fun_prop

private noncomputable def segmentAffine (a s : ℝ) : ProfilePoint →ᴬ[ℝ] ProfilePoint :=
  ((s • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ (ℝ × ℝ))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ProfilePoint (a * (1 - s), (0, 0))

private theorem segmentAffine_apply (s : ℝ) (z : ProfilePoint) :
    segmentAffine a s z = segment a z s := by
  change (s * z.1 + a * (1 - s), z.2 + 0) = (a + (z.1 - a) * s, z.2)
  rw [add_zero]
  congr 1
  ring

private theorem norm_segmentAffine_contLinear_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(segmentAffine a s).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
  rw [segmentAffine, ContinuousAffineMap.add_contLinear,
    ContinuousAffineMap.const_contLinear, add_zero,
    ContinuousLinearMap.toContinuousAffineMap_contLinear]
  change ‖(s * z.1, z.2)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs.1]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hs.2) le_rfl

private theorem norm_jet_segment_le {g : ProfilePoint → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a)) (z : profileDomain a)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ g (segment a w s)) (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ n g (profileDomain a) (segment a z s)‖ := by
  have hu := uniqueDiffOn_profile_domain a
  have ht := (hg.ftaylorSeriesWithin hu).comp_continuousAffineMap (segmentAffine a s)
  have hsub : profileDomain a ⊆ segmentAffine a s ⁻¹' profileDomain a := by
    intro w hw
    change segmentAffine a s w ∈ profileDomain a
    rw [segmentAffine_apply]
    exact segment_mem hw hs
  have he := (ht.mono hsub).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) hu z.property
  simp only [Function.comp_def, segmentAffine_apply] at he
  rw [← he]
  change ‖ContinuousMultilinearMap.compContinuousLinearMap
    (iteratedFDerivWithin ℝ n g (profileDomain a) (segment a z s))
    (fun _ ↦ (segmentAffine a s).contLinear)‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_segmentAffine_contLinear_le hs))

private noncomputable def segmentIntegral (f : SlowProfile a) (q : WaveLattice)
    (z : ProfilePoint) : ℂ :=
  ∫ s in (0 : ℝ)..1, f.representative (segment a z s) q

private theorem contDiffOn_segment_integrand (f : SlowProfile a) (q : WaveLattice) :
    ContDiffOn ℝ ∞ (uncurry fun z s ↦ f.representative (segment a z s) q)
      (profileDomain a ×ˢ Icc (0 : ℝ) 1) :=
  (f.locallyRapid_representative.contDiffOn q).comp contDiff_segment.contDiffOn
    (fun _ hp ↦ segment_mem hp.1 hp.2)

private theorem segmentIntegral_contDiffOn (f : SlowProfile a) (q : WaveLattice) :
    ContDiffOn ℝ ∞ (segmentIntegral f q) (profileDomain a) :=
  contDiffOn_unit_intervalIntegral ((convex_Ici a).prod convex_univ)
    (uniqueDiffOn_profile_domain a) (contDiffOn_segment_integrand f q)

private noncomputable def jetDensity (f : SlowProfile a) (n j : ℕ) (q : WaveLattice)
    (z : ProfilePoint) (s : ℝ) : ℝ :=
  latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n (fun w ↦ f.representative w q) (profileDomain a)
      (segment a z s)‖

private theorem continuousOn_jetDensity (f : SlowProfile a) (n j : ℕ) (z : profileDomain a)
    (q : WaveLattice) :
    ContinuousOn (jetDensity f n j q z) (Icc (0 : ℝ) 1) := by
  have hcont : Continuous (segment a z) := by
    change Continuous (fun s : ℝ ↦ (a + (z.val.1 - a) * s, z.val.2))
    fun_prop
  have h := (f.locallyRapid_representative.contDiffOn q).continuousOn_iteratedFDerivWithin
    (m := n) (by simp) (uniqueDiffOn_profile_domain a)
  exact continuousOn_const.mul
    (h.norm.comp hcont.continuousOn (fun _ hs ↦ segment_mem z.property hs))

private theorem jetDensity_nonneg (f : SlowProfile a) (n j : ℕ) (z : ProfilePoint)
    (q : WaveLattice) (s : ℝ) : 0 ≤ jetDensity f n j q z s :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)

private theorem norm_jet_segmentIntegral_le (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (segmentIntegral f q) (profileDomain a) z‖ ≤
      ∫ s in (0 : ℝ)..1, jetDensity f n j q z s := by
  let D := fun s ↦ iteratedFDerivWithin ℝ n
    (fun w ↦ f.representative (segment a w s) q) (profileDomain a) z
  unfold segmentIntegral
  rw [iteratedFDerivWithin_unit_intervalIntegral
    ((convex_Ici a).prod convex_univ) (uniqueDiffOn_profile_domain a)
    (contDiffOn_segment_integrand f q) n z.property]
  change latticeWeight q ^ j * ‖∫ s in (0 : ℝ)..1, D s‖ ≤ _
  have hw : 0 ≤ latticeWeight q ^ j :=
    pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _
  have hD : ContinuousOn D (Icc (0 : ℝ) 1) := by
    have hF := contDiffOn_segment_integrand f q
    let p := ftaylorSeriesWithin ℝ (uncurry fun w s ↦ f.representative (segment a w s) q)
      (profileDomain a ×ˢ Icc (0 : ℝ) 1)
    have hp := hF.ftaylorSeriesWithin
      ((uniqueDiffOn_profile_domain a).prod uniqueDiffOn_Icc_zero_one)
    let L := ContinuousMultilinearMap.compContinuousLinearMapL
      (F := ℂ) (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ ProfilePoint ℝ)
    have hcont : ContinuousOn (fun s : ℝ ↦ L (p (z, s) n)) (Icc (0 : ℝ) 1) :=
      L.continuous.comp_continuousOn ((hp.cont n (by simp)).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hs ↦ ⟨z.property, hs⟩))
    refine hcont.congr (fun s hs ↦ ?_)
    let B : ProfilePoint →ᴬ[ℝ] ProfilePoint × ℝ :=
      { toFun := fun w ↦ (w, s)
        linear := LinearMap.inl ℝ ProfilePoint ℝ
        map_vadd' _ _ := by simp
        cont := continuous_id.prodMk continuous_const }
    exact ((hp.comp_continuousAffineMap B).mono
      (fun w hw ↦ show (w, s) ∈ profileDomain a ×ˢ Icc (0 : ℝ) 1 from ⟨hw, hs⟩)
      ).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
        (uniqueDiffOn_profile_domain a) z.property |>.symm
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one) hw).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_const.mul hD.norm).intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_jetDensity f n j z q).intervalIntegrable_of_Icc zero_le_one)
    (fun s hs ↦ mul_le_mul_of_nonneg_left
      (norm_jet_segment_le (f.locallyRapid_representative.contDiffOn q) z hs n) hw)

private theorem exists_jetDensity_majorant (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    ∃ C : ℝ, ∀ q s, s ∈ Icc (0 : ℝ) 1 →
      jetDensity f n j q z s ≤ C * (latticeWeight q)⁻¹ ^ 8 := by
  have hcont : Continuous (segment a z) := by
    change Continuous (fun s : ℝ ↦ (a + (z.val.1 - a) * s, z.val.2))
    fun_prop
  obtain ⟨C, _, hbound⟩ := f.locallyRapid_representative.bounded_jet
    (isCompact_Icc.image hcont) (image_subset_iff.mpr (fun _ hs ↦ segment_mem z.property hs))
    n (j + 8)
  refine ⟨C, fun q s hs ↦ ?_⟩
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀
    (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) _)]
  unfold jetDensity
  rw [mul_right_comm, ← pow_add]
  exact hbound _ (mem_image_of_mem _ hs) q

private theorem summable_integral_jetDensity (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    Summable (fun q ↦ ∫ s in (0 : ℝ)..1, jetDensity f n j q z s) := by
  obtain ⟨C, hbound⟩ := exists_jetDensity_majorant f n j z
  refine (summable_inv_lattice_weight_pow_eight.mul_left C).of_nonneg_of_le
    (fun q ↦ intervalIntegral.integral_nonneg_of_forall zero_le_one
      (jetDensity_nonneg f n j z q)) (fun q ↦ ?_)
  have hq := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuousOn_jetDensity f n j z q).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const (c := C * (latticeWeight q)⁻¹ ^ 8)) (hbound q)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hq

private theorem tsum_integral_jetDensity (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    (∑' q, ∫ s in (0 : ℝ)..1, jetDensity f n j q z s) =
      ∫ s in (0 : ℝ)..1, ∑' q, jetDensity f n j q z s := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_tsum_of_summable_integral_norm
  · exact fun q ↦ ((continuousOn_jetDensity f n j z q).intervalIntegrable_of_Icc zero_le_one).1
  · simp_rw [Real.norm_of_nonneg (jetDensity_nonneg f n j z _ _)]
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      summable_integral_jetDensity f n j z

private theorem continuousOn_tsum_jetDensity (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) : ContinuousOn (fun s ↦ ∑' q, jetDensity f n j q z s) (Icc 0 1) := by
  obtain ⟨C, hbound⟩ := exists_jetDensity_majorant f n j z
  refine continuousOn_tsum (continuousOn_jetDensity f n j z)
    (summable_inv_lattice_weight_pow_eight.mul_left C) (fun q s hs ↦ ?_)
  rw [Real.norm_of_nonneg (jetDensity_nonneg f n j z q s)]
  exact hbound q s hs

private theorem fderivWithin_segment_length {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    fderivWithin ℝ (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) z =
      ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := z)).sub_const a
  exact h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_profile_domain a z hz)

private theorem norm_jet_length_zero (z : profileDomain a) :
    ‖iteratedFDerivWithin ℝ 0 (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) z‖ =
      z.val.1 - a := by
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr z.property.1)]

private theorem norm_jet_length_one_le (z : profileDomain a) :
    ‖iteratedFDerivWithin ℝ 1 (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) z‖ ≤ 1 := by
  rw [← norm_iteratedFDerivWithin_fderivWithin (n := 0)
    (uniqueDiffOn_profile_domain a) z.property, norm_iteratedFDerivWithin_zero,
    fderivWithin_segment_length z.property]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w ↦ by
    change ‖w.1‖ ≤ 1 * ‖w‖
    rw [one_mul]
    exact norm_fst_le w)

private theorem norm_jet_length_add_two (z : profileDomain a) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ (k + 2) (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) z‖ =
      0 := by
  rw [← norm_iteratedFDerivWithin_fderivWithin (n := k + 1)
    (uniqueDiffOn_profile_domain a) z.property]
  rw [iteratedFDerivWithin_congr (fun _ hw ↦ fderivWithin_segment_length hw)
    z.property (k + 1)]
  simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]

private theorem primitive_put_on_unit (f : SlowProfile a) (q : WaveLattice) (z : ProfilePoint) :
    profileRadialPrimitive a f.representative z q = (z.1 - a) • segmentIntegral f q z := by
  simpa only [profileRadialPrimitive, segmentIntegral, segment, mul_zero, add_zero, mul_one,
    add_sub_cancel] using (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t ↦ f.representative (t, z.2) q) (z.1 - a) a).symm

private theorem norm_weighted_jet_primitive_le (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) (q : WaveLattice) :
    latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n (fun w ↦ f.layerRadialPrimitive.representative w q)
          (profileDomain a) z‖ ≤
      (z.val.1 - a) * (∫ s in (0 : ℝ)..1, jetDensity f n j q z s) +
        (n : ℝ) * (∫ s in (0 : ℝ)..1, jetDensity f (n - 1) j q z s) := by
  rw [f.layerRadialPrimitive.iteratedFDerivWithin_representative_eq
    (fun w m ↦ (w.1 - a) • segmentIntegral f m w) (fun w m ↦ by
      rw [← primitive_put_on_unit, layerRadialPrimitive_apply, profileRadialPrimitive])]
  have hlen : ContDiffOn ℝ ∞ (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hprod := norm_iteratedFDerivWithin_smul_le hlen (segmentIntegral_contDiffOn f q)
    (uniqueDiffOn_profile_domain a) z.property (n := n) (by simp)
  have hw : 0 ≤ latticeWeight q ^ j :=
    pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _
  have hLength : 0 ≤ z.val.1 - a := sub_nonneg.mpr z.property.1
  refine (mul_le_mul_of_nonneg_left hprod hw).trans ?_
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    norm_jet_length_zero]
  cases n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, add_zero]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (norm_jet_segmentIntegral_le f 0 j z q) hLength
  | succ n =>
      rw [Finset.sum_range_succ', Nat.choose_one_right]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have hzero : (∑ i ∈ Finset.range n,
          ((n + 1).choose (i + 2) : ℝ) *
            ‖iteratedFDerivWithin ℝ (i + 2) (fun w : ProfilePoint ↦ w.1 - a) (profileDomain a) z‖ *
            ‖iteratedFDerivWithin ℝ (n + 1 - (i + 2)) (segmentIntegral f q) (profileDomain a) z‖)
          = 0 := by simp only [norm_jet_length_add_two, mul_zero, zero_mul, Finset.sum_const_zero]
      rw [hzero, zero_add, mul_add, add_comm]
      apply add_le_add
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (norm_jet_segmentIntegral_le f (n + 1) j z q) hLength
      · calc
          _ ≤ latticeWeight q ^ j * ((n + 1 : ℕ) *
              ‖iteratedFDerivWithin ℝ n (segmentIntegral f q) (profileDomain a) z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_jet_length_one_le z))
              (norm_nonneg _)) hw
          _ ≤ _ := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (norm_jet_segmentIntegral_le f n j z q)
              (Nat.cast_nonneg _)

private theorem jetSeminorm_primitive_le (f : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) :
    f.layerRadialPrimitive.jetSeminorm n j z ≤
      (z.val.1 - a) * (∫ s in (0 : ℝ)..1, ∑' q, jetDensity f n j q z s) +
        (n : ℝ) * (∫ s in (0 : ℝ)..1, ∑' q, jetDensity f (n - 1) j q z s) := by
  have h₁ := summable_integral_jetDensity f n j z
  have h₂ := summable_integral_jetDensity f (n - 1) j z
  rw [← tsum_integral_jetDensity, ← tsum_integral_jetDensity, ← h₁.tsum_mul_left,
    ← h₂.tsum_mul_left,
    ← ((h₁.mul_left (z.val.1 - a))).tsum_add (h₂.mul_left (n : ℝ))]
  unfold jetSeminorm profileJetSeminorm
  exact (f.layerRadialPrimitive.summable_jetSeminorm n j z).tsum_le_tsum
    (norm_weighted_jet_primitive_le f n j z)
    ((h₁.mul_left (z.val.1 - a)).add (h₂.mul_left (n : ℝ)))

private noncomputable def tailFactor (G : ℝ) (N : ℕ) : ℝ :=
  (2 * G) ^ N * (N.factorial : ℝ) * Real.exp (1 / (2 * G))

private theorem tailFactor_nonneg {G : ℝ} (hG : 0 < G) (N : ℕ) :
    0 ≤ tailFactor G N := by unfold tailFactor; positivity

private theorem exp_poly_le_shifted_kernel {g G t r : ℝ} (hg : 0 < g) (hgG : g ≤ G)
    (htr : t ≤ r) (hr : r ≤ 0) (N : ℕ) :
    (1 + |t|) ^ N * Real.exp (t / g) ≤
      tailFactor G N * ((1 + |r|) ^ N * Real.exp (r / g)) *
        Real.exp (-(r - t) / (2 * G)) := by
  have hG := hg.trans_le hgG
  have h2G : 0 < 2 * G := by positivity
  let d := r - t
  have hd : 0 ≤ d := sub_nonneg.mpr htr
  have hd' : 0 ≤ 1 + d := by positivity
  have hr' : 0 ≤ 1 + |r| := by positivity
  have hbase : 1 + |t| ≤ (1 + |r|) * (1 + d) := by
    rw [abs_of_nonpos (htr.trans hr), abs_of_nonpos hr]
    dsimp [d]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hr) hd]
  have hp := Real.pow_div_factorial_le_exp _ (div_nonneg hd' h2G.le) N
  rw [div_pow, div_div, div_le_iff₀ (by positivity : 0 < (2 * G) ^ N * (N.factorial : ℝ)),
    mul_comm (Real.exp _)] at hp
  have hshift : t / g + (1 + d) / (2 * G) ≤
      r / g + 1 / (2 * G) - d / (2 * G) := by
    have hdiv := div_le_div_of_nonneg_left hd hg hgG
    have ht : t / g = r / g - d / g := by rw [← sub_div]; congr 1; dsimp [d]; ring
    rw [show d / G = d / (2 * G) + d / (2 * G) by field_simp; ring] at hdiv
    rw [ht, add_div]
    linarith only [hdiv]
  calc
    _ ≤ ((1 + |r|) * (1 + d)) ^ N * Real.exp (t / g) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_pos _).le
    _ ≤ (1 + |r|) ^ N * ((2 * G) ^ N * (N.factorial : ℝ) *
          Real.exp ((1 + d) / (2 * G))) * Real.exp (t / g) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (pow_nonneg hr' _))
        (Real.exp_pos _).le
    _ = (2 * G) ^ N * (N.factorial : ℝ) * (1 + |r|) ^ N *
          Real.exp (t / g + (1 + d) / (2 * G)) := by rw [Real.exp_add]; ring
    _ ≤ (2 * G) ^ N * (N.factorial : ℝ) * (1 + |r|) ^ N *
          Real.exp (r / g + 1 / (2 * G) - d / (2 * G)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hshift) (by positivity)
    _ = _ := by rw [tailFactor, sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_div]; ring

private theorem kernel_average_le_one {L G : ℝ} (hL : 0 ≤ L) (hG : 0 < G) :
    (∫ s in (0 : ℝ)..1, Real.exp (-(L * (1 - s)) / (2 * G))) ≤ 1 := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(L * (1 - s)) / (2 * G))) := by
    fun_prop
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
    intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun s hs ↦
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hL (sub_nonneg.mpr hs.2)))
            (by positivity)))

private theorem length_mul_kernel_average_le {L G : ℝ} (hG : 0 < G) :
    L * (∫ s in (0 : ℝ)..1, Real.exp (-(L * (1 - s)) / (2 * G))) ≤ 2 * G := by
  have hs := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    Real.exp (L / (2 * G)) (-(L / (2 * G)))
  simp only [mul_zero, mul_one, add_zero, neg_add_cancel, smul_eq_mul, integral_exp,
    Real.exp_zero] at hs
  have he : (fun s : ℝ ↦ Real.exp (-(L * (1 - s)) / (2 * G))) =
      fun s ↦ Real.exp (-(L / (2 * G)) + L / (2 * G) * s) := by
    funext s
    congr 1
    ring
  rw [he]
  conv_lhs =>
    lhs
    rw [show L = 2 * G * (L / (2 * G)) by field_simp]
  rw [mul_assoc, hs]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

private theorem integral_jetDensity_le (f : SlowProfile a) (n j N : ℕ) (z : profileDomain a)
    (hr : z.val.1 ≤ 0) {g G C : ℝ} (hg : 0 < g) (hgG : g ≤ G) (hC : 0 ≤ C)
    (hf : ∀ w : profileDomain a, w.val.2 = z.val.2 → w.val.1 ≤ 0 →
      f.jetSeminorm n j w ≤ C * (1 + |w.val.1|) ^ N * Real.exp (w.val.1 / g)) :
    (∫ s in (0 : ℝ)..1, ∑' q, jetDensity f n j q z s) ≤
      (C * tailFactor G N * ((1 + |z.val.1|) ^ N * Real.exp (z.val.1 / g))) *
        (∫ s in (0 : ℝ)..1, Real.exp (-((z.val.1 - a) * (1 - s)) / (2 * G))) := by
  rw [← intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun s : ℝ ↦
      C * tailFactor G N * ((1 + |z.val.1|) ^ N * Real.exp (z.val.1 / g)) *
        Real.exp (-((z.val.1 - a) * (1 - s)) / (2 * G))) := by fun_prop
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_tsum_jetDensity f n j z).intervalIntegrable_of_Icc zero_le_one)
    (hcont.intervalIntegrable 0 1) (fun s hs ↦ ?_)
  let w : profileDomain a := ⟨segment a z s, segment_mem z.property hs⟩
  have hwr : w.val.1 ≤ z.val.1 := segment_le z.property hs
  have hdiff : z.val.1 - w.val.1 = (z.val.1 - a) * (1 - s) := by
    dsimp [w, segment]
    ring
  change f.jetSeminorm n j w ≤ _
  calc
    _ ≤ C * (1 + |w.val.1|) ^ N * Real.exp (w.val.1 / g) := hf w rfl (hwr.trans hr)
    _ = C * ((1 + |w.val.1|) ^ N * Real.exp (w.val.1 / g)) := by rw [mul_assoc]
    _ ≤ _ := by
      rw [← hdiff]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (exp_poly_le_shifted_kernel hg hgG hwr hr N) hC

/-- The normalized layer primitive preserves the source's polynomial degree, pointwise
exponential rate and harmonic weight. The constant is uniform in the lower endpoint.
Only the source jets of orders `n` and `n - 1` on the same spatial fiber are needed. -/
theorem jetSeminorm_layerRadialPrimitive_le_exp_poly
    (f : SlowProfile a) (n j N : ℕ) (z : profileDomain a) (hr : z.val.1 ≤ 0)
    {g G C : ℝ} (hg : 0 < g) (hgG : g ≤ G) (hC : 0 ≤ C)
    (hf : ∀ k, (k = n ∨ k = n - 1) → ∀ w : profileDomain a, w.val.2 = z.val.2 → w.val.1 ≤ 0 →
      f.jetSeminorm k j w ≤ C * (1 + |w.val.1|) ^ N * Real.exp (w.val.1 / g)) :
    f.layerRadialPrimitive.jetSeminorm n j z ≤
      ((2 * G + n) * C * ((2 * G) ^ N * (N.factorial : ℝ) * Real.exp (1 / (2 * G)))) *
        (1 + |z.val.1|) ^ N * Real.exp (z.val.1 / g) := by
  have hG := hg.trans_le hgG
  let M := C * tailFactor G N * ((1 + |z.val.1|) ^ N * Real.exp (z.val.1 / g))
  have hM : 0 ≤ M := by
    dsimp only [M]
    have := tailFactor_nonneg hG N
    positivity
  have hL : 0 ≤ z.val.1 - a := sub_nonneg.mpr z.property.1
  let I := ∫ s in (0 : ℝ)..1, Real.exp (-((z.val.1 - a) * (1 - s)) / (2 * G))
  have hI : I ≤ 1 := kernel_average_le_one hL hG
  have hLI : (z.val.1 - a) * I ≤ 2 * G := length_mul_kernel_average_le hG
  calc
    _ ≤ _ := jetSeminorm_primitive_le f n j z
    _ ≤ (z.val.1 - a) * (M * I) + (n : ℝ) * (M * I) :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (integral_jetDensity_le f n j N z hr hg hgG hC (hf n (Or.inl rfl))) hL)
        (mul_le_mul_of_nonneg_left
          (integral_jetDensity_le f (n - 1) j N z hr hg hgG hC (hf _ (Or.inr rfl)))
          (Nat.cast_nonneg _))
    _ = M * ((z.val.1 - a) * I) + M * ((n : ℝ) * I) := by ring
    _ ≤ M * (2 * G) + M * (n : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hLI hM)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _) hI) hM)
    _ = _ := by unfold M tailFactor; ring

/-- Any positive number of radial derivatives of the left-normalized primitive
can be evaluated by applying one fewer radial derivative to the source. -/
theorem iterate_kappaDerivation_layerRadialPrimitive (f : SlowProfile a) (m : ℕ) :
    ((kappaDerivation a : SlowProfile a → SlowProfile a)^[m + 1]) f.layerRadialPrimitive =
      ((kappaDerivation a : SlowProfile a → SlowProfile a)^[m]) f := by
  rw [Function.iterate_succ_apply, kappaDerivation_layerRadialPrimitive]

/-- For a spatially varying rate in a fixed positive compact interval, the layer radial
primitive preserves the exponential-polynomial bounds at every fixed joint order and
harmonic weight. The witnesses work simultaneously for all lower endpoints. -/
theorem exists_uniform_jetSeminorm_layerRadialPrimitive_le_exp_poly
    (f : (a : ℝ) → SlowProfile a) {Y : Set (ℝ × ℝ)} (Γ : ℝ × ℝ → ℝ)
    {g₀ G : ℝ} (hg₀ : 0 < g₀) (hΓ : ∀ y ∈ Y, Γ y ∈ Icc g₀ G)
    (hf : ∀ n j : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ a ≤ 0, ∀ z : profileDomain a, z.val.2 ∈ Y → z.val.1 ≤ 0 →
        (f a).jetSeminorm n j z ≤ C * (1 + |z.val.1|) ^ N * Real.exp (z.val.1 / Γ z.val.2)) :
    ∀ n j : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ a ≤ 0, ∀ z : profileDomain a, z.val.2 ∈ Y → z.val.1 ≤ 0 →
        (f a).layerRadialPrimitive.jetSeminorm n j z ≤
          C * (1 + |z.val.1|) ^ N * Real.exp (z.val.1 / Γ z.val.2) := by
  intro n j
  by_cases hY : Y.Nonempty
  · obtain ⟨y, hy⟩ := hY
    have hG : 0 < G := (hg₀.trans_le (hΓ y hy).1).trans_le (hΓ y hy).2
    obtain ⟨C₁, N₁, hC₁, h₁⟩ := hf n j
    obtain ⟨C₂, N₂, hC₂, h₂⟩ := hf (n - 1) j
    let C := max C₁ C₂
    let N := max N₁ N₂
    have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
    refine ⟨(2 * G + n) * C * tailFactor G N, N, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (by positivity) hC) (tailFactor_nonneg hG N)
    intro a ha z hz hr
    apply jetSeminorm_layerRadialPrimitive_le_exp_poly (f a) n j N z hr
      (hg₀.trans_le (hΓ _ hz).1) (hΓ _ hz).2 hC
    intro k hk w hw hwr
    have hwY : w.val.2 ∈ Y := hw.symm ▸ hz
    have hbase : 1 ≤ 1 + |w.val.1| := le_add_of_nonneg_right (abs_nonneg _)
    have hmono {B : ℝ} {d : ℕ} (hB : 0 ≤ B) (hBC : B ≤ C) (hd : d ≤ N) :
        B * (1 + |w.val.1|) ^ d * Real.exp (w.val.1 / Γ w.val.2) ≤
          C * (1 + |w.val.1|) ^ N * Real.exp (w.val.1 / Γ z.val.2) := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hBC (pow_le_pow_right₀ hbase hd) (by positivity) hC) (Real.exp_pos _).le
    rcases hk with rfl | rfl
    · exact (h₁ a ha w hwY hwr).trans (hmono hC₁ (le_max_left _ _) (le_max_left _ _))
    · exact (h₂ a ha w hwY hwr).trans (hmono hC₂ (le_max_right _ _) (le_max_right _ _))
  · exact ⟨0, 0, le_rfl, fun _ _ z hz _ ↦ (hY ⟨z.val.2, hz⟩).elim⟩

end NLW.SlowProfile
