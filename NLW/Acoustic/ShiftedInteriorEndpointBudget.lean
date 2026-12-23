module

public import NLW.Acoustic.AcousticOverlapConjugation
public import NLW.Acoustic.SeedChirpEstimate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbations of the frozen acoustic seed operator

The seed principal tensor is already evaluated at the endpoint. The
difference in the lower-order terms comes from the segment average and
the change in the graph Hessian.
-/

public section

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace NLW

/-- The derivative of the normalized residual at the corrected graph, in
the normalization of the physical seed trial operator. -/
theorem hasDerivAt_acoustic_interior_endpoint_seed_add {n : ℕ} {α c B w₀ W₀ : ℝ}
    {p d v : SeedFirstJet n} (H J K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |d.1| ≤ B) (hspace : ∑ i, d.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    let q := seedJetSegment p d c 1
    HasDerivAt (fun s : ℝ =>
      (acousticInteriorResidual α 0 (q + (c * s) • v) (H + c • J + (c * s) • K) -
        acousticInteriorResidual α 0 p H) / c)
      (seedTrialOperator α c p d v H K +
        (seedContract H (seedTensorVariation α q v) -
          ∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p d c t) v)) +
        c * seedContract J (seedTensorVariation α q v)) 0 := by
  intro q
  have h := hasDerivAt_acoustic_interior_normalized_endpoint (α := α) (δ := 0) (v := v)
    H J K hc hw₀ hW₀ hwpos hWpos hB htime hspace hwBudget hWBudget
  have he := acoustic_interior_endpoint_hessian_sub α 0 c p d v H J K
  change acousticInteriorVariation α 0 q v (H + c • J) K -
      acousticInteriorVariation α 0 q v H K = c * seedContract J (seedTensorVariation α q v) at he
  rw [sub_eq_iff_eq_add] at he
  change HasDerivAt _ (acousticInteriorVariation α 0 q v (H + c • J) K) 0 at h
  rw [he] at h
  convert h using 1
  simp only [seedTrialOperator, acousticInteriorVariation, mul_zero, zero_mul, add_zero, q]
  ring


/-- At the zero-chirp solution the derivative of the phase prefactor drops
out, leaving the frozen physical normalization of the seed correction. -/
theorem hasDerivAt_acoustic_interior_phase_frozen_seed {n : ℕ} {α c : ℝ}
    {p d v : SeedFirstJet n} (H J K : SeedHessianJet n)
    (hW : seedSpacelike (seedJetSegment p d c 1) ≠ 0)
    (hw : seedSlope (seedJetSegment p d c 1) ≠ 0)
    (hz : acousticInteriorResidual α 0 (seedJetSegment p d c 1) (H + c • J) = 0) :
    let q := seedJetSegment p d c 1
    let M := H + c • J
    HasDerivAt (fun s : ℝ =>
      (seedSlope (q + s • v) / seedSpacelike (q + s • v)) *
        acousticInteriorResidual α 0 (q + s • v) (M + s • K))
      ((seedSlope q / seedSpacelike q) *
        (seedTrialOperator α c p d v H K +
          (seedContract H (seedTensorVariation α q v) -
            ∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p d c t) v)) +
          c * seedContract J (seedTensorVariation α q v))) 0 := by
  intro q M
  have hp : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hM : HasDerivAt (fun s : ℝ => M + s • K) K 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const K).const_add M
  have hd := hasDerivAt_acousticInteriorPhaseOperator (α := α) (δ := 0) hp hM
    (by simpa only [zero_smul, add_zero, q] using hW)
    (by simpa only [zero_smul, add_zero, q] using hw)
  have hvar := acoustic_interior_endpoint_hessian_sub α 0 c p d v H J K
  change acousticInteriorVariation α 0 q v M K - acousticInteriorVariation α 0 q v H K =
    c * seedContract J (seedTensorVariation α q v) at hvar
  rw [sub_eq_iff_eq_add] at hvar
  simp only [zero_smul, add_zero] at hd
  have hz' : acousticInteriorResidual α 0 q M = 0 := hz
  rw [hz', mul_zero, add_zero, hvar] at hd
  convert hd using 1
  simp only [seedTrialOperator, acousticInteriorVariation, mul_zero, zero_mul, add_zero, q]
  ring

section Integral

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem continuousOn_seed_segment_jet (k : ℕ) {V : Set (E × ℝ)}
    (hV : IsOpen V) {f : E × ℝ → F} (hf : ContDiffOn ℝ (k : ℕ) f V)
    {x : E} (hx : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ V) :
    ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ k (fun y => f (y, t)) x) (Icc 0 1) := by
  let P : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hlin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedFDeriv ℝ k (fun y => f (y, t)) x =
        (iteratedFDeriv ℝ k f (x, t)).compContinuousLinearMap (fun _ => P) := by
    let V' := (fun z : E × ℝ => z + (0, t)) ⁻¹' V
    have hV' : IsOpen V' := hV.preimage (continuous_id.add continuous_const)
    have hPV' : P x ∈ V' := by
      simpa only [V', mem_preimage, P, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
        add_zero, zero_add] using hx t ht
    have hF : ContDiffOn ℝ (k : ℕ) (fun z : E × ℝ => f (z + (0, t))) V' :=
      hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
    have he := P.iteratedFDerivWithin_comp_right hF hV'.uniqueDiffOn
      (hV'.preimage P.continuous).uniqueDiffOn hPV' (i := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k (hV'.preimage P.continuous) (show x ∈ P ⁻¹' V' from hPV'),
      iteratedFDerivWithin_of_isOpen k hV' hPV', iteratedFDeriv_comp_add_right] at he
    simpa only [Function.comp_def, P, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add] using he
  apply ContinuousOn.congr _ hlin
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k => P)).continuous.comp_continuousOn ((ContinuousOn.continuousOn_iteratedFDeriv hf hV le_rfl).comp
      (continuous_const.prodMk continuous_id).continuousOn hx)

/-- Coordinate derivatives of an average over the seed segment can be
taken under the integral. Joint smoothness is only needed near the segment. -/
theorem iteratedFDeriv_seed_segment_integral [CompleteSpace F] (k : ℕ)
    {U : Set E} {V : Set (E × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V)
    {f : E × ℝ → F} (hf : ContDiffOn ℝ (k : ℕ) f V) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x =
      ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => f (y, t)) x := by
  induction k generalizing F with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hi : IntervalIntegrable (fun t : ℝ => f (x, t)) volume 0 1 :=
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => hUV ⟨hx, ht⟩)).intervalIntegrable_of_Icc zero_le_one
    exact (L.intervalIntegral_comp_comm hi).symm
  | succ k ih =>
    let P : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
    let g : E × ℝ → E →L[ℝ] F := fun z => (fderiv ℝ f z).comp P
    have hg : ContDiffOn ℝ (k : ℕ) g V :=
      (hf.fderiv_of_isOpen hV (by
        exact_mod_cast (show k + 1 ≤ k + 1 from le_rfl))).clm_comp contDiffOn_const
    have hfirst : ContDiffOn ℝ 1 f V := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hg_eq {y : E} {t : ℝ} (hy : (y, t) ∈ V) :
        fderiv ℝ (fun z => f (z, t)) y = g (y, t) := by
      have hd := ((hfirst.contDiffAt (hV.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
      have hp : HasFDerivAt (fun z : E => (z, t)) P y := by
        have hp := P.hasFDerivAt.add (hasFDerivAt_const (𝕜 := ℝ) (0, t) y)
        have he : ⇑P + (fun _ : E => (0, t)) = (fun z => (z, t)) := by
          funext z
          simp only [Pi.add_apply, P, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
            add_zero, zero_add]
        rw [add_zero, he] at hp
        exact hp
      exact (hd.comp y hp).fderiv
    have havg : fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) =ᶠ[𝓝 x]
        fun y => ∫ t in (0 : ℝ)..1, g (y, t) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hs : ContDiffOn ℝ 1 f (U ×ˢ uIcc (0 : ℝ) 1) :=
        hfirst.mono (by rwa [uIcc_of_le zero_le_one])
      rw [(intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (f := fun z t => f (z, t)) (hU.mem_nhds hy) hs).fderiv]
      exact intervalIntegral.integral_congr (fun t ht =>
        hg_eq (hUV ⟨hy, (uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ ht⟩))
    have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        iteratedFDeriv ℝ k (fun y => fderiv ℝ (fun z => f (z, t)) y) x =
          iteratedFDeriv ℝ k (fun y => g (y, t)) x := by
      have he : (fun y => fderiv ℝ (fun z => f (z, t)) y) =ᶠ[𝓝 x] fun y => g (y, t) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hg_eq (hUV ⟨hy, ht⟩)
      exact (he.iteratedFDeriv ℝ k).self_of_nhds
    let L := (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hi : IntervalIntegrable (fun t : ℝ => iteratedFDeriv ℝ k (fun y => g (y, t)) x)
        volume 0 1 := (continuousOn_seed_segment_jet k hV hg
      (fun _ ht => hUV ⟨hx, ht⟩)).intervalIntegrable_of_Icc zero_le_one
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      (havg.iteratedFDeriv ℝ k).self_of_nhds, ih hg]
    change L (∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => g (y, t)) x) = _
    rw [← L.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro t ht
    change L (iteratedFDeriv ℝ k (fun y => g (y, t)) x) =
      iteratedFDeriv ℝ (k + 1) (fun y => f (y, t)) x
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hslice t
      ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ ht)]
    rfl

/-- A uniform derivative budget along the unit segment passes to its average. -/
theorem norm_iteratedFDeriv_seed_segment_integral_le [CompleteSpace F] (k : ℕ)
    {U : Set E} {V : Set (E × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ (k : ℕ) f V) {x : E} (hx : x ∈ U) {D : ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y => f (y, t)) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x‖ ≤ D := by
  rw [iteratedFDeriv_seed_segment_integral k hU hV hUV hf hx]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (fun t ht => hD t ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ uIoc_subset_uIcc ht))

end Integral


/-- The scaled residual is smooth in the radial label and the two jet
variables on its nonsingular chart. -/
theorem contDiffOn_acoustic_outer_seed_residual (α L : ℝ) :
    ContDiffOn ℝ ∞
      (fun z : (ℝ × AcousticOuterFirstJet) × AcousticOuterSecondJet =>
        acousticOuterResidual α L z.1.1 0 z.1.2 z.2)
      (outerSeedChirpDomain α L ×ˢ univ) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hd : ScaledAcousticJet.chartDenom α L z.1.1 ≠ 0 := hz.1.1
  have hN : (acousticOuterJet z.1.2 z.2).numerator α L z.1.1 ≠ 0 := hz.1.2.1
  have hw : (acousticOuterJet z.1.2 z.2).slope α ≠ 0 := hz.1.2.2
  have hd₂ := pow_ne_zero 2 hd
  have hd₃ := pow_ne_zero 3 hd
  have hN₂ := mul_ne_zero two_ne_zero hN
  have hw₂ := pow_ne_zero 2 hw
  simp only [acousticOuterResidual, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator,
    ScaledAcousticJet.numeratorA, ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa,
    ScaledAcousticJet.hessGG, ScaledAcousticJet.lapG, ScaledAcousticJet.numerator,
    ScaledAcousticJet.slope, ScaledAcousticJet.gradSq, ScaledAcousticJet.angularCoeff,
    ScaledAcousticJet.angularCoeffκ, ScaledAcousticJet.chartDenom, acousticOuterJet] at *
  fun_prop (disch := first | exact hd | exact hd₂ | exact hd₃ | exact hN | exact hN₂ | exact hw | exact hw₂)

/-- In the scaled chart the endpoint and the seed trial share the principal
term. The two lower-order changes are the endpoint minus segment average
at the old Hessian and the endpoint derivative of the Hessian correction. -/
theorem acoustic_outer_endpoint_sub_seed {α L κ c : ℝ}
    {p d v : AcousticOuterFirstJet} (H J K : AcousticOuterSecondJet)
    (hseg : ((κ, p), (0, d)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    let q := p + c • d
    (acousticOuterPrincipal α L κ q K +
      fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z (H + c • J)) q v) -
      outerSeedTrialOperator α L κ c p d v H K =
      (fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H) q v -
        ∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H) (p + t • (c • d)) v) +
      c * fderiv ℝ (fun z => acousticOuterPrincipal α L κ z J) q v := by
  intro q
  let V := outerSeedChirpDomain α L
  have hV := isOpen_outerSeedChirpDomain α L
  have hR := contDiffOn_acoustic_outer_seed_residual α L
  have hfix (M : AcousticOuterSecondJet) :
      ContDiffOn ℝ ∞ (fun z : ℝ × AcousticOuterFirstJet =>
        acousticOuterResidual α L z.1 0 z.2 M) V :=
    hR.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz, trivial⟩)
  have hder (M : AcousticOuterSecondJet) {u : AcousticOuterFirstJet} (hu : (κ, u) ∈ V) :
      HasFDerivAt (fun z => acousticOuterResidual α L κ 0 z M)
        ((fderiv ℝ (fun z : ℝ × AcousticOuterFirstJet =>
          acousticOuterResidual α L z.1 0 z.2 M) (κ, u)).comp
          (ContinuousLinearMap.inr ℝ ℝ AcousticOuterFirstJet)) u := by
    have hi : HasFDerivAt (fun z : AcousticOuterFirstJet => (κ, z))
        (ContinuousLinearMap.inr ℝ ℝ AcousticOuterFirstJet) u := by
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (κ, (0 : AcousticOuterFirstJet)) u).add
        (ContinuousLinearMap.inr ℝ ℝ AcousticOuterFirstJet).hasFDerivAt
      have he : (fun _ : AcousticOuterFirstJet => (κ, (0 : AcousticOuterFirstJet))) +
          ⇑(ContinuousLinearMap.inr ℝ ℝ AcousticOuterFirstJet) = (fun z => (κ, z)) := by
        funext z
        simp only [Pi.add_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
          add_zero, zero_add]
      rw [zero_add, he] at hd
      exact hd
    exact (((hfix M).contDiffAt (hV.mem_nhds hu)).differentiableAt
      (by simp)).hasFDerivAt.comp u hi
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (κ, p + t • (c • d)) ∈ V := by
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using hseg t ht
  have hq : (κ, q) ∈ V := by
    simpa only [one_smul, q] using hs 1 (right_mem_Icc.mpr zero_le_one)
  have hdiff (M : AcousticOuterSecondJet) :
      DifferentiableAt ℝ (fun z => acousticOuterResidual α L κ 0 z M) q :=
    (hder M hq).differentiableAt
  have hP : DifferentiableAt ℝ (fun z => acousticOuterPrincipal α L κ z J) q :=
    (hdiff J).sub (hdiff 0)
  have he := ((hdiff H).hasFDerivAt.add
    (hP.hasFDerivAt.const_smul c)).fderiv
  have he' := DFunLike.congr_fun he v
  rw [show (fun z => acousticOuterResidual α L κ 0 z (H + c • J)) =
      (fun z => acousticOuterResidual α L κ 0 z H) +
        c • (fun z => acousticOuterPrincipal α L κ z J) by
    funext z
    exact acousticOuterResidual_add_smul α L κ 0 c z H J]
  unfold outerSeedTrialOperator
  rw [seedChirpAverage_apply hV (hfix H) hseg]
  have hI :
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun z : ℝ × AcousticOuterFirstJet =>
        acousticOuterResidual α L z.1 0 z.2 H) ((κ, p) + t • (c • (0, d))) (0, v)) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H)
        (p + t • (c • d)) v := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hh := DFunLike.congr_fun (hder H (hs t ((uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)) ▸ ht))).fderiv v
    simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hh.symm
  rw [hI, he']
  change acousticOuterPrincipal α L κ q K +
    (fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H) q v +
      c * fderiv ℝ (fun z => acousticOuterPrincipal α L κ z J) q v) - _ = _
  ring


/-- At an exact zero-chirp endpoint the physical phase coefficient equals the
frozen chart prefactor times the normalized variation. Its difference from
the seed operator with that same normalization is the segment defect plus
the correction Hessian term. -/
theorem acoustic_outer_phase_endpoint_sub_seed {α L κ c : ℝ}
    {p d v : AcousticOuterFirstJet} (H J K : AcousticOuterSecondJet)
    (hseg : ((κ, p), (0, d)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c)
    (hzero : acousticOuterResidual α L κ 0 (p + c • d) (H + c • J) = 0) :
    let q := p + c • d
    let M := acousticOuterPrefactor α L κ q
    acousticOuterShiftedCoefficient α L κ 0 0 0 q v (H + c • J) K -
      M * outerSeedTrialOperator α L κ c p d v H K =
      M * ((fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H) q v -
        ∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun z => acousticOuterResidual α L κ 0 z H) (p + t • (c • d)) v) +
      c * fderiv ℝ (fun z => acousticOuterPrincipal α L κ z J) q v) := by
  intro q M
  have hq : (κ, q) ∈ outerSeedChirpDomain α L := by
    simpa only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, q] using
      hseg 1 (right_mem_Icc.mpr zero_le_one)
  have hv : acousticOuterShiftFirst 0 0 v = v := by
    rcases v with ⟨v₁, v₂, v₃, v₄⟩
    simp only [acousticOuterShiftFirst, zero_mul, sub_zero]
  have hK : acousticOuterShiftSecond 0 0 v K = K := by
    funext i
    simp only [acousticOuterShiftSecond, zero_mul, mul_zero, sub_zero, add_zero, ite_self]
  rw [acousticOuterShiftedCoefficient_eq hq.1 hq.2.1 hq.2.2]
  dsimp only
  rw [hv, hK, hzero, mul_zero, add_zero, ← mul_sub]
  exact congrArg (fun z : ℝ => M * z) (acoustic_outer_endpoint_sub_seed H J K hseg)


/-- The first-order coefficient of the interior seed residual at a fixed
test direction is smooth where the slope and spacelike factor are nonzero. -/
theorem contDiffOn_acoustic_interior_seed_first (α : ℝ) {n : ℕ} (v : SeedFirstJet n) :
    ContDiffOn ℝ ∞ (fun z : SeedFirstJet n × SeedHessianJet n =>
      seedContract z.2 (seedTensorVariation α z.1 v))
      {z | seedSpacelike z.1 ≠ 0 ∧ seedSlope z.1 ≠ 0} := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hW : seedSpacelike z.1 ≠ 0 := hz.1
  have hw : seedSlope z.1 ≠ 0 := hz.2
  have hW₂ := pow_ne_zero 2 hW
  have hw₂ := pow_ne_zero 2 hw
  have hw₄ := pow_ne_zero 2 hw₂
  simp only [seedContract_apply, seedTensorVariation, seedSpacelike,
    seedSpacelikeVariation, seedSlope] at *
  fun_prop (disch := first | exact hW₂ | exact hw₂ | exact hw₄)

/-- Smoothness of the normalized outer first-order coefficient, with the
old Hessian and the radial label included as differentiable variables. -/
theorem contDiffOn_acoustic_outer_seed_first (α L : ℝ) (v : AcousticOuterFirstJet) :
    ContDiffOn ℝ ∞
      (fun z : (ℝ × AcousticOuterFirstJet) × AcousticOuterSecondJet =>
        fderiv ℝ (fun p => acousticOuterResidual α L z.1.1 0 p z.2) z.1.2 v)
      (outerSeedChirpDomain α L ×ˢ univ) := by
  let U := outerSeedChirpDomain α L ×ˢ (univ : Set AcousticOuterSecondJet)
  let R := fun z : (ℝ × AcousticOuterFirstJet) × AcousticOuterSecondJet =>
    acousticOuterResidual α L z.1.1 0 z.1.2 z.2
  have hU : IsOpen U := (isOpen_outerSeedChirpDomain α L).prod isOpen_univ
  have hR : ContDiffOn ℝ ∞ R U := contDiffOn_acoustic_outer_seed_residual α L
  apply ((hR.fderiv_of_isOpen hU (by simp)).clm_apply (contDiffOn_const (c := ((0, v), 0)))).congr
  intro z hz
  have hi := ((hasFDerivAt_const (𝕜 := ℝ) z.1.1 z.1.2).prodMk
    (hasFDerivAt_id z.1.2)).prodMk (hasFDerivAt_const z.2 z.1.2)
  have hd := ((hR.contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp z.1.2 hi
  exact DFunLike.congr_fun hd.fderiv v

/-- The nonsingular domain of the physical seed tensor is open. -/
theorem isOpen_acoustic_interior_seed_first_domain (n : ℕ) :
    IsOpen {z : SeedFirstJet n × SeedHessianJet n |
      seedSpacelike z.1 ≠ 0 ∧ seedSlope z.1 ≠ 0} := by
  have hW : Continuous (fun z : SeedFirstJet n × SeedHessianJet n => seedSpacelike z.1) := by
    unfold seedSpacelike
    fun_prop
  have hw : Continuous (fun z : SeedFirstJet n × SeedHessianJet n => seedSlope z.1) := by
    unfold seedSlope
    fun_prop
  exact ((@isOpen_ne ℝ _ _ 0).preimage hW).inter ((@isOpen_ne ℝ _ _ 0).preimage hw)


/-- The packed first- and second-jet inputs for the exact endpoint and
the seed average differ by at most one correction scale, uniformly along
the segment. This bound uses the old Hessian throughout the seed average. -/
theorem norm_iteratedFDeriv_acoustic_endpoint_input_sub_le
    {E P H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (k : ℕ) {p d : E → P} {h J : E → H} {x : E} {c t R : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : ContDiffAt ℝ (k : ℕ) d x) (hJ : ContDiffAt ℝ (k : ℕ) J x)
    (hdR : ‖iteratedFDeriv ℝ k d x‖ ≤ R) (hJR : ‖iteratedFDeriv ℝ k J x‖ ≤ R) :
    ‖iteratedFDeriv ℝ k (fun y =>
      (p y + c • d y, h y + c • J y) - (p y + t • (c • d y), h y)) x‖ ≤ |c| * R := by
  have he : (fun y => (p y + c • d y, h y + c • J y) -
      (p y + t • (c • d y), h y)) = fun y => (((1 - t) * c) • d y, c • J y) := by
    funext y
    rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, add_sub_cancel_left,
      ← mul_smul, ← sub_smul, sub_mul, one_mul]
  have hs : ‖(1 - t) * c‖ ≤ |c| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith only [ht.1])
  rw [he, iteratedFDeriv_prodMk (hd.const_smul _) (hJ.const_smul _) le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  change max ‖iteratedFDeriv ℝ k (((1 - t) * c) • d) x‖
    ‖iteratedFDeriv ℝ k (c • J) x‖ ≤ |c| * R
  rw [iteratedFDeriv_const_smul_apply hd, iteratedFDeriv_const_smul_apply hJ,
    norm_smul, norm_smul, Real.norm_eq_abs c]
  exact max_le ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hdR (abs_nonneg c))) (mul_le_mul_of_nonneg_left hJR (abs_nonneg c))

section CoefficientAverage

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

/-- A smooth coefficient symbol is Lipschitz on bounded finite jets after
replacing its segment average by the endpoint. The endpoint data can
include the corrected Hessian while the segment data use the old Hessian. -/
theorem exists_norm_iteratedFDeriv_acoustic_segment_defect
    (k : ℕ) {W K : Set P} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {A : P → ℝ} (hA : ContDiffOn ℝ ∞ A W) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : E → P} {q : E × ℝ → P} {U : Set E} {V : Set (E × ℝ)}
      {x : E} {D : ℝ}, IsOpen U → IsOpen V → U ×ˢ Icc (0 : ℝ) 1 ⊆ V →
      ContDiffOn ℝ (k : ℕ) p U → MapsTo p U W →
      ContDiffOn ℝ (k : ℕ) q V → MapsTo q V W → x ∈ U →
      p x ∈ K → (∀ t ∈ Icc (0 : ℝ) 1, q (x, t) ∈ K) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j p x‖ ≤ B) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun y => q (y, t)) x‖ ≤ B) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun y => p y - q (y, t)) x‖ ≤ D) →
      ‖iteratedFDeriv ℝ k (fun y => A (p y) -
        ∫ t in (0 : ℝ)..1, A (q (y, t))) x‖ ≤ C * D := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_iteratedFDeriv_comp_sub_le (E := E) k hW hK hKW hA B
  refine ⟨C, hC, ?_⟩
  intro p q U V x D hU hV hUV hp hpW hq hqW hx hpx hmem hpSize hsize hsmall
  let f := fun z : E × ℝ => A (q z)
  have hAk : ContDiffOn ℝ (k : ℕ) A W := hA.of_le (by simp)
  have hf : ContDiffOn ℝ (k : ℕ) f V := hAk.comp hq hqW
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (k : ℕ) (fun y => q (y, t)) x :=
    (hq.contDiffAt (hV.mem_nhds (hUV ⟨hx, ht⟩))).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  let V' := V ∩ Prod.fst ⁻¹' U
  have hV' : IsOpen V' := hV.inter (hU.preimage continuous_fst)
  have hUV' : U ×ˢ Icc (0 : ℝ) 1 ⊆ V' := fun _ hz => ⟨hUV hz, hz.1⟩
  let G := fun z : E × ℝ => A (p z.1) - f z
  have hm : MapsTo (Prod.fst : E × ℝ → E) V' U := fun _ h => h.2
  have hG : ContDiffOn ℝ (k : ℕ) G V' :=
    ((hAk.comp hp hpW).comp contDiff_fst.contDiffOn hm).sub (hf.mono inter_subset_left)
  have hI : (fun y => A (p y) - ∫ t in (0 : ℝ)..1, A (q (y, t))) =ᶠ[𝓝 x]
      fun y => ∫ t in (0 : ℝ)..1, G (y, t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hint : IntervalIntegrable (fun t : ℝ => f (y, t)) volume 0 1 :=
      (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => hUV ⟨hy, ht⟩)).intervalIntegrable_of_Icc zero_le_one
    change A (p y) - (∫ t in (0 : ℝ)..1, f (y, t)) =
      ∫ t in (0 : ℝ)..1, A (p y) - f (y, t)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [(hI.iteratedFDeriv ℝ k).self_of_nhds]
  apply norm_iteratedFDeriv_seed_segment_integral_le k hU hV' hUV' hG hx
  intro t ht
  exact hbound (hp.contDiffAt (hU.mem_nhds hx)) (hs t ht) hpx (hmem t ht)
    hpSize (hsize t ht) (hsmall t ht)

end CoefficientAverage

section Patch

variable {E : Type} [NormedAddCommGroup E]

/-- On the open initial collar the patch realizes the common coefficient
change as a germ, so the equality persists in every derivative order. -/
theorem acoustic_endpoint_patch_eventuallyEq {K r₁ : ℝ}
    {κ r base ball outer : E → ℝ} {x : E}
    (hr : ContinuousAt r x) (hx : r x < r₁ + 1 / 8)
    (hoverlap : ball =ᶠ[𝓝 x] outer) :
    (fun y => acousticPatchedCoefficient K r₁ (κ y) (r y) (base y) (ball y) (outer y))
      =ᶠ[𝓝 x] fun y => base y + outer y := by
  filter_upwards [hr (Iio_mem_nhds hx), hoverlap] with y hy he
  exact acousticPatchedCoefficient_eq_of_overlap (le_of_lt hy) he

/-- The prescribed principal coefficient enters the extended seed operator
additively, and the patch changes only the error coefficients. -/
theorem acoustic_endpoint_patch_fixed_principal_sub (K r₁ κ r base P₁ ball outer : ℝ) :
    acousticPatchedCoefficient K r₁ κ r (base + P₁) ball outer - (base + P₁) =
      acousticPatchedCoefficient K r₁ κ r base ball outer - base := by
  simp only [acousticPatchedCoefficient, add_sub_cancel_left]

/-- The original error plus the zero-chirp change, graph-convergence change,
and clock change fits within the same perturbation budget. Each change gets
one third of the original slack. -/
theorem acoustic_endpoint_slack {A : Type*} [NormedAddCommGroup A]
    {old seed chirp shift : A} {B s : ℝ} (hold : ‖old‖ ≤ B - s)
    (hseed : ‖seed‖ ≤ s / 3) (hchirp : ‖chirp‖ ≤ s / 3) (hshift : ‖shift‖ ≤ s / 3) :
    ‖old + seed + chirp + shift‖ ≤ B := by
  have h₁ := norm_add_le old seed
  have h₂ := norm_add_le (old + seed) chirp
  have h₃ := norm_add_le (old + seed + chirp) shift
  linarith only [hold, hseed, hchirp, hshift, h₁, h₂, h₃]

/-- At fixed seed parameters, finitely many chirped graph jet error moduli
and the clock perturbation fit in two successive shares of the slack.
Both radii are closed bounds and are common to the finite order list. -/
theorem exists_acoustic_endpoint_shift_radius (orders : Finset ℕ)
    {C D : ℕ → ℝ} {loss : ℕ → ℝ → ℝ} {s B : ℝ}
    (hs : 0 < s) (hB : 0 < B)
    (hlim : ∀ j ∈ orders, Tendsto (loss j) (𝓝 0) (𝓝 0)) :
    ∃ δ₀ γ₀ : ℝ, 0 < δ₀ ∧ 0 < γ₀ ∧ δ₀ ≤ B ∧ γ₀ ≤ B ∧
      (∀ j ∈ orders, ∀ δ : ℝ, |δ| ≤ δ₀ → C j * (loss j δ + |δ|) ≤ s / 3) ∧
      (∀ j ∈ orders, ∀ γ : ℝ, |γ| ≤ γ₀ → D j * (|γ| + γ ^ 2) ≤ s / 3) := by
  have hδ : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j ∈ orders, C j * (loss j δ + |δ|) ≤ s / 3 := by
    apply (Filter.eventually_all_finset orders).2
    intro j hj
    have h : Tendsto (fun δ => C j * (loss j δ + |δ|)) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, add_zero, mul_zero] using
        ((hlim j hj).add continuous_abs.continuousAt).const_mul (C j)
    exact h.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < s / 3)) |>.mono
      (fun _ h => le_of_lt h)
  have hγ : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ j ∈ orders, D j * (|γ| + γ ^ 2) ≤ s / 3 := by
    apply (Filter.eventually_all_finset orders).2
    intro j _
    have h : Tendsto (fun γ : ℝ => D j * (|γ| + γ ^ 2)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun γ : ℝ => D j * (|γ| + γ ^ 2)) :=
        continuous_const.mul (continuous_abs.add (continuous_id.pow 2))
      have ht : Tendsto (fun γ : ℝ => D j * (|γ| + γ ^ 2)) (𝓝 0)
          (𝓝 (D j * (|(0 : ℝ)| + 0 ^ 2))) := hc.continuousAt
      simpa only [abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using ht
    exact h.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < s / 3)) |>.mono
      (fun _ h => le_of_lt h)
  obtain ⟨d, hd, hδ⟩ := Metric.eventually_nhds_iff.1 hδ
  obtain ⟨g, hg, hγ⟩ := Metric.eventually_nhds_iff.1 hγ
  refine ⟨min B (d / 2), min B (g / 2), lt_min hB (half_pos hd),
    lt_min hB (half_pos hg), min_le_left _ _, min_le_left _ _, ?_, ?_⟩
  · intro j hj δ hδ'
    exact hδ (by rw [Real.dist_eq, sub_zero]; exact
      ((hδ'.trans (min_le_right _ _)).trans_lt (half_lt_self hd))) j hj
  · intro j hj γ hγ'
    exact hγ (by rw [Real.dist_eq, sub_zero]; exact
      ((hγ'.trans (min_le_right _ _)).trans_lt (half_lt_self hg))) j hj


/-- On the open initial collar the common physical phase coefficient
replaces the actual seed slot. The reference coefficient includes the
divergence contribution from the fixed principal perturbation. -/
theorem acoustic_endpoint_patch_phase_overlap_eventuallyEq
    {E : Type} [NormedAddCommGroup E] {x : E}
    {α L K r₁ : ℝ} {κ r σ C δ t seed : E → ℝ}
    (j : E → ℝ → ScaledAcousticJet) (hr : ContinuousAt r x)
    (hx : r x < r₁ + 1 / 8) (hα : α ≠ 0)
    (hchart : ∀ᶠ y in 𝓝 x, κ y ≠ 0 ∧ ScaledAcousticJet.chartDenom α L (κ y) ≠ 0 ∧
      σ y ^ 2 = κ y * ScaledAcousticJet.angularCoeff α L (κ y) ∧
      C y = 1 + 2 * α * L * κ y / ScaledAcousticJet.chartDenom α L (κ y) ∧
      (∀ᶠ s in 𝓝 (t y), (j y s).numerator α L (κ y) ≠ 0) ∧
      (∀ᶠ s in 𝓝 (t y), (j y s).slope α ≠ 0)) :
    let ball := fun y => deriv (fun s =>
      let p := acousticOverlapBallFirst α (κ y) (σ y) (j y s)
      let H := acousticOverlapBallSecond α (κ y) (σ y) (C y) (j y s)
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α (δ y) p H) (t y)
    let outer := fun y => deriv (fun s =>
      acousticOuterPrefactor α L (κ y) (acousticOuterFirst (j y s)) *
        (j y s).scaledRhs α L (κ y) (δ y)) (t y)
    (fun y => acousticPatchedCoefficient K r₁ (κ y) (r y) (seed y)
      (ball y - seed y) (outer y - seed y)) =ᶠ[𝓝 x] outer := by
  intro ball outer
  have he : (fun y => ball y - seed y) =ᶠ[𝓝 x] fun y => outer y - seed y := by
    filter_upwards [hchart] with y hy
    obtain ⟨hκ, hd, hσ, hC, hN, hw⟩ := hy
    exact congrArg (fun a : ℝ => a - seed y)
      (acoustic_overlap_phase_linearization (j y) hα hκ hd hσ hC hN hw)
  exact (acoustic_endpoint_patch_eventuallyEq (K := K) (κ := κ) (base := seed)
    hr hx he).trans (EventuallyEq.of_eq (by
      funext y
      ring))


/-- Once the zero-chirp correction is within its share of the original
slack, the convergence and clock bounds keep the full coefficient error
within tolerance for the entire list of derivative orders. -/
theorem exists_acoustic_endpoint_total_error_radius
    {A : Type*} [NormedAddCommGroup A] (orders : Finset ℕ)
    {C D tolerance : ℕ → ℝ} {loss : ℕ → ℝ → ℝ} {s B : ℝ}
    (hs : 0 < s) (hB : 0 < B)
    {old seed : ℕ → A} {chirp : ℕ → ℝ → A} {shift : ℕ → ℝ → ℝ → A}
    (hold : ∀ j ∈ orders, ‖old j‖ ≤ tolerance j - s)
    (hseed : ∀ j ∈ orders, ‖seed j‖ ≤ s / 3)
    (hlim : ∀ j ∈ orders, Tendsto (loss j) (𝓝 0) (𝓝 0))
    (hchirp : ∀ j ∈ orders, ∀ δ, |δ| ≤ B → ‖chirp j δ‖ ≤ C j * (loss j δ + |δ|))
    (hshift : ∀ j ∈ orders, ∀ δ γ, |δ| ≤ B → |γ| ≤ B →
      ‖shift j δ γ‖ ≤ D j * (|γ| + γ ^ 2)) :
    ∃ δ₀ γ₀ : ℝ, 0 < δ₀ ∧ 0 < γ₀ ∧
      ∀ j ∈ orders, ∀ δ γ : ℝ, |δ| ≤ δ₀ → |γ| ≤ γ₀ →
        ‖old j + seed j + chirp j δ + shift j δ γ‖ ≤ tolerance j := by
  obtain ⟨δ₀, γ₀, hδ₀, hγ₀, hδB, hγB, hδ, hγ⟩ :=
    exists_acoustic_endpoint_shift_radius (C := C) (D := D) orders hs hB hlim
  refine ⟨δ₀, γ₀, hδ₀, hγ₀, ?_⟩
  intro j hj δ γ hδ' hγ'
  exact acoustic_endpoint_slack (hold j hj) (hseed j hj)
    ((hchirp j hj δ (hδ'.trans hδB)).trans (hδ j hj δ hδ'))
    ((hshift j hj δ γ (hδ'.trans hδB) (hγ'.trans hγB)).trans (hγ j hj γ hγ'))

end Patch

/-- A coefficient error estimated separately in the two charts passes
through the fixed partition and departure taper. The bound holds in every
order up to `k`, with the fixed principal coefficient carried in the reference. -/
theorem exists_acoustic_patched_seed_difference_bound {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    {U S : Set E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {κ r : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hr : ContDiffOn ℝ ∞ r U)
    (K r₁ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {base principal ball outer : E → ℝ} {D : ℝ},
      ContDiffOn ℝ (k : ℕ) ball U → ContDiffOn ℝ (k : ℕ) outer U → 0 ≤ D →
      ∀ x ∈ S, (∀ i ≤ k, ‖iteratedFDeriv ℝ i ball x‖ ≤ D) →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i outer x‖ ≤ D) →
      ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun y =>
          acousticPatchedCoefficient K r₁ (κ y) (r y) (base y + principal y) (ball y) (outer y) -
            (base y + principal y)) x‖ ≤ C * D := by
  obtain ⟨C, hC, hcb⟩ := exists_acoustic_blended_coefficient_bound k K r₁ hU hS hSU hκ hr
  refine ⟨C, hC, ?_⟩
  intro base principal ball outer D hb ho hD x hx hball houter j hj
  exact hcb (base := base + principal) hb ho hD x hx hball houter j hj



section ShiftedChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E} {V : Set (E × ℝ)}

/-- Compare a shifted interior endpoint slot to the averaged zero-chirp
slots with the old Hessian. The same cutoff and denominator bounds are
used at each segment point. -/
theorem exists_interior_shifted_slot_segment_bound {n : ℕ} (k : ℕ) (α : ℝ)
    (slot : AcousticCoefficientSlot (Option (Fin n))) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : E → SeedFirstJet n} {H : E → SeedHessianJet n}
      {p₀ : E × ℝ → SeedFirstJet n} {H₀ : E → SeedHessianJet n}
      {χ : E → ℝ} {x : E} {D δ γ : ℝ},
      let F := fun y => ((p y, H y), χ y)
      let G := fun y t => ((p₀ (y, t), H₀ y), χ y)
      let defect := fun z : E × ℝ => χ z.1 *
        (((acousticInteriorCoefficients α δ p H).shift acousticClockRate γ).coefficient z.1 slot -
          (acousticInteriorCoefficients α 0 (fun y => p₀ (y, z.2)) H₀).coefficient z.1 slot)
      IsOpen U → IsOpen V → U ×ˢ Icc (0 : ℝ) 1 ⊆ V → x ∈ U →
      ContDiffOn ℝ (k : ℕ) defect V →
      0 ≤ D → |δ| ≤ B → |γ| ≤ B → ContDiffAt ℝ (k : ℕ) F x →
      η ≤ seedSpacelike (p x) → η ≤ seedSlope (p x) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ B) →
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) (fun y => G y t) x ∧
        η ≤ seedSpacelike (p₀ (x, t)) ∧ η ≤ seedSlope (p₀ (x, t)) ∧
        (∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => G y t) x‖ ≤ B) ∧
        (∀ j ≤ k, ‖iteratedFDeriv ℝ j (F - fun y => G y t) x‖ ≤ D)) →
      ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, defect (y, t)) x‖ ≤
        C * (D + |δ| + |γ| + γ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := exists_acoustic_interior_coefficient_perturbation (E := E) k α slot hB hη
  refine ⟨C, hC, ?_⟩
  intro p H p₀ H₀ χ x D δ γ F G defect hU hV hUV hx hdef hD hδ hγ hF hW hw hb hG
  apply norm_iteratedFDeriv_seed_segment_integral_le k hU hV hUV hdef hx
  intro t ht
  obtain ⟨hs, hW₀, hw₀, hb₀, hd⟩ := hG t ht
  exact hc (p := p) (p₀ := fun y => p₀ (y, t)) (H := H) (H₀ := H₀) (χ := χ)
    hD hδ hγ hF hs hW hW₀ hw hw₀ hb hb₀ hd

/-- Compare the shifted outer slot to the averaged zero-chirp outer slots
with the old Hessian, using the same radial label and cutoff throughout. -/
theorem exists_outer_shifted_slot_segment_bound (k : ℕ) (α L f : ℝ)
    (v : AcousticOuterFirstJet) (J : AcousticOuterSecondJet) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : E → AcousticOuterFirstJet}
      {p₀ : E × ℝ → AcousticOuterFirstJet}
      {H H₀ : E → AcousticOuterSecondJet} {κ χ : E → ℝ} {x : E} {D δ γ : ℝ},
      let F := fun y => ((κ y, p y, H y), χ y)
      let G := fun y t => ((κ y, p₀ (y, t), H₀ y), χ y)
      let defect := fun z : E × ℝ => χ z.1 *
        (acousticOuterShiftedCoefficient α L (κ z.1) δ γ f (p z.1) v (H z.1) J -
          acousticOuterShiftedCoefficient α L (κ z.1) 0 0 f (p₀ z) v (H₀ z.1) J)
      IsOpen U → IsOpen V → U ×ˢ Icc (0 : ℝ) 1 ⊆ V → x ∈ U →
      ContDiffOn ℝ (k : ℕ) defect V →
      0 ≤ D → |δ| ≤ B → |γ| ≤ B → ContDiffAt ℝ (k : ℕ) F x →
      η ≤ ScaledAcousticJet.chartDenom α L (κ x) →
      η ≤ acousticOuterNumerator α L (κ x) (p x) → η ≤ acousticOuterSlope α (p x) →
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ B) →
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) (fun y => G y t) x ∧
        η ≤ acousticOuterNumerator α L (κ x) (p₀ (x, t)) ∧
        η ≤ acousticOuterSlope α (p₀ (x, t)) ∧
        (∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => G y t) x‖ ≤ B) ∧
        (∀ j ≤ k, ‖iteratedFDeriv ℝ j (F - fun y => G y t) x‖ ≤ D)) →
      ‖iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, defect (y, t)) x‖ ≤
        C * (D + |δ| + |γ| + γ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := exists_acoustic_outer_coefficient_perturbation (E := E) k α L f v J hB hη
  refine ⟨C, hC, ?_⟩
  intro p p₀ H H₀ κ χ x D δ γ F G defect hU hV hUV hx hdef hD hδ hγ hF hcd hN hw hb hG
  apply norm_iteratedFDeriv_seed_segment_integral_le k hU hV hUV hdef hx
  intro t ht
  obtain ⟨hs, hN₀, hw₀, hb₀, hd⟩ := hG t ht
  exact hc (p := p) (p₀ := fun y => p₀ (y, t)) (H := H) (H₀ := H₀) (κ := κ) (χ := χ)
    hD hδ hγ hF hs hcd hN hN₀ hw hw₀ hb hb₀ hd

end ShiftedChart

end NLW
