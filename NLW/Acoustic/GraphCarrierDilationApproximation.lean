module

public import NLW.Acoustic.GraphCarrierDensityBridge
import all NLW.Acoustic.AcousticTubeLimit
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dilation and smoothing of acoustic jets

The spatial dilation transports the weak rows to a larger cylinder, keeping
track of the spatial order independently of the time order.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff ENNReal Topology Convolution

local notation "ST" => ℝ × Space
/-- The open spatial ball with unrestricted time. -/
@[expose] def carrierCylinder (R : ℝ) : Set ST := (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) R

local notation "Ω" => carrierCylinder

private def carrierDilation (c : ℝ) (hc : 0 < c) : ST ≃L[ℝ] ST :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((LinearEquiv.smulOfNeZero ℝ Space c hc.ne').toContinuousLinearEquiv)

@[simp] private theorem carrierDilation_apply (c : ℝ) (hc : 0 < c) (z : ST) :
    carrierDilation c hc z = (z.1, c • z.2) := rfl

private theorem carrierDilation_preimage (c : ℝ) (hc : 0 < c) (R : ℝ) :
    carrierDilation c hc ⁻¹' (Ω R) = Ω (R / c) := by
  ext z
  simp [carrierCylinder, Metric.mem_ball, dist_zero_right, norm_smul, abs_of_pos hc,
    lt_div_iff₀ hc, mul_comm]

private theorem carrierDilation_map (c : ℝ) (hc : 0 < c) :
    Measure.map (carrierDilation c hc) volume = ENNReal.ofReal (c ^ 3)⁻¹ • volume := by
  rw [Measure.volume_eq_prod]
  change Measure.map (Prod.map id (c • ·)) ((volume : Measure ℝ).prod (volume : Measure Space)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul c), Measure.map_id,
    Measure.map_addHaar_smul _ hc.ne', Measure.prod_smul_right]
  have hdim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [hdim, abs_of_pos (by positivity)]

private theorem carrierDilation_map_restrict (c : ℝ) (hc : 0 < c) (R : ℝ) :
    Measure.map (carrierDilation c hc) (volume.restrict (Ω (R / c))) =
      ENNReal.ofReal (c ^ 3)⁻¹ • volume.restrict (Ω R) := by
  have hm : MeasurableSet (Ω R) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  rw [← carrierDilation_preimage c hc R,
    ← Measure.restrict_map (carrierDilation c hc).continuous.measurable hm, carrierDilation_map,
    Measure.restrict_smul]

/-- The spatial order of a spacetime multiindex. -/
def AcousticMultiIndex.spatialOrder {k : ℕ} (a : AcousticMultiIndex k) : ℕ :=
  ∑ j : Fin 3, (a.val j.succ : ℕ)

private theorem spatialOrder_successor {k : ℕ} {a b : AcousticMultiIndex k} {i : Fin 4}
    (h : a.IsSuccessor b i) : b.spatialOrder = a.spatialOrder + if i = 0 then 0 else 1 := by
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
  · subst i
    unfold AcousticMultiIndex.spatialOrder
    have he (j : Fin 3) : (b.val j.succ : ℕ) = (a.val j.succ : ℕ) := by simpa using h j.succ
    simp [he]
  · subst i
    unfold AcousticMultiIndex.spatialOrder
    have he (l : Fin 3) : (b.val l.succ : ℕ) = (a.val l.succ : ℕ) +
        if l = j then 1 else 0 := by simpa using h l.succ
    simp [he, Finset.sum_add_distrib]

private theorem carrierDilation_direction (c : ℝ) (hc : 0 < c) (i : Fin 4) :
    carrierDilation c hc (spacetimeBasisDirection i) =
      (if i = 0 then 1 else c) • spacetimeBasisDirection i := by
  rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hi⟩
  · subst i; simp
  · subst i; simp

private theorem carrierDilation_partial (c : ℝ) (hc : 0 < c) (i : Fin 4)
    {φ : ST → ℝ} (hφ : Differentiable ℝ φ) (z : ST) :
    spacetimeBasisPartial i (φ ∘ carrierDilation c hc) z =
      (if i = 0 then 1 else c) * spacetimeBasisPartial i φ (carrierDilation c hc z) := by
  rw [spacetimeBasisPartial, fderiv_comp z (hφ _)
    (carrierDilation c hc).differentiableAt, ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (carrierDilation c hc z) (carrierDilation c hc (spacetimeBasisDirection i)) = _
  rw [carrierDilation_direction, map_smul, smul_eq_mul]
  rfl

/-- Lemma B.3: pull back a weak acoustic jet by a spatial contraction. The new weak jet has one
factor of the contraction for each spatial derivative, while its underlying measure changes by the
inverse cubic Jacobian. -/
theorem exists_acousticSegmentJet_spatial_dilation {k : ℕ} {R c : ℝ} (hc : 0 < c)
    (u : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hu : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i → AcousticSegmentIBP (Ω R) i (u a) (u b)) :
    ∃ v : AcousticSegmentJet k univ (Metric.ball (0 : Space) (R / c)),
      (∀ a, (v a : ST → ℝ) =ᵐ[volume.restrict (Ω (R / c))]
        fun z ↦ c ^ a.spatialOrder * u a (z.1, c • z.2)) ∧
      (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i → AcousticSegmentIBP (Ω (R / c)) i (v a) (v b)) ∧
      ∀ a, eLpNorm (v a : ST → ℝ) 2 (volume.restrict (Ω (R / c))) =
        ENNReal.ofReal (c ^ a.spatialOrder) *
          (ENNReal.ofReal (c ^ 3)⁻¹) ^ (1 / 2 : ℝ) *
          eLpNorm (u a : ST → ℝ) 2 (volume.restrict (Ω R)) := by
  let D := carrierDilation c hc
  let μ := volume.restrict (Ω R)
  let ν := volume.restrict (Ω (R / c))
  let J := (c ^ 3)⁻¹
  have hJ : 0 < J := by dsimp [J]; positivity
  have hmap : Measure.map D ν = ENNReal.ofReal J • μ := carrierDilation_map_restrict c hc R
  have hm (a : AcousticMultiIndex k) : MemLp (u a : ST → ℝ) 2 (Measure.map D ν) := by
    rw [hmap]
    exact (Lp.memLp (u a)).smul_measure ENNReal.ofReal_ne_top
  have hv (a : AcousticMultiIndex k) : MemLp (fun z ↦ c ^ a.spatialOrder * u a (D z)) 2 ν :=
    (hm a |>.comp_of_map D.continuous.measurable.aemeasurable).const_smul (c ^ a.spatialOrder)
  let v : AcousticSegmentJet k univ (Metric.ball (0 : Space) (R / c)) :=
    WithLp.toLp 2 fun a ↦ (hv a).toLp _
  have hcoe (a : AcousticMultiIndex k) : (v a : ST → ℝ) =ᵐ[ν]
      fun z ↦ c ^ a.spatialOrder * u a (D z) := (hv a).coeFn_toLp
  refine ⟨v, hcoe, ?_, ?_⟩
  · intro a b i hab φ hφ hcompact hsub
    let ψ := φ ∘ D.symm
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp D.symm.contDiff
    have hcψ : HasCompactSupport ψ := hcompact.comp_homeomorph D.symm.toHomeomorph
    have hsψ : tsupport ψ ⊆ Ω R := by
      have hp : tsupport ψ ⊆ D.symm ⁻¹' tsupport φ :=
        closure_minimal (fun _ hz ↦ subset_tsupport φ hz) ((isClosed_tsupport φ).preimage D.symm.continuous)
      intro z hz
      have hz' := hsub (hp hz)
      rw [← carrierDilation_preimage c hc R] at hz'
      simpa only [mem_preimage, ← show D = carrierDilation c hc from rfl, D.apply_symm_apply] using hz'
    have he : ψ ∘ D = φ := funext fun z ↦ congrArg φ (D.symm_apply_apply z)
    have hd := carrierDilation_partial c hc i (hψ.differentiable (by simp))
    change ∀ z, spacetimeBasisPartial i (ψ ∘ D) z = _ at hd
    rw [he] at hd
    have hi (f : ST → ℝ) : (∫ z, f (D z) ∂ν) = J * ∫ z, f z ∂μ := by
      let e := D.toHomeomorph.toMeasurableEquiv
      change (∫ z, f (e z) ∂ν) = _
      have hemap : Measure.map e ν = _ := hmap
      rw [← integral_map_equiv (μ := ν) e f, hemap, integral_smul_measure,
        ENNReal.toReal_ofReal hJ.le, smul_eq_mul]
    change (∫ z, v a z * spacetimeBasisPartial i φ z ∂ν) = -∫ z, v b z * φ z ∂ν
    rw [integral_congr_ae ((hcoe a).mono fun z hz ↦ congrArg (· * spacetimeBasisPartial i φ z) hz),
      integral_congr_ae ((hcoe b).mono fun z hz ↦ congrArg (· * φ z) hz)]
    simp_rw [hd, ← show ∀ z, ψ (D z) = φ z from congrFun he]
    have hrow := hu a b i hab ψ hψ hcψ hsψ
    change (∫ z, u a z * spacetimeBasisPartial i ψ z ∂μ) = -∫ z, u b z * ψ z ∂μ at hrow
    rw [show (fun z ↦ c ^ a.spatialOrder * u a (D z) *
        ((if i = 0 then 1 else c) * spacetimeBasisPartial i ψ (D z))) =
        (fun z ↦ (c ^ a.spatialOrder * (if i = 0 then 1 else c)) *
          (u a (D z) * spacetimeBasisPartial i ψ (D z))) from funext fun _ ↦ by ring,
      integral_const_mul, hi (fun z ↦ u a z * spacetimeBasisPartial i ψ z), hrow,
      show (fun z ↦ c ^ b.spatialOrder * u b (D z) * ψ (D z)) =
        (fun z ↦ c ^ b.spatialOrder * (u b (D z) * ψ (D z))) from
          funext fun _ ↦ mul_assoc _ _ _,
      integral_const_mul, hi (fun z ↦ u b z * ψ z)]
    have hp : c ^ b.spatialOrder = c ^ a.spatialOrder * (if i = 0 then 1 else c) := by
      rw [spatialOrder_successor hab, pow_add]
      split <;> simp_all only [pow_zero, pow_one]
    rw [hp]
    ring
  · intro a
    rw [eLpNorm_congr_ae (hcoe a)]
    change eLpNorm (c ^ a.spatialOrder • ((u a : ST → ℝ) ∘ D)) 2 ν = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
      ← eLpNorm_map_measure (hm a).aestronglyMeasurable D.continuous.measurable.aemeasurable,
      hmap, eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul, mul_assoc]
    norm_num [J, μ, ENNReal.toReal_div]

private theorem carrierCylinder_measurable (R : ℝ) : MeasurableSet (Ω R) :=
  MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet

/-- Lemma B.3: convolving on the dilated cylinder produces globally smooth coordinate entries
satisfying the classical derivative rows throughout the original closed cylinder. The mollifier is
nonnegative and has mass one. -/
theorem exists_smooth_acousticSegmentJet_spatial_dilation {k : ℕ} {R s η : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hηR : η < s * R)
    (u : AcousticSegmentJet k univ (Metric.ball (0 : Space) R))
    (hu : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      AcousticSegmentIBP (Ω R) i (u a) (u b)) :
    let c : ℝ := (1 + s)⁻¹
    ∃ (v : AcousticSegmentJet k univ (Metric.ball (0 : Space) (R / c))) (ρ : ST → ℝ),
      (∀ a, (v a : ST → ℝ) =ᵐ[volume.restrict (Ω (R / c))]
        fun z ↦ c ^ a.spatialOrder * u a (z.1, c • z.2)) ∧
      (∀ a, eLpNorm (v a : ST → ℝ) 2 (volume.restrict (Ω (R / c))) =
        ENNReal.ofReal (c ^ a.spatialOrder) *
          (ENNReal.ofReal (c ^ 3)⁻¹) ^ (1 / 2 : ℝ) *
          eLpNorm (u a : ST → ℝ) 2 (volume.restrict (Ω R))) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧ (∫ z, ρ z) = 1 ∧
      tsupport ρ ⊆ Metric.closedBall 0 η ∧
      let f (a : AcousticMultiIndex k) :=
        (Ω (R / c)).indicator (v a) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
      (∀ a, ContDiff ℝ ∞ (f a)) ∧
      ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
        EqOn (spacetimeBasisPartial i (f a)) (f b) (trialBallDomain ℝ (Y := Space) R) := by
  intro c
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨v, hv, hrow, hnorm⟩ := exists_acousticSegmentJet_spatial_dilation hc u hu
  let bump : ContDiffBump (0 : ST) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  let M := ∫ z, bump z
  have hM : 0 < M := (integral_pos_iff_support_of_nonneg bump.nonneg'
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)).mpr (by
      rw [bump.support_eq]; exact Metric.measure_ball_pos volume _ hη)
  let ρ (z : ST) := bump z / M
  have hρ : ContDiff ℝ ∞ ρ := bump.contDiff.div_const _
  have hsup' : tsupport ρ ⊆ tsupport bump := closure_mono fun z hz ↦
    div_ne_zero_iff.mp hz |>.1
  have hcomp : HasCompactSupport ρ :=
    bump.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ρ) hsup'
  have hsup : tsupport ρ ⊆ Metric.closedBall 0 η := hsup'.trans (by
    rw [tsupport, bump.support_eq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hm : (∫ z, ρ z) = 1 := by
    rw [show (∫ z, ρ z) = M / M from integral_div M _]
    exact div_self hM.ne'
  refine ⟨v, ρ, hv, hnorm, hρ, hcomp, fun z ↦ div_nonneg bump.nonneg hM.le, hm, hsup, ?_, ?_⟩
  · intro a
    let graphCarrierDilationApproximation_volumeInvariant :
        (volume : Measure ST).IsAddLeftInvariant :=
      inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddLeftInvariant)
    exact hcomp.contDiff_convolution_right _
      (((memLp_indicator_iff_restrict (carrierCylinder_measurable _).nullMeasurableSet).mpr
        (Lp.memLp (v a))).locallyIntegrable one_le_two) hρ
  · intro a b i hab z hz
    apply spacetimeBasisPartial_convolution_eq_of_acousticSegmentIBP
      (carrierCylinder_measurable _) (hrow a b i hab) hρ hcomp
    intro y hy
    have hdist : ‖z - y‖ < s * R := ((by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsup hy : ‖z - y‖ ≤ η)).trans_lt hηR
    have hball := spatial_dilation_sub_mem_ball hs (le_refl (s * R)) hz.2 hdist
    have hy' : carrierDilation c hc y ∈ Ω R := ⟨mem_univ _, hball⟩
    change y ∈ carrierDilation c hc ⁻¹' (Ω R) at hy'
    rwa [carrierDilation_preimage] at hy'

section ConvolutionBound

local instance graphCarrierDilationApproximation_leftInvariant :
    (volume : Measure ST).IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddLeftInvariant)

local instance graphCarrierDilationApproximation_negInvariant : (volume : Measure ST).IsNegInvariant :=
  ⟨by
    rw [Measure.volume_eq_prod]
    change Measure.map (Prod.map Neg.neg Neg.neg) ((volume : Measure ℝ).prod (volume : Measure Space)) = _
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, Measure.map_neg_eq_self,
      Measure.map_neg_eq_self]⟩

/-- A nonnegative compactly supported kernel of mass one is an `L²` contraction. -/
theorem eLpNorm_two_acoustic_convolution_le {ρ g : ST → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hm : (∫ z, ρ z) = 1) (hg : MemLp g 2 volume) :
    eLpNorm (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) 2 volume ≤ eLpNorm g 2 volume := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let f := g ⋆[L, volume] ρ
  let q (z : ST) := g z ^ 2
  let b := q ⋆[L, volume] ρ
  have hq : Integrable q := hg.integrable_sq
  have hρi : Integrable ρ (volume : Measure ST) := hρ.continuous.integrable_of_hasCompactSupport hc
  have hbi : Integrable b := hq.integrable_convolution L hρi
  have hf : ContDiff ℝ ∞ f := hc.contDiff_convolution_right L
    (hg.locallyIntegrable one_le_two) hρ
  have hb (x : ST) : f x ^ 2 ≤ b x := by
    have h₁ : Integrable (fun z ↦ q z * ρ (x - z)) :=
      (hc.convolutionExists_right L hq.locallyIntegrable hρ.continuous x).integrable
    have h₂ : Integrable (fun z ↦ g z * ρ (x - z)) :=
      (hc.convolutionExists_right L (hg.locallyIntegrable one_le_two) hρ.continuous x).integrable
    have h₃ : Integrable (fun z ↦ ρ (x - z)) := hρi.comp_sub_left x
    have he₃ : (∫ z, ρ (x - z)) = 1 := (integral_sub_left_eq_self ρ volume x).trans hm
    have he : (fun z ↦ (g z - f x) ^ 2 * ρ (x - z)) = fun z ↦
        (q z * ρ (x - z) - (2 * f x) * (g z * ρ (x - z))) + f x ^ 2 * ρ (x - z) := by
      ext z; dsimp [q]; ring
    have hpos : 0 ≤ ∫ z, (g z - f x) ^ 2 * ρ (x - z) :=
      integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hn _)
    rw [he] at hpos
    have h₂' := h₂.const_mul (2 * f x)
    have h₃' := h₃.const_mul (f x ^ 2)
    have hadd := integral_add (h₁.sub h₂') h₃'
    have hsub := integral_sub h₁ h₂'
    simp only [Pi.sub_apply] at hadd
    rw [hadd, hsub, integral_const_mul, integral_const_mul, he₃] at hpos
    change 0 ≤ b x - (2 * f x) * f x + f x ^ 2 * 1 at hpos
    rw [show b x - (2 * f x) * f x + f x ^ 2 * 1 = b x - f x ^ 2 by ring] at hpos
    exact sub_nonneg.mp hpos
  have hfi : Integrable (fun x ↦ f x ^ 2) := hbi.mono'
    (hf.continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb x)
  have hfm := (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr hfi
  have hi := integral_mono hfi hbi hb
  have hval : (∫ x, b x) = ∫ x, q x := by
    rw [show (∫ x, b x) = L (∫ x, q x) (∫ x, ρ x) from integral_convolution L hq hρi, hm]
    exact mul_one _
  rw [hval] at hi
  change eLpNorm f 2 volume ≤ _
  rw [hfm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ sq_nonneg _) hi (by norm_num : 0 ≤ (2 : ℝ)⁻¹))

end ConvolutionBound

private theorem carrier_multilinear_norm_le {j : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ST) ℝ) :
    ‖A‖ ≤ ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j *
      ∑ p : Fin j → Fin 4, ‖A (fun l ↦ spacetimeBasisDirection (p l))‖ := by
  classical
  let B : ST →L[ℝ] (Fin 4 → ℝ) := boxCoordinates
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm (l : Fin j) : m l = ∑ i : Fin 4, B (m l) i • spacetimeBasisDirection i := by
    apply boxCoordinates.injective
    simp only [_root_.map_sum, map_smul, boxCoordinates_spacetimeBasisDirection]
    ext i
    simp [Pi.single_apply, B]
  conv_lhs => rw [funext hm]
  rw [A.map_sum_finset]
  refine (norm_sum_le _ _).trans ?_
  simp only [Fintype.piFinset_univ, A.map_smul_univ, norm_smul, norm_prod]
  rw [mul_right_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hp (l : Fin j) : ‖B (m l) (p l)‖ ≤ ‖B‖ * ‖m l‖ :=
    (norm_le_pi_norm (B (m l)) (p l)).trans (B.le_opNorm _)
  rw [show ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j =
    ∏ _i : Fin j, ‖B‖ by simp [B], ← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun l _ ↦ hp l))
    (norm_nonneg _)

private theorem carrier_frechet_coordinate_entry {k : ℕ} {U : Set ST} (hU : IsOpen U)
    (f : AcousticMultiIndex k → ST → ℝ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hr : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      EqOn (spacetimeBasisPartial i (f a)) (f b) U)
    {j : ℕ} (hj : j ≤ k) (p : Fin j → Fin 4) :
    ∃ a : AcousticMultiIndex k, a.order = j ∧
      EqOn (fun z ↦ iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) z
        (fun l ↦ spacetimeBasisDirection (p l))) (f a) U := by
  induction j with
  | zero =>
    refine ⟨AcousticMultiIndex.zero k, by simp [AcousticMultiIndex.order, AcousticMultiIndex.zero], ?_⟩
    intro z _; exact iteratedFDeriv_zero_apply _
  | succ j ih =>
    obtain ⟨a, ha, he⟩ := ih (Nat.le_of_succ_le hj) (Fin.tail p)
    obtain ⟨b, hab⟩ := AcousticMultiIndex.exists_isSuccessor_of_order_lt
      (ha.symm ▸ Nat.lt_of_succ_le hj) (p 0)
    have hcount (i : Fin 4) : (b.val i : ℕ) = (a.val i : ℕ) + if i = p 0 then 1 else 0 := hab i
    refine ⟨b, ?_, ?_⟩
    · simp only [AcousticMultiIndex.order, hcount, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      exact congrArg (· + 1) ha
    · intro z hz
      have hg := ((hf (AcousticMultiIndex.zero k)).contDiffAt (x := z)).differentiableAt_iteratedFDeriv
        (show (j : ℕ∞ω) < (∞ : ℕ∞ω) by simp)
      change iteratedFDeriv ℝ (j + 1) (f (AcousticMultiIndex.zero k)) z
        (fun l ↦ spacetimeBasisDirection (p l)) = f b z
      rw [hg.iteratedFDeriv_succ_apply_left']
      have he' : (fun y ↦ iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) y
        (fun l ↦ spacetimeBasisDirection (p l.succ))) =ᶠ[𝓝 z] f a :=
        Filter.mem_of_superset (hU.mem_nhds hz) he
      change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ j (f (AcousticMultiIndex.zero k)) y
        (fun l ↦ spacetimeBasisDirection (p l.succ))) z (spacetimeBasisDirection (p 0)) = f b z
      rw [he'.fderiv_eq]
      exact hr a b (p 0) hab hz

/-- On a closed cylinder the Fréchet jet is controlled by the smooth
coordinate jet, provided the derivative rows hold in its interior. -/
theorem eLpNorm_iteratedFDerivWithin_le_of_acoustic_rows {k : ℕ} {R : ℝ} (hR : 0 < R)
    (f : AcousticMultiIndex k → ST → ℝ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (hr : ∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      EqOn (spacetimeBasisPartial i (f a)) (f b) (Ω R))
    {M : ℝ≥0∞} (hM : ∀ a, eLpNorm (f a) 2 volume ≤ M) {j : ℕ} (hj : j ≤ k) :
    let S := trialBallDomain ℝ (Y := Space) R
    eLpNorm (iteratedFDerivWithin ℝ j (f (AcousticMultiIndex.zero k)) S) 2 (volume.restrict S) ≤
      ENNReal.ofReal (‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j) * (4 : ℝ≥0∞) ^ j * M := by
  classical
  intro S
  let g := f (AcousticMultiIndex.zero k)
  let μ := volume.restrict S
  let B := ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j
  let F := iteratedFDerivWithin ℝ j g S
  have hΩ : IsOpen (Ω R) := isOpen_univ.prod Metric.isOpen_ball
  have hS : closure (Ω R) = S := by
    change closure ((univ : Set ℝ) ×ˢ Metric.ball (0 : Space) R) =
      (univ : Set ℝ) ×ˢ Metric.closedBall (0 : Space) R
    rw [closure_prod_eq, closure_univ, closure_ball _ hR.ne']
  have hdiff : UniqueDiffOn ℝ S :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R)
      ((Metric.nonempty_ball.mpr hR).mono Metric.ball_subset_interior_closedBall))
  choose a _ha he using fun p ↦ carrier_frechet_coordinate_entry hΩ f hf hr hj p
  have hg : ContDiff ℝ (j : ℕ∞ω) g := (hf _).of_le (by simp)
  have he' (p : Fin j → Fin 4) : EqOn (fun z ↦ iteratedFDeriv ℝ j g z
      (fun l ↦ spacetimeBasisDirection (p l))) (f (a p)) S := by
    rw [← hS]
    exact (he p).closure
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ST) ℝ
        (fun l ↦ spacetimeBasisDirection (p l))).continuous.comp
        ((hf (AcousticMultiIndex.zero k)).continuous_iteratedFDeriv (by simp))) (hf _).continuous
  let m (p : Fin j → Fin 4) := fun z ↦ ‖f (a p) z‖
  have hdom : ∀ᵐ z ∂μ, ‖F z‖ ≤ B • (∑ p, m p) z := by
    have hs : MeasurableSet S := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
    filter_upwards [ae_restrict_mem hs] with z hz
    have hF : F z = iteratedFDeriv ℝ j g z :=
      iteratedFDerivWithin_eq_iteratedFDeriv hdiff hg.contDiffAt hz
    rw [hF]
    simpa only [Finset.sum_apply, m, smul_eq_mul, fun p ↦ he' p hz] using
      carrier_multilinear_norm_le (iteratedFDeriv ℝ j g z)
  have hs : MeasurableSet S := MeasurableSet.univ.prod Metric.isClosed_closedBall.measurableSet
  have hFmeas : AEStronglyMeasurable F μ :=
    (hg.contDiffOn.continuousOn_iteratedFDerivWithin le_rfl hdiff).aestronglyMeasurable hs
  have hle (p : Fin j → Fin 4) : eLpNorm (m p) 2 μ ≤ M := by
    rw [eLpNorm_norm _ (hf _).continuous.aestronglyMeasurable]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hM _)
  refine (eLpNorm_mono_ae_real hFmeas hdom).trans ?_
  change eLpNorm (B • (∑ p, m p)) 2 μ ≤ _
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by dsimp [B]; positivity), mul_assoc]
  refine mul_le_mul_right ((eLpNorm_sum_le one_le_two).trans ?_) _
  calc
    _ ≤ ∑ _p : Fin j → Fin 4, M := Finset.sum_le_sum fun p _ ↦ hle p
    _ = _ := by simp [nsmul_eq_mul]

private def carrierApproximationConstant (k : ℕ) : ℝ :=
  8 * (max 1 ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ * 4) ^ k

/-- Lemma B.3: at every dilation and kernel scale with `s ≤ 1` and `η < s * R`, the smoothed zeroth
entry has uniformly bounded Fréchet jets on the closed ball. The bound does not use the norms of
kernel derivatives. -/
theorem exists_acoustic_ball_smoothing (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ {s η : ℝ}, 0 < s → s ≤ 1 → 0 < η → η < s * R →
    ∀ (u : AcousticSegmentJet k univ (Metric.ball (0 : Space) R)),
    (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
      AcousticSegmentIBP (Ω R) i (u a) (u b)) →
    let c : ℝ := (1 + s)⁻¹
    let S := trialBallDomain ℝ (Y := Space) R
    ∃ (ρ f : ST → ℝ), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z, 0 ≤ ρ z) ∧ (∫ z, ρ z) = 1 ∧ tsupport ρ ⊆ Metric.closedBall 0 η ∧
      f = (((Ω R).indicator (u (AcousticMultiIndex.zero k))) ∘ (fun z : ST ↦ (z.1, c • z.2)))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ ∧ ContDiff ℝ ∞ f ∧
      ∀ j ≤ k, eLpNorm (iteratedFDerivWithin ℝ j f S) 2 (volume.restrict S) ≤
        ENNReal.ofReal (C * ‖u‖) := by
  refine ⟨carrierApproximationConstant k, by unfold carrierApproximationConstant; positivity, ?_⟩
  intro s η hs hs₁ hη hηR u hu c S
  obtain ⟨v, ρ, hv, hvn, hρ, hcρ, hn, hm, hsup, hf, hrow⟩ :=
    exists_smooth_acousticSegmentJet_spatial_dilation hs hη hηR u hu
  let a₀ := AcousticMultiIndex.zero k
  let G (a : AcousticMultiIndex k) : ST → ℝ := (Ω (R / c)).indicator (v a)
  let F (a : AcousticMultiIndex k) := G a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
  have hG (a : AcousticMultiIndex k) : MemLp (G a) 2 volume :=
    (memLp_indicator_iff_restrict (carrierCylinder_measurable _).nullMeasurableSet).mpr (Lp.memLp (v a))
  have hG₀ : G a₀ =ᵐ[volume] ((Ω R).indicator (u a₀)) ∘ carrierDilation c (by dsimp [c]; positivity) := by
    have he := (ae_restrict_iff' (carrierCylinder_measurable (R / c))).mp (hv a₀)
    filter_upwards [he] with z hz
    have hc : 0 < c := by dsimp [c]; positivity
    have hpre : carrierDilation c hc z ∈ Ω R ↔ z ∈ Ω (R / c) :=
      Set.ext_iff.mp (carrierDilation_preimage c hc R) z
    by_cases hz' : z ∈ Ω (R / c)
    · have hzero : a₀.spatialOrder = 0 := by simp [a₀, AcousticMultiIndex.spatialOrder, AcousticMultiIndex.zero]
      rw [show G a₀ z = v a₀ z from indicator_of_mem hz' _, comp_apply, indicator_of_mem (hpre.mpr hz')]
      simpa only [hzero, pow_zero, one_mul, carrierDilation_apply] using hz hz'
    · simp only [G, comp_apply, indicator_of_notMem hz', indicator_of_notMem (mt hpre.mp hz')]
  refine ⟨ρ, F a₀, hρ, hcρ, hn, hm, hsup, ?_, hf a₀, ?_⟩
  · funext z
    rw [show F a₀ z = ∫ y, G a₀ y * ρ (z - y) from rfl, convolution_def]
    exact integral_congr_ae (hG₀.mono fun y hy ↦ congrArg (· * ρ (z - y)) hy)
  have hbound (a : AcousticMultiIndex k) : eLpNorm (F a) 2 volume ≤ ENNReal.ofReal (8 * ‖u‖) := by
    refine (eLpNorm_two_acoustic_convolution_le hρ hcρ hn hm (hG a)).trans ?_
    rw [show G a = (Ω (R / c)).indicator (v a) from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict (carrierCylinder_measurable _).nullMeasurableSet, hvn]
    have hc₁ : c ≤ 1 := inv_le_one₀ (by positivity) |>.mpr (by linarith only [hs])
    have hpow : ENNReal.ofReal (c ^ a.spatialOrder) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (pow_le_one₀ (by positivity) hc₁)
    have hJ : ENNReal.ofReal (c ^ 3)⁻¹ ≤ 8 := by
      rw [show (c ^ 3)⁻¹ = (1 + s) ^ 3 by simp [c, inv_pow]]
      have hh := pow_le_pow_left₀ (show 0 ≤ 1 + s by positivity)
        (show 1 + s ≤ 2 by linarith only [hs₁]) 3
      norm_num at hh
      simpa using hh
    have hJ' : ENNReal.ofReal (c ^ 3)⁻¹ ^ (1 / 2 : ℝ) ≤ 8 :=
      (ENNReal.rpow_le_rpow hJ (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
        (by simpa only [ENNReal.rpow_one] using (ENNReal.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ≥0∞) ≤ 8 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)))
    have hnorm : eLpNorm (u a : ST → ℝ) 2 (volume.restrict (Ω R)) ≤ ENNReal.ofReal ‖u‖ := by
      change eLpNorm (u a : ST → ℝ) 2 (volume.restrict (univ ×ˢ Metric.ball (0 : Space) R)) ≤ _
      rw [← ENNReal.ofReal_toReal (Lp.memLp (u a)).eLpNorm_ne_top, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u a)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    rw [show ENNReal.ofReal (8 : ℝ) = 8 by norm_num]
    exact (mul_le_mul' (mul_le_mul' hpow hJ') hnorm).trans_eq (by rw [one_mul])
  intro j hj
  have hrowseq (a b : AcousticMultiIndex k) (i : Fin 4) (hab : a.IsSuccessor b i) :
      EqOn (spacetimeBasisPartial i (F a)) (F b) (Ω R) :=
    (hrow a b i hab).mono (prod_mono_right Metric.ball_subset_closedBall)
  refine (eLpNorm_iteratedFDerivWithin_le_of_acoustic_rows hR F hf hrowseq hbound hj).trans ?_
  have hB : 0 ≤ ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖ ^ j := by positivity
  rw [← show ENNReal.ofReal (4 : ℝ) = 4 by norm_num, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold carrierApproximationConstant
  rw [← mul_pow, mul_assoc, mul_left_comm _ 8]
  gcongr
  exact (pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) j).trans
    (pow_le_pow_right₀ (by nlinarith only [le_max_left (1 : ℝ) ‖(boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))‖]) hj)

section ApproximateIdentity

local instance graphCarrierDilationApproximation_translate : (volume : Measure ST).IsAddLeftInvariant :=
  graphCarrierDilationApproximation_leftInvariant

local instance graphCarrierDilationApproximation_reflect : (volume : Measure ST).IsNegInvariant :=
  graphCarrierDilationApproximation_negInvariant

private theorem memLp_carrierDilation {g : ST → ℝ} (hg : MemLp g 2 volume)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    let D := carrierDilation (1 + s)⁻¹ (by positivity : 0 < (1 + s)⁻¹)
    MemLp (g ∘ D) 2 volume ∧ eLpNorm (g ∘ D) 2 volume ≤ 8 * eLpNorm g 2 volume := by
  intro D
  have hmap : Measure.map D volume = ENNReal.ofReal ((1 + s) ^ 3) • volume := by
    rw [show Measure.map D volume = ENNReal.ofReal (((1 + s)⁻¹ ^ 3)⁻¹) • volume from carrierDilation_map _ _,
      inv_pow, inv_inv]
  have hg' : MemLp g 2 (Measure.map D volume) := by
    rw [hmap]; exact hg.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hg'.comp_of_map D.continuous.measurable.aemeasurable, ?_⟩
  rw [← eLpNorm_map_measure hg'.aestronglyMeasurable D.continuous.measurable.aemeasurable, hmap,
    eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul]
  apply mul_le_mul_left
  have h : ENNReal.ofReal ((1 + s) ^ 3) ≤ 8 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1 + s by positivity) (show 1 + s ≤ 2 by linarith only [hs₁]) 3
    norm_num at hh; simpa using hh
  rw [show (1 / 2 : ℝ≥0∞).toReal = (2 : ℝ≥0∞).toReal⁻¹ by norm_num [ENNReal.toReal_div]]
  exact (ENNReal.rpow_le_rpow h (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (by simpa only [ENNReal.rpow_one] using (ENNReal.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ≥0∞) ≤ 8 by norm_num) (show (2 : ℝ≥0∞).toReal⁻¹ ≤ 1 by norm_num)))

private theorem carrier_convolution_tendsto_of_continuous {s η : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hs₀ : Tendsto s atTop (𝓝 0)) (hη₀ : Tendsto η atTop (𝓝 0))
    {ρ : ℕ → ST → ℝ} (hn : ∀ n z, 0 ≤ ρ n z) (hm : ∀ n, (∫ z, ρ n z) = 1)
    (hρs : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (η n))
    {g : ST → ℝ} (hg : Continuous g) (x : ST) :
    Tendsto (fun n ↦ ((g ∘ carrierDilation (1 + s n)⁻¹ (by have := hs n; positivity))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n) x) atTop (𝓝 (g x)) := by
  let d (n : ℕ) := carrierDilation (1 + s n)⁻¹ (by have := hs n; positivity)
  have hsmall : Tendsto (fun n ↦ support (ρ n)) atTop (𝓝 (0 : ST)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [hη₀.eventually_lt_const hr] with n hn'
    exact (subset_tsupport _).trans ((hρs n).trans ((Metric.closedBall_subset_ball hn').trans hsub))
  have hcont : ContinuousAt (fun p : ℝ × ST ↦ g (p.2.1, (1 + p.1)⁻¹ • p.2.2)) (0, x) := by
    apply hg.continuousAt.comp
    exact continuous_snd.continuousAt.fst.prodMk
      (((continuous_const.add continuous_fst).continuousAt.inv₀ (by norm_num)).smul
        continuous_snd.continuousAt.snd)
  have hjoint : Tendsto (uncurry (fun n ↦ g ∘ d n)) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
    have ht := hcont.tendsto.comp ((hs₀.comp tendsto_fst).prodMk_nhds tendsto_snd)
    convert ht using 1
    · funext p; rfl
    · simp
  have ht := convolution_tendsto_right (μ := (volume : Measure ST))
    (Eventually.of_forall hn) (Eventually.of_forall hm) hsmall
    (Eventually.of_forall fun n ↦ (hg.comp (d n).continuous).aestronglyMeasurable)
    hjoint (tendsto_const_nhds (x := x))
  apply ht.congr
  intro n
  rw [convolution_eq_swap]
  change (∫ t, ρ n (x - t) * g (d n t)) = ∫ t, g (d n t) * ρ n (x - t)
  simp only [mul_comm]

private theorem carrier_convolution_error_of_continuous {s η : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hs₁ : ∀ n, s n ≤ 1) (hs₀ : Tendsto s atTop (𝓝 0))
    (hη₁ : ∀ n, η n ≤ 1) (hη₀ : Tendsto η atTop (𝓝 0))
    {ρ : ℕ → ST → ℝ} (hρ : ∀ n, ContDiff ℝ ∞ (ρ n)) (hc : ∀ n, HasCompactSupport (ρ n))
    (hn : ∀ n z, 0 ≤ ρ n z) (hm : ∀ n, (∫ z, ρ n z) = 1)
    (hρs : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (η n))
    {g : ST → ℝ} (hg : Continuous g) (hgC : HasCompactSupport g) :
    let d (n : ℕ) := carrierDilation (1 + s n)⁻¹ (by have := hs n; positivity)
    Tendsto (fun n ↦ eLpNorm ((g ∘ d n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n - g)
      2 volume) atTop (𝓝 0) := by
  intro d
  let f n := (g ∘ d n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n
  obtain ⟨M, hM, hMg⟩ := hgC.isCompact.isBounded.subset_closedBall_lt 0 (0 : ST)
  obtain ⟨N, hN⟩ := hgC.isCompact.bddAbove_image hg.norm.continuousOn
  have hNg : ∀ z, ‖g z‖ ≤ max 0 N := by
    intro z
    by_cases hz : z ∈ tsupport g
    · exact (hN (mem_image_of_mem _ hz)).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_left ..
  let K := Metric.closedBall (0 : ST) (2 * M + 1)
  have hd (n : ℕ) (z : ST) : ‖z‖ ≤ 2 * ‖d n z‖ := by
    rw [carrierDilation_apply, Prod.norm_def, Prod.norm_def, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ (1 + s n)⁻¹ by have := hs n; positivity), max_le_iff]
    refine ⟨(le_max_left ..).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (le_max_left ..)) (by norm_num)), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (norm_nonneg _) ((le_div_iff₀ (by have := hs n; positivity)).mpr
      (by linarith only [hs₁ n]))
  have hzero (n : ℕ) {z : ST} (hz : z ∉ K) : f n z = 0 := by
    change (∫ y, g (d n y) * ρ n (z - y)) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_contra hne
    have hgy := hMg (subset_tsupport g (mul_ne_zero_iff.mp hne).1)
    have hry := hρs n (subset_tsupport _ (mul_ne_zero_iff.mp hne).2)
    apply hz
    change z ∈ Metric.closedBall (0 : ST) (2 * M + 1)
    rw [Metric.mem_closedBall, dist_zero_right] at hgy hry ⊢
    calc
      ‖z‖ ≤ ‖y‖ + ‖z - y‖ := by simpa only [add_comm y, sub_add_cancel] using norm_add_le y (z - y)
      _ ≤ 2 * M + 1 := add_le_add ((hd n y).trans (mul_le_mul_of_nonneg_left hgy (by norm_num)))
        (hry.trans (hη₁ n))
  have hfg n : MemLp (g ∘ d n) 2 volume :=
    (memLp_carrierDilation (hg.memLp_of_hasCompactSupport hgC) (hs n) (hs₁ n)).1
  have hf n : ContDiff ℝ ∞ (f n) := (hc n).contDiff_convolution_right _
    ((hfg n).locallyIntegrable one_le_two) (hρ n)
  have hfm n : MemLp (f n - g) 2 volume := by
    have hmem : MemLp (f n) 2 volume := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      ((eLpNorm_two_acoustic_convolution_le (hρ n) (hc n) (hn n) (hm n) (hfg n)).trans_lt
        (hfg n).eLpNorm_lt_top)
    exact hmem.sub (hg.memLp_of_hasCompactSupport hgC)
  have hfb n z : ‖f n z‖ ≤ max 0 N := by
    change ‖∫ y, g (d n y) * ρ n (z - y)‖ ≤ _
    refine (norm_integral_le_of_norm_le ((integrable_of_integral_eq_one (hm n)).comp_sub_left z |>.const_mul (max 0 N)) ?_).trans_eq ?_
    · exact Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hn n _)]; exact mul_le_mul_of_nonneg_right (hNg _) (hn n _)
    · rw [integral_const_mul, integral_sub_left_eq_self, hm, mul_one]
  let H := K.indicator (fun _ ↦ (2 * max 0 N) ^ 2)
  have hHi : Integrable H volume := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (integrableOn_const (isCompact_closedBall (0 : ST) (2 * M + 1)).measure_lt_top.ne)
  have ht : Tendsto (fun n ↦ ∫ z, (f n z - g z)^2) atTop (𝓝 (∫ _z : ST, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence H (fun n ↦ ((hf n).continuous.sub hg).pow 2 |>.aestronglyMeasurable)
      hHi
    · intro n
      refine Eventually.of_forall fun z ↦ ?_
      change ‖(f n z - g z)^2‖ ≤ K.indicator (fun _ ↦ (2 * max 0 N)^2) z
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f n z - g z)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        simpa only [Real.norm_eq_abs, two_mul] using (norm_sub_le (f n z) (g z)).trans (add_le_add (hfb n z) (hNg z))
      · have hz' : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hz
          (Metric.closedBall_subset_closedBall (by linarith only [hM]) (hMg h)))
        simp [indicator_of_notMem hz, hzero n hz, hz']
    · refine Eventually.of_forall fun z ↦ ?_
      simpa using (((carrier_convolution_tendsto_of_continuous hs hs₀ hη₀ hn hm hρs hg z).sub
        (tendsto_const_nhds (x := g z))).pow 2)
  have ht' : Tendsto (fun n ↦ ENNReal.ofReal ((∫ z, (f n z - g z)^2) ^ (2 : ℝ)⁻¹)) atTop (𝓝 0) := by
    rw [integral_zero] at ht
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (ht.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)))
  apply ht'.congr
  intro n
  rw [(hfm n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]

/-- Lemma B.3: spatial dilations approaching the identity, followed by normalized mollification with
shrinking support, converge strongly in `L²`. The contraction estimate extends joint translation and
dilation continuity from continuous compactly supported inputs to arbitrary `L²` inputs. -/
theorem tendsto_eLpNorm_acoustic_dilation_convolution_sub {s η : ℕ → ℝ}
    (hs : ∀ n, 0 < s n) (hs₁ : ∀ n, s n ≤ 1) (hs₀ : Tendsto s atTop (𝓝 0))
    (hη₁ : ∀ n, η n ≤ 1) (hη₀ : Tendsto η atTop (𝓝 0))
    {ρ : ℕ → ST → ℝ} (hρ : ∀ n, ContDiff ℝ ∞ (ρ n)) (hc : ∀ n, HasCompactSupport (ρ n))
    (hn : ∀ n z, 0 ≤ ρ n z) (hm : ∀ n, (∫ z, ρ n z) = 1)
    (hρs : ∀ n, tsupport (ρ n) ⊆ Metric.closedBall 0 (η n))
    {g : ST → ℝ} (hg : MemLp g 2 volume) :
    Tendsto (fun n ↦ eLpNorm (((fun z : ST ↦ g (z.1, (1 + s n)⁻¹ • z.2))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n) - g) 2 volume) atTop (𝓝 0) := by
  let d (n : ℕ) := carrierDilation (1 + s n)⁻¹ (by have := hs n; positivity)
  let T n (w : ST → ℝ) := (w ∘ d n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ n
  change Tendsto (fun n ↦ eLpNorm (T n g - g) 2 volume) atTop (𝓝 0)
  have hT (n : ℕ) {w : ST → ℝ} (hw : MemLp w 2 volume) :
      eLpNorm (T n w) 2 volume ≤ 8 * eLpNorm w 2 volume := by
    obtain ⟨h₁, h₂⟩ := memLp_carrierDilation hw (hs n) (hs₁ n)
    exact (eLpNorm_two_acoustic_convolution_le (hρ n) (hc n) (hn n) (hm n) h₁).trans h₂
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  let e := (min ε 1).toReal / 20
  have he₀ : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
    ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne
  have he : 0 < e := div_pos he₀ (by norm_num)
  obtain ⟨w, hwC, hgw, hw, hwL⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr he).ne'
  have ht := carrier_convolution_error_of_continuous hs hs₁ hs₀ hη₁ hη₀ hρ hc hn hm hρs hw hwC
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ht _ (ENNReal.ofReal_pos.mpr he)] with n hclose
  have hadd : T n g = T n (g - w) + T n w := by
    have hex {v : ST → ℝ} (hv : MemLp v 2 volume) :
        ConvolutionExists (v ∘ d n) (ρ n) (ContinuousLinearMap.mul ℝ ℝ) volume :=
      (hc n).convolutionExists_right _
        ((memLp_carrierDilation hv (hs n) (hs₁ n)).1.locallyIntegrable one_le_two) (hρ n).continuous
    have h := (hex (hg.sub hwL)).add_distrib (hex hwL)
    rwa [show (g - w) ∘ d n + w ∘ d n = g ∘ d n from funext fun _ ↦ sub_add_cancel _ _] at h
  have hsplit : T n g - g = T n (g - w) + (T n w - w) + -(g - w) := by
    rw [hadd]
    ext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  have hsum : eLpNorm (T n g - g) 2 volume ≤ 8 * ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e := by
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_add_le one_le_two).trans (add_le_add
        ((hT n (hg.sub hwL)).trans (mul_le_mul_right hgw _)) hclose)
    · simpa only [eLpNorm_neg] using hgw
  refine hsum.trans ?_
  rw [← show ENNReal.ofReal (8 : ℝ) = 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ← ENNReal.ofReal_add (by positivity) he.le, ← ENNReal.ofReal_add (by positivity) he.le]
  refine (ENNReal.ofReal_le_ofReal (show 8 * e + e + e ≤ (min ε 1).toReal by dsimp [e]; linarith only [he₀])).trans ?_
  rw [ENNReal.ofReal_toReal ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne]
  exact min_le_left ..

end ApproximateIdentity

/-- Lemma B.3: every weak jet on the open ball admits a bounded ambient weak extension. Dilation and
mollification supply the smooth approximations required by the reflection and weak-limit argument.
-/
theorem exists_ambient_acousticJet_of_ball (k : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ (u : AcousticSegmentJet k univ (Metric.ball (0 : Space) R)),
    (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i → AcousticSegmentIBP (Ω R) i (u a) (u b)) →
    ∃ U : AcousticSegmentJet k univ (univ : Set Space),
      (∀ (a b : AcousticMultiIndex k) i, a.IsSuccessor b i →
        AcousticSegmentIBP (univ : Set ST) i (U a) (U b)) ∧
      (U (AcousticMultiIndex.zero k) : ST → ℝ) =ᵐ[volume.restrict (Ω R)] u (AcousticMultiIndex.zero k) ∧
      ‖U‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, href⟩ := exists_ambient_acousticJet_of_ball_approximation k hR
  obtain ⟨B, hB, hsm⟩ := exists_acoustic_ball_smoothing k hR
  refine ⟨C * B, mul_nonneg hC hB, fun u hu ↦ ?_⟩
  let s (n : ℕ) := ((n : ℝ) + 2)⁻¹
  let P := min R 1 / 2
  let η (n : ℕ) := P * (s n)^2
  have hs n : 0 < s n := by dsimp [s]; positivity
  have hs₁ n : s n ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hs₀ : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hP : 0 < P := half_pos (lt_min hR zero_lt_one)
  have hP₁ : P ≤ 1 := (div_le_div_of_nonneg_right (min_le_right R 1) (by norm_num)).trans (by norm_num)
  have hPR : P < R := (half_lt_self (lt_min hR zero_lt_one)).trans_le (min_le_left ..)
  have hη n : 0 < η n := mul_pos hP (pow_pos (hs n) _)
  have hη₁ n : η n ≤ 1 := (mul_le_of_le_one_right hP.le (pow_le_one₀ (hs n).le (hs₁ n))).trans hP₁
  have hηR n : η n < s n * R := by
    dsimp [η]
    rw [pow_two, ← mul_assoc, mul_comm (s n) R]
    exact mul_lt_mul_of_pos_right ((mul_le_of_le_one_right hP.le (hs₁ n)).trans_lt hPR) (hs n)
  have hη₀ : Tendsto η atTop (𝓝 0) := by simpa [η] using (tendsto_const_nhds (x := P)).mul (hs₀.pow 2)
  choose ρ f hρ hc hn hm hsup hfDef hf hb using fun n ↦ hsm (hs n) (hs₁ n) (hη n) (hηR n) u hu
  let a := AcousticMultiIndex.zero k
  let μ := volume.restrict (Ω R)
  let g : ST → ℝ := (Ω R).indicator (u a)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict (carrierCylinder_measurable R).nullMeasurableSet).mpr (Lp.memLp (u a))
  have hlim : Tendsto (fun n ↦ eLpNorm (f n - g) 2 volume) atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_acoustic_dilation_convolution_sub hs hs₁ hs₀ hη₁ hη₀ hρ hc hn hm hsup hg).congr ?_
    intro n
    rw [hfDef n]
    rfl
  have hlim' : Tendsto (fun n ↦ eLpNorm (f n - (u a : ST → ℝ)) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) (fun n ↦ ?_)
    have he : (f n - (u a : ST → ℝ)) =ᵐ[μ] f n - g := by
      filter_upwards [ae_restrict_mem (carrierCylinder_measurable R)] with z hz
      simp [g, indicator_of_mem hz]
    rw [eLpNorm_congr_ae he]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have htest (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω R) :
      Tendsto (fun n ↦ ∫ z, f n z * φ z ∂μ) atTop (𝓝 (∫ z, u a z * φ z ∂μ)) := by
    have hfLp (n : ℕ) : MemLp (f n) 2 μ := by
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
      refine (eLpNorm_mono_measure (f n) Measure.restrict_le_self).trans_lt ?_
      rw [hfDef n]
      obtain ⟨hd, _⟩ := memLp_carrierDilation hg (hs n) (hs₁ n)
      exact (eLpNorm_two_acoustic_convolution_le (hρ n) (hc n) (hn n) (hm n) hd).trans_lt hd.eLpNorm_lt_top
    have heLp n := (hfLp n).sub (Lp.memLp (u a))
    let E (n : ℕ) := (heLp n).toLp (f n - (u a : ST → ℝ))
    have hE : Tendsto E atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [E, Lp.norm_toLp]
      exact ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hlim'
    have hφLp : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hcφ
    let eφ := hφLp.toLp φ
    have hL (n : ℕ) : inner ℝ (E n) eφ = ∫ z, (f n z - u a z) * φ z ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(heLp n).coeFn_toLp, hφLp.coeFn_toLp] with z hz hz'
      rw [hz, hz']
      simp [RCLike.inner_apply, mul_comm]
    have ht := (continuous_id.inner continuous_const : Continuous (fun e : Lp ℝ 2 μ ↦ inner ℝ e eφ)).continuousAt.tendsto.comp hE
    have hEq (n : ℕ) : (∫ z, f n z * φ z ∂μ) = inner ℝ (E n) eφ + ∫ z, u a z * φ z ∂μ := by
      rw [hL, show (fun z ↦ (f n z - u a z) * φ z) = (fun z ↦ f n z * φ z - u a z * φ z) from
        funext fun _ ↦ sub_mul _ _ _]
      have hi := integral_sub ((hfLp n).integrable_mul hφLp) ((Lp.memLp (u a)).integrable_mul hφLp)
      simp only [Pi.mul_apply] at hi
      rw [hi, sub_add_cancel]
    simpa only [Function.comp_def, id_eq, inner_zero_left, zero_add, ← hEq] using ht.add
      (tendsto_const_nhds (x := ∫ z, u a z * φ z ∂μ))
  obtain ⟨U, hU, hU₀, hnorm⟩ := href (mul_nonneg hB (norm_nonneg u)) f
    (fun n ↦ ((hf n).of_le (by simp)).contDiffOn) hb (u a) htest
  exact ⟨U, hU, hU₀, hnorm.trans_eq (mul_assoc C B ‖u‖).symm⟩

end NLW
