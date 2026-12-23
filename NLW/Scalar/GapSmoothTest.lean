module

public import NLW.Oscillator.PeriodTranslation
public import NLW.Scalar.ContinuousVirial

import NLW.Oscillator.GapMixed
import NLW.Oscillator.HillParameter
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Smooth frozen tests from the centered Hill form

The actual form and its angle derivative are continuous across the period seam.
A finite partition of unity in frequency approximates both by the same frozen
profiles and weights.
-/

public section

open Function Set Filter
open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "PosFreq" => Ioi (0 : ℝ)

/-- For a smooth periodic potential, the actual centered form is smooth in
the angle at every positive frequency. -/
theorem contDiff_centeredPeriodicHillForm_angle {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi) {k σ h : ℝ}
    (hk : 0 < k) (hσ : |σ| = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 10) :
    ContDiff ℝ ∞ (centeredPeriodicHillForm k σ h hV.continuous) := by
  simpa only [iteratedDeriv_zero] using
    contDiff_iteratedDeriv_centeredPeriodicHillForm hV hper hk hσ hh hh' 0

private theorem periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T : ℝ} (h : Periodic f T) :
    Periodic (deriv f) T := by
  intro t
  rw [← deriv_comp_add_const f T t, (funext h : (fun u => f (u + T)) = f)]

/-- The angle derivative of the centered form has period `π`. -/
theorem periodic_deriv_centeredPeriodicHillForm {V : ℝ → ℝ}
    (hV : Continuous V) (k σ h : ℝ) :
    Periodic (deriv (centeredPeriodicHillForm k σ h hV)) Real.pi :=
  periodic_deriv_of_periodic (periodic_centeredPeriodicHillForm k σ h hV)

/-- Both the form and its angle derivative have the weak test period `2π`. -/
theorem periodic_two_pi_centeredPeriodicHillForm {V : ℝ → ℝ}
    (hV : Continuous V) (k σ h : ℝ) :
    Periodic (centeredPeriodicHillForm k σ h hV) (2 * Real.pi) ∧
      Periodic (deriv (centeredPeriodicHillForm k σ h hV)) (2 * Real.pi) :=
  ⟨(periodic_centeredPeriodicHillForm k σ h hV).nat_mul 2,
    (periodic_deriv_centeredPeriodicHillForm hV k σ h).nat_mul 2⟩

private theorem continuous_normalized_transfer_joint {V : ℝ → ℝ}
    (hV : Continuous V) (a : ℝ) :
    Continuous (fun p : PosFreq × ℝ => normalizedHillTransfer p.1 hV a p.2) := by
  have hfund : Continuous (fun p : ℝ × ℝ => hillFundamentalMatrix p.1 hV a p.2) := by
    have h₀ := continuous_hillSolution_joint (a := a) (p := (1, 0)) hV
    have h₁ := continuous_hillSolution_joint (a := a) (p := (0, 1)) hV
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact h₀.fst
    · exact h₁.fst
    · exact h₀.snd
    · exact h₁.snd
  have hk : Continuous (fun p : PosFreq × ℝ => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hscale {r : PosFreq × ℝ → ℝ} (hr : Continuous r) :
      Continuous (fun p => (!![1, 0; 0, r p] : Mat)) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hr
  exact ((hscale (hk.inv₀ fun p => p.1.property.ne')).matrix_mul
    (hfund.comp (hk.prodMk continuous_snd))).matrix_mul (hscale hk)

private theorem contDiff_gap_matrix_joint (σ h : ℝ) :
    ContDiff ℝ ∞ (fun p : Mat × ℝ => gapMatrix σ h p.1 p.2) := by
  have hp (i j : Fin 2) : ContDiff ℝ ∞ (fun p : Mat × ℝ => p.1 i j) :=
    (contDiff_pi.mp (contDiff_pi.mp (contDiff_fst :
      ContDiff ℝ ∞ (Prod.fst : Mat × ℝ → Mat)) i) j)
  have hpb (B : Mat) (i j : Fin 2) :
      ContDiff ℝ ∞ (fun p : Mat × ℝ => gapPullback p.1 B i j) := by
    simp only [gapPullback, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact (((hp 0 i).mul contDiff_const).add ((hp 1 i).mul contDiff_const)).mul
      (hp 0 j) |>.add ((((hp 0 i).mul contDiff_const).add
        ((hp 1 i).mul contDiff_const)).mul (hp 1 j))
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [gap_matrix_apply, gapInterpolation]
  have hχ : ContDiff ℝ ∞ (fun p : Mat × ℝ => gapInterpolationCutoff p.2) :=
    contDiff_gapInterpolationCutoff.comp contDiff_snd
  exact ((contDiff_const.sub hχ).mul
    (contDiff_const.add ((contDiff_const.mul contDiff_snd).mul contDiff_const))).add
    (hχ.mul ((hpb _ _ _).add
      ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul (hpb _ _ _))))

private theorem continuous_deriv_gap_matrix_joint (σ h : ℝ) :
    Continuous (fun p : Mat × ℝ => deriv (gapMatrix σ h p.1) p.2) := by
  let G : Mat × ℝ → Mat := fun p => gapMatrix σ h p.1 p.2
  have hG : ContDiff ℝ ∞ G := contDiff_gap_matrix_joint σ h
  have heq (p : Mat × ℝ) :
      deriv (gapMatrix σ h p.1) p.2 = fderiv ℝ G p (0, 1) := by
    have ha : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (fderiv_comp_deriv p.2
      (l := G) (hG.differentiable (by simp) p)
      ha.differentiableAt).trans (congrArg _ ha.deriv)
  simp only [heq]
  exact (hG.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_of_periodic_on_centered_strip {Y E : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] {f : Y × ℝ → E}
    (hper : ∀ y, Periodic (fun t => f (y, t)) Real.pi)
    (hf : ContinuousOn f (Prod.snd ⁻¹' Icc (-(Real.pi / 2)) (Real.pi / 2))) :
    Continuous f := by
  let strip (n : ℤ) := Icc (-(Real.pi / 2) + (n : ℝ) * Real.pi)
    (Real.pi / 2 + (n : ℝ) * Real.pi)
  have ht : Tendsto (fun n : ℤ => (n : ℝ) * Real.pi) atTop atTop :=
    tendsto_intCast_atTop_atTop.atTop_mul_const Real.pi_pos
  have hb : Tendsto (fun n : ℤ => (n : ℝ) * Real.pi) atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const Real.pi_pos
  have hfin : LocallyFinite strip := locallyFinite_Icc_of_tendsto
    (tendsto_atTop_add_const_left _ _ ht) (tendsto_atBot_add_const_left _ _ hb)
  refine (hfin.preimage_continuous continuous_snd).continuous ?_
    (fun _ => isClosed_Icc.preimage continuous_snd) ?_
  · apply eq_univ_of_forall
    intro p
    let n := toIcoDiv Real.pi_pos (-(Real.pi / 2)) (p.2 : ℝ)
    have hm := toIcoMod_mem_Ico Real.pi_pos (-(Real.pi / 2)) (p.2 : ℝ)
    rw [← self_sub_toIcoDiv_zsmul] at hm
    change p.2 - n • Real.pi ∈ _ at hm
    rw [zsmul_eq_mul] at hm
    exact mem_iUnion.mpr ⟨n, by
      change -(Real.pi / 2) + (n : ℝ) * Real.pi ≤ p.2 ∧
        p.2 ≤ Real.pi / 2 + (n : ℝ) * Real.pi
      constructor <;> linarith only [hm.1, hm.2]⟩
  · intro n
    let shift : Y × ℝ → Y × ℝ := fun p => (p.1, p.2 - (n : ℝ) * Real.pi)
    have hc : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
    refine (hf.comp hc.continuousOn ?_).congr ?_
    · intro p hp
      change -(Real.pi / 2) + (n : ℝ) * Real.pi ≤ p.2 ∧
        p.2 ≤ Real.pi / 2 + (n : ℝ) * Real.pi at hp
      exact ⟨le_sub_iff_add_le.mpr hp.1, sub_le_iff_le_add.mpr hp.2⟩
    · intro p _
      simpa only [Function.comp_def, shift, zsmul_eq_mul, Prod.eta] using
        ((hper p.1).sub_zsmul_eq n (x := p.2)).symm

private theorem continuous_scaled_generator_joint {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (fun p : PosFreq × ℝ => scaledHillGenerator p.1 (V p.2)) := by
  have hk : Continuous (fun p : PosFreq × ℝ => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact hk
  · exact hk.neg.sub ((hV.comp continuous_snd).div hk fun p => p.1.property.ne')
  · exact continuous_const

/-- The centered Hill form and its angle derivative are jointly continuous on
the positive frequency axis times the real angle line. -/
theorem continuous_centeredPeriodicHillForm_angle_jet {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Periodic V Real.pi) (σ h : ℝ) :
    Continuous (fun p : PosFreq × ℝ =>
      (centeredPeriodicHillForm p.1 σ h hV p.2,
        deriv (centeredPeriodicHillForm p.1 σ h hV) p.2)) := by
  apply continuous_of_periodic_on_centered_strip
  · intro k t
    exact Prod.ext (periodic_centeredPeriodicHillForm k σ h hV t)
      (periodic_deriv_centeredPeriodicHillForm hV k σ h t)
  let P := fun p : PosFreq × ℝ =>
    (normalizedHillTransfer p.1 hV (-(Real.pi / 2)) p.2).adjugate
  let M := fun p : PosFreq × ℝ =>
    normalizedHillTransfer p.1 hV (-(Real.pi / 2)) (Real.pi / 2)
  let R := fun p : PosFreq × ℝ => gapMatrix σ h (M p) (p.2 + Real.pi / 2)
  let D := fun p : PosFreq × ℝ => deriv (gapMatrix σ h (M p)) (p.2 + Real.pi / 2)
  let A := fun p : PosFreq × ℝ => scaledHillGenerator p.1 (V p.2)
  have hbase := continuous_normalized_transfer_joint hV (-(Real.pi / 2))
  have hP : Continuous P := hbase.matrix_adjugate
  have hM : Continuous M := hbase.comp (continuous_fst.prodMk continuous_const)
  let arg : PosFreq × ℝ → Mat × ℝ := fun p => (M p, p.2 + Real.pi / 2)
  have harg : Continuous arg := hM.prodMk (continuous_snd.add continuous_const)
  have hR : Continuous R := by
    change Continuous ((fun q : Mat × ℝ => gapMatrix σ h q.1 q.2) ∘ arg)
    exact (contDiff_gap_matrix_joint σ h).continuous.comp harg
  have hD : Continuous D := by
    change Continuous ((fun q : Mat × ℝ => deriv (gapMatrix σ h q.1) q.2) ∘ arg)
    exact (continuous_deriv_gap_matrix_joint σ h).comp harg
  have hA : Continuous A := continuous_scaled_generator_joint hV
  have hpull {Q : PosFreq × ℝ → Mat} (hQ : Continuous Q) :
      Continuous (fun p => gapPullback (P p) (Q p)) :=
    (hP.matrix_transpose.matrix_mul hQ).matrix_mul hP
  have hS := hpull hR
  refine (hS.prodMk (((hpull hD).sub (hA.matrix_transpose.matrix_mul hS)).sub
    (hS.matrix_mul hA))).continuousOn.congr ?_
  intro p hp
  have hk : (p.1 : ℝ) ≠ 0 := p.1.property.ne'
  have hP_eq : (normalizedHillTransfer p.1 hV (-(Real.pi / 2)) p.2)⁻¹ = P p := by
    rw [Matrix.inv_def, det_normalized_hill_transfer hV hk, Ring.inverse_one, one_smul]
  have heq : centeredPeriodicHillForm p.1 σ h hV p.2 = gapPullback (P p) (R p) := by
    rw [centered_periodic_hill_form_eq hV hk hper hp, hP_eq]
  have hd := deriv_centered_periodic_hill_form_add (σ := σ) (h := h) hV hk hper hp
  rw [hP_eq, heq] at hd
  refine Prod.ext heq ?_
  change deriv (centeredPeriodicHillForm p.1 σ h hV) p.2 =
    gapPullback (P p) (D p) - (A p)ᵀ * gapPullback (P p) (R p) -
      gapPullback (P p) (R p) * A p
  rw [sub_right_comm]
  exact eq_sub_of_add_eq (eq_sub_of_add_eq hd)


private theorem norm_sub_weighted_sum_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (x : E) (y : ι → E) {r : ℝ}
    (hd : ∀ i, w i ≠ 0 → ‖x - y i‖ ≤ r) :
    ‖x - ∑ i, w i • y i‖ ≤ r := by
  have hx : ∑ i, w i • x = x := by rw [← Finset.sum_smul, hsum, one_smul]
  calc
    _ = ‖∑ i, w i • (x - y i)‖ := by simp only [smul_sub, Finset.sum_sub_distrib, hx]
    _ ≤ ∑ i, ‖w i • (x - y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * r := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i = 0
      · simp only [hi, zero_smul, norm_zero, zero_mul, le_refl]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hd i hi) (hw i)
    _ = r := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Continuous families of smooth periodic tests whose angle derivatives are
jointly continuous can be approximated in both quantities by the same finite
partition of unity in frequency. The weights are continuous on the real line,
nonnegative, and sum to one on the compact frequency set. Every profile is
frozen at a frequency in that set. The estimates hold at every real angle. -/
theorem exists_frozen_periodic_approximation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set ℝ} (hK : IsCompact K)
    (R : K → ℝ → E) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hjoint : Continuous (fun p : K × ℝ => (R p.1 p.2, deriv (R p.1) p.2)))
    (hsmooth : ∀ k, ContDiff ℝ ∞ (R k)) (hper : ∀ k, Periodic (R k) T) :
    ∃ (s : Finset ℝ) (hs : (↑s : Set ℝ) ⊆ K) (w : s → C(ℝ, ℝ)),
      (∀ i k, 0 ≤ w i k) ∧ (∀ k : K, ∑ i, w i k = 1) ∧
      (∀ i : s, ContDiff ℝ ∞ (R ⟨i, hs i.property⟩) ∧
        Periodic (R ⟨i, hs i.property⟩) T) ∧
      ∀ (k : K) (θ : ℝ),
        ‖R k θ - ∑ i : s, w i k • R ⟨i, hs i.property⟩ θ‖ < ε ∧
        ‖deriv (R k) θ - ∑ i : s, w i k • deriv (R ⟨i, hs i.property⟩) θ‖ < ε := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K × ℝ → E × E := fun p => (R p.1 p.2, deriv (R p.1) p.2)
  let J : Set (K × ℝ) := univ ×ˢ Icc (0 : ℝ) T
  have hJ : IsCompact J := isCompact_univ.prod isCompact_Icc
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hJ.uniformContinuousOn_of_continuous (f := F) hjoint.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨s, hs, hcover⟩ :=
    hK.elim_nhds_subcover (fun k => Metric.ball k δ)
      (fun _ _ => Metric.ball_mem_nhds _ hδ)
  let U (i : s) := Metric.ball (i : ℝ) δ
  have hU : K ⊆ ⋃ i, U i := by
    intro k hk
    obtain ⟨c, hc, hkc⟩ := mem_iUnion₂.mp (hcover hk)
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, hkc⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    hK.isClosed U (fun _ => Metric.isOpen_ball) (locallyFinite_of_finite _) hU
  have hsum (k : K) : ∑ i, w i k = 1 :=
    w.sum_finsupport' k.property (Finset.subset_univ _)
  let center (i : s) : K := ⟨i, hs i i.property⟩
  refine ⟨s, hs, w, w.nonneg, hsum, fun i => ⟨hsmooth (center i), hper (center i)⟩, ?_⟩
  intro k θ
  let n := toIcoDiv hT 0 θ
  let t := θ - n • T
  have ht : t ∈ Icc 0 T := by
    apply Ico_subset_Icc_self
    rw [show t = toIcoMod hT 0 θ from self_sub_toIcoDiv_zsmul hT 0 θ]
    exact toIcoMod_mem_Ico' hT θ
  have hshift (c : K) : F (c, t) = F (c, θ) :=
    Prod.ext ((hper c).sub_zsmul_eq n) ((periodic_deriv_of_periodic (hper c)).sub_zsmul_eq n)
  have hdiff (i : s) (hi : w i k ≠ 0) :
      ‖F (k, θ) - F (center i, θ)‖ ≤ ε / 2 := by
    have hkU : (k : ℝ) ∈ U i := hw i (subset_closure hi)
    have hdist : dist (k, t) (center i, t) < δ := by
      rw [dist_prod_same_right]
      exact hkU
    rw [← hshift k, ← hshift (center i), ← dist_eq_norm]
    exact (hclose (k, t) (show (k, t) ∈ J from ⟨mem_univ _, ht⟩)
      (center i, t) (show (center i, t) ∈ J from ⟨mem_univ _, ht⟩) hdist).le
  have bound := norm_sub_weighted_sum_le (fun i => w i k) (fun i => w.nonneg i k)
    (hsum k) (F (k, θ)) (fun i => F (center i, θ)) hdiff
  have hfst := (norm_fst_le _).trans bound
  have hsnd := (norm_snd_le _).trans bound
  simp only [F, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum] at hfst hsnd
  exact ⟨hfst.trans_lt (half_lt_self hε), hsnd.trans_lt (half_lt_self hε)⟩

/-- Uniform frozen approximation of the actual centered gap form in value and
first angle derivative on any compact set of positive frequencies. The frozen
profiles are smooth and have the weak test period `2π`. -/
theorem exists_frozen_centeredPeriodicHillForm_approximation {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi) {σ h : ℝ}
    (hσ : |σ| = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 10)
    {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    let S := fun k => centeredPeriodicHillForm k σ h hV.continuous
    ∃ (s : Finset ℝ) (_hs : (↑s : Set ℝ) ⊆ K) (w : s → C(ℝ, ℝ)),
      (∀ i k, 0 ≤ w i k) ∧ (∀ k : K, ∑ i, w i k = 1) ∧
      (∀ i : s, ContDiff ℝ ∞ (S i) ∧ Periodic (S i) (2 * Real.pi)) ∧
      ∀ (k : K) (θ : ℝ), ‖S k θ - ∑ i : s, w i k • S i θ‖ < ε ∧
        ‖deriv (S k) θ - ∑ i : s, w i k • deriv (S i) θ‖ < ε := by
  intro S
  let embed : K × ℝ → PosFreq × ℝ := fun p => (⟨p.1, hpos p.1.property⟩, p.2)
  have hmap : Continuous embed :=
    ((continuous_subtypeVal.comp continuous_fst).subtype_mk
      (fun p => hpos p.1.property)).prodMk continuous_snd
  have hjet : Continuous (fun p : K × ℝ => (S p.1 p.2, deriv (S p.1) p.2)) := by
    change Continuous ((fun p : PosFreq × ℝ => (S p.1 p.2, deriv (S p.1) p.2)) ∘ embed)
    exact (continuous_centeredPeriodicHillForm_angle_jet hV.continuous hper σ h).comp hmap
  refine exists_frozen_periodic_approximation (E := Mat) hK (fun k : K => S k)
    (T := 2 * Real.pi) (mul_pos (by norm_num) Real.pi_pos) hε hjet ?_ ?_
  · intro k
    exact contDiff_centeredPeriodicHillForm_angle hV hper (hpos k.property) hσ hh hh'
  · intro k
    exact (periodic_two_pi_centeredPeriodicHillForm hV.continuous k σ h).1


local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def complexifyMatrix : Mat →L[ℝ] CMat where
  toLinearMap := Complex.ofRealCLM.toLinearMap.mapMatrix
  cont := continuous_id.matrix_map Complex.continuous_ofReal

private theorem complexifyMatrix_eq (B : Mat) :
    complexifyMatrix B = Complex.ofRealHom.mapMatrix B := by
  apply Matrix.ext
  intro i j
  rfl

private theorem norm_complexifyMatrix_le (B : Mat) : ‖complexifyMatrix B‖ ≤ ‖B‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  change ‖(B i j : ℂ)‖ ≤ ‖B‖
  rw [Complex.norm_real]
  exact Matrix.norm_apply_le_norm _

/-- The actual centered Hill form with complex entries, as used by the weak
covariance equation. -/
@[expose] noncomputable def complexCenteredPeriodicHillForm {V : ℝ → ℝ}
    (k σ h : ℝ) (hV : Continuous V) (θ : ℝ) : CMat :=
  Complex.ofRealHom.mapMatrix (centeredPeriodicHillForm k σ h hV θ)

private theorem complexCenteredPeriodicHillForm_eq_comp {V : ℝ → ℝ}
    (k σ h : ℝ) (hV : Continuous V) :
    complexCenteredPeriodicHillForm k σ h hV =
      complexifyMatrix ∘ centeredPeriodicHillForm k σ h hV :=
  funext fun _ => (complexifyMatrix_eq _).symm

/-- Complexification commutes with the angle derivative of the actual form. -/
theorem deriv_complexCenteredPeriodicHillForm {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Periodic V Real.pi) {k σ h : ℝ}
    (hk : k ≠ 0) (θ : ℝ) :
    deriv (complexCenteredPeriodicHillForm k σ h hV) θ =
      Complex.ofRealHom.mapMatrix (deriv (centeredPeriodicHillForm k σ h hV) θ) := by
  rw [complexCenteredPeriodicHillForm_eq_comp, ← complexifyMatrix_eq]
  have hd := ((contDiff_centeredPeriodicHillForm (σ := σ) (h := h) hV hk hper).differentiable
    (by simp) θ).hasDerivAt
  exact (complexifyMatrix.hasFDerivAt.comp_hasDerivAt θ hd).deriv

/-- The complexified form and its first angle derivative are jointly continuous
on the full positive frequency axis and at every real angle. -/
theorem continuous_complexCenteredPeriodicHillForm_angle_jet {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Periodic V Real.pi) (σ h : ℝ) :
    Continuous (fun p : PosFreq × ℝ =>
      (complexCenteredPeriodicHillForm p.1 σ h hV p.2,
        deriv (complexCenteredPeriodicHillForm p.1 σ h hV) p.2)) := by
  have hjoint := continuous_centeredPeriodicHillForm_angle_jet hV hper σ h
  refine ((complexifyMatrix.continuous.comp hjoint.fst).prodMk
    (complexifyMatrix.continuous.comp hjoint.snd)).congr ?_
  intro p
  exact Prod.ext (complexifyMatrix_eq _)
    ((complexifyMatrix_eq _).trans
      (deriv_complexCenteredPeriodicHillForm hV hper p.1.property.ne' p.2).symm)

/-- The complexified form and its first angle derivative have the same uniform
frozen approximation, with smooth profiles of the type used in
`IsContinuousFrozenCovariance`. -/
theorem exists_frozen_complexCenteredPeriodicHillForm_approximation {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V Real.pi) {σ h : ℝ}
    (hσ : |σ| = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 10)
    {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    let S := fun k => complexCenteredPeriodicHillForm k σ h hV.continuous
    ∃ (s : Finset ℝ) (_hs : (↑s : Set ℝ) ⊆ K) (w : s → C(ℝ, ℝ)),
      (∀ i k, 0 ≤ w i k) ∧ (∀ k : K, ∑ i, w i k = 1) ∧
      (∀ i : s, ContDiff ℝ ∞ (S i) ∧ Periodic (S i) (2 * Real.pi)) ∧
      ∀ (k : K) (θ : ℝ), ‖S k θ - ∑ i : s, w i k • S i θ‖ < ε ∧
        ‖deriv (S k) θ - ∑ i : s, w i k • deriv (S i) θ‖ < ε := by
  intro S
  obtain ⟨s, hs, w, hw, hsum, hprofile, herr⟩ :=
    exists_frozen_centeredPeriodicHillForm_approximation hV hper hσ hh hh' hK hpos hε
  refine ⟨s, hs, w, hw, hsum, ?_, ?_⟩
  · intro i
    have hi := hprofile i
    change ContDiff ℝ ∞ (complexCenteredPeriodicHillForm i σ h hV.continuous) ∧
      Periodic (complexCenteredPeriodicHillForm i σ h hV.continuous) (2 * Real.pi)
    rw [complexCenteredPeriodicHillForm_eq_comp]
    exact ⟨complexifyMatrix.contDiff.comp hi.1, hi.2.comp complexifyMatrix⟩
  · intro k θ
    have hvalue (q : ℝ) : S q θ =
        complexifyMatrix (centeredPeriodicHillForm q σ h hV.continuous θ) := by
      exact (complexifyMatrix_eq _).symm
    have hderiv (q : K) : deriv (S q) θ =
        complexifyMatrix (deriv (centeredPeriodicHillForm q σ h hV.continuous) θ) := by
      exact (deriv_complexCenteredPeriodicHillForm hV.continuous hper
        (hpos q.property).ne' θ).trans (complexifyMatrix_eq _).symm
    have hfrozen (i : s) : deriv (S i) θ =
        complexifyMatrix (deriv (centeredPeriodicHillForm i σ h hV.continuous) θ) :=
      hderiv ⟨i, hs i.property⟩
    have he := herr k θ
    constructor
    · simp_rw [hvalue, ← map_smul complexifyMatrix, ← map_sum complexifyMatrix,
        ← map_sub complexifyMatrix]
      exact (norm_complexifyMatrix_le _).trans_lt he.1
    · simp_rw [hderiv k, hfrozen, ← map_smul complexifyMatrix, ← map_sum complexifyMatrix,
        ← map_sub complexifyMatrix]
      exact (norm_complexifyMatrix_le _).trans_lt he.2


/-- The frozen weak equation annihilates the finite sum of the operator tests
for a family of frozen profiles, each with its own continuous slow weight. -/
theorem IsContinuousFrozenCovariance.sum_frozen_tests
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι]
    {Λ : C(X, CMat) →ₗ[ℝ] ℝ} {slow : C(X, Y)}
    {θ : C(X, Icc (0 : ℝ) (2 * Real.pi))} {k : C(Y, ℝ)}
    {V : C(ℝ, ℝ)} {hk : ∀ y, 0 < k y}
    (hweak : IsContinuousFrozenCovariance Λ slow θ k V hk)
    (w : ι → C(Y, ℝ)) (R : ι → ℝ → CMat)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (R i)) (hper : ∀ i, Periodic (R i) (2 * Real.pi)) :
    Λ (∑ i, (w i).comp slow • continuousCovarianceOperatorTest
      (k.comp slow) (V.comp (covarianceAngle θ)) (covarianceAngle θ)
      (fun x => (hk (slow x)).ne') (R i) (hsmooth i)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => hweak (w i) (R i) (hsmooth i) (hper i)

end NLW
