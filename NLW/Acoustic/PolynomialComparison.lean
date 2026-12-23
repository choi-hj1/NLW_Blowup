module

public import NLW.Acoustic.UniformParameter
import NLW.Acoustic.ParameterRange
import NLW.Acoustic.PolynomialJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! # Polynomial comparison of the scaled and model acoustic formulas

For each order, derivatives in the jet, `L`, `κ`, and `δ` retain the factor
`|α|` uniformly on the quantitative parameter boxes.
-/

public section

open scoped ContDiff BigOperators
open Set

namespace NLW

/-- The scalar acoustic jet coordinates followed by `L`, `κ`, and `δ`. -/
abbrev AcousticJetParametersWithoutAlpha := AcousticJetParameters.Base

namespace AcousticJetParameters

private abbrev embed : AcousticJetParametersWithoutAlpha →L[ℝ] AcousticJetParameters :=
  (ContinuousLinearMap.id ℝ (Fin 14 → ℝ)).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.inl ℝ ℝ ℝ)))

private theorem norm_embed_le : ‖embed‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  change ‖withAlpha 0 q‖ ≤ 1 * ‖q‖
  simp [withAlpha, Prod.norm_def]

private noncomputable abbrev difference (p : AcousticJetParameters) : ℝ :=
  scaledRhs p - modelRhs p

private def comparisonDomain : Set AcousticJetParameters :=
  {p | ∃ M : ℝ, 1 ≤ M ∧ ‖p‖ ≤ M ∧ M⁻¹ ≤ |p.1 0| ∧ |p.2.2.2.2| ≤ (16 * M ^ 4)⁻¹}

private noncomputable def weight (p : AcousticJetParameters) : ℝ :=
  1 + ‖p‖ + |(p.1 0)⁻¹|

private theorem one_le_weight (p : AcousticJetParameters) : 1 ≤ weight p := by
  unfold weight
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

private theorem comparisonDomain_subset : comparisonDomain ⊆ nondegenerateDomain := by
  rintro p ⟨M, hM, hp, hR, hα⟩
  exact (reciprocal_denominator_bounds hM hp hR hα).1

private theorem intrinsic_denominator_bounds {p : AcousticJetParameters} (hp : p ∈ comparisonDomain) :
    |(ScaledAcousticJet.chartDenom p.2.2.2.2 p.2.1 p.2.2.1)⁻¹| ≤ 2 ∧
    |((ScaledAcousticJet.ofTuple p.1).slope p.2.2.2.2)⁻¹| ≤ 2 ∧
    |((ScaledAcousticJet.ofTuple p.1).numerator p.2.2.2.2 p.2.1 p.2.2.1)⁻¹| ≤ weight p := by
  obtain ⟨M, hM, hpM, hR, hα⟩ := hp
  obtain ⟨hn, hRi, _, _, _⟩ := reciprocal_denominator_bounds hM hpM hR hα
  let m := max (max 1 ‖p‖) |(p.1 0)⁻¹|
  have hm : 1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmM : m ≤ M := max_le (max_le hM hpM) hRi
  have hpm : ‖p‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hrm : m⁻¹ ≤ |p.1 0| := by
    apply (inv_le_comm₀ (zero_lt_one.trans_le hm) (abs_pos.mpr hn.1)).mpr
    rw [← abs_inv]
    exact le_max_right _ _
  have hαm : |p.2.2.2.2| ≤ (16 * m ^ 4)⁻¹ :=
    hα.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hm) hmM 4) (by norm_num)))
  obtain ⟨_, _, hd, hw, hH⟩ := reciprocal_denominator_bounds hm hpm hrm hαm
  have hmW : m ≤ weight p := by
    apply max_le (max_le (one_le_weight p) ?_) ?_
    · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _))
  exact ⟨hd, hw, hH.trans hmW⟩

private theorem polynomial_jets_difference :
    polynomial_jets nondegenerateDomain comparisonDomain weight difference := by
  have hB : ∀ p ∈ comparisonDomain, 1 ≤ weight p := fun p _ => one_le_weight p
  have hSize : ∀ p ∈ comparisonDomain, ‖p‖ ≤ weight p := fun p _ =>
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hR := polynomial_bound.of_le hB 1 1
    (g := fun p => |(p.1 0)⁻¹|) (fun p _ => by
      rw [pow_one, one_mul]
      exact le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _)))
  have hd := polynomial_bound.of_le hB 2 0
    (fun _ hp => by simpa only [pow_zero, mul_one] using (intrinsic_denominator_bounds hp).1)
  have hw := polynomial_bound.of_le hB 2 0
    (fun _ hp => by simpa only [pow_zero, mul_one] using (intrinsic_denominator_bounds hp).2.1)
  have hH := polynomial_bound.of_le hB 1 1
    (fun _ hp => by simpa only [pow_one, one_mul] using (intrinsic_denominator_bounds hp).2.2)
  obtain ⟨hs, hm⟩ := polynomial_jets_rhs comparisonDomain_subset hB hSize hR hd hw hH
  exact hs.sub hm isOpen_nondegenerateDomain comparisonDomain_subset hB

private theorem iteratedFDeriv_slice (q : AcousticJetParametersWithoutAlpha) (α : ℝ)
    (n : ℕ) (hq : withAlpha α q ∈ nondegenerateDomain) :
    iteratedFDeriv ℝ n (fun x => difference (withAlpha α x)) q =
      (iteratedFDeriv ℝ n difference (withAlpha α q)).compContinuousLinearMap (fun _ => embed) := by
  let a : AcousticJetParameters := (0, 0, 0, 0, α)
  let g : AcousticJetParameters → ℝ := fun x => difference (x + a)
  let V : Set AcousticJetParameters := (fun x => x + a) ⁻¹' nondegenerateDomain
  have hV : IsOpen V := isOpen_nondegenerateDomain.preimage (continuous_id.add continuous_const)
  have hshift (x : AcousticJetParametersWithoutAlpha) : embed x + a = withAlpha α x := by
    change withAlpha 0 x + (0, 0, 0, 0, α) = withAlpha α x
    simp only [withAlpha, Prod.mk_add_mk, add_zero, zero_add]
  have hqV : embed q ∈ V := by
    change embed q + a ∈ nondegenerateDomain
    rwa [hshift]
  have hg : ContDiffOn ℝ ∞ g V :=
    polynomial_jets_difference.contDiffOn.comp
      ((contDiff_id.add contDiff_const).contDiffOn) (fun _ h => h)
  have h := embed.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
    (hV.preimage embed.continuous).uniqueDiffOn hqV (i := n) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ (hV.preimage embed.continuous) hqV,
    iteratedFDerivWithin_of_isOpen _ hV hqV] at h
  rw [show iteratedFDeriv ℝ n g (embed q) =
      iteratedFDeriv ℝ n difference (embed q + a) from
    iteratedFDeriv_comp_add_right n a (embed q)] at h
  simpa only [Function.comp_def, g, hshift] using h

private theorem iteratedFDeriv_slice_zero (q : AcousticJetParametersWithoutAlpha)
    (hR : q.1 0 ≠ 0) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => difference (withAlpha 0 x)) q = 0 := by
  have hU := isOpen_nondegenerateDomain.preimage embed.continuous
  have hq : q ∈ embed ⁻¹' nondegenerateDomain :=
    mem_nondegenerateDomain_zero hR
  have hEq : (fun x => difference (withAlpha 0 x)) =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hq] with x hx
    have hxR : x.1 0 ≠ 0 := hx.1
    exact sub_eq_zero.mpr (scaledRhs_zero x.1 x.2.1 x.2.2.1 x.2.2.2 hxR)
  rw [(hEq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  cases n <;> simp

/-- For each order, the Fréchet derivative in all parameters other than `α` of the
scaled-minus-model right-hand side is bounded by `C * M ^ N * |α|` on every quantitative
box. The constants are independent of the box size and of the point in the box. -/
theorem norm_iteratedFDeriv_difference_le (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ (q : AcousticJetParametersWithoutAlpha) (α M : ℝ), 1 ≤ M →
        ‖withAlpha α q‖ ≤ M → M⁻¹ ≤ |q.1 0| → |α| ≤ (16 * M ^ 4)⁻¹ →
        ‖iteratedFDeriv ℝ n (fun x => scaledRhs (withAlpha α x) - modelRhs (withAlpha α x)) q‖
          ≤ C * M ^ N * |α| := by
  obtain ⟨C, N, hC, hCN⟩ := polynomial_jets_difference.bound (n + 1)
  refine ⟨C * 3 ^ N, N, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num)), ?_⟩
  intro q α M hM hq hR hα
  let I := Icc (-|α|) |α|
  have hzero : 0 ∈ I := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hend : α ∈ I := ⟨neg_abs_le _, le_abs_self _⟩
  have hnorm (t : ℝ) (ht : t ∈ I) : ‖withAlpha t q‖ ≤ M := by
    obtain ⟨hv, hL, hκ, hδ, hαM⟩ := (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).mp hq
    exact (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).mpr
      ⟨hv, hL, hκ, hδ, (abs_le.mpr ht).trans hαM⟩
  have hbox : ∀ t ∈ I, withAlpha t q ∈ comparisonDomain := fun t ht =>
    ⟨M, hM, hnorm t ht, hR, (abs_le.mpr ht).trans hα⟩
  have hU : ∀ t ∈ I, withAlpha t q ∈ nondegenerateDomain :=
    fun t ht => comparisonDomain_subset (hbox t ht)
  have hW : ∀ t ∈ I, weight (withAlpha t q) ≤ 3 * M := by
    intro t ht
    obtain ⟨_, hRi, _, _, _⟩ := reciprocal_denominator_bounds hM hq hR hα
    change |(q.1 0)⁻¹| ≤ M at hRi
    change 1 + ‖withAlpha t q‖ + |(q.1 0)⁻¹| ≤ 3 * M
    linarith only [hM, hnorm t ht, hRi]
  let J := iteratedFDeriv ℝ n difference
  let e : AcousticJetParameters := (0, 0, 0, 0, 1)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have hline (t : ℝ) : HasDerivAt (fun t => withAlpha t q) e t :=
    (hasDerivAt_const t q.1).prodMk ((hasDerivAt_const t q.2.1).prodMk
      ((hasDerivAt_const t q.2.2.1).prodMk ((hasDerivAt_const t q.2.2.2).prodMk (hasDerivAt_id' t))))
  have hJsmooth (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ ∞ J (withAlpha t q) :=
    (polynomial_jets_difference.contDiffOn.contDiffAt
      (isOpen_nondegenerateDomain.mem_nhds (hU t ht))).iteratedFDeriv_right (by simp)
  have hdiff (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (J ∘ (fun s => withAlpha s q)) (fderiv ℝ J (withAlpha t q) e) t :=
    ((hJsmooth t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hdb (t : ℝ) (ht : t ∈ I) :
      ‖fderiv ℝ J (withAlpha t q) e‖ ≤ C * (3 * M) ^ N := by
    calc
      _ ≤ ‖fderiv ℝ J (withAlpha t q)‖ * ‖e‖ := (fderiv ℝ J (withAlpha t q)).le_opNorm e
      _ = ‖iteratedFDeriv ℝ (n + 1) difference (withAlpha t q)‖ := by
        rw [he, mul_one, norm_fderiv_iteratedFDeriv]
      _ ≤ C * (weight (withAlpha t q)) ^ N := hCN _ (hbox t ht)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_weight _)) (hW t ht) _) (zero_le_one.trans hC)
  have hseg : uIcc 0 α ⊆ I := uIcc_subset_Icc hzero hend
  have hcont : ContinuousOn (fun t => fderiv ℝ J (withAlpha t q) e) (uIcc 0 α) := by
    intro t ht
    have hfd := (hJsmooth t (hseg ht)).continuousAt_fderiv (by simp)
    have hfdSlice : ContinuousAt (fun s => fderiv ℝ J (withAlpha s q)) t :=
      hfd.comp' (f := fun s => withAlpha s q) (hline t).continuousAt
    exact (hfdSlice.clm_apply continuousAt_const).continuousWithinAt
  let completeJets : CompleteSpace (AcousticJetParameters [×n]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.instCompleteSpace
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hdiff t (hseg ht)) hcont.intervalIntegrable
  have hmv : ‖J (withAlpha α q) - J (withAlpha 0 q)‖ ≤ C * (3 * M) ^ N * |α| := by
    change (∫ t in (0 : ℝ)..α, fderiv ℝ J (withAlpha t q) e) =
      J (withAlpha α q) - J (withAlpha 0 q) at hIntegral
    rw [← hIntegral]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht => hdb t (hseg (uIoc_subset_uIcc ht)))
  let T := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin n => embed)
  have hRne : q.1 0 ≠ 0 := (hU 0 hzero).1
  have hTzero : T (J (withAlpha 0 q)) = 0 :=
    (iteratedFDeriv_slice q 0 n (hU 0 hzero)).symm.trans (iteratedFDeriv_slice_zero q hRne n)
  change ‖iteratedFDeriv ℝ n (fun x => difference (withAlpha α x)) q‖ ≤ _
  rw [iteratedFDeriv_slice q α n (hU α hend)]
  change ‖T (J (withAlpha α q))‖ ≤ _
  rw [← sub_zero (T (J (withAlpha α q))), ← hTzero, ← map_sub]
  calc
    _ ≤ ‖J (withAlpha α q) - J (withAlpha 0 q)‖ := by
      apply ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _ |>.trans
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_embed_le)
    _ ≤ C * (3 * M) ^ N * |α| := hmv
    _ = C * 3 ^ N * M ^ N * |α| := by simp only [mul_pow, mul_assoc]

end AcousticJetParameters

end NLW
