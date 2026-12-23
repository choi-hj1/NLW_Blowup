module

public import NLW.Scalar.LevelMidpointKernel
public import NLW.Scalar.WeightedLevelInverse
public import Mathlib.Analysis.Fourier.LpSpace

import NLW.Scalar.AnnularSeparation
import NLW.Scalar.FourierField
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform slice estimates for the properly supported level cutoffs -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

private theorem midpoint_fourier_dilate {H : ℝ} (hH : 0 < H)
    (b : Space → ℂ) (z : Space) :
    𝓕⁻ (fun ξ ↦ b (H • ξ)) z = (H ^ 3)⁻¹ • 𝓕⁻ b (H⁻¹ • z) := by
  let f := fun ξ : Space ↦ Real.fourierChar (inner ℝ ξ (H⁻¹ • z)) • b ξ
  have he (ξ : Space) :
      Real.fourierChar (inner ℝ ξ z) • b (H • ξ) = f (H • ξ) := by
    dsimp only [f]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
  simp only [Real.fourierInv_eq, he]
  simpa only [finrank_euclideanSpace_fin] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure Space) f H (hR := hH.le)

private theorem norm_midpoint_fourier_le {S : Set Space} (hS : IsCompact S)
    {H B : ℝ} (hH : 0 < H) (_hB : 0 ≤ B) {b : Space → ℂ}
    (hb : ContDiff ℝ 4 b) (hs : tsupport b ⊆ S)
    (hd : ∀ k ≤ 4, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ B) (r : ℝ) (z : Space) :
    ‖(levelMidpointDiagonal r z : ℂ) * 𝓕⁻ (fun ξ ↦ b (H • ξ)) z‖ ≤
      (compactFourierDecayConstant 2 S * B) * (H ^ 3)⁻¹ *
        japaneseBracket (H⁻¹ • z) ^ (-4 : ℤ) := by
  have hχ₀ : 0 ≤ levelMidpointDiagonal r z :=
    sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hχ₁ : levelMidpointDiagonal r z ≤ 1 :=
    sub_le_self _ (Real.smoothTransition.nonneg _)
  have hw := norm_fourier_le_compact_derivative_bound (n := 2) hS hb hs hd (-(H⁻¹ • z))
  have he : japaneseBracket (-(H⁻¹ • z)) = japaneseBracket (H⁻¹ • z) := japaneseBracket_neg _
  rw [he] at hw
  norm_num at hw
  rw [midpoint_fourier_dilate hH, norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ₀,
    norm_smul, Real.norm_of_nonneg (by positivity), Real.fourierInv_eq_fourier_neg]
  calc
    _ ≤ (H ^ 3)⁻¹ * (compactFourierDecayConstant 2 S * B *
        japaneseBracket (H⁻¹ • z) ^ (-4 : ℤ)) :=
      (mul_le_of_le_one_left (by positivity) hχ₁).trans
        (mul_le_mul_of_nonneg_left hw (by positivity))
    _ = _ := by ring

private theorem memLp_midpoint_kernel_slice {k : KS → ℝ} (hk : Continuous k)
    {H C a : ℝ} (hH : 0 < H) (hC : 0 ≤ C)
    (hdom : ∀ x y, ‖k ((a, x), y)‖ ≤ C * (H ^ 3)⁻¹ *
      japaneseBracket (H⁻¹ • (x - y)) ^ (-4 : ℤ))
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let v := fun x ↦ ∫ y, (k ((a, x), y) : ℂ) * u y
    MemLp v 2 volume ∧ norm₂ v ≤
      (C * ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) * norm₂ u := by
  intro v
  let w := fun z : Space ↦ japaneseBracket z ^ (-4 : ℤ)
  let B := fun z : Space ↦ C * (H ^ 3)⁻¹ * w (H⁻¹ • z)
  let K := fun x z : Space ↦ (k ((a, x), x - z) : ℂ) * u (x - z)
  have hB : Integrable B :=
    (integrable_japaneseBracket_neg_four.comp_smul (inv_ne_zero hH.ne')).const_mul _
  have hK : Measurable (Function.uncurry K) :=
    (Complex.continuous_ofReal.measurable.comp
      (hk.measurable.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_fst.sub measurable_snd)))).mul (hu.comp (measurable_fst.sub measurable_snd))
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_shift hK.aestronglyMeasurable hB
    (.of_forall fun z ↦ mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos _).le _))
    hu₂ (.of_forall fun x ↦ .of_forall fun z ↦ by
      change ‖(k ((a, x), x - z) : ℂ) * u (x - z)‖ ≤ B z * ‖u (x - z)‖
      rw [norm_mul, Complex.norm_real]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [sub_sub_cancel] using hdom x (x - z))
  have hv : (fun x ↦ ∫ z, K x z) = v := by
    funext x
    exact integral_sub_left_eq_self (fun y ↦ (k ((a, x), y) : ℂ) * u y) volume x
  have hmass : ∫ z, B z = C * ∫ z, w z := by
    unfold B
    rw [integral_const_mul, Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity), smul_eq_mul]
    field_simp [hH.ne']
  rw [hv, hmass] at hn
  exact ⟨hv ▸ hm, hn⟩


private abbrev MetricEntries := Fin 3 → Fin 3 → ℝ

private def entryQuad (M : MetricEntries) (ξ : Space) : ℝ :=
  ∑ i, ∑ j, M i j * ξ i * ξ j

private theorem contDiff_entryQuad :
    ContDiff ℝ ∞ (fun q : MetricEntries × Space ↦ entryQuad q.1 q.2) :=
  ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((contDiff_apply_apply (𝕜 := ℝ) (E := ℝ) i j).comp contDiff_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd)

private def levelSliceJet (lo hi : ℝ) (d : Bool) (M : MetricEntries × MetricEntries)
    (ξ : Space) : ℂ :=
  if d then
    (deriv (fun s : ℝ ↦ 1 - Real.smoothTransition ((s - lo ^ 2) / (hi ^ 2 - lo ^ 2)))
      (entryQuad M.1 ξ) * entryQuad M.2 ξ : ℝ)
  else (1 - Real.smoothTransition ((entryQuad M.1 ξ - lo ^ 2) / (hi ^ 2 - lo ^ 2)) : ℝ)

private theorem contDiff_levelSliceJet (lo hi : ℝ) (d : Bool) :
    ContDiff ℝ ∞ (Function.uncurry (levelSliceJet lo hi d)) := by
  have hp : ContDiff ℝ ∞ (fun s : ℝ ↦
      1 - Real.smoothTransition ((s - lo ^ 2) / (hi ^ 2 - lo ^ 2))) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  cases d
  · exact Complex.ofRealCLM.contDiff.comp
      (hp.comp (contDiff_entryQuad.comp (contDiff_fst.fst.prodMk contDiff_snd)))
  · exact Complex.ofRealCLM.contDiff.comp
      (((contDiff_infty_iff_deriv.mp hp).2.comp
        (contDiff_entryQuad.comp (contDiff_fst.fst.prodMk contDiff_snd))).mul
          (contDiff_entryQuad.comp (contDiff_fst.snd.prodMk contDiff_snd)))

private theorem tsupport_levelSliceJet {lo hi c R : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hc : 0 < c) (hR : 0 ≤ R) (hupper : hi ^ 2 ≤ c * R ^ 2)
    (M : MetricEntries × MetricEntries)
    (hell : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ entryQuad M.1 ξ) (d : Bool) :
    tsupport (levelSliceJet lo hi d M) ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  by_contra h
  have hn : R < ‖ξ‖ := lt_of_not_ge (fun hl ↦ h (by simpa only [Metric.mem_closedBall,
    dist_zero_right] using hl))
  have hs : hi ^ 2 < entryQuad M.1 ξ :=
    hupper.trans_lt ((mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hn hR (by decide : (2 : ℕ) ≠ 0)) hc).trans_le (hell ξ))
  have hden : 0 < hi ^ 2 - lo ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hhi hlo (by decide : (2 : ℕ) ≠ 0))
  have he : (fun s : ℝ ↦ 1 - Real.smoothTransition ((s - lo ^ 2) / (hi ^ 2 - lo ^ 2))) =ᶠ[
      𝓝 (entryQuad M.1 ξ)] (fun _ ↦ 0) := by
    filter_upwards [lt_mem_nhds hs] with s hs'
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    exact (le_div_iff₀ hden).2 (by simpa only [one_mul] using sub_le_sub_right hs'.le (lo ^ 2))
  have hd := he.deriv.eq_of_nhds.trans (deriv_const _ _)
  apply hξ
  cases d
  · change (↑(1 - Real.smoothTransition ((entryQuad M.1 ξ - lo ^ 2) /
        (hi ^ 2 - lo ^ 2))) : ℂ) = 0
    rw [he.eq_of_nhds, Complex.ofReal_zero]
  · change (↑(deriv _ (entryQuad M.1 ξ) * entryQuad M.2 ξ) : ℂ) = 0
    rw [hd, zero_mul, Complex.ofReal_zero]

private theorem exists_levelSliceJet_derivative_bound {lo hi c R D : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hR : 0 ≤ R)
    (hupper : hi ^ 2 ≤ c * R ^ 2) (d : Bool) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : MetricEntries × MetricEntries, ‖M‖ ≤ D →
      (∀ ξ, c * ‖ξ‖ ^ 2 ≤ entryQuad M.1 ξ) →
      ∀ k ≤ n, ∀ ξ, ‖iteratedFDeriv ℝ k (levelSliceJet lo hi d M) ξ‖ ≤ B := by
  let f := Function.uncurry (levelSliceJet lo hi d)
  let S := Metric.closedBall (0 : MetricEntries × MetricEntries) D ×ˢ
    Metric.closedBall (0 : Space) R
  have hf : ContDiff ℝ ∞ f := contDiff_levelSliceJet lo hi d
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hbound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ S, ‖iteratedFDeriv ℝ k f q‖ ≤ B := by
    obtain ⟨B, hB⟩ := hS.bddAbove_image
      (hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun q hq ↦
      (hB (mem_image_of_mem _ hq)).trans (le_max_right _ _)⟩
  choose B hB₀ hB using hbound
  refine ⟨∑ k ∈ Finset.range (n + 1), B k, Finset.sum_nonneg (fun k _ ↦ hB₀ k), ?_⟩
  intro M hM hell k hk ξ
  by_cases hξ : ξ ∈ Metric.closedBall (0 : Space) R
  · let L : Space →L[ℝ] (MetricEntries × MetricEntries) × Space :=
      ContinuousLinearMap.inr ℝ (MetricEntries × MetricEntries) Space
    let F := fun q : (MetricEntries × MetricEntries) × Space ↦ f (q + (M, 0))
    have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_id.add contDiff_const)
    have he : F ∘ L = levelSliceJet lo hi d M := by
      funext z
      change f ((0, z) + (M, 0)) = _
      simp [f]
    rw [← he]
    rw [L.iteratedFDeriv_comp_right hF ξ (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k F (L ξ)‖ * ‖L‖ ^ k :=
        by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ k F (L ξ))
            (fun _ ↦ L)
      _ ≤ ‖iteratedFDeriv ℝ k F (L ξ)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
          (ContinuousLinearMap.norm_inr_le_one ℝ _ _))
      _ = ‖iteratedFDeriv ℝ k f (M, ξ)‖ := by
        rw [show F = (fun q ↦ f (q + (M, 0))) from rfl, iteratedFDeriv_comp_add_right]
        simp [L]
      _ ≤ B k := hB k _ ⟨by simpa only [Metric.mem_closedBall, dist_zero_right], hξ⟩
      _ ≤ _ := Finset.single_le_sum (fun j _ ↦ hB₀ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · have hz : iteratedFDeriv ℝ k (levelSliceJet lo hi d M) ξ = 0 := by
      by_contra hn
      exact hξ (tsupport_levelSliceJet hlo hhi hc hR hupper M hell d
        (support_iteratedFDeriv_subset (𝕜 := ℝ) k hn))
    rw [hz, norm_zero]
    exact Finset.sum_nonneg fun j _ ↦ hB₀ j

private theorem entryQuad_scale (s : ℝ) (M : MetricEntries) (ξ : Space) :
    entryQuad M (s • ξ) = s ^ 2 * entryQuad M ξ := by
  simp only [entryQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem entryQuad_hasDerivAt {M : ℝ → MetricEntries} {a : ℝ} {N : MetricEntries}
    (hM : HasDerivAt M N a) (ξ : Space) :
    HasDerivAt (fun b ↦ entryQuad (M b) ξ) (entryQuad N ξ) a := by
  unfold entryQuad
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    (((hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul_const _).mul_const _)

private theorem scaled_metric_complement_jet {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {lo hi a : ℝ} (hH : ContDiff ℝ ∞ H) (hHp : 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (x ξ : Space) (d : Bool) :
    let G : ℝ → MetricEntries := fun b i j ↦ g i j (b, x)
    let N := fun i j ↦ deriv (fun b ↦ g i j (b, x)) a +
        (2 * (deriv H a / H a)) * g i j (a, x)
    let p := physicalLevelMetricComplement H g lo hi
    (↑((if d then levelMidpointTimeDerivative p else p) ((a, x), (H a)⁻¹ • ξ)) : ℂ) =
      levelSliceJet lo hi d (G a, N) ξ := by
  intro G N p
  have he (b : ℝ) : H b ^ 2 * entryQuad (G b) ((H a)⁻¹ • ξ) =
      (H b / H a) ^ 2 * entryQuad (G b) ξ := by
    rw [entryQuad_scale, div_eq_mul_inv, mul_pow, mul_assoc]
  cases d
  · unfold levelSliceJet
    change (↑(1 - Real.smoothTransition ((H a ^ 2 * entryQuad (G a) ((H a)⁻¹ • ξ) -
      lo ^ 2) / (hi ^ 2 - lo ^ 2))) : ℂ) = _
    rw [he, div_self hHp.ne', one_pow, one_mul]
    rfl
  · let G' : MetricEntries := fun i j ↦ deriv (fun b ↦ g i j (b, x)) a
    have hG : HasDerivAt G G' a :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
        (((hg i j).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) a).hasDerivAt
    have hv : HasDerivAt (fun b ↦ (H b / H a) ^ 2 * entryQuad (G b) ξ)
        (entryQuad N ξ) a := by
      refine (((((hH.differentiable (by simp) a).hasDerivAt.div_const (H a)).pow 2).mul
        (entryQuad_hasDerivAt hG ξ))).congr_deriv ?_
      change (2 * (H a / H a) ^ (2 - 1) * (deriv H a / H a)) * entryQuad (G a) ξ +
        (H a / H a) ^ 2 * entryQuad G' ξ = _
      rw [div_self hHp.ne']
      simp only [one_pow, mul_one, one_mul]
      simp only [N, G, G', entryQuad, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    let P := fun s : ℝ ↦ 1 - Real.smoothTransition ((s - lo ^ 2) / (hi ^ 2 - lo ^ 2))
    have hP : Differentiable ℝ P :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _)) : ContDiff ℝ ∞ P).differentiable (by simp)
    have hd := ((hP _).hasDerivAt.comp a hv).deriv
    change (↑(deriv (fun b ↦ p ((b, x), (H a)⁻¹ • ξ)) a) : ℂ) =
      (↑(deriv P (entryQuad (G a) ξ) * entryQuad N ξ) : ℂ)
    have hp : (fun b ↦ p ((b, x), (H a)⁻¹ • ξ)) =
        P ∘ (fun b ↦ (H b / H a) ^ 2 * entryQuad (G b) ξ) := by
      funext b
      change P (H b ^ 2 * entryQuad (G b) ((H a)⁻¹ • ξ)) = _
      rw [he]
      rfl
    rw [hp, hd, div_self hHp.ne', one_pow, one_mul]


private theorem levelMidpoint_derivative_symbol_even
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (z : ST) :
    Function.Even (fun ξ ↦ levelMidpointTimeDerivative
      (physicalLevelMetricComplement H g lo hi) (z, ξ)) := by
  intro ξ
  unfold levelMidpointTimeDerivative
  exact congrArg (fun f : ℝ → ℝ ↦ deriv f z.1)
    (funext fun b ↦ physicalLevelMetricComplement_even H g lo hi (b, z.2) ξ)

private theorem metric_entries_pair_le {G G' : MetricEntries} {l D : ℝ} (hD : 0 ≤ D)
    (hl : |l| ≤ D) (hG : ∀ i j, |G i j| ≤ D) (hG' : ∀ i j, |G' i j| ≤ D) :
    ‖(G, fun i j ↦ G' i j + (2 * l) * G i j)‖ ≤ D + 2 * D * D := by
  let n : MetricEntries := fun i j ↦ G' i j + (2 * l) * G i j
  have hG₀ : ‖G‖ ≤ D := (pi_norm_le_iff_of_nonempty G).2 fun i ↦
    (pi_norm_le_iff_of_nonempty (G i)).2 (hG i)
  have hn (i j : Fin 3) : ‖n i j‖ ≤ D + 2 * D * D := by
    change ‖G' i j + (2 * l) * G i j‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add (hG' i j) ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) (hG i j)
      (abs_nonneg _) (mul_nonneg (by norm_num) hD)
  have hn₀ : ‖n‖ ≤ D + 2 * D * D := (pi_norm_le_iff_of_nonempty n).2 fun i ↦
    (pi_norm_le_iff_of_nonempty (n i)).2 (hn i)
  exact norm_prod_le_iff.2 ⟨hG₀.trans (le_add_of_nonneg_right (by positivity)), hn₀⟩

private theorem norm_levelSliceJet_fourier_le {lo hi c R H B r : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hR : 0 ≤ R)
    (hupper : hi ^ 2 ≤ c * R ^ 2) (hH : 0 < H) (hB : 0 ≤ B)
    (M : MetricEntries × MetricEntries) (hell : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ entryQuad M.1 ξ)
    (d : Bool) (hd : ∀ k ≤ 4, ∀ ξ, ‖iteratedFDeriv ℝ k (levelSliceJet lo hi d M) ξ‖ ≤ B)
    (z : Space) :
    ‖(levelMidpointDiagonal r z : ℂ) *
      𝓕⁻ (fun ξ ↦ levelSliceJet lo hi d M (H • ξ)) z‖ ≤
      (compactFourierDecayConstant 2 (Metric.closedBall 0 R) * B) * (H ^ 3)⁻¹ *
        japaneseBracket (H⁻¹ • z) ^ (-4 : ℤ) :=
  norm_midpoint_fourier_le (isCompact_closedBall _ _) hH hB
    (((contDiff_levelSliceJet lo hi d).comp (contDiff_const.prodMk contDiff_id)).of_le
      (by simp : (4 : ℕ∞ω) ≤ ∞))
    (tsupport_levelSliceJet hlo hhi hc hR hupper M hell d) hd r z

/-- The low kernel and its fixed-frequency time derivative have a common spatial
majorant. The constant depends only on the cutoff edges, ellipticity, and the
bounds on the metric entries, their time derivatives, and the scale's logarithmic
derivative. All three bounds are needed only on the slice being estimated. -/
theorem exists_levelMidpoint_kernel_decay {lo hi c D : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ),
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, |deriv H a / H a| ≤ D →
      (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ x y, let k := levelMidpointLowKernel r H g lo hi
      let B := C * (H a ^ 3)⁻¹ * japaneseBracket ((H a)⁻¹ • (x - y)) ^ (-4 : ℤ)
      ‖k ((a, x), y)‖ ≤ B ∧ ‖levelMidpointTimeDerivative k ((a, x), y)‖ ≤ B := by
  let R := max 1 (hi ^ 2 / c)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR : 0 ≤ R := zero_le_one.trans hR₁
  have hupper : hi ^ 2 ≤ c * R ^ 2 := by
    calc
      hi ^ 2 ≤ R * c := (div_le_iff₀ hc).1 (le_max_right _ _)
      _ = c * R := mul_comm _ _
      _ ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using le_mul_of_one_le_left hR hR₁) hc.le
  let S := Metric.closedBall (0 : Space) R
  let E := D + 2 * D * D
  obtain ⟨B₀, hb₀, hB₀⟩ := exists_levelSliceJet_derivative_bound
    (D := E) hlo hhi hc hR hupper false 4
  obtain ⟨B₁, hb₁, hB₁⟩ := exists_levelSliceJet_derivative_bound
    (D := E) hlo hhi hc hR hupper true 4
  let B := max B₀ B₁
  have hB : 0 ≤ B := hb₀.trans (le_max_left _ _)
  refine ⟨compactFourierDecayConstant 2 S * B, mul_nonneg ?_ hB, ?_⟩
  · unfold compactFourierDecayConstant
    positivity
  intro r H g hH hHp hg hell a hlog hg₀ hg₁ x y k
  let m := (1 / 2 : ℝ) • (x + y)
  let M : MetricEntries × MetricEntries :=
    (fun i j ↦ g i j (a, m), fun i j ↦ deriv (fun b ↦ g i j (b, m)) a +
      (2 * (deriv H a / H a)) * g i j (a, m))
  have hM : ‖M‖ ≤ E := metric_entries_pair_le hD hlog (fun i j ↦ hg₀ i j m)
    (fun i j ↦ hg₁ i j m)
  have hME (ξ : Space) : c * ‖ξ‖ ^ 2 ≤ entryQuad M.1 ξ := hell (a, m) ξ
  let p := physicalLevelMetricComplement H g lo hi
  let p' := levelMidpointTimeDerivative p
  have hscaled (d : Bool) :
      (fun ξ ↦ ((if d then p' else p) ((a, m), ξ) : ℂ)) =
        fun ξ ↦ levelSliceJet lo hi d M (H a • ξ) := by
    funext ξ
    have he := scaled_metric_complement_jet (lo := lo) (hi := hi) hH (hHp a) hg m (H a • ξ) d
    dsimp only at he
    rwa [smul_smul, inv_mul_cancel₀ (hHp a).ne', one_smul] at he
  have hestimate (d : Bool) :
      ‖(levelMidpointDiagonal r (x - y) : ℂ) *
        𝓕⁻ (fun ξ ↦ ((if d then p' else p) ((a, m), ξ) : ℂ)) (x - y)‖ ≤
      (compactFourierDecayConstant 2 S * B) * (H a ^ 3)⁻¹ *
        japaneseBracket ((H a)⁻¹ • (x - y)) ^ (-4 : ℤ) := by
    rw [hscaled d]
    refine norm_levelSliceJet_fourier_le hlo hhi hc hR hupper (hHp a) hB M hME d ?_ (x - y)
    intro j hj ξ
    cases d
    · exact (hB₀ M hM hME j hj ξ).trans (le_max_left _ _)
    · exact (hB₁ M hM hME j hj ξ).trans (le_max_right _ _)
  intro bound
  constructor
  · rw [← Complex.norm_real, levelMidpointLowKernel_eq_inverse_fourier hH hHp hg hc hell hlo hhi]
    exact hestimate false
  · have hp := contDiff_physicalLevelMetricComplement hH hg lo hi
    have hs (b : ℝ) : ∃ F : Set Space, IsCompact F ∧
        ∀ᶠ b' in 𝓝 b, ∀ u ξ : Space, ξ ∉ F → p' ((b', u), ξ) = 0 := by
      obtain ⟨F, hF, hb⟩ :=
        physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi b
      exact ⟨F, hF, levelMidpointTimeDerivative_local_support hb⟩
    dsimp only [k]
    rw [levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hell hlo hhi,
      ← Complex.norm_real, physicalLevelWeylKernel_eq_inverse_fourier _
        (integrable_physicalLevelWeyl_slice (contDiff_levelMidpointTimeDerivative hp).continuous hs _)
        (levelMidpoint_derivative_symbol_even H g lo hi)]
    exact hestimate true


/-- The properly supported high cutoff on a complex spatial slice. -/
@[expose] def levelMidpointHighCutoffSlice (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ) (u : Space → ℂ) (x : Space) : ℂ :=
  u x - ∫ y, (levelMidpointLowKernel r H g lo hi ((a, x), y) : ℂ) * u y

/-- The first slow time derivative of the cutoff, with the input slice held fixed. -/
@[expose] def levelMidpointHighCutoffTimeSlice (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ) (u : Space → ℂ) (x : Space) : ℂ :=
  -(∫ y, (levelMidpointTimeDerivative (levelMidpointLowKernel r H g lo hi)
    ((a, x), y) : ℂ) * u y)

/-- On smooth compact real tests, the time derivative uses the actual
cutoff on the input derivative and the differentiated cutoff on the input. -/
theorem hasDerivAt_levelMidpointHighCutoffSlice_time {r lo hi c : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ levelMidpointHighCutoffSlice r H g lo hi b (fun y ↦ (w (b, y) : ℂ)) x)
      (levelMidpointHighCutoffSlice r H g lo hi a
        (fun y ↦ (physicalLevelTimeDerivative w (a, y) : ℂ)) x +
        levelMidpointHighCutoffTimeSlice r H g lo hi a (fun y ↦ (w (a, y) : ℂ)) x) a := by
  have h := (hasDerivAt_levelMidpointHighCutoff_time (r := r) hH hHp hg hc hell hlo hhi hw hwc
    a x).ofReal_comp
  rw [← levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hell hlo hhi] at h
  simpa only [levelMidpointHighCutoffSlice, levelMidpointHighCutoffTimeSlice,
    levelMidpointHighCutoff, physicalLevelKernelTest, ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, ← Complex.ofReal_neg, sub_eq_add_neg] using h

/-- Lebesgue dilation cancels the kernel prefactor, giving common L²
bounds for the properly supported cutoff and its first time derivative. -/
theorem exists_levelMidpoint_slice_bounds {lo hi c D : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ),
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, |deriv H a / H a| ≤ D →
      (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ {u : Space → ℂ}, Measurable u → MemLp u 2 volume →
      let Q := levelMidpointHighCutoffSlice r H g lo hi a u
      let Q' := levelMidpointHighCutoffTimeSlice r H g lo hi a u
      MemLp Q 2 volume ∧ norm₂ Q ≤ C * norm₂ u ∧
      MemLp Q' 2 volume ∧ norm₂ Q' ≤ C * norm₂ u := by
  obtain ⟨C, hC, hdecay⟩ := exists_levelMidpoint_kernel_decay hlo hhi hc hD
  let M := C * ∫ z : Space, japaneseBracket z ^ (-4 : ℤ)
  have hM : 0 ≤ M := mul_nonneg hC (integral_nonneg fun _ ↦ zpow_nonneg
    (japaneseBracket_pos _).le _)
  refine ⟨1 + M, le_add_of_nonneg_right hM, ?_⟩
  intro r H g hH hHp hg hell a hlog hg₀ hg₁ u hu hu₂ Q Q'
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi
  have hd := hdecay r H g hH hHp hg hell a hlog hg₀ hg₁
  obtain ⟨hm, hn⟩ := memLp_midpoint_kernel_slice hk.continuous (hHp a) hC
    (fun x y ↦ (hd x y).1) hu hu₂
  obtain ⟨hm', hn'⟩ := memLp_midpoint_kernel_slice
    (contDiff_levelMidpointTimeDerivative hk).continuous (hHp a) hC
    (fun x y ↦ (hd x y).2) hu hu₂
  refine ⟨hu₂.sub hm, (lpNorm_sub_le hu₂ (by norm_num)).trans ?_, hm'.neg, ?_⟩
  · refine (add_le_add (le_refl (norm₂ u)) hn).trans_eq ?_
    change norm₂ u + M * norm₂ u = (1 + M) * norm₂ u
    rw [add_mul, one_mul]
  · dsimp only
    rw [show Q' = -(fun x ↦ ∫ y, (levelMidpointTimeDerivative
        (levelMidpointLowKernel r H g lo hi) ((a, x), y) : ℂ) * u y) from rfl, lpNorm_neg]
    exact hn'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) lpNorm_nonneg)

private theorem sourceScheduleScale_deriv_div {h δ a : ℝ} (hh : 0 < h) :
    deriv (sourceScheduleScale h δ) a / sourceScheduleScale h δ a = -δ := by
  have hd := (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h).deriv
  change deriv (fun b ↦ h * Real.exp (-δ * b)) a / (h * Real.exp (-δ * a)) = _
  simp only [id_eq, mul_one] at hd
  rw [hd]
  field_simp [hh.ne', (Real.exp_pos (-δ * a)).ne']

/-- The activated slice operator at level zero is the identity. At successor levels it is the
physical high cutoff multiplied by the ramp `ϑ_i` of the paper. -/
@[expose] def levelMidpointActivatedSlice (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (A lo hi : ℕ → ℝ)
    (a : ℝ) (u : Space → ℂ) : ℕ → Space → ℂ
  | 0 => u
  | i + 1 => Real.smoothTransition ((a - (A i - Real.sqrt (A i))) / Real.sqrt (A i)) •
      levelMidpointHighCutoffSlice r H g (lo i) (hi i) a u

/-- The successor slice agrees pointwise with the activated physical cutoff
used in the weighted inverse's test encoding. -/
theorem levelMidpointActivatedSlice_succ_ofReal (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (A lo hi : ℕ → ℝ)
    (w : ST → ℝ) (a : ℝ) (i : ℕ) (x : Space) :
    levelMidpointActivatedSlice r H g A lo hi a (fun y ↦ (w (a, y) : ℂ)) (i + 1) x =
      (physicalLevelLocalizedTest (A i) (levelMidpointLowKernel r H g (lo i) (hi i))
        w (a, x) : ℂ) := by
  simp only [levelMidpointActivatedSlice, Pi.smul_apply, Complex.real_smul,
    levelMidpointHighCutoffSlice, physicalLevelLocalizedTest, physicalLevelKernelTest,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    integral_complex_ofReal]

/-- The activated slices have uniform bounds even when the starting times
vary. The constants are chosen before the starting times and scale. -/
theorem exists_levelMidpoint_activatedSlice_bounds {lo hi : ℕ → ℝ} {c D : ℝ}
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ i, 1 ≤ C i) ∧
      ∀ (A : ℕ → ℝ) (r h δ : ℝ) (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ {u : Space → ℂ}, Measurable u → MemLp u 2 volume →
      ∀ i, let v := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A lo hi a u i
      MemLp v 2 volume ∧ norm₂ v ≤ C i * norm₂ u := by
  choose B hB hbound using fun i ↦ exists_levelMidpoint_slice_bounds (hlo i) (hhi i) hc hD
  let C : ℕ → ℝ := fun i ↦ Nat.casesOn i 1 B
  refine ⟨C, fun i ↦ Nat.casesOn i le_rfl hB, ?_⟩
  intro A r h δ g hh hδ hg hell a hg₀ hg₁ u hu hu₂ i
  cases i with
  | zero => exact ⟨hu₂, (one_mul _).ge⟩
  | succ i =>
    let H := sourceScheduleScale h δ
    have hH : ContDiff ℝ ∞ H :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hHp (b : ℝ) : 0 < H b := mul_pos hh (Real.exp_pos _)
    have hlog : |deriv H a / H a| ≤ D := by
      rw [sourceScheduleScale_deriv_div hh, abs_neg]
      exact hδ
    obtain ⟨hm, hn, _, _⟩ := hbound i r H g hH hHp hg hell a hlog hg₀ hg₁ hu hu₂
    let θ := Real.smoothTransition ((a - (A i - Real.sqrt (A i))) / Real.sqrt (A i))
    change MemLp (θ • _) 2 volume ∧ norm₂ (θ • _) ≤ B i * norm₂ u
    refine ⟨hm.const_smul θ, ?_⟩
    dsimp only
    rw [lpNorm_const_smul]
    change ‖θ‖ * _ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ θ from Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left lpNorm_nonneg (Real.smoothTransition.le_one _)).trans hn


/-- The Fourier input retained by the source restriction `F₋ ≤ Fⱼ`. -/
@[expose] def levelRestrictedSourceSlice (W : Space → ℝ) (F : ℝ)
    (U : Space → ℂ) : Space → ℂ :=
  {ξ | Real.log (W ξ) ≤ F}.indicator U

/-- The weighted restricted source is a contraction into unweighted L².
Here the input norm is the slice source norm used in the weighted inverse. -/
theorem memLp_levelRestrictedSourceSlice {W : Space → ℝ} {F : ℝ} {U : Space → ℂ}
    (hW : Measurable W) (hWp : ∀ ξ, 0 < W ξ)
    (hY : MemLp (fun ξ ↦ (W ξ)⁻¹ • U ξ) 2 volume) :
    let V := levelRestrictedSourceSlice W F U
    MemLp V 2 volume ∧ Real.exp (-F) * norm₂ V ≤ norm₂ (fun ξ ↦ (W ξ)⁻¹ • U ξ) := by
  intro V
  let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
  have hU : AEStronglyMeasurable U (volume : Measure Space) := by
    have he (ξ : Space) : W ξ • Y ξ = U ξ := by
      change W ξ • ((W ξ)⁻¹ • U ξ) = U ξ
      rw [smul_smul, mul_inv_cancel₀ (hWp ξ).ne', one_smul]
    exact (hW.aestronglyMeasurable.smul hY.aestronglyMeasurable).congr (.of_forall he)
  have hV : AEStronglyMeasurable V (volume : Measure Space) :=
    hU.indicator (measurableSet_le (Real.measurable_log.comp hW) measurable_const)
  have hdom (ξ : Space) : ‖V ξ‖ ≤ Real.exp F * ‖Y ξ‖ := by
    by_cases hf : Real.log (W ξ) ≤ F
    · have hwf : W ξ ≤ Real.exp F := by
        simpa only [Real.exp_log (hWp ξ)] using Real.exp_le_exp.mpr hf
      rw [show V ξ = U ξ from indicator_of_mem hf _, show Y ξ = (W ξ)⁻¹ • U ξ from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hWp ξ).le), ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_div (hWp ξ)).2 hwf)
    · rw [show V ξ = 0 from indicator_of_notMem hf _, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let B := Real.exp F • fun ξ ↦ ‖Y ξ‖
  have hm : MemLp B 2 volume := hY.norm.const_smul (Real.exp F)
  have hb (ξ : Space) : ‖V ξ‖ ≤ B ξ := by
    simp only [B, Pi.smul_apply, smul_eq_mul]
    exact hdom ξ
  have hn := lpNorm_mono_real hm hb
  dsimp only [B] at hn
  rw [lpNorm_const_smul, lpNorm_norm hY.aestronglyMeasurable] at hn
  change norm₂ V ≤ ‖Real.exp F‖ * norm₂ Y at hn
  rw [Real.norm_of_nonneg (Real.exp_pos F).le] at hn
  refine ⟨hm.mono' hV (.of_forall hb), ?_⟩
  calc
    _ ≤ Real.exp (-F) * (Real.exp F * norm₂ Y) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem norm_toLp_eq_sliceNorm {u : Space → ℂ} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ = norm₂ u := Lp.norm_toLp u hu

/-- For the scheduled weights of the inverse, the Fourier image of the
actual activated difference on inputs with `F₋ ≤ Fⱼ`, multiplied by
`exp (-Fⱼ)`, has L² norm at most `Cⱼ Yₐ`. The constant is
independent of the starting times, the initial scale, and the slice time.
The inverse and forward Fourier transforms here are the L² isometries,
so the sharp input restriction requires no L¹ assumption. -/
theorem exists_weightedLevel_restricted_source_slice_bound
    {lo hi : ℕ → ℝ} {c D : ℝ}
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {A t : ℕ → ℝ}
      (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (_ht : ∀ i, 0 < t i) (K : ℕ → ℝ) (γ h δ Cb r : ℝ)
      (g : Fin 3 → Fin 3 → ST → ℝ),
      0 < h → |δ| ≤ D → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      ∀ j {U : Space → ℂ},
      let W := fun ξ ↦ weightedLevelFrequencyWeight hstart t K γ h δ Cb (a, ξ)
      let F := smoothLevel γ (δ / 32) A t j a
      let Y := fun ξ ↦ (W ξ)⁻¹ • U ξ
      MemLp Y 2 volume →
      let V := levelRestrictedSourceSlice W F U
      ∃ hV : MemLp V 2 volume,
        let u := (𝓕⁻ (hV.toLp V) : Lp ℂ 2 (volume : Measure Space))
        let Q := levelMidpointActivatedSlice r (sourceScheduleScale h δ) g A lo hi a u
        let Tu := Q j - Q (j + 1)
        ∃ hTu : MemLp Tu 2 volume,
          ‖Real.exp (-F) • 𝓕 (hTu.toLp Tu)‖ ≤ C j * norm₂ Y := by
  obtain ⟨B, hB, hbound⟩ := exists_levelMidpoint_activatedSlice_bounds hlo hhi hc hD
  refine ⟨fun j ↦ B j + B (j + 1),
    fun j ↦ add_nonneg (zero_le_one.trans (hB j)) (zero_le_one.trans (hB (j + 1))), ?_⟩
  intro A t hstart ht K γ h δ Cb r g hh hδ hg hell a hg₀ hg₁ j U W F Y hY V
  have hW : Measurable W :=
    (measurable_weightedLevelFrequencyWeight ht hstart K γ h δ Cb).comp
      (measurable_const.prodMk measurable_id)
  have hWp (ξ : Space) : 0 < W ξ := weightedLevelFrequencyWeight_pos hstart t K γ h δ Cb (a, ξ)
  obtain ⟨hV, hVn⟩ := memLp_levelRestrictedSourceSlice (F := F) hW hWp hY
  refine ⟨hV, ?_⟩
  intro u Q Tu
  have hu : Measurable u := (Lp.stronglyMeasurable u).measurable
  have hu₂ : MemLp (u : Space → ℂ) 2 volume := Lp.memLp u
  have hnorm : norm₂ u = norm₂ V := by
    have huEq : hu₂.toLp (u : Space → ℂ) = u := Lp.toLp_coeFn u hu₂
    rw [← norm_toLp_eq_sliceNorm hu₂, huEq]
    exact ((Lp.fourierTransformₗᵢ Space ℂ).symm.norm_map (hV.toLp V)).trans
      (norm_toLp_eq_sliceNorm hV)
  obtain ⟨hm₀, hn₀⟩ := hbound A r h δ g hh hδ hg hell a hg₀ hg₁ hu hu₂ j
  obtain ⟨hm₁, hn₁⟩ := hbound A r h δ g hh hδ hg hell a hg₀ hg₁ hu hu₂ (j + 1)
  have hTu : MemLp Tu 2 volume := hm₀.sub hm₁
  refine ⟨hTu, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Lp.norm_fourier_eq,
    norm_toLp_eq_sliceNorm hTu]
  calc
    _ ≤ Real.exp (-F) * ((B j + B (j + 1)) * norm₂ V) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine (lpNorm_sub_le hm₀ (by norm_num)).trans ((add_le_add hn₀ hn₁).trans_eq ?_)
      rw [hnorm, add_mul]
    _ = (B j + B (j + 1)) * (Real.exp (-F) * norm₂ V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hVn
      (add_nonneg (zero_le_one.trans (hB j)) (zero_le_one.trans (hB (j + 1))))

end NLW
