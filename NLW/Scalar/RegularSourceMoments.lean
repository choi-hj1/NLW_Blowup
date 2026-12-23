module

public import NLW.Scalar.ShiftWeight
public import NLW.Statement
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier moments of compact spatial sources

Plancherel and the multinomial expansion of the squared frequency norm
give estimates using spatial derivatives through precisely the requested order.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

private theorem lpNorm_two_le_of_tsupport_subset {f : Space → ℂ} {K : Set Space} {M : ℝ}
    (hK : IsCompact K) (hsupp : tsupport f ⊆ K) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖f x‖ ≤ M) :
    lpNorm f 2 volume ≤ M * Real.sqrt (volume.real K) := by
  let g : Space → ℝ := K.indicator (fun _ ↦ M)
  have hmeas := hK.measurableSet.nullMeasurableSet (μ := (volume : Measure Space))
  have hg : MemLp g 2 volume :=
    memLp_indicator_const 2 hmeas M (Or.inr hK.measure_lt_top.ne)
  have hle (x : Space) : ‖f x‖ ≤ g x := by
    by_cases hx : x ∈ K
    · simpa only [g, indicator_of_mem hx] using hbound x
    · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h))
      simp only [g, indicator_of_notMem hx, hz, norm_zero, le_refl]
  refine (lpNorm_mono_real hg hle).trans_eq ?_
  rw [← toReal_eLpNorm, eLpNorm_indicator_const hmeas (by norm_num) (by simp)]
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_of_nonneg hM,
    Real.sqrt_eq_rpow]
  norm_num [Measure.real]

private theorem schwartz_lpNorm_fourier (f : 𝓢(Space, ℂ)) :
    lpNorm (⇑(𝓕 f : 𝓢(Space, ℂ))) 2 volume = lpNorm (⇑f) 2 volume := by
  simpa only [SchwartzMap.norm_toLp, toReal_eLpNorm] using
    SchwartzMap.norm_fourier_toL2_eq f

private theorem norm_fourier_iteratedLineDeriv (f : 𝓢(Space, ℂ)) {j : ℕ}
    (m : Fin j → Space) (ξ : Space) :
    ‖(𝓕 (∂^{m} f)) ξ‖ =
      (∏ k, (2 * Real.pi) * |⟪ξ, m k⟫_ℝ|) * ‖(𝓕 f) ξ‖ := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hg : (fun x : Space ↦ ⟪x, m 0⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip (m 0)).hasTemperateGrowth
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_eq,
      smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul, norm_smul,
      ih (Fin.tail m), Fin.prod_univ_succ]
    have hconst : ‖(2 * Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_cast
      exact Real.norm_of_nonneg (by positivity)
    rw [hconst, Real.norm_eq_abs, show Fin.tail m = (fun k ↦ m k.succ) from rfl]
    ring

private theorem norm_pow_mul_fourier_le_sum (f : 𝓢(Space, ℂ)) (j : ℕ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (ξ : Space) :
    ‖ξ‖ ^ j * ‖(𝓕 f) ξ‖ ≤
      ∑ m : Fin j → Fin 3, ‖(𝓕 (∂^{b ∘ m} f)) ξ‖ := by
  let c := fun m : Fin j → Fin 3 ↦ ∏ k, |⟪ξ, b (m k)⟫_ℝ|
  have hsq : (‖ξ‖ ^ j) ^ 2 = ∑ m, c m ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← b.sum_sq_inner_left, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro m _
    simp only [c, ← Finset.prod_pow, sq_abs]
  have hnorm : ‖ξ‖ ^ j ≤ ∑ m, c m := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (Finset.sum_nonneg fun m _ ↦ by dsimp [c]; positivity)
    rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun m _ ↦ by dsimp [c]; positivity
  calc
    ‖ξ‖ ^ j * ‖(𝓕 f) ξ‖ ≤ (∑ m, c m) * ‖(𝓕 f) ξ‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m _
      rw [norm_fourier_iteratedLineDeriv]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [c, Function.comp_apply]
      apply Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg ⟪ξ, b (m k)⟫_ℝ)
      exact fun k _ ↦ le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])

private theorem bracket_pow_le (ξ : Space) (j : ℕ) :
    japaneseBracket ξ ^ j ≤ (2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j) := by
  have hbr : japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
    rw [japaneseBracket, Real.sqrt_le_left (by positivity)]
    nlinarith only [norm_nonneg ξ]
  obtain h | h := le_total ‖ξ‖ 1
  · have hb : japaneseBracket ξ ≤ 2 := by linarith
    exact (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hb j).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg (norm_nonneg ξ) j)))
  · have hb : japaneseBracket ξ ≤ 2 * ‖ξ‖ := by linarith
    exact (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hb j).trans
      (by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one)

/-- A smooth compactly supported spatial function has a Fourier moment of order j in
L², bounded using the function and its order-j Fréchet derivative. -/
theorem memLp_two_japaneseBracket_pow_fourier_of_tsupport_subset
    {f : Space → ℂ} {K : Set Space} {M₀ Mj : ℝ} (j : ℕ)
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hsupp : tsupport f ⊆ K)
    (hM₀ : 0 ≤ M₀) (hMj : 0 ≤ Mj)
    (hzero : ∀ x, ‖f x‖ ≤ M₀)
    (hderiv : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ Mj) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 f ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 f ξ) 2 volume ≤
        (2 : ℝ) ^ j * (M₀ + (3 : ℝ) ^ j * Mj) * Real.sqrt (volume.real K) := by
  have hfc : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hsupp
  let s := hfc.toSchwartzMap hf
  let b : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun (Fin 3) ℝ
  let d := fun m : Fin j → Fin 3 ↦ (∂^{b ∘ m} s : 𝓢(Space, ℂ))
  let g₀ := fun ξ ↦ ‖(𝓕 s) ξ‖
  let g := fun m ξ ↦ ‖(𝓕 (d m)) ξ‖
  have hg₀ : MemLp g₀ 2 volume := ((𝓕 s).memLp 2 (by norm_num) volume).norm
  have hg (m) : MemLp (g m) 2 volume := ((𝓕 (d m)).memLp 2 (by norm_num) volume).norm
  have hnorm₀ : lpNorm g₀ 2 volume ≤ M₀ * Real.sqrt (volume.real K) := by
    rw [lpNorm_norm ((𝓕 s).continuous.aestronglyMeasurable), schwartz_lpNorm_fourier]
    exact lpNorm_two_le_of_tsupport_subset hK hsupp hM₀ hzero
  have hnorm (m) : lpNorm (g m) 2 volume ≤ Mj * Real.sqrt (volume.real K) := by
    rw [lpNorm_norm ((𝓕 (d m)).continuous.aestronglyMeasurable), schwartz_lpNorm_fourier]
    apply lpNorm_two_le_of_tsupport_subset hK
      ((SchwartzMap.tsupport_iteratedLineDerivOp_subset (b ∘ m) s).trans hsupp) hMj
    intro x
    rw [show d m x = iteratedFDeriv ℝ j f x (b ∘ m) from
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hunit : ‖b ∘ m‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (b.orthonormal.norm_eq_one (m k)).le
    exact ((iteratedFDeriv ℝ j f x).unit_le_opNorm hunit).trans (hderiv x)
  let G := (2 : ℝ) ^ j • (g₀ + ∑ m, g m)
  have hsum : MemLp (∑ m, g m) 2 volume := memLp_finsetSum' _ (fun m _ ↦ hg m)
  have hG : MemLp G 2 volume := (hg₀.add hsum).const_smul _
  have hmeas : AEStronglyMeasurable (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 f ξ) volume := by
    have hcont : Continuous (fun ξ ↦ japaneseBracket ξ ^ j • (𝓕 s) ξ) :=
      (lipschitzWith_japaneseBracket.continuous.pow j).smul (𝓕 s).continuous
    exact hcont.aestronglyMeasurable
  have hle (ξ : Space) : ‖japaneseBracket ξ ^ j • 𝓕 f ξ‖ ≤ G ξ := by
    change ‖japaneseBracket ξ ^ j • (𝓕 s) ξ‖ ≤ G ξ
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le j)]
    have hpoint := norm_pow_mul_fourier_le_sum s j b ξ
    calc
      _ ≤ ((2 : ℝ) ^ j * (1 + ‖ξ‖ ^ j)) * ‖(𝓕 s) ξ‖ :=
        mul_le_mul_of_nonneg_right (bracket_pow_le ξ j) (norm_nonneg _)
      _ = (2 : ℝ) ^ j * (g₀ ξ + ‖ξ‖ ^ j * ‖(𝓕 s) ξ‖) := by dsimp [g₀]; ring
      _ ≤ G ξ := by
        simpa only [G, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply] using
          mul_le_mul_of_nonneg_left (add_le_add (le_refl (g₀ ξ)) hpoint)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
  refine ⟨hG.mono' hmeas (.of_forall hle), (lpNorm_mono_real hG hle).trans ?_⟩
  have hsumNorm : lpNorm (∑ m, g m) 2 volume ≤
      (3 : ℝ) ^ j * (Mj * Real.sqrt (volume.real K)) := calc
    _ ≤ ∑ m, lpNorm (g m) 2 volume := lpNorm_sum_le (fun m _ ↦ hg m) (by norm_num)
    _ ≤ ∑ _ : Fin j → Fin 3, Mj * Real.sqrt (volume.real K) :=
      Finset.sum_le_sum fun m _ ↦ hnorm m
    _ = _ := by simp
  calc
    lpNorm G 2 volume = (2 : ℝ) ^ j * lpNorm (g₀ + ∑ m, g m) 2 volume := by
      dsimp only [G]
      rw [lpNorm_const_smul]
      simp [Real.nnNorm_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)]
    _ ≤ (2 : ℝ) ^ j * (M₀ * Real.sqrt (volume.real K) +
        (3 : ℝ) ^ j * (Mj * Real.sqrt (volume.real K))) :=
      mul_le_mul_of_nonneg_left
        ((lpNorm_add_le hg₀ (by norm_num)).trans (add_le_add hnorm₀ hsumNorm))
        (by positivity)
    _ = _ := by ring

/-- A pointwise bound on a smooth compactly supported function transfers to its
full-frequency Fourier L² norm with the square root of the common support volume. -/
theorem memLp_two_fourier_of_tsupport_subset
    {f : Space → ℂ} {K : Set Space} {M : ℝ}
    (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (hsupp : tsupport f ⊆ K)
    (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    MemLp (𝓕 f) 2 volume ∧ lpNorm (𝓕 f) 2 volume ≤ M * Real.sqrt (volume.real K) := by
  have hfc : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hsupp
  let s := hfc.toSchwartzMap hf
  change MemLp (⇑(𝓕 s : 𝓢(Space, ℂ))) 2 volume ∧ lpNorm (⇑(𝓕 s : 𝓢(Space, ℂ))) 2 volume ≤ _
  exact ⟨(𝓕 s).memLp 2 (by norm_num) volume,
    (schwartz_lpNorm_fourier s).trans_le (lpNorm_two_le_of_tsupport_subset hK hsupp hM hbound)⟩


private theorem tsupport_ofReal_subset (f : Space → ℝ) :
    tsupport (fun x ↦ (f x : ℂ)) ⊆ tsupport f :=
  tsupport_comp_subset (g := Complex.ofRealCLM) rfl f

/-- Uniform compact support and spatial derivative bounds give every Fourier
moment of the real source with the same power of H as the corresponding derivative.
The Fourier representative may be specified by equality almost everywhere on the product. -/
theorem ae_memLp_two_regular_source_moments
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Space → ℝ} {R : α × Space → ℂ} {H : α → ℝ}
    {K : Set Space} {C : ℕ → ℝ}
    (hK : IsCompact K) (hC : ∀ j, 0 ≤ C j)
    (hH : ∀ᵐ a ∂μ, 0 < H a ∧ H a ≤ 1)
    (hspatial : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (f a) ∧ tsupport (f a) ⊆ K)
    (hderiv : ∀ j : ℕ, ∀ᵐ a ∂μ, ∀ x,
      ‖iteratedFDeriv ℝ j (f a) x‖ ≤ C j * H a ^ (-2 - (j : ℝ) / 2))
    (hR : R =ᵐ[μ.prod volume] fun z ↦ 𝓕 (fun x ↦ (f z.1 x : ℂ)) z.2) :
    ∃ CR : ℕ → ℝ, (∀ j, 0 ≤ CR j) ∧ ∀ j : ℕ, ∀ᵐ a ∂μ,
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) 2 volume ≤
        CR j * H a ^ (-2 - (j : ℝ) / 2) := by
  refine ⟨fun j ↦ (2 : ℝ) ^ j * (C 0 + (3 : ℝ) ^ j * C j) * Real.sqrt (volume.real K),
    ?_, ?_⟩
  · intro j
    have hC₀ := hC 0
    have hCj := hC j
    positivity
  intro j
  filter_upwards [hH, hspatial, hderiv 0, hderiv j, Measure.ae_ae_of_ae_prod hR]
    with a ha hs hzero hj hRa
  let F := fun x ↦ (f a x : ℂ)
  let S : ℝ := H a ^ (-2 - (j : ℝ) / 2)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hs.1
  have hscale : H a ^ (-2 : ℝ) ≤ S :=
    Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2
      (sub_le_self _ (div_nonneg (Nat.cast_nonneg j) zero_le_two))
  have hS : 0 ≤ S := Real.rpow_nonneg ha.1.le _
  have hz (x : Space) : ‖F x‖ ≤ C 0 * S := by
    change ‖(f a x : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    have h0 : ‖f a x‖ ≤ C 0 * H a ^ (-2 : ℝ) := by
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_div, sub_zero] using hzero x
    exact h0.trans (mul_le_mul_of_nonneg_left hscale (hC 0))
  have hd (x : Space) : ‖iteratedFDeriv ℝ j F x‖ ≤ C j * S := by
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f a) x‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.1.contDiffAt (by simp)]
    exact hj x
  obtain ⟨hm, hn⟩ := memLp_two_japaneseBracket_pow_fourier_of_tsupport_subset j hF hK
    ((tsupport_ofReal_subset (f a)).trans hs.2) (mul_nonneg (hC 0) hS)
    (mul_nonneg (hC j) hS) hz hd
  have hEq : (fun ξ ↦ japaneseBracket ξ ^ j • R (a, ξ)) =ᵐ[volume]
      (fun ξ ↦ japaneseBracket ξ ^ j • 𝓕 F ξ) :=
    hRa.mono fun ξ hξ ↦ congrArg (fun z : ℂ ↦ japaneseBracket ξ ^ j • z) hξ
  refine ⟨hm.ae_eq hEq.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
  exact hn.trans_eq (by change _ = _ * S; ring)

/-- A uniform pointwise bound of order H to the power 199 on a real source
gives the same order in the full-frequency spatial Fourier L² norm. -/
theorem ae_memLp_two_regular_source_fourier_small
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Space → ℝ} {R : α × Space → ℂ} {H : α → ℝ} {K : Set Space} {B : ℝ}
    (hK : IsCompact K) (hB : 0 ≤ B)
    (hH : ∀ᵐ a ∂μ, 0 ≤ H a)
    (hspatial : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (f a) ∧ tsupport (f a) ⊆ K)
    (hsmall : ∀ᵐ a ∂μ, ∀ x, ‖f a x‖ ≤ B * H a ^ (199 : ℕ))
    (hR : R =ᵐ[μ.prod volume] fun z ↦ 𝓕 (fun x ↦ (f z.1 x : ℂ)) z.2) :
    ∀ᵐ a ∂μ, MemLp (fun ξ ↦ R (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ R (a, ξ)) 2 volume ≤
        (B * Real.sqrt (volume.real K)) * H a ^ (199 : ℕ) := by
  filter_upwards [hH, hspatial, hsmall, Measure.ae_ae_of_ae_prod hR] with a ha hs hb hRa
  let F := fun x ↦ (f a x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hs.1
  obtain ⟨hm, hn⟩ := memLp_two_fourier_of_tsupport_subset hF hK
    ((tsupport_ofReal_subset (f a)).trans hs.2) (mul_nonneg hB (pow_nonneg ha _))
    (fun x ↦ by simpa only [F, Complex.norm_real] using hb x)
  have hEq : (fun ξ ↦ R (a, ξ)) =ᵐ[volume] 𝓕 F := hRa
  refine ⟨hm.ae_eq hEq.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
  exact hn.trans_eq (by ring)

end NLW
