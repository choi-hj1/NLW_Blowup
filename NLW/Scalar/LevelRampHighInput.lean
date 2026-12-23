module

public import NLW.Scalar.LevelRampLowInput

import all NLW.Scalar.LevelRampLowInput
import all NLW.Scalar.LevelTimeCutoff
import NLW.Scalar.FourierField
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High-frequency inputs to the properly supported level ramp -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "norm₂" => fun (u : Space → ℂ) ↦ lpNorm u 2 volume

/-- The high-input part of the expanded ramp commutator. The projection acts on the
two frozen Fourier profiles separately, with the cutoff derivative acting on displacement. -/
@[expose] def levelMidpointRampHighInput
    (r A R a : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ)
    (β : Fin 3 → Space → ℝ) (β₀ : Space → ℝ) (w v : Space → ℂ) : Space → ℂ :=
  let u := 𝓕⁻ (levelTimeHighInput (H a) w)
  levelRampSliceExpression A R a β β₀
    (levelMidpointHighCutoffSlice r H g lo hi a u)
    (levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ (levelTimeHighInput (H a) v)))
    (levelMidpointHighCutoffTimeSlice r H g lo hi a u)

private theorem inverse_fourier_first_order {f : Space → ℂ} (hf : Measurable f)
    (hf₁ : Integrable (fun ξ ↦ japaneseBracket ξ • f ξ))
    (hf₂ : MemLp (fun ξ ↦ japaneseBracket ξ • f ξ) 2 volume) (e : Space) :
    let u := 𝓕⁻ f
    let u' := 𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e)
    let N := norm₂ (fun ξ ↦ japaneseBracket ξ • f ξ)
    Integrable f ∧ Continuous u ∧ MemLp u 2 volume ∧ norm₂ u ≤ N ∧
      Continuous u' ∧ MemLp u' 2 volume ∧ norm₂ u' ≤ (2 * Real.pi * ‖e‖) * N ∧
      (∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖u x‖ ≤ M) ∧ (∀ x, ‖u' x‖ ≤ M)) ∧
      ∀ x, HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (u' x) 0 := by
  intro u u' N
  let w := fun ξ ↦ japaneseBracket ξ • f ξ
  let g := fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) f ξ e
  let K := 2 * Real.pi * ‖e‖
  have hK : 0 ≤ K := by unfold K; positivity
  have hnorm (ξ : Space) : ‖w ξ‖ = japaneseBracket ξ * ‖f ξ‖ := by
    simp only [w, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
  have hfInt : Integrable f :=
    hf₁.norm.mono' hf.aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [hnorm]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ))
  have hm : Integrable (fun ξ ↦ ‖ξ‖ * ‖f ξ‖) :=
    hf₁.norm.mono' ((measurable_norm (α := Space)).mul hf.norm).aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [hnorm, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (norm_le_japaneseBracket _) (norm_nonneg _))
  have hg : Measurable g := by
    change Measurable (fun ξ ↦ (-(2 * ↑Real.pi * Complex.I) : ℂ) • (-inner ℝ ξ e) • f ξ)
    exact (measurable_const (a := (-(2 * ↑Real.pi * Complex.I) : ℂ))).smul
      ((measurable_ramp_inner measurable_id measurable_const).neg.smul hf)
  have hpoint (ξ : Space) : ‖g ξ‖ ≤ K * ‖w ξ‖ := by
    rw [hnorm]
    simp only [g, VectorFourier.fourierSMulRight_apply, norm_neg, norm_mul, norm_smul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      neg_apply, abs_of_pos Real.pi_pos]
    calc
      _ ≤ (2 * Real.pi) * ((‖ξ‖ * ‖e‖) * ‖f ξ‖) := by
        gcongr
        exact abs_real_inner_le_norm ξ e
      _ ≤ (2 * Real.pi) * ((japaneseBracket ξ * ‖e‖) * ‖f ξ‖) := by
        gcongr
        exact norm_le_japaneseBracket _
      _ = _ := by unfold K; ring
  have hgInt : Integrable g :=
    (hf₁.norm.const_mul K).mono' hg.aestronglyMeasurable (.of_forall hpoint)
  have hg₂ : MemLp g 2 volume :=
    (hf₂.norm.const_mul K).mono' hg.aestronglyMeasurable (.of_forall hpoint)
  obtain ⟨hfMem, hfN⟩ := memLp_of_japaneseBracket hf hf₂
  obtain ⟨hu, huN⟩ := inverse_memLp_and_lpNorm_eq hfInt hfMem
  obtain ⟨hu', hu'N⟩ := inverse_memLp_and_lpNorm_eq hgInt hg₂
  have hgN : norm₂ g ≤ K * N := by
    have h := lpNorm_mono_real (hf₂.norm.const_mul K) hpoint
    change norm₂ g ≤ lpNorm (K • fun ξ ↦ ‖w ξ‖) 2 volume at h
    rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hK,
      lpNorm_norm hf₂.aestronglyMeasurable] at h
  have hcont {p : Space → ℂ} (hp : Integrable p) : Continuous (𝓕⁻ p) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hp)]
    exact (Real.Lp.fourierTransformInv _).continuous
  have hB (p : Space → ℂ) (x : Space) : ‖𝓕⁻ p x‖ ≤ ∫ ξ, ‖p ξ‖ := by
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _))
  exact ⟨hfInt, hcont hfInt, hu, huN.trans_le hfN, hcont hgInt, hu', hu'N.trans_le hgN,
    ⟨max (∫ ξ, ‖f ξ‖) (∫ ξ, ‖g ξ‖),
      (integral_nonneg fun _ ↦ norm_nonneg _).trans (le_max_left _ _),
      fun x ↦ (hB f x).trans (le_max_left _ _), fun x ↦ (hB g x).trans (le_max_right _ _)⟩,
    fun x ↦ hasDerivAt_inverse_fourier_line hfInt hm x e⟩


private theorem hasDerivAt_midpoint_slice_translate {r lo hi c D a : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} (hH : 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c) (hD : 0 ≤ D)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (e : Space)
    (hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
    (hg₁ : ∀ i j x, |deriv (fun t : ℝ ↦ g i j (a, x + t • e)) 0| ≤ D)
    {u u' : Space → ℂ} (hu : Measurable u) (hu' : Measurable u')
    (hdu : ∀ x, HasDerivAt (fun t : ℝ ↦ u (x + t • e)) (u' x) 0)
    {M : ℝ} (huB : ∀ x, ‖u x‖ ≤ M) (hu'B : ∀ x, ‖u' x‖ ≤ M)
    (x : Space) :
    let G := fun i j (z : ST) ↦ g i j (a, z.2 + z.1 • e)
    HasDerivAt (fun t : ℝ ↦ levelMidpointHighCutoffSlice r H g lo hi a u (x + t • e))
      (levelMidpointHighCutoffSlice r (fun _ ↦ H a) G lo hi 0 u' x +
        levelMidpointHighCutoffTimeSlice r (fun _ ↦ H a) G lo hi 0 u x) 0 := by
  intro G
  let k := levelMidpointLowKernel r (fun _ ↦ H a) G lo hi
  let k' := levelMidpointTimeDerivative k
  have hG (i j : Fin 3) : ContDiff ℝ ∞ (G i j) :=
    (hg i j).comp (contDiff_const.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
  have hGE (z : ST) (ξ : Space) : c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G i j z * ξ i * ξ j :=
    hell (a, z.2 + z.1 • e) ξ
  have hk : ContDiff ℝ ∞ k :=
    contDiff_levelMidpointLowKernel contDiff_const (fun _ ↦ hH) hG hc hGE hlo hhi
  have hk' : ContDiff ℝ ∞ k' := contDiff_levelMidpointTimeDerivative hk
  have hshift (s t : ℝ) (y : Space) :
      y + s • e = (y + t • e) + (s - t) • e := by module
  have hGd (t : ℝ) (i j : Fin 3) (y : Space) :
      |deriv (fun s ↦ G i j (s, y)) t| ≤ D := by
    have h := ((hG i j).comp (contDiff_id.prodMk (contDiff_const (c := y + t • e)))).differentiable (by simp) 0
    have hd := h.hasDerivAt.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    have heq : (fun s ↦ G i j (s, y)) = (fun s ↦ G i j (s - t, y + t • e)) :=
      funext fun s ↦ congrArg (fun z ↦ g i j (a, z)) (hshift s t y)
    have hd' : deriv (fun s ↦ G i j (s - t, y + t • e)) t =
        deriv (fun s ↦ G i j (s, y + t • e)) 0 := by
      simpa only [Function.comp_def, id_eq, one_smul] using hd.deriv
    rw [heq, hd']
    exact hg₁ i j (y + t • e)
  obtain ⟨C, hC, hdecay⟩ := exists_levelMidpoint_kernel_decay hlo hhi hc hD
  let B := fun y : Space ↦ C * (H a ^ 3)⁻¹ *
    japaneseBracket ((H a)⁻¹ • (x - y)) ^ (-4 : ℤ)
  have hB : Integrable B :=
    ((integrable_japaneseBracket_neg_four.comp_smul (inv_ne_zero hH.ne')).comp_sub_left x).const_mul _
  have hBn (y : Space) : 0 ≤ B y := by
    exact mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos _).le _)
  have hK (t : ℝ) (y : Space) : ‖k ((t, x), y)‖ ≤ B y ∧ ‖k' ((t, x), y)‖ ≤ B y :=
    hdecay r _ G contDiff_const (fun _ ↦ hH) hG hGE t (by simp [hD])
      (fun i j z ↦ hg₀ i j (z + t • e)) (hGd t) x y
  let F (t : ℝ) (y : Space) := (k ((t, x), y) : ℂ) * u (y + t • e)
  let F' (t : ℝ) (y : Space) :=
    (k' ((t, x), y) : ℂ) * u (y + t • e) + (k ((t, x), y) : ℂ) * u' (y + t • e)
  have hkm (t : ℝ) := Complex.continuous_ofReal.measurable.comp
    (hk.continuous.measurable.comp (measurable_const.prodMk
      (measurable_id : Measurable (id : Space → Space)) :
        Measurable (fun y : Space ↦ ((t, x), y))))
  have hk'm (t : ℝ) := Complex.continuous_ofReal.measurable.comp
    (hk'.continuous.measurable.comp (measurable_const.prodMk
      (measurable_id : Measurable (id : Space → Space)) :
        Measurable (fun y : Space ↦ ((t, x), y))))
  have hFm (t : ℝ) : Measurable (F t) := (hkm t).mul (hu.comp (measurable_id.add_const _))
  have hF'm (t : ℝ) : Measurable (F' t) :=
    ((hk'm t).mul (hu.comp (measurable_id.add_const _))).add
      ((hkm t).mul (hu'.comp (measurable_id.add_const _)))
  have hFint (t : ℝ) : Integrable (F t) :=
    (hB.mul_const M).mono' (hFm t).aestronglyMeasurable (.of_forall fun y ↦ by
      change ‖(k ((t, x), y) : ℂ) * u (y + t • e)‖ ≤ _
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hK t y).1 (huB _) (norm_nonneg _) (hBn y))
  have hF'B (t : ℝ) (y : Space) : ‖F' t y‖ ≤ (2 * M) * B y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact (add_le_add (mul_le_mul (hK t y).2 (huB _) (norm_nonneg _) (hBn y))
      (mul_le_mul (hK t y).1 (hu'B _) (norm_nonneg _) (hBn y))).trans_eq (by ring)
  have hFd (t : ℝ) (y : Space) : HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    have hkt := ((hk.comp ((contDiff_id.prodMk (contDiff_const (c := x))).prodMk
      (contDiff_const (c := y)))).differentiable (by simp) t).hasDerivAt
    have hut := (hdu (y + t • e)).scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    have hut' : HasDerivAt (fun s : ℝ ↦ u (y + s • e)) (u' (y + t • e)) t := by
      simpa only [one_smul, id_eq, Function.comp_def, ← hshift] using hut
    exact hkt.ofReal_comp.mul hut'
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) univ_mem (.of_forall fun t ↦ (hFm t).aestronglyMeasurable)
    (hFint 0) (hF'm 0).aestronglyMeasurable (.of_forall fun y t _ ↦ hF'B t y)
    (hB.const_mul (2 * M)) (.of_forall fun y t _ ↦ hFd t y)).2
  have htrans (t : ℝ) (y : Space) :
      k ((t, x), y) = levelMidpointLowKernel r H g lo hi ((a, x + t • e), y + t • e) := by
    simp only [k, levelMidpointLowKernel, physicalLevelWeylKernel, physicalLevelMidpointKernel,
      physicalLevelMetricComplement, add_sub_add_right_eq_sub]
    have hmid : (1 / 2 : ℝ) • (x + t • e + (y + t • e)) =
        (1 / 2 : ℝ) • (x + y) + t • e := by module
    rw [hmid]
  have hact (t : ℝ) :
      levelMidpointHighCutoffSlice r H g lo hi a u (x + t • e) =
        u (x + t • e) - ∫ y, F t y := by
    unfold levelMidpointHighCutoffSlice
    congr 1
    simp only [F, htrans]
    exact (integral_add_right_eq_self
      (fun y ↦ (levelMidpointLowKernel r H g lo hi ((a, x + t • e), y) : ℂ) * u y)
      (t • e)).symm
  simp_rw [hact]
  refine ((hdu x).sub hint).congr_deriv ?_
  have hpart₁ : Integrable (fun y ↦ (k' ((0, x), y) : ℂ) * u y) :=
    (hB.mul_const M).mono' ((hk'm 0).mul hu).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hK 0 y).2 (huB _) (norm_nonneg _) (hBn y))
  have hpart₂ : Integrable (fun y ↦ (k ((0, x), y) : ℂ) * u' y) :=
    (hB.mul_const M).mono' ((hkm 0).mul hu').aestronglyMeasurable (.of_forall fun y ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hK 0 y).1 (hu'B _) (norm_nonneg _) (hBn y))
  simp only [F', zero_smul, add_zero, integral_add hpart₁ hpart₂,
    levelMidpointHighCutoffSlice, levelMidpointHighCutoffTimeSlice, k, k']
  abel

private theorem levelRampSliceExpression_bound_div_width {Q V T : Space → ℂ}
    {A R a Dβ M : ℝ} (hR : 1 ≤ R) (hDβ : 0 ≤ Dβ)
    {β : Fin 3 → Space → ℝ} {β₀ : Space → ℝ} (hβ : ∀ j, Measurable (β j))
    (hβ₀ : Measurable β₀) (hB : ∀ j x, |β j x| ≤ Dβ) (hB₀ : ∀ x, |β₀ x| ≤ Dβ)
    (hQ : MemLp Q 2 volume) (hV : MemLp V 2 volume) (hT : MemLp T 2 volume)
    (hQN : norm₂ Q ≤ M) (hVN : norm₂ V ≤ M) (hTN : norm₂ T ≤ M)
    (hGrad : ∀ j : Fin 3,
      let q := fun x ↦ deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0
      MemLp q 2 volume ∧ norm₂ q ≤ (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * M)
    {N : ℝ} (hN : 0 ≤ N) (hθ₁ : |deriv (levelRamp A R) a| ≤ N / R)
    (hθ₂ : |deriv (deriv (levelRamp A R)) a| ≤ N / R ^ 2) :
    let SD := ∑ j : Fin 3, (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖)
    let err := levelRampSliceExpression A R a β β₀ Q V T
    MemLp err 2 volume ∧ norm₂ err ≤ ((2 * N * (2 + Dβ * SD + Dβ) + N) / R) * M := by
  intro SD err
  let drift := fun j x ↦ β j x • deriv (fun t : ℝ ↦ Q (x + t • levelRampSpatialDirection j)) 0
  have hd (j : Fin 3) : MemLp (drift j) 2 volume ∧
      norm₂ (drift j) ≤ Dβ * (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * M := by
    obtain ⟨hm, hn⟩ := hGrad j
    obtain ⟨hdm, hdn⟩ := memLp_ramp_bounded_smul (hβ j) hm hDβ (hB j)
    exact ⟨hdm, (hdn.trans (mul_le_mul_of_nonneg_left hn hDβ)).trans_eq (by ring)⟩
  have hdrift : MemLp (∑ j, drift j) 2 volume := memLp_finsetSum' _ (fun j _ ↦ (hd j).1)
  have hdriftN : norm₂ (∑ j, drift j) ≤ Dβ * SD * M := by
    refine (lpNorm_sum_le (fun j _ ↦ (hd j).1) (by norm_num)).trans ?_
    exact (Finset.sum_le_sum fun j _ ↦ (hd j).2).trans_eq (by dsimp only [SD]; rw [Finset.mul_sum, Finset.sum_mul])
  obtain ⟨h₀m, h₀n⟩ := memLp_ramp_bounded_smul hβ₀ hQ hDβ hB₀
  let Z := V + T + (∑ j, drift j) + (fun x ↦ β₀ x • Q x)
  have hZm : MemLp Z 2 volume := ((hV.add hT).add hdrift).add h₀m
  have hZN : norm₂ Z ≤ (2 + Dβ * SD + Dβ) * M := by
    have h := lpNorm_add_le (g := fun x ↦ β₀ x • Q x) ((hV.add hT).add hdrift) (by norm_num)
    have h' := lpNorm_add_le (g := ∑ j, drift j) (hV.add hT) (by norm_num)
    have h'' := lpNorm_add_le (g := T) hV (by norm_num)
    have h₀ := h₀n.trans (mul_le_mul_of_nonneg_left hQN hDβ)
    exact (h.trans (add_le_add (h'.trans (add_le_add (h''.trans (add_le_add hVN hTN))
      hdriftN)) h₀)).trans_eq (by ring)
  let θ := levelRamp A R
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hNR : 0 ≤ N / R := div_nonneg hN hRp.le
  have hθ₂' : |deriv (deriv θ) a| ≤ N / R :=
    hθ₂.trans (div_le_div_of_nonneg_left hN hRp (by
      simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hR hRp.le))
  have herr : err = (2 * deriv θ a) • Z + deriv (deriv θ) a • Q := by
    funext x
    simp only [err, levelRampSliceExpression, θ, Z, drift, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply]
  rw [herr]
  have h1 := hZm.const_smul (2 * deriv θ a)
  have h2 := hQ.const_smul (deriv (deriv θ) a)
  refine ⟨h1.add h2, (lpNorm_add_le h1 (by norm_num)).trans ?_⟩
  simp only [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_two]
  have hSD : 0 ≤ SD := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hθ₁ (by norm_num)) hZN
    lpNorm_nonneg (by positivity))
    (mul_le_mul hθ₂' hQN lpNorm_nonneg hNR)).trans_eq (by ring)


/-- Uniform spatial bounds for the expanded ramp on a Fourier pair. Here the
pair can be either the full slice or one frozen input projection. The drift uses
one displacement derivative and the slow cutoff derivative uses none. -/
theorem exists_levelMidpoint_ramp_slice_bound {lo hi c D Dβ : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r A R a : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
      1 ≤ R → ContDiff ℝ ∞ H → (∀ a, 0 < H a) →
      (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      |deriv H a / H a| ≤ D → (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      (∀ k : Fin 3, ∀ i j x,
        |deriv (fun t : ℝ ↦ g i j (a, x + t • levelRampSpatialDirection k)) 0| ≤ D) →
      ∀ {β : Fin 3 → Space → ℝ} {β₀ : Space → ℝ},
      (∀ j, Measurable (β j)) → Measurable β₀ →
      (∀ j x, |β j x| ≤ Dβ) → (∀ x, |β₀ x| ≤ Dβ) →
      ∀ {w v : Space → ℂ}, Measurable w →
      Integrable (fun ξ ↦ japaneseBracket ξ • w ξ) → Integrable v →
      MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume → MemLp v 2 volume →
      let u := 𝓕⁻ w
      let Q := levelMidpointHighCutoffSlice r H g lo hi a
      let err := levelRampSliceExpression A R a β β₀ (Q u) (Q (𝓕⁻ v))
        (levelMidpointHighCutoffTimeSlice r H g lo hi a u)
      MemLp err 2 volume ∧
        norm₂ err ≤ C / R * max (norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) (norm₂ v) := by
  obtain ⟨B, hB, hslice⟩ := exists_levelMidpoint_slice_bounds hlo hhi hc hD
  obtain ⟨N, hN, hθ⟩ := level_ramp_deriv_bounds
  let SD := ∑ j : Fin 3, (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖)
  have hSD : 0 ≤ SD := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C := (2 * N * (2 + Dβ * SD + Dβ) + N) * B
  have hBp : 0 ≤ B := zero_le_one.trans hB
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro r A R a H g hR hH hHp hg hell hlog hg₀ hg₁ hgS β β₀ hβ hβ₀ hβB hβ₀B
    w v hw hw₁ hv₁ hw₂ hv₂ u Q err
  let M := max (norm₂ (fun ξ ↦ japaneseBracket ξ • w ξ)) (norm₂ v)
  obtain ⟨_, huC, hu, huN, _⟩ := inverse_fourier_first_order hw hw₁ hw₂ (0 : Space)
  obtain ⟨hv, hvN⟩ := inverse_memLp_and_lpNorm_eq hv₁ hv₂
  have hvC : Continuous (𝓕⁻ v) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hv₁)]
    exact (Real.Lp.fourierTransformInv _).continuous
  obtain ⟨hQ, hQN, hT, hTN⟩ :=
    hslice r H g hH hHp hg hell a hlog hg₀ hg₁ huC.measurable hu
  obtain ⟨hV, hVN, _, _⟩ :=
    hslice r H g hH hHp hg hell a hlog hg₀ hg₁ hvC.measurable hv
  have hQGrad (j : Fin 3) :
      let q := fun x ↦ deriv (fun t : ℝ ↦ Q u (x + t • levelRampSpatialDirection j)) 0
      MemLp q 2 volume ∧ norm₂ q ≤ (1 + 2 * Real.pi * ‖levelRampSpatialDirection j‖) * (B * M) := by
    let e := levelRampSpatialDirection j
    let G := fun i j (z : ST) ↦ g i j (a, z.2 + z.1 • e)
    let u' := 𝓕⁻ (fun ξ ↦ VectorFourier.fourierSMulRight (-innerSL ℝ) w ξ e)
    obtain ⟨_, _, _, _, hu'C, hu', hu'N, ⟨J, _, huB, hu'B⟩, hdu⟩ :=
      inverse_fourier_first_order hw hw₁ hw₂ e
    have hG (i j : Fin 3) : ContDiff ℝ ∞ (G i j) :=
      (hg i j).comp (contDiff_const.prodMk (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
    have hGE (z : ST) (ξ : Space) : c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, G i j z * ξ i * ξ j :=
      hell (a, z.2 + z.1 • e) ξ
    obtain ⟨hQ', hQ'N, _, _⟩ := hslice r (fun _ ↦ H a) G contDiff_const (fun _ ↦ hHp a)
      hG hGE 0 (by simp [hD]) (fun i j x ↦ hg₀ i j (x + (0 : ℝ) • e)) (hgS j)
      hu'C.measurable hu'
    obtain ⟨_, _, hT', hT'N⟩ := hslice r (fun _ ↦ H a) G contDiff_const (fun _ ↦ hHp a)
      hG hGE 0 (by simp [hD]) (fun i j x ↦ hg₀ i j (x + (0 : ℝ) • e)) (hgS j)
      huC.measurable hu
    have heq : (fun x ↦ deriv (fun t : ℝ ↦ Q u (x + t • e)) 0) =
        levelMidpointHighCutoffSlice r (fun _ ↦ H a) G lo hi 0 u' +
        levelMidpointHighCutoffTimeSlice r (fun _ ↦ H a) G lo hi 0 u :=
      funext fun x ↦ (hasDerivAt_midpoint_slice_translate (r := r) (H := H) (hHp a) hg hc hD
        hell hlo hhi e hg₀ (hgS j) huC.measurable hu'C.measurable hdu huB hu'B x).deriv
    dsimp only
    rw [heq]
    refine ⟨hQ'.add hT', (lpNorm_add_le hQ' (by norm_num)).trans ?_⟩
    have hKN : 0 ≤ 2 * Real.pi * ‖e‖ := by positivity
    exact (add_le_add (hQ'N.trans (mul_le_mul_of_nonneg_left
        (hu'N.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hKN)) hBp))
      (hT'N.trans (mul_le_mul_of_nonneg_left (huN.trans (le_max_left _ _)) hBp))).trans_eq
      (by change B * ((2 * Real.pi * ‖e‖) * M) + B * M = _; ring)
  obtain ⟨hθ₁, hθ₂⟩ := hθ A R a (zero_lt_one.trans_le hR)
  obtain ⟨hm, hn⟩ := levelRampSliceExpression_bound_div_width hR hDβ hβ hβ₀ hβB hβ₀B
    hQ hV hT (hQN.trans (mul_le_mul_of_nonneg_left (huN.trans (le_max_left _ _)) hBp))
    (hVN.trans (mul_le_mul_of_nonneg_left (hvN.trans_le (le_max_right _ _)) hBp))
    (hTN.trans (mul_le_mul_of_nonneg_left (huN.trans (le_max_left _ _)) hBp))
    hQGrad hN.le hθ₁ hθ₂
  exact ⟨hm, hn.trans_eq (by change _ = C / R * M; unfold C SD; ring)⟩


private theorem high_input_pair_weight_bound {H L e : ℝ} {W : Space → ℝ}
    (hL : 0 < L) (he : 0 ≤ e) (hW : ∀ ξ, e ≤ (W ξ)⁻¹) {w v : Space → ℂ}
    (hw : MemLp (fun ξ ↦ ((L ^ (1 / 4 : ℝ))⁻¹ * (W ξ)⁻¹) •
      (japaneseBracket ξ • w ξ)) 2 volume)
    (hv : MemLp (fun ξ ↦ ((L ^ (1 / 4 : ℝ))⁻¹ * (W ξ)⁻¹ *
      min 1 (H * japaneseBracket ξ)) • v ξ) 2 volume) :
    let f := fun ξ ↦ ((L ^ (1 / 4 : ℝ))⁻¹ * (W ξ)⁻¹) • (japaneseBracket ξ • w ξ)
    let b := fun ξ ↦ ((L ^ (1 / 4 : ℝ))⁻¹ * (W ξ)⁻¹ * min 1 (H * japaneseBracket ξ)) • v ξ
    e * max (norm₂ (fun ξ ↦ japaneseBracket ξ • levelTimeHighInput H w ξ))
        (norm₂ (levelTimeHighInput H v)) ≤
      L ^ (1 / 4 : ℝ) * Real.sqrt (norm₂ f ^ 2 + norm₂ b ^ 2) := by
  intro f b
  have hwm : MemLp (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹ * 1) •
      (japaneseBracket ξ • w ξ)) 2 volume := by
    simpa only [Real.rpow_neg hL.le, mul_one] using hw
  have hvm : MemLp (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹ *
      min 1 (H * japaneseBracket ξ)) • v ξ) 2 volume := by
    simpa only [Real.rpow_neg hL.le] using hv
  have hwN : e * norm₂ (fun ξ ↦ japaneseBracket ξ • levelTimeHighInput H w ξ) ≤
      L ^ (1 / 4 : ℝ) * norm₂ f := by
    have h := norm_levelTimeHighInput_le_weighted (H := H) (L := L) (e := e) (W := W)
      (u := fun ξ ↦ japaneseBracket ξ • w ξ) (r := fun _ ↦ 1) hL he hW
      (fun _ _ ↦ rfl) hwm
    rw [lambda_levelTimeHighInput]
    simpa only [Real.rpow_neg hL.le, mul_one, f] using h
  have hvN : e * norm₂ (levelTimeHighInput H v) ≤ L ^ (1 / 4 : ℝ) * norm₂ b := by
    have h := norm_levelTimeHighInput_le_weighted (H := H) (L := L) (e := e) (W := W)
      (u := v) (r := fun ξ ↦ min 1 (H * japaneseBracket ξ))
      hL he hW (fun _ hξ ↦ min_eq_left hξ) hvm
    simpa only [Real.rpow_neg hL.le, b] using h
  have hf : norm₂ f ≤ Real.sqrt (norm₂ f ^ 2 + norm₂ b ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hb : norm₂ b ≤ Real.sqrt (norm₂ f ^ 2 + norm₂ b ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  rw [mul_max_of_nonneg _ _ he]
  exact max_le (hwN.trans (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hL.le _)))
    (hvN.trans (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hL.le _)))

/-- On the scheduled ramp, the actual high-input commutator costs
`C * L^(1/4) / sqrt (A i)` times the weighted displacement–velocity slice norm.
Both neighboring levels satisfy the same bound. The weight is compared on the
input, where the velocity multiplier is one, before applying the spatial operator. -/
theorem weighted_level_midpoint_ramp_high_input {lo hi c D Dβ : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A t K : ℕ → ℝ}, (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      ∀ (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      ∀ {i j : ℕ}, j = i ∨ j = i + 1 → 1 ≤ A i →
      ∀ {a : ℝ}, A i - Real.sqrt (A i) ≤ a → a ≤ A i →
      ∀ (γ : ℝ) {δ : ℝ}, 0 ≤ δ →
      ∀ {r Cb : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → H a < 1 →
      (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      |deriv H a / H a| ≤ D → (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D) →
      (∀ k : Fin 3, ∀ i j x,
        |deriv (fun t : ℝ ↦ g i j (a, x + t • levelRampSpatialDirection k)) 0| ≤ D) →
      ∀ {β : Fin 3 → Space → ℝ} {β₀ : Space → ℝ},
      (∀ j, Measurable (β j)) → Measurable β₀ →
      (∀ j x, |β j x| ≤ Dβ) → (∀ x, |β₀ x| ≤ Dβ) →
      ∀ {w v : Space → ℂ}, Measurable w →
      Integrable (fun ξ ↦ japaneseBracket ξ • w ξ) → Integrable v →
      MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume → MemLp v 2 volume →
      let J := sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hB a
      let Δ := fun k ↦ smoothStageIncrement A t δ k a
      MemLp (fun ξ ↦ annularTailPlus J K Δ (γ * a) Cb (H a) ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity J K Δ (γ * a) Cb (H a) ξ • v ξ) 2 volume →
      let X := annularTailX J K Δ (γ * a) Cb (H a) w v
      let L := Real.log (H a)⁻¹
      let err := levelMidpointRampHighInput r (A i) (Real.sqrt (A i)) a H g lo hi β β₀ w v
      let cost := Real.exp (-smoothLevel γ (δ / 32) A t j a) * norm₂ err
      MemLp err 2 volume ∧ cost ≤ C * L ^ (1 / 4 : ℝ) / Real.sqrt (A i) * X ∧
        cost ^ 2 ≤ C ^ 2 * L ^ (1 / 2 : ℝ) / A i * X ^ 2 := by
  obtain ⟨C, hC, hslice⟩ := exists_levelMidpoint_ramp_slice_bound hlo hhi hc hD hDβ
  refine ⟨C, hC, ?_⟩
  intro A t K ht hgap hB i j hj hA a ha₁ ha₂ γ δ hδ r Cb H g hH hHp hsmall
    hg hell hlog hg₀ hg₁ hgS β β₀ hβ hβ₀ hβB hβ₀B w v hw hw₁ hv₁ hw₂ hv₂
    J Δ hW₂ hV₂ X L err cost
  let e := Real.exp (-smoothLevel γ (δ / 32) A t j a)
  let W := fun ξ : Space ↦ thresholdWeightPlus J K Δ (γ * a) Cb (H a) (japaneseBracket ξ)
  let R := Real.sqrt (A i)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr hA
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hL : 0 < L := by
    dsimp only [L]
    rw [Real.log_inv]
    exact neg_pos.mpr (Real.log_neg (hHp a) hsmall)
  have hW (ξ : Space) : e ≤ (W ξ)⁻¹ :=
    exp_neg_level_le_inv_thresholdWeightPlus_on_ramp ht hgap hB hj ha₁ ha₂ γ hδ Cb (H a) _
  have hset := measurableSet_levelTimeHighInput (H a)
  let wh := levelTimeHighInput (H a) w
  let vh := levelTimeHighInput (H a) v
  let weightedWh := fun ξ ↦ japaneseBracket ξ • wh ξ
  have hWeightedWh : weightedWh = levelTimeHighInput (H a) (fun ξ ↦ japaneseBracket ξ • w ξ) :=
    lambda_levelTimeHighInput (H a) w
  have hweightedWhInt : Integrable weightedWh := hWeightedWh ▸ hw₁.indicator hset
  have hweightedWhMem : MemLp weightedWh 2 volume := hWeightedWh ▸ hw₂.indicator hset.nullMeasurableSet
  obtain ⟨hm, hn⟩ := hslice (r := r) (A := A i) (a := a) hR hH hHp hg hell hlog hg₀ hg₁ hgS
    hβ hβ₀ hβB hβ₀B (hw.indicator hset) hweightedWhInt (hv₁.indicator hset) hweightedWhMem
    (hv₂.indicator hset.nullMeasurableSet)
  have hmax : e * max (norm₂ weightedWh) (norm₂ vh) ≤ L ^ (1 / 4 : ℝ) * X :=
    high_input_pair_weight_bound (H := H a) (L := L) (e := e) (W := W) (w := w) (v := v)
      hL he hW hW₂ hV₂
  have hcost : cost ≤ C * L ^ (1 / 4 : ℝ) / R * X := by
    change e * norm₂ err ≤ _
    calc
      _ ≤ e * (C / R * max (norm₂ weightedWh) (norm₂ vh)) := mul_le_mul_of_nonneg_left hn he
      _ = C / R * (e * max (norm₂ weightedWh) (norm₂ vh)) := by ring
      _ ≤ C / R * (L ^ (1 / 4 : ℝ) * X) :=
        mul_le_mul_of_nonneg_left hmax (div_nonneg hC (zero_le_one.trans hR))
      _ = _ := by ring
  refine ⟨hm, hcost, (pow_le_pow_left₀ (mul_nonneg he lpNorm_nonneg) hcost 2).trans_eq ?_⟩
  have hpow : (L ^ (1 / 4 : ℝ)) ^ 2 = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  rw [mul_pow, div_pow, mul_pow, hpow, Real.sq_sqrt (zero_le_one.trans hA)]


/-- The high-input contribution vanishes on both plateaux of the ramp. -/
theorem levelMidpointRampHighInput_eq_zero_of_outside {r A R a lo hi : ℝ}
    (hR : 0 < R) (ha : a ≤ A - R ∨ A ≤ a) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (β : Fin 3 → Space → ℝ) (β₀ : Space → ℝ) (w v : Space → ℂ) :
    levelMidpointRampHighInput r A R a H g lo hi β β₀ w v = 0 := by
  obtain ⟨h₁, h₂⟩ := level_ramp_derivs_eq_zero hR ha
  funext x
  simp only [levelMidpointRampHighInput, levelRampSliceExpression, h₁, h₂,
    mul_zero, zero_smul, add_zero, Pi.zero_apply]

/-- The low and high spatial contributions sum to the actual expanded midpoint
ramp on the original pair. The split is taken at one time, after taking the
time derivative of the cutoff action. -/
theorem levelMidpointRampLowInput_add_highInput {r lo hi c D A R a : ℝ}
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D)
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlog : |deriv H a / H a| ≤ D) (hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
    (hg₁ : ∀ i j x, |deriv (fun b ↦ g i j (b, x)) a| ≤ D)
    (hgS : ∀ k : Fin 3, ∀ i j x,
      |deriv (fun t : ℝ ↦ g i j (a, x + t • levelRampSpatialDirection k)) 0| ≤ D)
    (β : Fin 3 → Space → ℝ) (β₀ : Space → ℝ) {w v : Space → ℂ} (hw : Measurable w)
    (hw₁ : Integrable (fun ξ ↦ japaneseBracket ξ • w ξ))
    (hw₂ : MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume) (hv : Integrable v) :
    let Q := levelMidpointHighCutoffSlice r H g lo hi a
    let T := levelMidpointHighCutoffTimeSlice r H g lo hi a
    levelMidpointRampLowInput r A R a H g lo hi β β₀ w v +
        levelMidpointRampHighInput r A R a H g lo hi β β₀ w v =
      levelRampSliceExpression A R a β β₀ (Q (𝓕⁻ w)) (Q (𝓕⁻ v)) (T (𝓕⁻ w)) := by
  intro Q T
  obtain ⟨C, hC, hdecay⟩ := exists_levelMidpoint_kernel_decay hlo hhi hc hD
  let k := levelMidpointLowKernel r H g lo hi
  let k' := levelMidpointTimeDerivative k
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi
  let B := fun x y : Space ↦ C * (H a ^ 3)⁻¹ *
    japaneseBracket ((H a)⁻¹ • (x - y)) ^ (-4 : ℤ)
  have hB (x : Space) : Integrable (B x) :=
    ((integrable_japaneseBracket_neg_four.comp_smul (inv_ne_zero (hHp a).ne')).comp_sub_left x).const_mul _
  have haction {p : ST × Space → ℝ} (hp : Continuous p)
      (hpB : ∀ x y, ‖p ((a, x), y)‖ ≤ B x y) {f : Space → ℂ} (hf : Integrable f) (x : Space) :
      Integrable (fun y ↦ (p ((a, x), y) : ℂ) * 𝓕⁻ (levelTimeLowInput (H a) f) y) ∧
      Integrable (fun y ↦ (p ((a, x), y) : ℂ) * 𝓕⁻ (levelTimeHighInput (H a) f) y) := by
    have hI {q : Space → ℂ} (hq : Integrable q) :
        Integrable (fun y ↦ (p ((a, x), y) : ℂ) * 𝓕⁻ q y) := by
      have hCont : Continuous (𝓕⁻ q) := by
        rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hq)]
        exact (Real.Lp.fourierTransformInv _).continuous
      have hpCont : Continuous (fun y ↦ (p ((a, x), y) : ℂ)) :=
        Complex.continuous_ofReal.comp (hp.comp (continuous_const.prodMk continuous_id))
      refine ((hB x).mul_const (∫ ξ, ‖q ξ‖)).mono'
        (hpCont.mul hCont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have hqB : ‖𝓕⁻ q y‖ ≤ ∫ ξ, ‖q ξ‖ := by
        rw [Real.fourierInv_eq]
        exact (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hpB x y) hqB (norm_nonneg _) ((norm_nonneg _).trans (hpB x y))
    exact ⟨hI (hf.indicator (measurableSet_lt
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const)),
      hI (hf.indicator (measurableSet_levelTimeHighInput _))⟩
  have hkernel := hdecay r H g hH hHp hg hell a hlog hg₀ hg₁
  have hlin {p : ST × Space → ℝ} (hp : Continuous p)
      (hpB : ∀ x y, ‖p ((a, x), y)‖ ≤ B x y) {f : Space → ℂ} (hf : Integrable f) (x : Space) :
      (∫ y, (p ((a, x), y) : ℂ) * 𝓕⁻ f y) =
        (∫ y, (p ((a, x), y) : ℂ) * 𝓕⁻ (levelTimeLowInput (H a) f) y) +
        ∫ y, (p ((a, x), y) : ℂ) * 𝓕⁻ (levelTimeHighInput (H a) f) y := by
    obtain ⟨hl, hh⟩ := haction hp hpB hf x
    rw [← integral_add hl hh]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      dsimp only
      rw [← mul_add, ← Pi.add_apply, inverse_fourier_levelTimeLowInput_add_highInput hf]
  have hQ {f : Space → ℂ} (hf : Integrable f) :
      Q (𝓕⁻ f) =
        Q (𝓕⁻ (levelTimeLowInput (H a) f)) + Q (𝓕⁻ (levelTimeHighInput (H a) f)) := by
    funext x
    dsimp only [Q, levelMidpointHighCutoffSlice, Pi.add_apply]
    rw [hlin hk.continuous (fun x y ↦ (hkernel x y).1) hf,
      ← congrFun (inverse_fourier_levelTimeLowInput_add_highInput hf) x]
    simp only [Pi.add_apply]
    abel
  obtain ⟨hwInt, _, _, _, _⟩ := inverse_fourier_first_order hw hw₁ hw₂ (0 : Space)
  have hT : T (𝓕⁻ w) =
      T (𝓕⁻ (levelTimeLowInput (H a) w)) + T (𝓕⁻ (levelTimeHighInput (H a) w)) := by
    funext x
    dsimp only [T, levelMidpointHighCutoffTimeSlice, Pi.add_apply]
    rw [hlin (contDiff_levelMidpointTimeDerivative hk).continuous
      (fun x y ↦ (hkernel x y).2) hwInt, neg_add]
  have hdir (j : Fin 3) (x : Space) :
      deriv (fun t : ℝ ↦ Q (𝓕⁻ w) (x + t • levelRampSpatialDirection j)) 0 =
        deriv (fun t : ℝ ↦ Q (𝓕⁻ (levelTimeLowInput (H a) w))
          (x + t • levelRampSpatialDirection j)) 0 +
        deriv (fun t : ℝ ↦ Q (𝓕⁻ (levelTimeHighInput (H a) w))
          (x + t • levelRampSpatialDirection j)) 0 := by
    let e := levelRampSpatialDirection j
    have hdiff {f : Space → ℂ} (hf : Measurable f)
        (hf₁ : Integrable (fun ξ ↦ japaneseBracket ξ • f ξ))
        (hf₂ : MemLp (fun ξ ↦ japaneseBracket ξ • f ξ) 2 volume) :
        DifferentiableAt ℝ (fun t : ℝ ↦ Q (𝓕⁻ f) (x + t • e)) 0 := by
      obtain ⟨_, hu, _, _, hu', _, _, ⟨M, _, h₀, h₁⟩, hd⟩ :=
        inverse_fourier_first_order hf hf₁ hf₂ e
      exact (hasDerivAt_midpoint_slice_translate (r := r) (H := H) (hHp a) hg hc hD
        hell hlo hhi e hg₀ (hgS j) hu.measurable hu'.measurable hd h₀ h₁ x).differentiableAt
    have hproj (E : Set Space) (hE : MeasurableSet E) :
        DifferentiableAt ℝ (fun t : ℝ ↦ Q (𝓕⁻ (E.indicator w)) (x + t • e)) 0 := by
      have heq : (fun ξ ↦ japaneseBracket ξ • E.indicator w ξ) =
          E.indicator (fun ξ ↦ japaneseBracket ξ • w ξ) := by
        funext ξ
        by_cases h : ξ ∈ E
        · simp only [indicator_of_mem h]
        · simp only [indicator_of_notMem h, smul_zero]
      exact hdiff (hw.indicator hE) (heq ▸ hw₁.indicator hE)
        (heq ▸ hw₂.indicator hE.nullMeasurableSet)
    have hl := hproj _ (measurableSet_lt
      (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const :
        MeasurableSet {ξ : Space | H a * japaneseBracket ξ < 1})
    have hh := hproj _ (measurableSet_levelTimeHighInput (H a))
    have hsum := deriv_fun_add hl hh
    rw [show (fun t : ℝ ↦ Q (𝓕⁻ w) (x + t • levelRampSpatialDirection j)) =
      (fun t : ℝ ↦ Q (𝓕⁻ (levelTimeLowInput (H a) w)) (x + t • e) +
        Q (𝓕⁻ (levelTimeHighInput (H a) w)) (x + t • e)) from
      congrArg (fun F : Space → ℂ ↦ fun t : ℝ ↦ F (x + t • e)) (hQ hwInt)]
    exact hsum
  change levelRampSliceExpression A R a β β₀
      (Q (𝓕⁻ (levelTimeLowInput (H a) w))) (Q (𝓕⁻ (levelTimeLowInput (H a) v)))
      (T (𝓕⁻ (levelTimeLowInput (H a) w))) +
    levelRampSliceExpression A R a β β₀
      (Q (𝓕⁻ (levelTimeHighInput (H a) w))) (Q (𝓕⁻ (levelTimeHighInput (H a) v)))
      (T (𝓕⁻ (levelTimeHighInput (H a) w))) = _
  funext x
  have hwQ := congrFun (hQ hwInt) x
  have hvQ := congrFun (hQ hv) x
  have hwT := congrFun hT x
  simp only [Pi.add_apply] at hwQ hvQ hwT
  simp only [Pi.add_apply, levelRampSliceExpression, hdir, hwQ, hvQ, hwT, smul_add,
    Finset.sum_add_distrib]
  abel

end NLW
