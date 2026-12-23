module

public import NLW.Scalar.LevelRampSpacetime
public import NLW.Scalar.LevelGrowingSupport

import all NLW.Scalar.LevelScheduleBadOutput
import NLW.Scalar.AnnularSeparation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! # Symbols for the scheduled midpoint ramp

The compact remainder is obtained by subtracting the symbol at a fixed exterior
point. Its inverse Fourier kernel has a common integrable envelope in the displacement.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space

private theorem inverse_kernel_of_compact_frequency
    {F : Set Space} (hF : IsCompact F) {q : Space → Space → ℂ}
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) (hs : ∀ x, tsupport (q x) ⊆ F)
    {L : ℝ}
    (hj : ∀ k ≤ 4, ∀ x ξ, ‖iteratedFDeriv ℝ k (q x) ξ‖ ≤ L) :
    (∃ G : Space → ℝ, Integrable G ∧ ∀ x y, ‖𝓕⁻ (q x) y‖ ≤ G y) ∧
      ∀ y, Continuous (fun x ↦ 𝓕⁻ (q x) y) := by
  let D := compactFourierDecayConstant 2 F * L
  refine ⟨⟨fun y ↦ D * japaneseBracket y ^ (-4 : ℤ),
      integrable_japaneseBracket_neg_four.const_mul D, ?_⟩, ?_⟩
  · intro x y
    rw [Real.fourierInv_eq_fourier_neg]
    have hqx : ContDiff ℝ ∞ (q x) := hq.comp (contDiff_const.prodMk contDiff_id)
    simpa only [D, japaneseBracket, norm_neg] using
      compact_fourier_bound hF hqx (hs x) (fun k hk ↦ hj k hk x) (-y)
  · intro y
    simp_rw [Real.fourierInv_eq']
    let phase := fun ξ : Space ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I)
    have hphase : Continuous phase := by unfold phase; fun_prop
    refine continuous_of_dominated
      (bound := F.indicator (fun _ ↦ L)) (fun x ↦ ?_) (fun x ↦ .of_forall fun ξ ↦ ?_)
      ((integrable_indicator_iff hF.measurableSet).2 (integrableOn_const hF.measure_ne_top))
      (.of_forall fun ξ ↦ by
        have hqξ : Continuous (fun x ↦ q x ξ) := hq.continuous.comp (continuous_id.prodMk continuous_const)
        exact (continuous_const (y := phase ξ)).smul hqξ)
    · exact (hphase.smul (hq.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · change ‖phase ξ • q x ξ‖ ≤ _
      rw [norm_smul, show ‖phase ξ‖ = 1 by simp [phase, Complex.norm_exp], one_mul]
      by_cases hξ : ξ ∈ F
      · rw [indicator_of_mem hξ]
        simpa only [norm_iteratedFDeriv_zero] using hj 0 (by decide) x ξ
      · rw [indicator_of_notMem hξ, image_eq_zero_of_notMem_tsupport (fun h ↦ hξ (hs x h)), norm_zero]

/-- The slice plateaus and raw symbol jets give the spatial and inverse-kernel data
for either member of the fixed-frequency time jet. -/
theorem level_ramp_low_input_symbol_data_of_slice_bounds
    {S : Set Space} (hS : IsCompact S) {H K C R E a κ : ℝ} {d : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 ≤ K) (hC : 0 < C) (hE : 0 ≤ E)
    (hd : 4 ≤ 2 * d) {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hfreq : LevelScaledFrequencyBounds (Metric.closedBall 0 R) H E a d p)
    (xExterior : Space) (hext : ∀ x ∉ S, ∀ ξ, p ((a, x), ξ) = p ((a, xExterior), ξ))
    (hlow : ∀ x ξ, H * japaneseBracket ξ < K / C → p ((a, x), ξ) = κ)
    (hhigh : ∀ x ξ, C * K < H * japaneseBracket ξ → p ((a, x), ξ) = 0)
    (hspace : ∀ k ≤ 2 * d, ∀ x ξ,
      ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤ E * H ^ (-(d : ℤ))) :
    LevelRampLowInputSymbolData S (Metric.closedBall 0 R) H K C (2 * E) a κ d p
      (fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)) := by
  obtain ⟨hfourier, hjet⟩ :=
    levelMidpointFourierData_of_levelScaledFrequencyBounds hS hd hH hH₁ hE hp hfreq xExterior hext
  obtain ⟨_, hq, hqs, hqj⟩ :=
    exterior_remainder_data hS hH hH₁ hE hd hp hfreq hext hspace
  have hs (x : Space) : tsupport (fun ξ ↦ (p ((a, x), ξ) : ℂ) - (p ((a, xExterior), ξ) : ℂ)) ⊆
      Metric.closedBall 0 (R / H) :=
    (tsupport_sub _ _).trans (union_subset (tsupport_physical_level_slice_subset hH hfreq x)
      (tsupport_physical_level_slice_subset hH hfreq xExterior))
  obtain ⟨hmajorant, hcontinuous⟩ := inverse_kernel_of_compact_frequency
    (isCompact_closedBall _ _) hq hs fun k hk x ξ ↦
      (hjet k (hk.trans hd) x ξ).trans
        (mul_le_of_le_one_right (mul_nonneg zero_le_two hE) (pow_le_one₀ hH.le hH₁))
  refine ⟨⟨?_, hq.continuous.measurable, ?_, hqs, ?_, hqj⟩,
    ⟨hfreq.support, fun k hk x ξ ↦ (hfreq.jet k hk x ξ).trans
      (le_mul_of_one_le_left hE one_le_two)⟩, hfourier, hmajorant, hcontinuous⟩
  · intro ξ hξ
    have hr : K / (2 * C) ≤ K / C :=
      div_le_div_of_nonneg_left hK hC (by linarith only [hC])
    exact sub_eq_zero.mpr (congrArg Complex.ofReal (hlow xExterior ξ (hξ.trans_le hr))).symm
  · intro ξ
    exact (hq.comp (contDiff_id.prodMk contDiff_const)).of_le (show ((2 * d : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
  · intro x ξ hξ
    have he : 2 * C / 2 = C := by ring
    change ¬ (K / (2 * C / 2) ≤ H * japaneseBracket ξ ∧
      H * japaneseBracket ξ ≤ (2 * C / 2) * K) at hξ
    rw [he] at hξ
    rcases not_and_or.mp hξ with hl | hu
    · simp only [hlow x ξ (lt_of_not_ge hl), hlow xExterior ξ (lt_of_not_ge hl), sub_self]
    · simp only [hhigh x ξ (lt_of_not_ge hu), hhigh xExterior ξ (lt_of_not_ge hu), sub_self]


private theorem affine_metric_zero (B₀ B₁ : LevelMetric) : B₀ + (0 : ℝ) • B₁ = B₀ :=
  (congrArg (fun q : LevelMetric ↦ B₀ + q) (zero_smul ℝ B₁)).trans (add_zero B₀)

private theorem affine_metric_deriv (B₀ B₁ : LevelMetric) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ B₀ + s • B₁) B₁ t := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const B₁).const_add B₀

private theorem affine_metric_jet (B₀ B₁ : LevelMetric) (j : Fin 3) :
    iteratedDeriv (j : ℕ) (fun s : ℝ ↦ B₀ + s • B₁) 0 =
      if j = 0 then B₀ else if j = 1 then B₁ else 0 := by
  have hd : deriv (fun s : ℝ ↦ B₀ + s • B₁) = fun _ ↦ B₁ :=
    funext fun t ↦ (affine_metric_deriv B₀ B₁ t).deriv
  fin_cases j
  · change B₀ + (0 : ℝ) • B₁ = B₀
    exact affine_metric_zero B₀ B₁
  · simpa only [id_eq, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, Fin.val_one,
      ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_true, iteratedDeriv_one]
      using congrFun hd 0
  · change iteratedDeriv 2 (fun s : ℝ ↦ B₀ + s • B₁) 0 = 0
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]

local notation "affineCutoff" => fun (l u : ℝ) (B₀ B₁ : LevelMetric) (ξ : Space) ↦
  deriv (fun t : ℝ ↦ levelLowCutoffSymbol l u (B₀ + t • B₁) ξ) 0

private theorem contDiff_affine_cutoff (l u : ℝ) (B₀ B₁ : LevelMetric) :
    ContDiff ℝ ∞ (affineCutoff l u B₀ B₁) := by
  have hform (ξ : Space) : affineCutoff l u B₀ B₁ ξ =
      deriv (levelLowProfile l u) (levelMetricSq B₀ ξ) * levelMetricSq B₁ ξ := by
    let L : LevelMetric →L[ℝ] ℝ := (innerSL ℝ ξ).comp (ContinuousLinearMap.apply ℝ Space ξ)
    have hL (B : LevelMetric) : L B = levelMetricSq B ξ := by
      simp only [L, levelMetricSq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    have hq := L.hasFDerivAt.comp_hasDerivAt 0 (affine_metric_deriv B₀ B₁ 0)
    have he : L (B₀ + (0 : ℝ) • B₁) = levelMetricSq B₀ ξ := by
      exact congrArg L (affine_metric_zero B₀ B₁)
    have hp := ((contDiff_levelLowProfile l u).differentiable (by simp) (levelMetricSq B₀ ξ)).hasDerivAt
    rw [← he] at hp
    simpa only [Function.comp_def, he, hL, levelLowCutoffSymbol, smul_eq_mul, mul_comm] using (hp.scomp 0 hq).deriv
  simp_rw [hform]
  have hprof := (contDiff_infty_iff_deriv.mp (contDiff_levelLowProfile l u)).2
  have hmetric (B : LevelMetric) : ContDiff ℝ ∞ (fun ξ ↦ levelMetricSq B ξ) :=
    contDiff_levelMetricSq.comp (contDiff_const.prodMk contDiff_id)
  exact (hprof.comp (hmetric B₀)).mul (hmetric B₁)

/-- All scaled-frequency derivatives of the linear response of a cutoff to a
metric perturbation are uniformly bounded on bounded metric first jets. -/
theorem exists_norm_iteratedFDeriv_affine_cutoff_le
    {l u c R D : ℝ} (hlu : l < u) (hc : 0 < c) (hR : 0 ≤ R) (hu : u ≤ c * R ^ 2)
    (hD : 1 ≤ D) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B₀ B₁ : LevelMetric), ‖B₀‖ ≤ D → ‖B₁‖ ≤ D →
      (∀ ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq B₀ ξ) →
      ∀ n ≤ 2 * d, ∀ ξ, ‖iteratedFDeriv ℝ n (affineCutoff l u B₀ B₁) ξ‖ ≤ C := by
  choose C hC hjet using fun n ↦
    exists_norm_mixed_levelLowPhysicalSymbol_le hlu hc hR hu hD 0 n (1 : Fin 3)
  let M := ∑ n ∈ Finset.range (2 * d + 1), C n
  refine ⟨M, Finset.sum_nonneg fun n _ ↦ hC n, ?_⟩
  intro B₀ B₁ h₀ h₁ hell n hn ξ
  let B := fun t : ℝ ↦ fun _ : Space ↦ B₀ + t • B₁
  let b := fun j : Fin 3 ↦ if j = 0 then B₀ else if j = 1 then B₁ else 0
  have hb (x : Space) : (fun j : Fin 3 ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) 0) = b :=
    funext (affine_metric_jet B₀ B₁)
  have hDb : ‖b‖ ≤ D := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hD)).2 fun j ↦ by
    unfold b
    split_ifs
    · exact h₀
    · exact h₁
    · rw [norm_zero]
      exact zero_le_one.trans hD
  have hs (t : ℝ) : levelSymbolScale 1 0 t = 1 := by simp [levelSymbolScale]
  have htime (x : Space) : ContDiff ℝ 2 (fun t ↦ B t x) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hB (x z : Space) : c * ‖z‖ ^ 2 ≤ levelMetricSq (B 0 x) z := by
    change c * ‖z‖ ^ 2 ≤ levelMetricSq (B₀ + (0 : ℝ) • B₁) z
    exact (affine_metric_zero B₀ B₁).symm ▸ hell z
  have hbe : (fun (x : Space) (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) 0) = fun _ ↦ b :=
    funext hb
  have hj := hjet n B 1 0 zero_lt_one htime hB (by rw [hbe]; exact contDiff_const)
    (by
      intro k _ x
      rw [hbe]
      simp only [hs, Real.sqrt_one, one_pow, div_one]
      by_cases hk : k = 0
      · subst k
        simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using hDb
      · rw [iteratedFDeriv_const_of_ne hk b, Pi.zero_apply, norm_zero]
        positivity)
  have he : (fun p : Space × Space ↦ iteratedDeriv ((1 : Fin 3) : ℕ)
      (fun t ↦ levelLowPhysicalSymbol l u 1 0 B t p.1 ((levelSymbolScale 1 0 0)⁻¹ • p.2)) 0) =
      fun p ↦ affineCutoff l u B₀ B₁ p.2 := by
    simp only [Fin.val_one, iteratedDeriv_one, levelLowPhysicalSymbol, hs, inv_one, one_smul, B]
  have hCM : C n ≤ M := Finset.single_le_sum (fun k _ ↦ hC k)
    (Finset.mem_range.mpr (by omega : n < 2 * d + 1))
  apply le_trans _ hCM
  apply norm_multilinear_le_of_unit _ (hC n)
  intro v hv
  let f := fun p : Space × Space ↦ affineCutoff l u B₀ B₁ p.2
  have hf : ContDiff ℝ ∞ f := (contDiff_affine_cutoff l u B₀ B₁).comp contDiff_snd
  have hm := hj 0 ξ (fun _ ↦ false) v hv
  rw [he] at hm
  change ‖iteratedFDeriv ℝ n (fun η ↦ f (0, η)) ξ v‖ ≤ C n
  rw [frequency_slice_jet hf n 0 ξ v]
  simpa only [f, hs, Real.sqrt_one, one_pow, div_one] using hm

/-- The scaled-frequency seminorms of a spatial derivative use only the
pointwise metric and its first derivative in that direction. -/
theorem exists_level_ramp_directional_frequency_bounds
    {lo hi c R D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hR : 0 ≤ R) (hRad : hi ^ 2 ≤ c * R ^ 2) (hD : 1 ≤ D) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (h δ a : ℝ), 0 < h →
      let H := sourceScheduleScale h δ
      let p := physicalLevelMetricComplement H g lo hi
      let B := levelScheduleMetric g a
      ContDiff ℝ ∞ B →
      (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B x) ξ) →
      (∀ x, ‖B x‖ ≤ D) →
      ∀ e : Space, (∀ x, ‖fderiv ℝ B x e‖ ≤ D) →
      let q := fun x ξ ↦ fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ)) x e
      (∀ x, ContDiff ℝ (2 * d : ℕ) (q x)) ∧
      (∀ x, tsupport (q x) ⊆ Metric.closedBall 0 R) ∧
      ∀ n ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ n (q x) ξ‖ ≤ C := by
  have hlu : lo ^ 2 < hi ^ 2 := pow_lt_pow_left₀ hhi hlo (by decide)
  obtain ⟨C, hC, hjet⟩ := exists_norm_iteratedFDeriv_affine_cutoff_le hlu hc hR hRad hD d
  refine ⟨C, hC, ?_⟩
  intro g h δ a hh H p B hB hell hB₀ e hB₁ q
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hs (x ξ : Space) : p ((a, x), (H a)⁻¹ • ξ) = levelLowCutoffSymbol (lo ^ 2) (hi ^ 2) (B x) ξ := by
    rw [show p = physicalLevelMetricComplement (sourceScheduleScale h δ) g lo hi from rfl,
      physicalLevelMetricComplement_eq_levelLowPhysicalSymbol, levelLowPhysicalSymbol]
    change levelLowCutoffSymbol _ _ _ (H a • ((H a)⁻¹ • ξ)) = _
    rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul]
  have hq (x ξ : Space) : q x ξ = (affineCutoff (lo ^ 2) (hi ^ 2) (B x) (fderiv ℝ B x e) ξ : ℂ) := by
    let F := fun M : LevelMetric ↦ levelLowCutoffSymbol (lo ^ 2) (hi ^ 2) M ξ
    have hF : DifferentiableAt ℝ F (B x) :=
      ((contDiff_levelLowCutoffSymbol _ _).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) _
    have hcomp := hF.hasFDerivAt.comp x ((hB.differentiable (by simp) x).hasFDerivAt)
    have he₀ := affine_metric_zero (B x) (fderiv ℝ B x e)
    have hd := (show HasFDerivAt F (fderiv ℝ F (B x)) (B x + (0 : ℝ) • fderiv ℝ B x e)
      from he₀.symm ▸ hF.hasFDerivAt).comp_hasDerivAt 0
      (show HasDerivAt (fun s : ℝ ↦ B x + s • fderiv ℝ B x e) (fderiv ℝ B x e) 0
        from affine_metric_deriv _ _ 0)
    change fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ)) x e = _
    simp_rw [hs]
    rw [show (fun y ↦ (levelLowCutoffSymbol (lo ^ 2) (hi ^ 2) (B y) ξ : ℂ)) =
      Complex.ofRealCLM ∘ F ∘ B from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp x hcomp).fderiv]
    simpa only [F, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_def] using
      congrArg Complex.ofReal hd.deriv.symm
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun n hn x ξ ↦ ?_⟩
  · rw [show q x = _ from funext (hq x)]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_affine_cutoff _ _ _ _)).of_le (show ((2 * d : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    by_contra hn
    have hz : R < ‖ξ‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hf (y : Space) : p ((a, y), (H a)⁻¹ • ξ) = 0 :=
      (hs y ξ).trans (levelLowCutoffSymbol_eq_zero hlu
        (hRad.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hz.le 2) hc.le).trans (hell y ξ))))
    apply hξ
    change fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ)) x e = 0
    simp [hf]
  · rw [show q x = _ from funext (hq x)]
    change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘
      affineCutoff (lo ^ 2) (hi ^ 2) (B x) (fderiv ℝ B x e)) ξ‖ ≤ C
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (contDiff_affine_cutoff _ _ _ _).contDiffAt (by simp)]
    exact hjet _ _ (hB₀ x) (hB₁ x) (hell x) n hn ξ


/-- A scaled metric transition maps strictly inside the ordinary weight annulus. -/
theorem level_ramp_transition_mem_weight_annulus
    {K width : ℕ → ℝ} {i : ℕ} {Cb M c H s : ℝ} {ξ : Space}
    (hK : 1 ≤ K i) (hw : 0 < width i)
    (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hCb : 100 * M ≤ Cb)
    (hl : c * ‖ξ‖ ^ 2 ≤ s) (hu : s ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (hk : Real.sqrt (H ^ 2 * s) ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
    H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10) := by
  obtain ⟨_, hkl, hlk⟩ := metric_bracket_comparison hH hH₁ hc hM hcM hl hu
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hCbp : 0 < Cb := (mul_pos (by norm_num) hMp).trans_le hCb
  have hKp : 0 < K i := zero_lt_one.trans_le hK
  refine (levelTransition_mem_annulus (Cb := Cb) (l := H * japaneseBracket ξ) hK hw ?_ hk).2
  intro h₁ h₂
  constructor
  · apply (div_lt_iff₀ hCbp).mpr
    have hp := mul_nonneg (show 0 ≤ Cb - 20 * M by linarith only [hCb, hM])
      (mul_nonneg hH.le (japaneseBracket_pos ξ).le)
    linarith only [mul_lt_mul_of_pos_left (h₁.trans_le hkl) (show 0 < (20 : ℝ) by norm_num), hp]
  · have hMK : 1 ≤ M * K i := one_le_mul_of_one_le_of_one_le hM hK
    have hMC := mul_nonneg (sub_nonneg.mpr hCb) hKp.le
    have hupper : 1 + M * (2 * K i) ≤ Cb * K i / 10 := by nlinarith only [hMC, hMK]
    have hstrict : 1 + M * Real.sqrt (H ^ 2 * s) < 1 + M * (2 * K i) :=
      by linarith only [mul_lt_mul_of_pos_left h₂ hMp]
    exact hlk.trans_lt (hstrict.trans_le hupper)

/-- Both ramp symbol records and the directional frequency seminorms are
uniform on a cutoff's own scaled-frequency ball. The exterior slices use
the same spatial point, with the velocity slice differentiated at fixed frequency. -/
theorem exists_level_ramp_symbol_data
    {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {i d : ℕ} {c Cb M Djet δ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K i) (hw : 0 < width i) (hd : 4 ≤ 2 * d)
    (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c) (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ j k, ContDiff ℝ ∞ (g j k))
        (h a : ℝ), 0 < h → sourceScheduleScale h δ a ≤ 1 →
        ∀ xExterior : Space,
        (∀ t x, x ∉ S → ∀ j k, g j k (t, x) = g j k (t, xExterior)) →
        let H := sourceScheduleScale h δ
        let B := levelScheduleMetric g
        let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
        (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
        (∀ x ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B a x) ξ) →
        (∀ x ξ, levelMetricSq (B a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) →
        ContDiff ℝ ∞ b →
        (∀ k ≤ 2 * d, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ Djet ^ k * Djet / Real.sqrt (H a) ^ k) →
        (∀ j x, ‖fderiv ℝ (B a) x (levelRampSpatialDirection j)‖ ≤ Djet) →
        let Sξ := levelScaledFrequencySet K width c i
        let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
          (levelTransitionHi K width i)
        let pDot := levelMidpointTimeDerivative p
        LevelRampLowInputSymbolData S Sξ (H a) (K i) Cb C a 1 d p
          (fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)) ∧
        LevelRampLowInputSymbolData S Sξ (H a) (K i) Cb C a 0 d pDot
          (fun ξ ↦ (pDot ((a, xExterior), ξ) : ℂ)) ∧
        (∀ j : Fin 3,
          let q := fun x ξ ↦ fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ)) x
            (levelRampSpatialDirection j)
          (∀ x, ContDiff ℝ (2 * d : ℕ) (q x)) ∧ (∀ x, tsupport (q x) ⊆ Sξ) ∧
          ∀ k ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ k (q x) ξ‖ ≤ C) := by
  let lo := levelTransitionLo K width i
  let hi := levelTransitionHi K width i
  let R := hi / Real.sqrt c
  have hKp := zero_lt_one.trans_le hK
  have hCbpos : 0 < Cb := (by positivity : 0 < 100 * M).trans_le hCb
  have hbds := levelTransition_bounds hKp hw
  have hlo : 0 ≤ lo := (half_pos hKp).le.trans hbds.1.le
  have hhi : lo < hi := hbds.2.1.trans hbds.2.2.1
  have hR : 0 ≤ R := div_nonneg (hlo.trans hhi.le) (Real.sqrt_nonneg _)
  have hRad : hi ^ 2 ≤ c * R ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  obtain ⟨E, hE, hjet⟩ :=
    exists_physical_level_schedule_jet_bounds hlo hhi hc hR hRad hDjet δ d
  obtain ⟨J, hJ, hgrad⟩ := exists_level_ramp_directional_frequency_bounds hlo hhi hc hR hRad hDjet d
  refine ⟨max (2 * E) J, hJ.trans (le_max_right _ _), ?_⟩
  intro g hg h a hh hsmall xExterior hext H B b htime hell hupp hb hmetric hfirst Sξ p pDot
  have hH : ContDiff ℝ ∞ H := schedule_scale_smooth h δ
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hCompare (x ξ : Space) :=
    metric_bracket_comparison (ξ := ξ) (s := ∑ k, ∑ l, g k l (a, x) * ξ k * ξ l)
      hHp hsmall hc hM hcM
      (by rw [← levelScheduleMetric_sq]; exact hell x ξ)
      (by rw [← levelScheduleMetric_sq]; exact hupp x ξ)
  have hrecords (v : Bool) :
      let P := scheduleSymbolJet p v
      LevelRampLowInputSymbolData S Sξ (H a) (K i) Cb (max (2 * E) J) a
        (if v then 0 else 1) d P (fun ξ ↦ (P ((a, xExterior), ξ) : ℂ)) := by
    intro P
    obtain ⟨hfreq, hspace⟩ := hjet g hg h a hh hsmall htime hell hb hmetric v
    obtain ⟨hl, hu⟩ := schedule_symbol_outside_annular hK hw hM hCb
      hH.continuous (fun j k ↦ (hg j k).continuous) hCompare v
    have hr := level_ramp_low_input_symbol_data_of_slice_bounds hS hHp hsmall hKp.le hCbpos hE hd
      (smooth_scheduleSymbolJet hp v) hfreq xExterior (actual_exterior_jet_eq hext v)
      (fun x ξ hξ ↦ hl x ξ (hξ.trans_le (div_le_div_of_nonneg_left hKp.le (half_pos hCbpos)
        (half_le_self hCbpos.le))))
      (fun x ξ hξ ↦ hu x ξ (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (half_le_self hCbpos.le) hKp.le) hξ))
      hspace
    refine ⟨⟨hr.spatial.profile_zero, hr.spatial.measurable, hr.spatial.smooth,
      hr.spatial.spatial_support, hr.spatial.frequency_support, ?_⟩, ⟨hr.frequency.support, ?_⟩,
      hr.fourier, hr.inverse_majorant, hr.inverse_continuous⟩
    · intro k hk x ξ
      exact (hr.spatial.derivative_bound k hk x ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hHp.le _))
    · intro k hk x ξ
      exact (hr.frequency.jet k hk x ξ).trans (le_max_left _ _)
  refine ⟨hrecords false, hrecords true, ?_⟩
  intro j
  have hb₀ (x : Space) : b x 0 = B a x := by
    change iteratedDeriv 0 (fun t ↦ B t x) a = B a x
    rw [iteratedDeriv_zero]
  have hB : ContDiff ℝ ∞ (B a) := by
    simpa only [Function.comp_def, hb₀] using (contDiff_apply ℝ (fun _ : Fin 3 ↦ LevelMetric) 0).comp hb
  have hB₀ (x : Space) : ‖B a x‖ ≤ Djet := by
    rw [← hb₀]
    apply ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hDjet)).1 ?_) 0
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul, div_one] using hmetric 0 (Nat.zero_le _) x
  obtain ⟨hs, hf, hj⟩ := hgrad g h δ a hh hB hell hB₀ (levelRampSpatialDirection j) (hfirst j)
  exact ⟨hs, hf, fun k hk x ξ ↦ (hj k hk x ξ).trans (le_max_right _ _)⟩


private theorem exists_norm_levelScheduleMetric_direction_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : Fin 3 → Fin 3 → ST → ℝ},
      (∀ j k, ContDiff ℝ ∞ (g j k)) → ∀ {a : ℝ} {x e : Space} {D : ℝ}, 0 ≤ D →
      (∀ j k, |deriv (fun t : ℝ ↦ g j k (a, x + t • e)) 0| ≤ D) →
      ‖fderiv ℝ (levelScheduleMetric g a) x e‖ ≤ C * D := by
  let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  refine ⟨‖L‖, L.opNorm_nonneg, ?_⟩
  intro g hg a x e D hD hcoeff
  let B := levelScheduleMetric g a
  let z : ℝ → Space := fun t ↦ x + t • e
  let v := fun j k ↦ deriv (fun t ↦ g j k (a, z t)) 0
  have hv : ‖v‖ ≤ D := (pi_norm_le_iff_of_nonneg hD).2 fun j ↦
    (pi_norm_le_iff_of_nonneg hD).2 fun k ↦ hcoeff j k
  have hz : ContDiff ℝ ∞ z := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hjet : HasDerivAt (fun t ↦ fun j k ↦ g j k (a, z t)) v 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    apply hasDerivAt_pi.mpr
    intro k
    exact (((hg j k).comp (contDiff_const.prodMk hz)).differentiable (by simp) 0).hasDerivAt
  have hB : ContDiff ℝ ∞ B := by
    change ContDiff ℝ ∞ (L ∘ fun y ↦ fun j k ↦ g j k (a, y))
    exact L.contDiff.comp (contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun k ↦
      (hg j k).comp (contDiff_const.prodMk contDiff_id))
  have hline : HasDerivAt z e 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hz₀ : z 0 = x := (congrArg (fun y : Space ↦ x + y) (zero_smul ℝ e)).trans (add_zero x)
  have h₁ : HasDerivAt (B ∘ z) (L v) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hjet
  have h₂ : HasDerivAt (B ∘ z) (fderiv ℝ B x e) 0 :=
    ((hB.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline hz₀.symm
  change ‖fderiv ℝ B x e‖ ≤ ‖L‖ * D
  rw [← h₂.deriv, h₁.deriv]
  exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv L.opNorm_nonneg)

/-- The integrated ramp estimate for a scheduled physical cutoff and either
neighboring weight. The kernel radius fits strictly inside the coercivity ball,
and both the radius and the bound are chosen before the activation times. -/
theorem weighted_level_midpoint_ramp_spacetime_of_metric_jets
    (i : ℕ) {S : Set Space} (hS : IsCompact S)
    {K width : ℕ → ℝ} {c Cb M Djet δ D Dβ radius outerRadius : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K i) (hwid : 0 < width i)
    (hsep : 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : 1 ≤ Djet) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) (hradius : radius < outerRadius) :
    ∃ r Cstage : ℝ, 0 < r ∧ radius + r < outerRadius ∧ 0 ≤ Cstage ∧
    ∀ {A t : ℕ → ℝ}, (∀ l, 1 ≤ A l) → (∀ l, 0 < t l) →
      (∀ l, A l + t l + 10 ≤ A (l + 1) - Real.sqrt (A (l + 1))) →
      ∀ (hstart : Tendsto (fun l ↦ A l - Real.sqrt (A l)) atTop atTop),
      ∀ {j : ℕ}, j = i ∨ j = i + 1 →
      ∀ {h γ a₀ b : ℝ} {T : Set ℝ} {x₀ xExterior : Space},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ → IsCompact T →
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ} {U : ST → ℂ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l) →
      (∀ t x, x ∉ S → ∀ k l, g k l (t, x) = g k l (t, xExterior)) →
      (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let H := sourceScheduleScale h δ
      let R := Real.sqrt (A i)
      let N := delayedLevelCount A hstart
      let E := Icc (A i - R) (A i)
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let Wt := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) Cb (H a) (W a) (Wt a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) Cb (H a) (fun ξ ↦ U (a, ξ))
      let F := smoothLevel γ (δ / 32) A t j
      let lo := levelTransitionLo K width i
      let hi := levelTransitionHi K width i
      let P := physicalLevelRampCommutator r (A i) R H g lo hi B V b w
      let G := fun z : ST ↦ Real.exp (-F z.1) • (P z : ℂ)
      (∀ a ∈ E, a₀ < a →
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ∈ E, a₀ < a →
        let metric := levelScheduleMetric g
        let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ metric s x) a
        (∀ x, ContDiff ℝ 2 (fun s ↦ metric s x)) ∧
        (∀ x ξ, levelMetricSq (metric a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
        ContDiff ℝ ∞ jet ∧
        (∀ k ≤ 2 * (i + 1 + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet ^ k * Djet / Real.sqrt (H a) ^ k)) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), a ∈ E →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ • Wt a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) → MemLp Y 2 (volume.restrict (Ioi a₀)) →
      tsupport P ⊆ T ×ˢ Metric.ball x₀ outerRadius ∧
      MemLp G 2 (sourceTailMeasure a₀) ∧
      lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a in E, Cstage * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) *
          (X a ^ 2 + Y a ^ 2) ∂volume.restrict (Ioi a₀) := by
  let r := (outerRadius - radius) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hradius)
  have hr' : radius + r < outerRadius := by dsimp only [r]; linarith only [hradius]
  have hCb₁ : 1 ≤ Cb := by linarith only [hCb, hM]
  have hKp := zero_lt_one.trans_le hK
  have ht := levelTransition_bounds hKp hwid
  have hlo := (half_pos hKp).le.trans ht.1.le
  have hhi := ht.2.1.trans ht.2.2.1
  obtain ⟨L, _, hmetric_direction⟩ := exists_norm_levelScheduleMetric_direction_le
  let D' := max Djet (L * D)
  have hDD' : Djet ≤ D' := le_max_left _ _
  obtain ⟨Mstage, hMstage, hsymbol⟩ := exists_level_ramp_symbol_data (δ := δ)
    hS hc hK hwid (by omega : 4 ≤ 2 * (i + 1 + 13)) hM hcM hCb (hDjet.trans hDD')
  obtain ⟨Cstage, hCstage, hestimate⟩ := weighted_level_midpoint_ramp_spacetime i hS
    (isCompact_levelScaledFrequencySet K width c i) hKp hCb₁ hsep hr hlo hhi hc hD hDβ hMstage
  refine ⟨r, Cstage, hr, hr', hCstage, ?_⟩
  intro A t hA htp hgap hstart j hj h γ a₀ b T x₀ xExterior hh hh₁ ha₀ hT
    g B V w U hg hell hext hB hV hw hwc hws H R N E J K' Δ W Wt X Y F lo hi P G
    hcoeff hmetric hweights hX hY
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hEll (a : ℝ) (x ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    exact hell (a, x) ξ
  obtain ⟨_, hsupport⟩ := physicalLevelRampCommutator_test (A := A i) (R := R) (b := b)
    hr hT (schedule_scale_smooth h δ) hHp hg hc hell hlo hhi hB hV hw hwc hws
  refine ⟨hsupport.trans (Set.prod_mono_right (Metric.closedBall_subset_ball hr')), ?_⟩
  apply hestimate hA htp hgap hstart hj hh hh₁ hδ ha₀ hT hg hell hB hV hw hwc hws
    hcoeff _ hweights hX hY
  intro a ha hlate
  have han : 0 ≤ a := ha₀.trans hlate.le
  have hsmall : H a ≤ 1 :=
    (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) han))).trans
      (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  obtain ⟨htime, hupp, hb, hjet⟩ := hmetric a ha hlate
  have hfirst (k : Fin 3) (x : Space) :
      ‖fderiv ℝ (levelScheduleMetric g a) x (levelRampSpatialDirection k)‖ ≤ D' :=
    (hmetric_direction hg hD (fun j l ↦ (hcoeff a ha hlate).2.2.2.1 k j l x)).trans
      (le_max_right _ _)
  have hjet' (k : ℕ) (hk : k ≤ 2 * (i + 1 + 13)) (x : Space) :
      ‖iteratedFDeriv ℝ k (fun x (l : Fin 3) ↦
        iteratedDeriv (l : ℕ) (fun s ↦ levelScheduleMetric g s x) a) x‖ ≤
        D' ^ k * D' / Real.sqrt (H a) ^ k :=
    (hjet k hk x).trans (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hDjet) hDD' _) hDD'
        (zero_le_one.trans hDjet) (pow_nonneg (zero_le_one.trans (hDjet.trans hDD')) _))
      (pow_nonneg (Real.sqrt_nonneg _) _))
  obtain ⟨hp, hpd, hgrad⟩ := hsymbol g hg h a hh hsmall xExterior hext htime
    (hEll a) hupp hb hjet' hfirst
  exact ⟨_, _, hp, hpd, hgrad⟩

end NLW
