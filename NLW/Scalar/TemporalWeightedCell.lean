module

public import NLW.Scalar.TemporalCell
public import NLW.Scalar.TemporalCover
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frozen linear weights in the temporal cell estimate -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integrable_smul_of_memLp_on_Ioo {a : ℝ} {f : ℝ → E}
    (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b))) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi a) :
    Integrable (fun t ↦ ψ t • f t) := by
  obtain ⟨B, hB⟩ := hc.bddAbove
  let b := max a B + 1
  have hab : a < b := (le_max_left _ _).trans_lt (lt_add_one _)
  have hsub : tsupport ψ ⊆ Ioo a b :=
    fun t ht ↦ ⟨hs ht, (hB ht).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  let F := (Ioo a b).indicator f
  have hF : Integrable F :=
    (integrable_indicator_iff measurableSet_Ioo).2 ((hf b hab).integrable (by norm_num))
  convert hF.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hψ hc using 1
  funext t
  by_cases ht : t ∈ Ioo a b
  · rw [show F t = f t from indicator_of_mem ht _]
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hsub h)), zero_smul, zero_smul]

/-- A fixed continuous linear weight commutes with the Bochner integral against a compact
interior time test. Local square integrability is sufficient for the commutation. -/
theorem integral_smul_comp_clm_of_memLp_on_Ioo {a : ℝ} {f : ℝ → E}
    (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b))) (W : E →L[ℝ] E)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioi a) :
    (∫ t, ψ t • W (f t)) = W (∫ t, ψ t • f t) := by
  simpa only [map_smul] using
    W.integral_comp_comm (integrable_smul_of_memLp_on_Ioo hf hψ hc hs)

/-- Applying a time-independent continuous linear weight preserves the weak second time
equation on the open half-line. -/
theorem weak_second_Ioi_comp_clm {a : ℝ} {g h₁ h₂ : ℝ → E}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • g t) + (∫ t, deriv φ t • h₁ t) = ∫ t, φ t • h₂ t)
    (W : E →L[ℝ] E) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a) :
    (∫ t, deriv (deriv φ) t • W (g t)) + (∫ t, deriv φ t • W (h₁ t)) =
      ∫ t, φ t • W (h₂ t) := by
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hd₂ := (contDiff_infty_iff_deriv.mp hd).2
  have hds := tsupport_deriv_subset.trans hs
  rw [integral_smul_comp_clm_of_memLp_on_Ioo hg W hd₂.continuous hc.deriv.deriv
      (tsupport_deriv_subset.trans hds),
    integral_smul_comp_clm_of_memLp_on_Ioo hh₁ W hd.continuous hc.deriv hds,
    integral_smul_comp_clm_of_memLp_on_Ioo hh₂ W hφ.continuous hc hs,
    ← map_add, hsecond φ hφ hc hs]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem lintegral_enorm_sq_eq_ofReal_lpNorm_sq {μ : Measure ℝ} {f : ℝ → E}
    (hf : MemLp f 2 μ) :
    (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (lpNorm f 2 μ ^ 2) := by
  rw [ENNReal.ofReal_pow lpNorm_nonneg, ofReal_lpNorm hf]
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf.aestronglyMeasurable).symm

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem lintegral_enorm_sq_smul {μ : Measure ℝ} {f : ℝ → E}
    [NormedSpace ℝ E] (hf : MemLp f 2 μ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ t, ‖c • f t‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal ((c * lpNorm f 2 μ) ^ 2) := by
  have hnorm (t : ℝ) : ‖c • f t‖ₑ = ENNReal.ofReal c * ‖f t‖ₑ := by
    rw [← ofReal_norm (c • f t), norm_smul, Real.norm_of_nonneg hc,
      ENNReal.ofReal_mul hc, ofReal_norm]
  simp_rw [hnorm, mul_pow]
  rw [lintegral_const_mul'' _ (hf.aestronglyMeasurable.eNorm.pow_const _),
    lintegral_enorm_sq_eq_ofReal_lpNorm_sq hf, ENNReal.ofReal_mul (sq_nonneg c),
    ENNReal.ofReal_pow hc]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem weighted_sq_bound_of_lpNorm_cell {μ : Measure ℝ} {v g h₁ h₂ : ℝ → E}
    [NormedSpace ℝ E] {L c : ℝ} (hc : 0 ≤ c) (hlo : c ≤ L) (hhi : L ≤ 2 * c)
    (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (hh₁ : MemLp h₁ 2 μ) (hh₂ : MemLp h₂ 2 μ)
    (hcell : L * lpNorm v 2 μ ≤
      6 * (lpNorm g 2 μ + L * lpNorm h₁ 2 μ + L ^ 2 * lpNorm h₂ 2 μ)) :
    (∫⁻ t, ‖c • v t‖ₑ ^ (2 : ℕ) ∂μ) ≤
      108 * (∫⁻ t, ‖g t‖ₑ ^ (2 : ℕ) ∂μ) +
      432 * (∫⁻ t, ‖c • h₁ t‖ₑ ^ (2 : ℕ) ∂μ) +
      1728 * (∫⁻ t, ‖c ^ 2 • h₂ t‖ₑ ^ (2 : ℕ) ∂μ) := by
  let x := lpNorm g 2 μ
  let y := c * lpNorm h₁ 2 μ
  let z := c ^ 2 * lpNorm h₂ 2 μ
  have hL₁ : L * lpNorm h₁ 2 μ ≤ 2 * y := by
    simpa only [y, mul_assoc] using mul_le_mul_of_nonneg_right hhi (lpNorm_nonneg (f := h₁))
  have hL₂ : L ^ 2 * lpNorm h₂ 2 μ ≤ 4 * z := by
    have hs := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hc.trans hlo) hhi 2) (lpNorm_nonneg (f := h₂) (p := 2) (μ := μ))
    convert hs using 1
    dsimp only [z]
    ring
  have hle : c * lpNorm v 2 μ ≤ 6 * (x + 2 * y + 4 * z) := by
    have hv' := mul_le_mul_of_nonneg_right hlo (lpNorm_nonneg (f := v) (p := 2) (μ := μ))
    change L * lpNorm v 2 μ ≤ 6 * (x + L * lpNorm h₁ 2 μ + L ^ 2 * lpNorm h₂ 2 μ) at hcell
    linarith only [hv', hcell, hL₁, hL₂]
  have hsq : (c * lpNorm v 2 μ) ^ 2 ≤ 108 * x ^ 2 + 432 * y ^ 2 + 1728 * z ^ 2 := by
    have hle₂ := pow_le_pow_left₀ (mul_nonneg hc lpNorm_nonneg) hle 2
    nlinarith only [hle₂, sq_nonneg (x - 2 * y), sq_nonneg (x - 4 * z),
      sq_nonneg (2 * y - 4 * z)]
  rw [lintegral_enorm_sq_smul hv hc, lintegral_enorm_sq_eq_ofReal_lpNorm_sq hg,
    lintegral_enorm_sq_smul hh₁ hc, lintegral_enorm_sq_smul hh₂ (sq_nonneg c)]
  have h108 : ENNReal.ofReal (108 * x ^ 2) = 108 * ENNReal.ofReal (x ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 108)]
    norm_num
  have h432 : ENNReal.ofReal (432 * y ^ 2) = 432 * ENNReal.ofReal (y ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 432)]
    norm_num
  have h1728 : ENNReal.ofReal (1728 * z ^ 2) = 1728 * ENNReal.ofReal (z ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1728)]
    norm_num
  have hbound := ENNReal.ofReal_le_ofReal hsq
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), h108, h432, h1728] at hbound
  exact hbound

/-- A half-line weak second equation determines one derivative representative for all frozen
weights. After applying a fixed weight, the derivative has the weighted first weak identity
and is the almost-everywhere derivative of the weighted absolutely continuous representative.
On every scheduled cell, its squared integral at scale `M⁻¹` is bounded by the squared
integrals of the weighted data at scales `1`, `M⁻¹`, and `M⁻²`, respectively. -/
theorem exists_time_primitive_with_weighted_source_cell_estimate {a : ℝ} {g h₁ h₂ : ℝ → E}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv (deriv φ) t • g t) + (∫ t, deriv φ t • h₁ t) = ∫ t, φ t • h₂ t) :
    ∃ C : E, ∃ G : ℝ → E,
      let v : ℝ → E := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
      G =ᵐ[volume.restrict (Ioi a)] g ∧
      ∀ W : E →L[ℝ] E,
        (∀ b, a < b → MemLp (fun t ↦ W (v t)) 2 (volume.restrict (Ioo a b))) ∧
        (∀ t, a ≤ t →
          W (v t) = W (h₁ t) + (∫ x in a..t, W (h₂ x)) + W C) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ t, deriv φ t • W (g t)) = -(∫ t, φ t • W (v t))) ∧
        (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval (fun t ↦ W (G t)) l r) ∧
        (∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt (fun x ↦ W (G x)) (W (v t)) t) ∧
        ∀ {h δ : ℝ}, 0 < h → ∀ (m k : ℕ) (j : Fin (sourceCellCount h δ a m k)),
          let M := sourceCellFrequency h δ a m k
          let J := sourceTimeCell h δ a m k j
          (∫⁻ t in J, ‖M⁻¹ • W (v t)‖ₑ ^ (2 : ℕ)) ≤
            108 * (∫⁻ t in J, ‖W (g t)‖ₑ ^ (2 : ℕ)) +
            432 * (∫⁻ t in J, ‖M⁻¹ • W (h₁ t)‖ₑ ^ (2 : ℕ)) +
            1728 * (∫⁻ t in J, ‖(M⁻¹) ^ 2 • W (h₂ t)‖ₑ ^ (2 : ℕ)) := by
  obtain ⟨C, G, hvlp, hweak, hrep, hinc, hac, hd⟩ :=
    exists_time_primitive_of_weak_second_Ici hg hh₁ hh₂ hsecond
  let v : ℝ → E := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
  refine ⟨C, G, hrep, fun W ↦ ?_⟩
  have hint {f : ℝ → E} (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b)))
      {l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r) : IntervalIntegrable f volume l r := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2
    have hi : IntegrableOn f (Ioo a (r + 1)) :=
      (hf (r + 1) ((hal.trans hlr).trans_lt (lt_add_one _))).integrable (by norm_num)
    exact hi.mono_set (fun _ ht ↦ ⟨hal.trans_lt ht.1, ht.2.trans_lt (lt_add_one _)⟩)
  refine ⟨fun b hb ↦ (hvlp b hb).continuousLinearMap_comp W, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change W (h₁ t + (∫ x in a..t, h₂ x) + C) = _
    rw [map_add, map_add, W.intervalIntegral_comp_comm (hint hh₂ le_rfl ht)]
  · intro φ hφ hc hs
    have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
    rw [integral_smul_comp_clm_of_memLp_on_Ioo hg W hdφ.continuous hc.deriv
        (tsupport_deriv_subset.trans hs),
      integral_smul_comp_clm_of_memLp_on_Ioo hvlp W hφ.continuous hc hs,
      hweak φ hφ hc hs, map_neg]
  · exact fun l r hl hr ↦ W.lipschitzWith.comp_absolutelyContinuousOnInterval (hac l r hl hr)
  · exact hd.mono fun t ht ↦ HasFDerivAt.comp_hasDerivAt t W.hasFDerivAt ht
  · intro h δ hh m k j
    let M := sourceCellFrequency h δ a m k
    let l := sourceCellNode h δ a m k j
    let r := sourceCellNode h δ a m k (j.val + 1)
    let μ := volume.restrict (Ioc l r)
    have hM : 0 < M := by
      change 0 < (2 : ℝ) ^ k + (sourceScheduleScale h δ (sourceTimeNode h δ a m))⁻¹
      unfold sourceScheduleScale
      positivity
    have hbounds := sourceCellLength_bounds (a := a) (δ := δ) hh m k
    have hlen : r - l = sourceCellLength h δ a m k :=
      sourceCellNode_succ_sub h δ a m k j
    have hlo : M⁻¹ ≤ r - l := hlen.symm ▸ hbounds.1
    have hhi : r - l ≤ 2 * M⁻¹ := hlen.symm ▸ hbounds.2
    have hlr : l ≤ r := sub_nonneg.mp ((inv_nonneg.mpr hM.le).trans hlo)
    have hal : a ≤ l := by
      have ham : a ≤ sourceTimeNode h δ a m := by
        rw [← sourceTimeNode_zero h δ a]
        exact (strictMono_sourceTimeNode hh).monotone (Nat.zero_le m)
      exact ham.trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg j.val) ((inv_nonneg.mpr hM.le).trans hbounds.1)))
    have hlocal {f : ℝ → E} (hf : ∀ b, a < b → MemLp f 2 (volume.restrict (Ioo a b))) :
        MemLp (fun t ↦ W (f t)) 2 μ :=
      ((hf (r + 1) ((hal.trans hlr).trans_lt (lt_add_one _))).mono_measure
        (Measure.restrict_mono (show Ioc l r ⊆ Ioo a (r + 1) from
          fun _ ht ↦ ⟨hal.trans_lt ht.1, ht.2.trans_lt (lt_add_one _)⟩) le_rfl)).continuousLinearMap_comp W
    have hwrep : (fun t ↦ W (G t)) =ᵐ[μ] fun t ↦ W (g t) := by
      have hμ : μ ≤ volume.restrict (Ioi a) :=
        Measure.restrict_mono (show Ioc l r ⊆ Ioi a from fun _ ht ↦ hal.trans_lt ht.1) le_rfl
      have heq : G =ᵐ[μ] g := ae_mono hμ hrep
      exact heq.mono fun _ ht ↦ congrArg W ht
    have hwv : (fun t ↦ W (v t)) =ᵐ[μ] fun t ↦
        W (h₁ t) + (∫ x in l..t, W (h₂ x)) + W ((∫ x in a..l, h₂ x) + C) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      change W (h₁ t + (∫ x in a..t, h₂ x) + C) = _
      rw [W.intervalIntegral_comp_comm (hint hh₂ hal ht.1.le), ← map_add, ← map_add]
      congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint hh₂ le_rfl hal)
        (hint hh₂ hal ht.1.le)]
      abel
    have hwinc (t : ℝ) (ht : t ∈ Icc l r) :
        W (G t) - W (G l) = ∫ x in l..t, W (v x) := by
      rw [W.intervalIntegral_comp_comm (hint (f := v) hvlp hal ht.1), ← map_sub,
        hinc l t hal (hal.trans ht.1)]
    obtain ⟨hv, hcell⟩ := memLp_and_sub_mul_lpNorm_le_of_time_increment hlr
      ((memLp_congr_ae hwrep).2 (hlocal hg)) (hlocal hh₁) (hlocal hh₂) hwv hwinc
    change (r - l) * lpNorm (fun t ↦ W (v t)) 2 μ ≤ _ at hcell
    rw [← toReal_eLpNorm (f := fun t ↦ W (G t)), eLpNorm_congr_ae hwrep, toReal_eLpNorm] at hcell
    exact weighted_sq_bound_of_lpNorm_cell (inv_nonneg.mpr hM.le) hlo hhi hv
      (hlocal hg) (hlocal hh₁) (hlocal hh₂) hcell

end NLW
