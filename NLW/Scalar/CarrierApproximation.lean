module

public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Carrier approximation by spacetime Fourier cutoffs

The low-frequency part of an (H^1) carrier is an (H^{40}) test. Balancing its
test norm against the discarded (L^2) tail yields a rate for the reconstructed field.
-/

public section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The Fourier representative weighted for the inhomogeneous Sobolev norm of order `s`.
Membership in the Sobolev space requires this representative to belong to `L²`. -/
@[expose] noncomputable def carrierWeightedFourier (s : ℕ) (U : L²) (ξ : E) : ℂ :=
  (japaneseBracket ξ ^ s) • (𝓕 U) ξ

private theorem memLp_and_lpNorm_le_of_norm_le_mul {u v : E → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hv : MemLp v 2 volume)
    (hu : AEStronglyMeasurable u volume) (h : ∀ ξ, ‖u ξ‖ ≤ C * ‖v ξ‖) :
    MemLp u 2 volume ∧ lpNorm u 2 volume ≤ C * lpNorm v 2 volume := by
  have hd : MemLp (fun ξ => C * ‖v ξ‖) 2 volume := hv.norm.const_smul C
  refine ⟨hd.mono' hu (.of_forall h), (lpNorm_mono_real hd h).trans_eq ?_⟩
  rw [show (fun ξ => C * ‖v ξ‖) = C • (fun ξ => ‖v ξ‖) from rfl,
    lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hC, lpNorm_norm hv.aestronglyMeasurable]

/-- Cut off at Japanese bracket `σ⁻¹`. One derivative controls the discarded tail
with factor `σ` and the retained Sobolev norm of order 40 with factor `(σ⁻¹)^39`. -/
theorem exists_carrier_fourier_approximation (U : L²) {σ : ℝ} (hσ : 0 < σ)
    (hU : MemLp (carrierWeightedFourier 1 U) 2 volume) :
    ∃ V : L², MemLp (carrierWeightedFourier 40 V) 2 volume ∧
      ‖U - V‖ ≤ σ * lpNorm (carrierWeightedFourier 1 U) 2 volume ∧
      lpNorm (carrierWeightedFourier 40 V) 2 volume ≤
        (σ⁻¹)^39 * lpNorm (carrierWeightedFourier 1 U) 2 volume := by
  let S : Set E := {ξ | japaneseBracket ξ ≤ σ⁻¹}
  have hbr : Continuous (japaneseBracket : E → ℝ) := lipschitzWith_japaneseBracket.continuous
  have hS : MeasurableSet S := measurableSet_le hbr.measurable measurable_const
  let F := 𝓕 U
  let v : E → ℂ := S.indicator F
  have hv : MemLp v 2 volume := (Lp.memLp F).indicator hS.nullMeasurableSet
  let V : L² := 𝓕⁻ (hv.toLp v)
  have hFV : 𝓕 V = hv.toLp v := (Lp.fourierTransformₗᵢ E ℂ).apply_symm_apply _
  let tail : E → ℂ := fun ξ => F ξ - v ξ
  let weighted : E → ℂ := fun ξ => (japaneseBracket ξ ^ (40 : ℕ)) • v ξ
  have htail := memLp_and_lpNorm_le_of_norm_le_mul hσ.le hU
    ((Lp.memLp F).aestronglyMeasurable.sub hv.aestronglyMeasurable)
    (u := tail) (fun ξ => by
      have hb := (japaneseBracket_pos ξ).le
      by_cases hξ : ξ ∈ S
      · simp [tail, v, Set.indicator_of_mem hξ, mul_nonneg hσ.le (norm_nonneg _)]
      · have hξ' : σ⁻¹ ≤ japaneseBracket ξ := le_of_lt (lt_of_not_ge hξ)
        have hscale : 1 ≤ σ * japaneseBracket ξ := by
          simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hσ).mp hξ'
        simp only [tail, v, Set.indicator_of_notMem hξ, sub_zero, carrierWeightedFourier,
          pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) hscale)
  have hweighted := memLp_and_lpNorm_le_of_norm_le_mul
    (pow_nonneg (inv_nonneg.mpr hσ.le) 39) hU
    ((hbr.pow 40).measurable.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    (u := weighted) (fun ξ => by
      have hb := (japaneseBracket_pos ξ).le
      by_cases hξ : ξ ∈ S
      · have hp : japaneseBracket ξ ^ (39 : ℕ) ≤ (σ⁻¹)^39 :=
          pow_le_pow_left₀ hb hξ 39
        simp only [weighted, v, Set.indicator_of_mem hξ, carrierWeightedFourier,
          pow_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg (pow_nonneg hb _)]
        rw [show japaneseBracket ξ ^ (40 : ℕ) = japaneseBracket ξ ^ 39 * japaneseBracket ξ from
          pow_succ _ _ , mul_assoc]
        exact mul_le_mul_of_nonneg_right hp (mul_nonneg hb (norm_nonneg _))
      · simp only [weighted, v, Set.indicator_of_notMem hξ, smul_zero, norm_zero]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) _) (norm_nonneg _))
  have hweighted_eq : weighted =ᵐ[volume] carrierWeightedFourier 40 V := by
    filter_upwards [hv.coeFn_toLp] with ξ hξ
    simp only [weighted, carrierWeightedFourier, hFV, hξ]
  have htail_eq : (𝓕 (U - V) : L²) =ᵐ[volume] tail := by
    rw [show 𝓕 (U - V) = F - 𝓕 V from (Lp.fourierTransformₗᵢ E ℂ).map_sub U V, hFV]
    exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub hv.coeFn_toLp)
  refine ⟨V, hweighted.1.ae_eq hweighted_eq, ?_, ?_⟩
  · rw [← Lp.norm_fourier_eq (U - V), Lp.norm_def, eLpNorm_congr_ae htail_eq]
    exact htail.2
  · rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hweighted_eq]
    exact hweighted.2

/-- Reconstruct the squared norm from the cutoff test and the carrier error.
The uniform bound on the field is the bound in the adjoint-test normalization. -/
theorem norm_sq_le_carrier_approximation (g : L² →L[ℂ] L²) (w U : L²)
    {M W A P h ε σ : ℝ} (hσ : 0 < σ) (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hU : MemLp (carrierWeightedFourier 1 U) 2 volume)
    (hM : lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ M)
    (hw : ‖w‖ ≤ W) (hcarrier : ‖w - g U‖ ≤ A * h)
    (hprojection : ∀ V : L², MemLp (carrierWeightedFourier 40 V) 2 volume →
      ‖⟪w, g V⟫_ℂ‖ ≤ P * ε * lpNorm (carrierWeightedFourier 40 V) 2 volume) :
    ‖w‖ ^ 2 ≤ P * M * (ε * (σ⁻¹)^39) + W * (A * h + ‖g‖ * M * σ) := by
  obtain ⟨V, hV, htail, htest⟩ := exists_carrier_fourier_approximation U hσ hU
  have hres : ‖w - g V‖ ≤ A * h + ‖g‖ * M * σ := by
    calc
      ‖w - g V‖ = ‖(w - g U) + g (U - V)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖w - g U‖ + ‖g (U - V)‖ := norm_add_le _ _
      _ ≤ A * h + ‖g‖ * (σ * M) := add_le_add hcarrier
        ((g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (htail.trans (mul_le_mul_of_nonneg_left hM hσ.le)) (norm_nonneg _)))
      _ = _ := by ring
  have hpair := (hprojection V hV).trans (mul_le_mul_of_nonneg_left
    (htest.trans (mul_le_mul_of_nonneg_left hM (pow_nonneg (inv_nonneg.mpr hσ.le) _)))
    (mul_nonneg hP hε))
  calc
    ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ = ‖⟪w, g V⟫_ℂ + ⟪w, w - g V⟫_ℂ‖ := by rw [← inner_add_right, add_sub_cancel]
    _ ≤ ‖⟪w, g V⟫_ℂ‖ + ‖⟪w, w - g V⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (P * ε * ((σ⁻¹)^39 * M)) + W * (A * h + ‖g‖ * M * σ) :=
      add_le_add hpair ((norm_inner_le_norm _ _).trans
        (mul_le_mul hw hres (norm_nonneg _) ((norm_nonneg _).trans hw)))
    _ = _ := by ring

/-- At positive residual size the balanced scale is the fortieth root of that size. -/
theorem norm_sq_le_carrier_balanced (g : L² →L[ℂ] L²) (w U : L²)
    {M W A P h ε : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hU : MemLp (carrierWeightedFourier 1 U) 2 volume)
    (hM : lpNorm (carrierWeightedFourier 1 U) 2 volume ≤ M)
    (hw : ‖w‖ ≤ W) (hcarrier : ‖w - g U‖ ≤ A * h)
    (hprojection : ∀ V : L², MemLp (carrierWeightedFourier 40 V) 2 volume →
      ‖⟪w, g V⟫_ℂ‖ ≤ P * ε * lpNorm (carrierWeightedFourier 40 V) 2 volume) :
    ‖w‖ ^ 2 ≤ P * M * ε ^ (1 / 40 : ℝ) + W * (A * h + ‖g‖ * M * ε ^ (1 / 40 : ℝ)) := by
  let σ := ε ^ (1 / 40 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hε _
  have hσ40 : σ ^ (40 : ℕ) = ε := by
    dsimp only [σ]
    rw [← Real.rpow_mul_natCast hε.le]
    norm_num
  have hbalance : ε * (σ⁻¹)^39 = σ := by
    rw [← hσ40, pow_succ σ 39, inv_pow]
    field_simp
  simpa only [hbalance, σ] using
    norm_sq_le_carrier_approximation g w U hσ hP hε.le hU hM hw hcarrier hprojection

/-- Uniform carrier reconstruction and Sobolev projection bounds force the fields
to tend to zero along any sequence with vanishing residual and scale. -/
theorem tendsto_norm_zero_of_carrier_projection
    (g : ℕ → L² →L[ℂ] L²) (w U f : ℕ → L²) (h : ℕ → ℝ)
    {G M W A P : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hP : 0 ≤ P)
    (hh₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hf : Tendsto (fun n => ‖f n‖) atTop (𝓝 0))
    (hU : ∀ n, MemLp (carrierWeightedFourier 1 (U n)) 2 volume)
    (hM : ∀ n, lpNorm (carrierWeightedFourier 1 (U n)) 2 volume ≤ M)
    (hw : ∀ n, ‖w n‖ ≤ W) (hcarrier : ∀ n, ‖w n - g n (U n)‖ ≤ A * h n)
    (hprojection : ∀ n (V : L²), MemLp (carrierWeightedFourier 40 V) 2 volume →
      ‖⟪w n, g n V⟫_ℂ‖ ≤ P * (‖f n‖ + h n) * lpNorm (carrierWeightedFourier 40 V) 2 volume) :
    Tendsto (fun n => ‖w n‖) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n => ‖f n‖ + h n + 1 / ((n : ℝ) + 1)
  let σ : ℕ → ℝ := fun n => ε n ^ (1 / 40 : ℝ)
  have hεpos (n : ℕ) : 0 < ε n :=
    add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (hh₀ n)) (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_add] using (hf.add hh).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have ht := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 40)).tendsto 0).comp hε
    rwa [Real.zero_rpow (by norm_num : (1 / 40 : ℝ) ≠ 0)] at ht
  let B : ℕ → ℝ := fun n => P * M * σ n + W * (A * h n + G * M * σ n)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hσ.const_mul (P * M)).add (((hh.const_mul A).add (hσ.const_mul (G * M))).const_mul W)
  have hsq (n : ℕ) : ‖w n‖ ^ 2 ≤ B n := by
    have hbound := norm_sq_le_carrier_balanced (g n) (w n) (U n)
      (hεpos n) hP (hU n) (hM n) (hw n) (hcarrier n) (fun V hV =>
        (hprojection n V hV).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
            (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))) hP) lpNorm_nonneg))
    have hM₀ := lpNorm_nonneg.trans (hM n)
    have hσ₀ : 0 ≤ σ n := Real.rpow_nonneg (hεpos n).le _
    have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG n) hM₀) hσ₀
    exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg)
      ((norm_nonneg _).trans (hw n))))
  have hsqrt : Tendsto (fun n => Real.sqrt (B n)) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at ht
    exact ht.comp hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
    (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (hsq n))

end NLW
