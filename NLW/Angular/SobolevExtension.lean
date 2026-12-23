module

public import NLW.Angular.CommutatorEstimate

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.NormNum

/-! # Extension in weighted Fourier coordinates

The weighted Fourier image of the valid unweighted inputs is dense in the
coordinate space. A weighted bound therefore extends the action uniquely to
the full coordinate space at every integer input and output order.
-/

public section

open Filter MeasureTheory
open scoped ContDiff ENNReal FourierTransform Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The Fourier weight for the inhomogeneous Sobolev norm of integer order `s`. -/
@[expose] noncomputable def sobolevFourierWeight (s : ℤ) (ξ : Space) : ℝ :=
  Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s)

/-- The square-root and real-power formulas for the Sobolev Fourier weight agree. -/
theorem sobolevFourierWeight_eq_rpow (s : ℤ) (ξ : Space) :
    sobolevFourierWeight s ξ = (1 + ‖ξ‖ ^ 2) ^ ((s : ℝ) / 2) := by
  rw [sobolevFourierWeight, Real.sqrt_eq_rpow]
  simpa only [div_eq_mul_inv, one_mul] using
    (Real.rpow_intCast_mul (add_nonneg zero_le_one (sq_nonneg ‖ξ‖)) s (1 / 2)).symm

private theorem sobolevFourierWeight_pos (s : ℤ) (ξ : Space) :
    0 < sobolevFourierWeight s ξ :=
  Real.sqrt_pos.2 (zpow_pos (lt_add_of_pos_of_le zero_lt_one (sq_nonneg ‖ξ‖)) _)

private theorem continuous_sobolevFourierWeight (s : ℤ) :
    Continuous (sobolevFourierWeight s) :=
  Real.continuous_sqrt.comp
    ((continuous_const.add (continuous_norm.pow 2)).zpow₀ _ fun ξ : Space ↦
      Or.inl (ne_of_gt (lt_add_of_pos_of_le zero_lt_one (sq_nonneg ‖ξ‖))))

/-- The representative obtained by weighting the `L²` Fourier transform of an input. -/
@[expose] noncomputable def weightedFourier (s : ℤ) (v : L²) (ξ : Space) : ℂ :=
  sobolevFourierWeight s ξ • (𝓕 v) ξ

/-- Weighting the Fourier transform preserves addition almost everywhere. -/
theorem weightedFourier_add (s : ℤ) (v w : L²) :
    weightedFourier s (v + w) =ᵐ[volume] weightedFourier s v + weightedFourier s w := by
  change (fun ξ ↦ sobolevFourierWeight s ξ •
    Lp.fourierTransformₗᵢ Space ℂ (v + w) ξ) =ᵐ[volume] _
  rw [map_add]
  filter_upwards [Lp.coeFn_add (𝓕 v : L²) (𝓕 w : L²)] with ξ hξ
  change sobolevFourierWeight s ξ • (𝓕 v + 𝓕 w : L²) ξ = _
  simp only [weightedFourier, hξ, Pi.add_apply, smul_add]

/-- Weighting the Fourier transform commutes with complex scalar multiplication almost everywhere. -/
theorem weightedFourier_smul (s : ℤ) (c : ℂ) (v : L²) :
    weightedFourier s (c • v) =ᵐ[volume] c • weightedFourier s v := by
  change (fun ξ ↦ sobolevFourierWeight s ξ •
    Lp.fourierTransformₗᵢ Space ℂ (c • v) ξ) =ᵐ[volume] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕 v : L²)] with ξ hξ
  change sobolevFourierWeight s ξ • (c • 𝓕 v : L²) ξ = _
  simp only [weightedFourier, hξ, Pi.smul_apply, smul_comm (sobolevFourierWeight s ξ) c]

/-- Unweighted `L²` inputs whose weighted Fourier transforms also belong to `L²`. -/
@[expose] def weightedFourierDomain (s : ℤ) : Submodule ℂ L² where
  carrier := {v | MemLp (weightedFourier s v) 2 volume}
  zero_mem' := by
    change MemLp (weightedFourier s 0) 2 volume
    apply MemLp.zero.ae_eq
    change (0 : Space → ℂ) =ᵐ[volume]
      (fun ξ ↦ sobolevFourierWeight s ξ • Lp.fourierTransformₗᵢ Space ℂ 0 ξ)
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Space))]
      with ξ hξ
    rw [hξ, Pi.zero_apply, smul_zero]
  add_mem' hv hw := (MemLp.add hv hw).ae_eq (weightedFourier_add _ _ _).symm
  smul_mem' c _ hv := (MemLp.const_smul hv c).ae_eq (weightedFourier_smul _ _ _).symm

/-- Membership in the domain is finiteness of the weighted Fourier `L²` norm. -/
theorem mem_weightedFourierDomain_iff (s : ℤ) (v : L²) :
    v ∈ weightedFourierDomain s ↔ eLpNorm (weightedFourier s v) 2 volume < (∞ : ℝ≥0∞) := by
  change MemLp (weightedFourier s v) 2 volume ↔ _
  exact memLp_iff_eLpNorm_of_ne_zero (by norm_num)

/-- The weighted Fourier identification on the unweighted `L²` inputs in its domain. -/
noncomputable def weightedFourierCoord (s : ℤ) : weightedFourierDomain s →ₗ[ℂ] L² where
  toFun v := (show MemLp (weightedFourier s v) 2 volume from v.property).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [
      (show MemLp (weightedFourier s (v + w : weightedFourierDomain s)) 2 volume
        from (v + w).property).coeFn_toLp,
      Lp.coeFn_add (v.property.toLp _) (w.property.toLp _),
      (show MemLp (weightedFourier s v) 2 volume from v.property).coeFn_toLp,
      (show MemLp (weightedFourier s w) 2 volume from w.property).coeFn_toLp,
      weightedFourier_add s v w] with ξ h₁ h₂ h₃ h₄ h₅
    exact h₁.trans (h₅.trans ((congrArg₂ (· + ·) h₃ h₄).symm.trans h₂.symm))
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [
      (show MemLp (weightedFourier s (c • v : weightedFourierDomain s)) 2 volume
        from (c • v).property).coeFn_toLp,
      Lp.coeFn_smul c (v.property.toLp _),
      (show MemLp (weightedFourier s v) 2 volume from v.property).coeFn_toLp,
      weightedFourier_smul s c v] with ξ h₁ h₂ h₃ h₄
    exact h₁.trans (h₄.trans ((congrArg (c • ·) h₃).symm.trans h₂.symm))

/-- The coordinate map has the weighted Fourier transform as its almost-everywhere
representative. -/
theorem coeFn_weightedFourierCoord (s : ℤ) (v : weightedFourierDomain s) :
    ⇑(weightedFourierCoord s v) =ᵐ[volume] weightedFourier s v :=
  (show MemLp (weightedFourier s v) 2 volume from v.property).coeFn_toLp

/-- The norm in weighted Fourier coordinates is the finite weighted Fourier norm. -/
theorem norm_weightedFourierCoord (s : ℤ) (v : weightedFourierDomain s) :
    ‖weightedFourierCoord s v‖ = (eLpNorm (weightedFourier s v) 2 volume).toReal :=
  Lp.norm_toLp _ v.property

/-- The weighted Fourier identification is injective on its unweighted `L²` domain. -/
theorem weightedFourierCoord_injective (s : ℤ) :
    Function.Injective (weightedFourierCoord s) := by
  intro v w hvw
  apply Subtype.ext
  apply (Lp.fourierTransformₗᵢ Space ℂ).injective
  apply Lp.ext
  have h := (coeFn_weightedFourierCoord s v).symm.trans
    (hvw ▸ coeFn_weightedFourierCoord s w)
  filter_upwards [h] with ξ hξ
  change sobolevFourierWeight s ξ • (𝓕 (v : L²)) ξ =
    sobolevFourierWeight s ξ • (𝓕 (w : L²)) ξ at hξ
  change (𝓕 (v : L²)) ξ = (𝓕 (w : L²)) ξ
  have hinv := congrArg ((sobolevFourierWeight s ξ)⁻¹ • ·) hξ
  simpa only [smul_smul, inv_mul_cancel₀ (sobolevFourierWeight_pos s ξ).ne', one_smul] using hinv

/-- The graph's subspace of valid input coordinates, inside the full weighted `L²` model. -/
noncomputable abbrev weightedFourierRange (s : ℤ) : Submodule ℂ L² :=
  LinearMap.range (weightedFourierCoord s)

/-- A full-space coordinate comes from an unweighted `L²` input exactly when
removing the weight gives an `L²` Fourier transform. -/
theorem mem_weightedFourierRange_iff (s : ℤ) (f : L²) :
    f ∈ weightedFourierRange s ↔
      MemLp (fun ξ ↦ (sobolevFourierWeight s ξ)⁻¹ • f ξ) 2 volume := by
  constructor
  · rintro ⟨v, rfl⟩
    apply (Lp.memLp (𝓕 (v : L²) : L²)).ae_eq
    filter_upwards [coeFn_weightedFourierCoord s v] with ξ hξ
    rw [hξ, weightedFourier, smul_smul, inv_mul_cancel₀ (sobolevFourierWeight_pos s ξ).ne',
      one_smul]
  · intro hf
    let g := hf.toLp _
    let v := (Lp.fourierTransformₗᵢ Space ℂ).symm g
    have hv : weightedFourier s v =ᵐ[volume] ⇑f := by
      change (fun ξ ↦ sobolevFourierWeight s ξ •
        Lp.fourierTransformₗᵢ Space ℂ ((Lp.fourierTransformₗᵢ Space ℂ).symm g) ξ) =ᵐ[volume] _
      rw [LinearIsometryEquiv.apply_symm_apply]
      filter_upwards [hf.coeFn_toLp] with ξ hξ
      change sobolevFourierWeight s ξ • g ξ = f ξ
      rw [hξ, smul_smul, mul_inv_cancel₀ (sobolevFourierWeight_pos s ξ).ne', one_smul]
    have hvdom : v ∈ weightedFourierDomain s := (Lp.memLp f).ae_eq hv.symm
    exact ⟨⟨v, hvdom⟩, Lp.ext ((coeFn_weightedFourierCoord s ⟨v, hvdom⟩).trans hv)⟩

/-- The valid input coordinates are dense at every integer order. Frequency cutoffs
make the inverse weight bounded on the support of each approximant. -/
theorem denseRange_weightedFourierCoord (s : ℤ) :
    DenseRange (weightedFourierCoord s) := by
  intro f
  let χ : Space → ℝ := (Metric.ball (0 : Space) 1).indicator (fun _ ↦ 1)
  have hχ : Measurable χ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hχ₁ : ∀ᶠ ξ in 𝓝 (0 : Space), χ ξ = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Space) zero_lt_one] with ξ hξ
    exact Set.indicator_of_mem hξ _
  have hχle (ξ : Space) : ‖χ ξ‖ ≤ 1 := by
    by_cases hξ : ξ ∈ Metric.ball (0 : Space) 1
    · simp [χ, hξ]
    · simp [χ, hξ]
  let b : Space → ℂ := fun _ ↦ 1
  have hb : Measurable b := measurable_const
  have hble (ξ : Space) : ‖b ξ‖ ≤ 1 := by simp [b]
  have hf : mulCoefficientL2 b hb hble f = f := by
    apply Lp.ext
    filter_upwards [coeFn_mulCoefficientL2 b hb hble f] with ξ hξ
    simpa only [b, one_mul] using hξ
  have hlim := tendsto_mulCoefficientL2_spatialCutoff hχ hχle hχ₁ hb hble f
  rw [hf] at hlim
  apply mem_closure_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let q : Space → ℂ := fun ξ ↦ ((sobolevFourierWeight s ξ)⁻¹ : ℝ)
  have hq : Continuous q := Complex.continuous_ofReal.comp
    ((continuous_sobolevFourierWeight s).inv₀ fun ξ ↦ (sobolevFourierWeight_pos s ξ).ne')
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    hq.continuousOn
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Metric.mem_closedBall_self hRpos.le))
  have hqle (ξ : Space) : ‖spatialCutoff χ q R ξ‖ ≤ K := by
    by_cases hξ : R⁻¹ • ξ ∈ Metric.ball (0 : Space) 1
    · have hn : ‖ξ‖ < R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
          ← div_eq_inv_mul, div_lt_iff₀ hRpos, one_mul] at hξ
        exact hξ
      simpa only [spatialCutoff, χ, Set.indicator_of_mem hξ, one_smul] using
        hK ξ (mem_closedBall_zero_iff.mpr hn.le)
    · simpa only [spatialCutoff, χ, Set.indicator_of_notMem hξ, zero_smul, norm_zero] using hK₀
  let g := mulCoefficientL2 (spatialCutoff χ q R)
    (measurable_spatialCutoff hχ hq.measurable R) hqle f
  let fR := mulCoefficientL2 (spatialCutoff χ b R)
    (measurable_spatialCutoff hχ hb R) (norm_spatialCutoff_le hχle hble R) f
  change fR ∈ weightedFourierRange s
  rw [mem_weightedFourierRange_iff]
  apply (Lp.memLp g).ae_eq
  filter_upwards [coeFn_mulCoefficientL2 (spatialCutoff χ q R)
    (measurable_spatialCutoff hχ hq.measurable R) hqle f,
    coeFn_mulCoefficientL2 (spatialCutoff χ b R)
      (measurable_spatialCutoff hχ hb R) (norm_spatialCutoff_le hχle hble R) f] with ξ h₁ h₂
  rw [h₁, h₂]
  simp only [spatialCutoff, q, b, Complex.real_smul, mul_one]
  ac_rfl

/-- A linear operator satisfying a weighted Fourier estimate on its unweighted `L²`
domain has a unique bounded extension to the full weighted coordinate spaces. -/
theorem existsUnique_weightedFourier_extension (T : L² →ₗ[ℂ] L²) (s t : ℤ)
    {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ v : L², eLpNorm (weightedFourier t (T v)) 2 volume ≤
      ENNReal.ofReal B * eLpNorm (weightedFourier s v) 2 volume) :
    ∃! E : L² →L[ℂ] L², ‖E‖ ≤ B ∧ ∀ v : weightedFourierDomain s,
      ⇑(E (weightedFourierCoord s v)) =ᵐ[volume] weightedFourier t (T v) := by
  have hfin (v : weightedFourierDomain s) : T v ∈ weightedFourierDomain t := by
    rw [mem_weightedFourierDomain_iff]
    exact (hT v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.property.eLpNorm_lt_top)
  let F : weightedFourierDomain s →ₗ[ℂ] L² :=
    (weightedFourierCoord t).comp
      ((T.comp (weightedFourierDomain s).subtype).codRestrict (weightedFourierDomain t) hfin)
  have hF (v : weightedFourierDomain s) : ‖F v‖ ≤ B * ‖weightedFourierCoord s v‖ := by
    change ‖weightedFourierCoord t ⟨T v, hfin v⟩‖ ≤ _
    rw [norm_weightedFourierCoord, norm_weightedFourierCoord,
      ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.property.eLpNorm_ne_top) (hT v)
  let E := F.extendOfNorm (weightedFourierCoord s)
  have hdense := denseRange_weightedFourierCoord s
  have hE (v : weightedFourierDomain s) : E (weightedFourierCoord s v) = F v :=
    LinearMap.extendOfNorm_eq hdense ⟨B, hF⟩ v
  refine ⟨E, ⟨LinearMap.opNorm_extendOfNorm_le hdense hB hF, ?_⟩, ?_⟩
  · intro v
    rw [hE v]
    exact coeFn_weightedFourierCoord t ⟨T v, hfin v⟩
  · intro G hG
    apply DFunLike.coe_injective
    refine Continuous.ext_on hdense G.continuous E.continuous ?_
    rintro _ ⟨v, rfl⟩
    rw [hE v]
    exact Lp.ext ((hG.2 v).trans (coeFn_weightedFourierCoord t ⟨T v, hfin v⟩).symm)

/-- For `|u| ≤ 5` and `d ∈ {-2, 0}`, the bounded-coefficient multiplier commutator
extends from Sobolev order `u` to order `u - d + 1` in weighted Fourier coordinates.
The norm bound uses the same constant as the weighted Fourier estimate. -/
theorem exists_weightedFourier_coefficientCommutator_extension_of_order
    {u d : ℤ} (hu : |u| ≤ 5) (hd : d = -2 ∨ d = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {A a : Space → ℂ} (hA : ContDiff ℝ ∞ A) (ha : ContDiff ℝ ∞ a)
        {Ka C D : ℝ} (hKa : ∀ x, ‖a x‖ ≤ Ka) (hC : 0 ≤ C)
        (horder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
          C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((d : ℝ) - (j : ℝ)))
        (hD : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space, ‖iteratedFDeriv ℝ j a x‖ ≤ D),
      let hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
      let M := boundedFourierMultiplierL2 A hA.continuous.measurable
        (norm_symbol_le_of_order hd₀ hC horder)
      ∃! E : L² →L[ℂ] L², ‖E‖ ≤ K * C * D ∧ ∀ v : weightedFourierDomain u,
        ⇑(E (weightedFourierCoord u v)) =ᵐ[volume]
          weightedFourier (u - d + 1) (coefficientCommutatorL2 M a ha.continuous.measurable hKa v) := by
  obtain ⟨K, hK, hcomm⟩ := exists_weighted_fourier_eLpNorm_coefficientCommutatorL2_le_of_order hu hd
  refine ⟨K, hK, ?_⟩
  intro A a hA ha Ka C D hKa hC horder hD
  dsimp only
  have hd₀ : (d : ℝ) ≤ 0 := by rcases hd with rfl | rfl <;> norm_num
  let M := boundedFourierMultiplierL2 A hA.continuous.measurable
    (norm_symbol_le_of_order hd₀ hC horder)
  let P := mulCoefficientL2CLM a ha.continuous.measurable hKa
  let T := M.comp P - P.comp M
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 1 le_rfl (by norm_num) 0)
  exact existsUnique_weightedFourier_extension T.toLinearMap u (u - d + 1)
    (mul_nonneg (mul_nonneg hK hC) hD₀) (hcomm hA ha hKa hC horder hD)

end NLW
