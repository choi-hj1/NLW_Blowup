module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.Analysis.Distribution.Sobolev

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sobolev inclusions in weighted Fourier coordinates

Each spatial Sobolev order has the same coordinate Hilbert space. Lowering the
order by a natural number multiplies the coordinates by a negative bracket power.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem bracket_neg_power_le_one (n : ℕ) (ξ : Space) :
    japaneseBracket ξ ^ (-(n : ℤ)) ≤ 1 := by
  rw [← zpow_zero (japaneseBracket ξ)]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket ξ) (by omega)

private theorem memLp_bracket_neg_power_smul (n : ℕ) (u : L²) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • u ξ) 2 volume := by
  apply (Lp.memLp u).norm.mono'
  · exact (lipschitzWith_japaneseBracket.continuous.zpow₀ _
      (fun ξ ↦ Or.inl (japaneseBracket_pos ξ).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable u)
  · exact Eventually.of_forall fun ξ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos ξ).le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (bracket_neg_power_le_one n ξ)

private noncomputable def backwardBesselLowerLinear (n : ℕ) : L² →ₗ[ℂ] L² where
  toFun u := (memLp_bracket_neg_power_smul n u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_bracket_neg_power_smul n (u + v)).coeFn_toLp,
      (memLp_bracket_neg_power_smul n u).coeFn_toLp,
      (memLp_bracket_neg_power_smul n v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_bracket_neg_power_smul n u).toLp _)
        ((memLp_bracket_neg_power_smul n v).toLp _)] with ξ hsum hu hv huv hadd
    simp only [hsum, hadd, huv, Pi.add_apply, smul_add, hu, hv]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_bracket_neg_power_smul n (c • u)).coeFn_toLp,
      (memLp_bracket_neg_power_smul n u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_bracket_neg_power_smul n u).toLp _)] with ξ hcu hu hc hsmul
    simp only [RingHom.id_apply, hcu, hc, hsmul, Pi.smul_apply, hu]
    exact smul_comm _ _ _

private theorem norm_backwardBesselLowerLinear_apply_le (n : ℕ) (u : L²) :
    ‖backwardBesselLowerLinear n u‖ ≤ ‖u‖ :=
  Lp.norm_le_norm_of_ae_le <| by
    filter_upwards [(memLp_bracket_neg_power_smul n u).coeFn_toLp] with ξ hξ
    change ‖(memLp_bracket_neg_power_smul n u).toLp _ ξ‖ ≤ ‖u ξ‖
    rw [hξ, norm_smul, Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos ξ).le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (bracket_neg_power_le_one n ξ)

/-- The inclusion from Sobolev order s to s - n in weighted Fourier coordinates. -/
noncomputable def backwardBesselLower (n : ℕ) : L² →L[ℂ] L² :=
  (backwardBesselLowerLinear n).mkContinuous 1 fun u ↦ by
    rw [one_mul]
    exact norm_backwardBesselLowerLinear_apply_le n u

/-- Lowering the order multiplies the coordinate representative by ⟨ξ⟩⁻ⁿ almost everywhere. -/
theorem backwardBesselLower_ae (n : ℕ) (u : L²) :
    backwardBesselLower n u =ᵐ[volume] fun ξ ↦ japaneseBracket ξ ^ (-(n : ℤ)) • u ξ :=
  (memLp_bracket_neg_power_smul n u).coeFn_toLp

/-- The coordinate inclusion has operator norm at most one. -/
theorem norm_backwardBesselLower_le (n : ℕ) : ‖backwardBesselLower n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The lowering symbol never vanishes, so the coordinate inclusion is injective. -/
theorem backwardBesselLower_injective (n : ℕ) : Function.Injective (backwardBesselLower n) := by
  intro u v huv
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae n u, backwardBesselLower_ae n v] with ξ hu hv
  rw [huv] at hu
  exact smul_right_injective ℂ (zpow_pos (japaneseBracket_pos ξ) (-(n : ℤ))).ne'
    (hu.symm.trans hv)

/-- Lowering by zero is the identity. -/
@[simp] theorem backwardBesselLower_zero :
    backwardBesselLower 0 = ContinuousLinearMap.id ℂ L² := by
  ext1 u
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae 0 u] with ξ hξ
  simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul, ContinuousLinearMap.id_apply] using hξ

/-- Successive losses add in the weighted Fourier coordinates. -/
theorem backwardBesselLower_comp (n m : ℕ) :
    (backwardBesselLower n).comp (backwardBesselLower m) = backwardBesselLower (n + m) := by
  ext1 u
  apply Lp.ext
  filter_upwards [backwardBesselLower_ae n (backwardBesselLower m u),
    backwardBesselLower_ae m u, backwardBesselLower_ae (n + m) u] with ξ hn hm hnm
  rw [ContinuousLinearMap.comp_apply, hn, hm, hnm, smul_smul,
    ← zpow_add₀ (japaneseBracket_pos ξ).ne', Nat.cast_add, neg_add]

private theorem bracket_zpow_eq_rpow (k : ℤ) (ξ : Space) :
    japaneseBracket ξ ^ k = (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) := by
  rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem complex_bracket_zpow_hasTemperateGrowth (k : ℤ) :
    (fun ξ : Space ↦ (↑(japaneseBracket ξ ^ k) : ℂ)).HasTemperateGrowth := by
  simp only [bracket_zpow_eq_rpow]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space ((k : ℝ) / 2))

/-- The range is dense because it contains every Schwartz profile. -/
theorem backwardBesselLower_denseRange (n : ℕ) : DenseRange (backwardBesselLower n) := by
  refine Dense.mono ?_ (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2)
    (μ := (volume : Measure Space)) (by norm_num))
  rintro _ ⟨φ, rfl⟩
  let g : 𝓢(Space, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (↑(japaneseBracket ξ ^ (n : ℤ)) : ℂ)) φ
  refine ⟨g.toLp 2 volume, Lp.ext ?_⟩
  change backwardBesselLower n (g.toLp 2 volume) =ᵐ[volume] φ.toLp 2 volume
  filter_upwards [backwardBesselLower_ae n (g.toLp 2 volume),
    g.coeFn_toLp (p := 2) (by norm_num) volume,
    φ.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hlow hg hφ
  rw [hlow, hφ, hg]
  change _ • SchwartzMap.smulLeftCLM ℂ _ φ ξ = φ ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (complex_bracket_zpow_hasTemperateGrowth (n : ℤ))]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← zpow_add₀ (japaneseBracket_pos ξ).ne', neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul]

private theorem toTemperedDistribution_backwardBesselLower (n : ℕ) (u : L²) :
    (backwardBesselLower n u : 𝓢'(Space, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ ↦ (↑(japaneseBracket ξ ^ (-(n : ℤ))) : ℂ)) (u : 𝓢'(Space, ℂ)) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply]
  apply integral_congr_ae
  filter_upwards [backwardBesselLower_ae n u] with ξ hξ
  rw [SchwartzMap.smulLeftCLM_apply_apply
    (complex_bracket_zpow_hasTemperateGrowth (-(n : ℤ))), hξ, Complex.real_smul]
  simp only [smul_eq_mul]
  ring

/-- Recover the physical distribution from the weighted Fourier coordinates at order s. -/
noncomputable def backwardBesselReconstruct (s : ℝ) (u : L²) : 𝓢'(Space, ℂ) :=
  TemperedDistribution.besselPotential Space ℂ (-s) (𝓕⁻ (u : 𝓢'(Space, ℂ)))

/-- Applying the order-s potential recovers the inverse Fourier transform of the coordinates. -/
theorem besselPotential_backwardBesselReconstruct (s : ℝ) (u : L²) :
    TemperedDistribution.besselPotential Space ℂ s (backwardBesselReconstruct s u) =
      (𝓕⁻ u : L²) := by
  rw [backwardBesselReconstruct, TemperedDistribution.besselPotential_besselPotential_apply,
    neg_add_cancel, TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
  exact Lp.fourierInv_toTemperedDistribution_eq u

/-- The reconstructed distribution is in the Sobolev space at its chart order. -/
theorem memSobolev_backwardBesselReconstruct (s : ℝ) (u : L²) :
    TemperedDistribution.MemSobolev s 2 (backwardBesselReconstruct s u) :=
  ⟨𝓕⁻ u, besselPotential_backwardBesselReconstruct s u⟩

/-- The coordinate lowering map represents the same physical distribution at order s - n. -/
theorem backwardBesselReconstruct_lower (s : ℝ) (n : ℕ) (u : L²) :
    backwardBesselReconstruct (s - (n : ℝ)) (backwardBesselLower n u) =
      backwardBesselReconstruct s u := by
  have hFourier : 𝓕⁻ (backwardBesselLower n u : 𝓢'(Space, ℂ)) =
      TemperedDistribution.besselPotential Space ℂ (-(n : ℝ)) (𝓕⁻ (u : 𝓢'(Space, ℂ))) := by
    rw [toTemperedDistribution_backwardBesselLower, TemperedDistribution.besselPotential,
      TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    simp only [bracket_zpow_eq_rpow, Int.cast_neg, Int.cast_natCast]
  have horder : -(n : ℝ) + -(s - (n : ℝ)) = -s := by ring
  rw [backwardBesselReconstruct, hFourier,
    TemperedDistribution.besselPotential_besselPotential_apply, horder, backwardBesselReconstruct]

/-- Distinct L² coordinates give distinct distributions at each Sobolev order. -/
theorem backwardBesselReconstruct_injective (s : ℝ) :
    Function.Injective (backwardBesselReconstruct s) := by
  intro u v huv
  have h := congrArg (TemperedDistribution.besselPotential Space ℂ s) huv
  rw [besselPotential_backwardBesselReconstruct, besselPotential_backwardBesselReconstruct] at h
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have hinv : (𝓕⁻ u : L²) = 𝓕⁻ v := hinj h
  simpa only [FourierTransform.fourier_fourierInv_eq] using
    congrArg (fun w : L² ↦ 𝓕 w) hinv

/-- Every Sobolev distribution at order s has weighted Fourier coordinates in L². -/
theorem memSobolev_iff_mem_range_backwardBesselReconstruct (s : ℝ) (f : 𝓢'(Space, ℂ)) :
    TemperedDistribution.MemSobolev s 2 f ↔ f ∈ Set.range (backwardBesselReconstruct s) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨𝓕 v, ?_⟩
    rw [backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq,
      FourierTransform.fourierInv_fourier_eq, ← hv,
      TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
      TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
  · rintro ⟨u, rfl⟩
    exact memSobolev_backwardBesselReconstruct s u

end NLW
