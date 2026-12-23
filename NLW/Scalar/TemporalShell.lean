module

public import NLW.Statement
public import NLW.Scalar.BackwardBesselMap
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.WeakRegular
import NLW.Scalar.WeightedJointOutput
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.NormNum

/-! # Dyadic Fourier shells for temporal regularity

The shell maps act on weighted Fourier coordinates. Their outputs are spatial
L² classes represented by zero extension from the shell.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ST" => ℝ × Space

/-- The half-open dyadic band for the Japanese bracket. -/
@[expose] def temporalShell (k : ℕ) : Set Space :=
  {ξ | (2 : ℝ) ^ k ≤ japaneseBracket ξ ∧ japaneseBracket ξ < 2 ^ (k + 1)}

/-- Each dyadic shell is measurable. -/
theorem measurableSet_temporalShell (k : ℕ) : MeasurableSet (temporalShell k) :=
  (measurableSet_le measurable_const lipschitzWith_japaneseBracket.continuous.measurable).inter
    (measurableSet_lt lipschitzWith_japaneseBracket.continuous.measurable measurable_const)

/-- Different dyadic shells are disjoint, including at dyadic endpoints. -/
theorem pairwise_disjoint_temporalShell :
    Pairwise (fun k l ↦ Disjoint (temporalShell k) (temporalShell l)) := by
  have hlt (k l : ℕ) (hkl : k < l) :
      Disjoint (temporalShell k) (temporalShell l) := by
    refine Set.disjoint_left.mpr fun ξ hk hl ↦ hk.2.not_ge ?_
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hkl)).trans hl.1
  intro k l h
  rcases lt_or_gt_of_ne h with hkl | hlk
  · exact hlt k l hkl
  · exact (hlt l k hlk).symm

/-- The shells cover all frequencies because the bracket is at least one. -/
theorem iUnion_temporalShell : ⋃ k, temporalShell k = univ := by
  refine Set.eq_univ_of_forall fun ξ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_pow_near (one_le_japaneseBracket ξ) (by norm_num : (1 : ℝ) < 2)
  exact mem_iUnion.mpr ⟨k, hk⟩

section Mass

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {frequency : X → Space}

/-- The total squared mass splits over the shell partition pulled back by
the frequency map. This applies to both spatial and spacetime measures. -/
theorem lintegral_sq_eNorm_eq_tsum_temporalShell (hf : Measurable frequency) (u : X → ℂ) :
    (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) =
      ∑' k, ∫⁻ x in frequency ⁻¹' temporalShell k, ‖u x‖ₑ ^ 2 ∂μ := by
  have hcover : ⋃ k, frequency ⁻¹' temporalShell k = univ := by
    rw [← preimage_iUnion, iUnion_temporalShell, preimage_univ]
  have hdisj : Pairwise (fun k l ↦
      Disjoint (frequency ⁻¹' temporalShell k) (frequency ⁻¹' temporalShell l)) :=
    fun _ _ hkl ↦ (pairwise_disjoint_temporalShell hkl).preimage frequency
  conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hcover]
  exact lintegral_iUnion (fun k ↦ hf (measurableSet_temporalShell k)) hdisj _

private theorem eLpNorm_sq_eq_lintegral {u : X → ℂ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hu)

/-- The spatial or spacetime L² norm squared is the sum of the squares of its
restrictions, with frequency given by the identity or the second projection. -/
theorem lpNorm_sq_eq_tsum_temporalShell {u : X → ℂ} (hf : Measurable frequency)
    (hu : MemLp u 2 μ) :
    lpNorm u 2 μ ^ 2 =
      ∑' k, lpNorm u 2 (μ.restrict (frequency ⁻¹' temporalShell k)) ^ 2 := by
  have hpow {ν : Measure X} (h : MemLp u 2 ν) :
      lpNorm u 2 ν ^ 2 = (∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν).toReal := by
    rw [← eLpNorm_sq_eq_lintegral h.aestronglyMeasurable, ENNReal.toReal_pow, toReal_eLpNorm]
  rw [hpow hu, lintegral_sq_eNorm_eq_tsum_temporalShell hf, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun k ↦ (hpow (hu.restrict (frequency ⁻¹' temporalShell k))).symm
  · intro k
    have hk := hu.restrict (frequency ⁻¹' temporalShell k)
    rw [← eLpNorm_sq_eq_lintegral hk.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hk.eLpNorm_ne_top

/-- Zero extending each of the spatial or spacetime restrictions preserves its mass. -/
theorem lpNorm_sq_eq_tsum_indicator_temporalShell {u : X → ℂ} (hf : Measurable frequency)
    (hu : MemLp u 2 μ) :
    lpNorm u 2 μ ^ 2 =
      ∑' k, lpNorm ((frequency ⁻¹' temporalShell k).indicator u) 2 μ ^ 2 := by
  rw [lpNorm_sq_eq_tsum_temporalShell hf hu]
  refine tsum_congr fun k ↦ ?_
  simp only [← toReal_eLpNorm,
    eLpNorm_indicator_eq_eLpNorm_restrict (hf (measurableSet_temporalShell k)).nullMeasurableSet]

end Mass

/-- The recovering symbol from coordinates of order minus m. -/
@[expose] noncomputable def temporalShellSymbol (k m : ℕ) : Space → ℝ :=
  (temporalShell k).indicator (fun ξ ↦ japaneseBracket ξ ^ m)

/-- The recovering symbol is measurable even at the shell boundaries. -/
theorem measurable_temporalShellSymbol (k m : ℕ) : Measurable (temporalShellSymbol k m) :=
  (lipschitzWith_japaneseBracket.continuous.measurable.pow_const m).indicator
    (measurableSet_temporalShell k)

private theorem norm_temporalShellSymbol_le (k m : ℕ) (ξ : Space) :
    ‖temporalShellSymbol k m ξ‖ ≤ ((2 : ℝ) ^ (k + 1)) ^ m := by
  by_cases hξ : ξ ∈ temporalShell k
  · rw [temporalShellSymbol, indicator_of_mem hξ,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]
    exact pow_le_pow_left₀ (japaneseBracket_pos ξ).le hξ.2.le m
  · rw [temporalShellSymbol, indicator_of_notMem hξ, norm_zero]
    positivity

private theorem temporalShellSymbol_unweight (k m : ℕ) (ξ : Space) (u : ℂ) :
    temporalShellSymbol k m ξ • ((japaneseBracket ξ ^ m)⁻¹ • u) =
      (temporalShell k).indicator (fun _ ↦ u) ξ := by
  by_cases hξ : ξ ∈ temporalShell k
  · rw [temporalShellSymbol, indicator_of_mem hξ, indicator_of_mem hξ, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos ξ).ne'), one_smul]
  · rw [temporalShellSymbol, indicator_of_notMem hξ, indicator_of_notMem hξ, zero_smul]

private theorem memLp_temporalShellSymbol_smul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {frequency : X → Space} (hf : Measurable frequency)
    (k m : ℕ) {u : X → ℂ} (hu : MemLp u 2 μ) :
    MemLp (fun x ↦ temporalShellSymbol k m (frequency x) • u x) 2 μ := by
  let C : ℝ := ((2 : ℝ) ^ (k + 1)) ^ m
  refine (hu.const_smul C).of_le
    (((measurable_temporalShellSymbol k m).comp hf).aestronglyMeasurable.smul
      hu.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ C by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_temporalShellSymbol_le k m (frequency x)) (norm_nonneg _)

/-- Shell restriction recovers unweighted L² from a negative-order L² bound. -/
theorem memLp_indicator_temporalShell_of_weighted {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {frequency : X → Space} (hf : Measurable frequency)
    (k m : ℕ) {u : X → ℂ}
    (hu : MemLp (fun x ↦ (japaneseBracket (frequency x) ^ m)⁻¹ • u x) 2 μ) :
    MemLp ((frequency ⁻¹' temporalShell k).indicator u) 2 μ := by
  refine (memLp_temporalShellSymbol_smul hf k m hu).ae_eq (Eventually.of_forall fun x ↦ ?_)
  rw [temporalShellSymbol_unweight]
  by_cases h : frequency x ∈ temporalShell k
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ frequency ⁻¹' temporalShell k from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ frequency ⁻¹' temporalShell k from h)]

private theorem memLp_temporalShellCoordinate (k m : ℕ) (u : L²) :
    MemLp (fun ξ ↦ temporalShellSymbol k m ξ • u ξ) 2 volume :=
  memLp_temporalShellSymbol_smul measurable_id k m (Lp.memLp u)

private noncomputable def temporalShellLinear (k m : ℕ) : L² →ₗ[ℂ] L² where
  toFun u := (memLp_temporalShellCoordinate k m u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_temporalShellCoordinate k m (u + v)).coeFn_toLp,
      (memLp_temporalShellCoordinate k m u).coeFn_toLp,
      (memLp_temporalShellCoordinate k m v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((memLp_temporalShellCoordinate k m u).toLp _)
        ((memLp_temporalShellCoordinate k m v).toLp _)] with ξ hs hu hv huv hadd
    simp only [hs, hadd, huv, Pi.add_apply, smul_add, hu, hv]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_temporalShellCoordinate k m (c • u)).coeFn_toLp,
      (memLp_temporalShellCoordinate k m u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_temporalShellCoordinate k m u).toLp _)] with ξ hcu hu hc hs
    simp only [RingHom.id_apply, hcu, hc, hs, Pi.smul_apply, hu]
    exact smul_comm _ _ _

private theorem norm_temporalShellLinear_apply_le (k m : ℕ) (u : L²) :
    ‖temporalShellLinear k m u‖ ≤ ((2 : ℝ) ^ (k + 1)) ^ m * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_temporalShellCoordinate k m u).coeFn_toLp] with ξ hξ
  change ‖(memLp_temporalShellCoordinate k m u).toLp _ ξ‖ ≤ _
  rw [hξ, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_temporalShellSymbol_le k m ξ) (norm_nonneg _)

/-- Bounded complex-linear restriction from order minus m Fourier coordinates
to a spatial L² class on shell k, extended by zero. -/
noncomputable def temporalShellProjection (k m : ℕ) : L² →L[ℂ] L² :=
  (temporalShellLinear k m).mkContinuous _ (norm_temporalShellLinear_apply_le k m)

/-- The shell map acts by the recovering symbol on representatives. -/
theorem temporalShellProjection_ae (k m : ℕ) (u : L²) :
    temporalShellProjection k m u =ᵐ[volume] fun ξ ↦ temporalShellSymbol k m ξ • u ξ :=
  (memLp_temporalShellCoordinate k m u).coeFn_toLp

/-- The operator norm is bounded by the upper shell radius to the recovered order. -/
theorem norm_temporalShellProjection_le (k m : ℕ) :
    ‖temporalShellProjection k m‖ ≤ ((2 : ℝ) ^ (k + 1)) ^ m :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Weighted Fourier representatives are sent to their unweighted shell restrictions. -/
theorem temporalShellProjection_ae_indicator {k m : ℕ} {u : L²} {f : Space → ℂ}
    (hu : u =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ m)⁻¹ • f ξ) :
    temporalShellProjection k m u =ᵐ[volume] (temporalShell k).indicator f := by
  filter_upwards [temporalShellProjection_ae k m u, hu] with ξ hproj hξ
  rw [hproj, hξ, temporalShellSymbol_unweight]
  by_cases h : ξ ∈ temporalShell k
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

/-- Restriction in order zero is the sharp shell indicator. -/
theorem temporalShellProjection_zero_ae (k : ℕ) (u : L²) :
    temporalShellProjection k 0 u =ᵐ[volume] (temporalShell k).indicator u := by
  apply temporalShellProjection_ae_indicator
  exact Eventually.of_forall fun ξ ↦ by simp only [pow_zero, inv_one, one_smul]

/-- Restricting after lowering the Sobolev order gives the ordinary shell projection. -/
theorem temporalShellProjection_backwardBesselLower (k m : ℕ) (u : L²) :
    temporalShellProjection k m (backwardBesselLower m u) = temporalShellProjection k 0 u := by
  have hu : backwardBesselLower m u =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ m)⁻¹ • u ξ := by
    simpa only [zpow_neg, zpow_natCast] using backwardBesselLower_ae m u
  exact Lp.ext ((temporalShellProjection_ae_indicator hu).trans
    (temporalShellProjection_zero_ae k u).symm)

/-- The ordinary sharp projection is idempotent. -/
theorem temporalShellProjection_zero_idempotent (k : ℕ) (u : L²) :
    temporalShellProjection k 0 (temporalShellProjection k 0 u) = temporalShellProjection k 0 u := by
  apply Lp.ext
  filter_upwards [temporalShellProjection_zero_ae k (temporalShellProjection k 0 u),
    temporalShellProjection_zero_ae k u] with ξ hp hu
  by_cases hξ : ξ ∈ temporalShell k
  · rw [hp, indicator_of_mem hξ]
  · rw [hp, hu, indicator_of_notMem hξ, indicator_of_notMem hξ]

/-- Spatial L² mass is the sum of the squared norms of the sharp projections. -/
theorem norm_sq_eq_tsum_temporalShellProjection (u : L²) :
    ‖u‖ ^ 2 = ∑' k, ‖temporalShellProjection k 0 u‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_sq_eq_tsum_indicator_temporalShell measurable_id (Lp.memLp u)]
  refine tsum_congr fun k ↦ ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (temporalShellProjection_zero_ae k u), toReal_eLpNorm]
  rfl

private theorem memLp_jointSpatialSlice {μ : Measure ℝ} [SFinite μ]
    {f : ST → ℂ} (hf : MemLp f 2 (μ.prod volume)) :
    MemLp (jointSpatialSlice f) 2 μ ∧
      ∀ᵐ a ∂μ, jointSpatialSlice f a =ᵐ[volume] fun ξ ↦ f (a, ξ) := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[μ.prod volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  obtain ⟨hs, hn, _⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hgm (hf.ae_eq he)
  have hrep : ∀ᵐ a ∂μ, jointSpatialSlice f a =ᵐ[volume] fun ξ ↦ g (a, ξ) := by
    filter_upwards [hs, ae_ae_eq_curry_of_prod he] with a ha hea
    exact (jointSpatialSlice_ae (ha.ae_eq hea.symm)).trans hea
  have hmeas := aestronglyMeasurable_of_ae_fourier_slice (u := fun a ξ ↦ g (a, ξ))
    (by change Measurable g; exact hgm) hrep
  refine ⟨(memLp_norm_iff hmeas).mp (hn.ae_eq ?_), ?_⟩
  · filter_upwards [hrep] with a ha
    rw [← toReal_eLpNorm, Lp.norm_def, eLpNorm_congr_ae ha]
  · filter_upwards [hrep, ae_ae_eq_curry_of_prod he] with a ha hea
    exact ha.trans hea.symm

/-- Local weighted spacetime L² gives one shell-valued profile on the whole
half-line. It is L² on every bounded interval from the initial time and
represents the unweighted Fourier profile on the shell almost everywhere.
The order parameter covers the losses zero, one, and two in the weak equation. -/
theorem exists_temporalShell_profile {a₀ : ℝ} {f : ST → ℂ} (k m : ℕ)
    (hf : ∀ b : ℝ, MemLp (fun z ↦ (japaneseBracket z.2 ^ m)⁻¹ • f z) 2
      ((volume.restrict (Ioc a₀ b)).prod volume)) :
    ∃ F : ℝ → L², (∀ b : ℝ, MemLp F 2 (volume.restrict (Ioc a₀ b))) ∧
      ∀ᵐ a ∂volume.restrict (Ioi a₀), F a =ᵐ[volume]
        (temporalShell k).indicator (fun ξ ↦ f (a, ξ)) := by
  let g := (Prod.snd ⁻¹' temporalShell k : Set ST).indicator f
  have hlocal (b : ℝ) := memLp_jointSpatialSlice
    (memLp_indicator_temporalShell_of_weighted measurable_snd k m (hf b))
  refine ⟨jointSpatialSlice g, fun b ↦ (hlocal b).1, ?_⟩
  have hcover : (⋃ n : ℕ, Ioc a₀ (n : ℝ)) = Ioi a₀ := by
    ext a
    constructor
    · intro ha
      obtain ⟨n, hn⟩ := mem_iUnion.mp ha
      exact hn.1
    · intro ha
      obtain ⟨n, hn⟩ := exists_nat_ge a
      exact mem_iUnion.mpr ⟨n, ha, hn⟩
  rw [← hcover, ae_restrict_iUnion_iff]
  intro n
  refine (hlocal n).2.mono fun a ha ↦ ha.trans (Eventually.of_forall fun ξ ↦ ?_)
  change (Prod.snd ⁻¹' temporalShell k : Set ST).indicator f (a, ξ) =
    (temporalShell k).indicator (fun η ↦ f (a, η)) ξ
  by_cases h : ξ ∈ temporalShell k
  · rw [indicator_of_mem (show (a, ξ) ∈ Prod.snd ⁻¹' temporalShell k from h),
      indicator_of_mem h]
  · rw [indicator_of_notMem (show (a, ξ) ∉ Prod.snd ⁻¹' temporalShell k from h),
      indicator_of_notMem h]

end NLW

end
