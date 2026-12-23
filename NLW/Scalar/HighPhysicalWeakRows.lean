module

public import NLW.Scalar.HighSignedWeakAssembly
public import NLW.Scalar.PositiveWeakSliceTransfer
public import NLW.Scalar.TemporalLocal
public import NLW.Scalar.AdjointLowRealization
public import NLW.Scalar.LowCarrierPhysicalEvolution

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.LevelTimeCutoff
import all NLW.Scalar.PositiveSchwartzDisplacement

import NLW.Scalar.HighCrossSchwartzKernels
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Weak time rows in negative Fourier coordinates

Compact time tests allow passage from physical slice identities to Bochner weak
rows. Negative spatial order controls the full order-one generator before
applying any upper Fourier cutoff.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology SchwartzMap InnerProductSpace

namespace NLW

local notation "FT" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "J" => japaneseBracket

/-- The full order-one Weyl action maps joint spatial L² to order-minus-one
coordinates, with the integrable second shift moment as a uniform bound. -/
theorem memLp_high_physical_order_one
    {τ : Measure ℝ} [SFinite τ] {μ : Measure Space} [SFinite μ]
    {q : ℝ → Space → Space → ℂ} {u : FT → ℂ} {W : Space → ℝ}
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hqb : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ, ∀ x, ‖q t z x‖ ≤ W z * J x)
    (hW : Integrable (fun z ↦ W z * (2 * J z) ^ (2 : ℕ)) μ)
    (hum : Measurable u) (hu : MemLp u 2 (τ.prod volume)) :
    let g := fun p : FT ↦ weylFourierOp μ (q p.1) (fun x ↦ u (p.1, x)) p.2
    MemLp (fun p ↦ (J p.2)⁻¹ • g p) 2 (τ.prod volume) ∧
      lpNorm (fun p ↦ (J p.2)⁻¹ • g p) 2 (τ.prod volume) ≤
        max 0 (∫ z, W z * (2 * J z) ^ (2 : ℕ) ∂μ) * lpNorm u 2 (τ.prod volume) := by
  intro g
  have h := memLp_timeWeylShiftIntegral (ν := μ) (τ := τ) 0 1 hqm hum
    (by simpa only [Real.rpow_one] using hqb)
    (by simpa only [zero_sub, abs_neg, abs_one, one_add_one_eq_two, Real.rpow_two] using hW)
    (le_max_left 0 (∫ z, W z * (2 * J z) ^ (2 : ℕ) ∂μ))
    (by simpa only [zero_sub, abs_neg, abs_one, one_add_one_eq_two, Real.rpow_two] using
      le_max_right 0 (∫ z, W z * (2 * J z) ^ (2 : ℕ) ∂μ))
    (by simpa only [spatialFourierWeight_zero] using hu)
  have he : spatialFourierWeight (-1) (timeWeylShiftIntegral μ
      (fun p ↦ q p.1 p.2.1 p.2.2) u) = fun p ↦ (J p.2)⁻¹ • g p := by
    funext p
    rw [spatialFourierWeight, Real.rpow_neg_one]
    rfl
  simpa only [spatialFourierWeight_zero, zero_sub, he] using h

/-- Applying the order-minus-one spatial weight preserves joint square
integrability of a forcing term. -/
theorem memLp_high_physical_weight {τ : Measure ℝ} {u : FT → ℂ}
    (hu : MemLp u 2 (τ.prod volume)) :
    MemLp (fun p : FT ↦ (J p.2)⁻¹ • u p) 2 (τ.prod volume) := by
  have he : spatialFourierWeight (-1) u = fun p ↦ (J p.2)⁻¹ • u p := by
    funext p
    rw [spatialFourierWeight, Real.rpow_neg_one]
  rw [← he]
  exact (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) hu).1

private theorem memLp_high_physical_separable {φ : ℝ → ℝ} {v : Space → ℂ}
    (hφ : MemLp φ 2 volume) (hv : MemLp v 2 volume) :
    MemLp (fun p : FT ↦ φ p.1 • v p.2) 2 (volume.prod volume) := by
  have hm := hφ.aestronglyMeasurable.comp_fst.smul hv.aestronglyMeasurable.comp_snd
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  change Integrable (fun p : FT ↦ ‖φ p.1 • v p.2‖ ^ 2) _
  simp_rw [norm_smul, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ).mul_prod
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)

/-- Transfer a slice calculation for the actual field to a Bochner weak
row. Fubini transfers the scalar pairings against fixed spatial L² vectors;
the derivative can be identified almost everywhere in the joint variables. -/
theorem high_physical_weak_time_row_of_slice_deriv
    {u f : FT → ℂ} {a b : ℝ}
    (hu : MemLp u 2 (volume.prod volume)) (hf : MemLp f 2 (volume.prod volume))
    (hd : ∀ x t, t ∈ Ioo a b → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hderiv : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioo a b → deriv (fun s ↦ u (s, x)) t = f (t, x)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
      (∫ t, deriv φ t • jointSpatialSlice u t) = -(∫ t, φ t • jointSpatialSlice f t) := by
  obtain ⟨hu₂, hur, _⟩ := memLp_jointSpatialSlice hu
  obtain ⟨hf₂, hfr, _⟩ := memLp_jointSpatialSlice hf
  apply high_signed_weak_time_row_of_dense_tests (D := (univ : Set L²)) dense_univ
    (hu₂.locallyIntegrable (by norm_num)) (hf₂.locallyIntegrable (by norm_num))
  intro φ hφ hφc hφs v _
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hφ₂ := hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hφc
  have hφ'₂ := hφ'.memLp_of_hasCompactSupport (μ := volume) (p := 2) hφc.deriv
  let A (p : FT) := (deriv φ p.1 • u p) * star (v p.2)
  let B (p : FT) := (φ p.1 • f p) * star (v p.2)
  have hAi : Integrable A (volume.prod volume) := by
    have hi := hu.integrable_mul (memLp_high_physical_separable hφ'₂ (Lp.memLp v).star)
    refine hi.congr (.of_forall fun p ↦ ?_)
    simp only [A, Pi.mul_apply, Pi.star_apply, Complex.real_smul]
    ring
  have hBi : Integrable B (volume.prod volume) := by
    have hi := hf.integrable_mul (memLp_high_physical_separable hφ₂ (Lp.memLp v).star)
    refine hi.congr (.of_forall fun p ↦ ?_)
    simp only [B, Pi.mul_apply, Pi.star_apply, Complex.real_smul]
    ring
  have hA : (∫ t, inner ℂ v (deriv φ t • jointSpatialSlice u t)) =
      ∫ p, A p ∂(volume.prod volume) := by
    rw [integral_prod A hAi]
    apply integral_congr_ae
    filter_upwards [hur] with t ht
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, Lp.coeFn_smul (deriv φ t) (jointSpatialSlice u t)] with x hx hs
    rw [RCLike.inner_apply', hs]
    change star (v x) * (deriv φ t • jointSpatialSlice u t x) = A (t, x)
    rw [hx, mul_comm]
  have hB : (∫ t, inner ℂ v (φ t • jointSpatialSlice f t)) =
      ∫ p, B p ∂(volume.prod volume) := by
    rw [integral_prod B hBi]
    apply integral_congr_ae
    filter_upwards [hfr] with t ht
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, Lp.coeFn_smul (φ t) (jointSpatialSlice f t)] with x hx hs
    rw [RCLike.inner_apply', hs]
    change star (v x) * (φ t • jointSpatialSlice f t x) = B (t, x)
    rw [hx, mul_comm]
  change (∫ t, inner ℂ v ((deriv φ t : ℝ) • jointSpatialSlice u t)) =
    -(∫ t, inner ℂ v ((φ t : ℝ) • jointSpatialSlice f t))
  rw [hA, hB, ← add_eq_zero_iff_eq_neg, ← integral_add hAi hBi]
  change (∫ p, (A + B) p ∂(volume.prod volume)) = 0
  rw [integral_prod_symm _ (hAi.add hBi)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(hAi.add hBi).swap.prod_right_ae, hderiv] with x hxi hx
  let F (t : ℝ) := (φ t • u (t, x)) * star (v x)
  have hF (t : ℝ) :
      HasDerivAt F ((deriv φ t • u (t, x) + φ t • deriv (fun s ↦ u (s, x)) t) * star (v x)) t := by
    by_cases ht : t ∈ Ioo a b
    · simp only [F, Complex.real_smul]
      exact (((hφ.differentiable (by simp) t).hasDerivAt.ofReal_comp.mul
        (hd x t ht).hasDerivAt).mul_const (star (v x)))
    · have hts : t ∉ tsupport φ := fun h ↦ ht (hφs h)
      have hzero : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
      have hz : φ t = 0 := hzero.eq_of_nhds
      rw [hz, deriv_of_notMem_tsupport hts, zero_smul, zero_smul, add_zero, zero_mul]
      refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with s hs
      simp only [F, hs, Pi.zero_apply, zero_smul, zero_mul]
  have he : deriv F =ᵐ[volume] fun t ↦ (A + B) (t, x) := by
    filter_upwards [hx] with t ht
    rw [(hF t).deriv]
    by_cases ht' : t ∈ Ioo a b
    · rw [ht ht']
      exact add_mul _ _ _
    · have hz : φ t = 0 := notMem_support.mp
        (fun h ↦ ht' (hφs (subset_tsupport _ h)))
      simp only [Pi.add_apply, A, B, hz, zero_smul, zero_mul, add_zero]
  have hFi : Integrable (deriv F) := hxi.congr he.symm
  obtain ⟨l₀, hl₀⟩ := hφc.isCompact.bddBelow
  obtain ⟨r₀, hr₀⟩ := hφc.isCompact.bddAbove
  let l := l₀ - 1
  let r := r₀ + 1
  have hK : tsupport φ ⊆ Ioo l r := by
    intro t ht
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (hl₀ ht),
      (hr₀ ht).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
  have hsub : support (deriv F) ⊆ Ioc l r := by
    intro t ht
    have hs : t ∈ tsupport φ := by
      by_contra h
      exact ht (by
        rw [(hF t).deriv, deriv_of_notMem_tsupport h, notMem_support.mp
          (fun hs ↦ h (subset_tsupport _ hs)), zero_smul, zero_smul, add_zero, zero_mul])
    exact Ioo_subset_Ioc_self (hK hs)
  have hFl : F l = 0 := by
    have h : l ∉ support φ := fun hs ↦ (lt_irrefl l) (hK (subset_tsupport _ hs)).1
    simp only [F, notMem_support.mp h, zero_smul, zero_mul]
  have hFr : F r = 0 := by
    have h : r ∉ support φ := fun hs ↦ (lt_irrefl r) (hK (subset_tsupport _ hs)).2
    simp only [F, notMem_support.mp h, zero_smul, zero_mul]
  rw [← integral_congr_ae he, ← intervalIntegral.integral_eq_integral_of_support_subset hsub,
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ (hF t).differentiableAt)
      hFi.intervalIntegrable, hFl, hFr, sub_self, Pi.zero_apply]


/-- Multiplication by a bounded time cutoff extends a joint L² profile
from a time slab to the whole line. -/
theorem memLp_high_physical_time_cutoff {a b : ℝ} {η : ℝ → ℝ} {u : FT → ℂ}
    (hηm : Measurable η) (hη : ∀ t, η t ∈ Icc (0 : ℝ) 1) (hηz : tsupport η ⊆ Ioo a b)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a b)).prod volume)) :
    MemLp (fun p : FT ↦ η p.1 • u p) 2 (volume.prod volume) := by
  let S : Set FT := Prod.fst ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioo
  have hμ : ((volume : Measure ℝ).restrict (Ioo a b)).prod (volume : Measure Space) =
      (volume.prod volume).restrict S := by
    have he : Ioo a b ×ˢ (univ : Set Space) = S := by ext p; simp [S]
    rw [← he, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hu
  have hI := (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hu
  have he (p : FT) : η p.1 • u p = η p.1 • S.indicator u p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · have hz : η p.1 = 0 := notMem_support.mp
        (fun h ↦ hp (hηz (subset_tsupport _ h)))
      rw [hz, zero_smul, zero_smul]
  refine hI.mono ?_ (.of_forall fun p ↦ ?_)
  · simp_rw [he]
    exact (hηm.comp measurable_fst).aestronglyMeasurable.smul hI.aestronglyMeasurable
  · rw [he, norm_smul, Real.norm_of_nonneg (hη p.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη p.1).2

/-- Local time slice identities give the weighted weak row on any
strictly interior slab. The cutoff is constant near all its tests. -/
theorem exists_high_physical_weighted_weak_row
    {a₀ a b b₀ : ℝ} {u f : FT → ℂ}
    (ha : a₀ < a) (hab : a ≤ b) (hb : b < b₀)
    (hum : Measurable u) (hfm : Measurable f)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp f 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hd : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (he : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x)) :
    ∃ z g : ℝ → L², MemLp z 2 volume ∧ MemLp g 2 volume ∧
      (∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        (z t =ᵐ[volume] fun x ↦ u (t, x)) ∧ (g t =ᵐ[volume] fun x ↦ f (t, x))) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t, deriv φ t • z t) = -(∫ t, φ t • g t) := by
  obtain ⟨η, hηs, _, hηc, hηl, hηu, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo ha hab hb
  have hη (t : ℝ) : η t ∈ Icc (0 : ℝ) 1 := ⟨(indicator_nonneg (fun _ _ ↦ zero_le_one) t).trans (hηl t),
    (hηu t).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) t)⟩
  have hη₁ (t : ℝ) (ht : t ∈ Ioo a b) : η t = 1 := by
    apply le_antisymm (hη t).2
    simpa only [indicator_of_mem (Ioo_subset_Icc_self ht), Pi.one_apply] using hηl t
  let U (p : FT) := η p.1 • u p
  let F (p : FT) := η p.1 • f p
  have hUm : Measurable U := (hηs.continuous.measurable.comp measurable_fst).smul hum
  have hFm : Measurable F := (hηs.continuous.measurable.comp measurable_fst).smul hfm
  have hU := memLp_high_physical_time_cutoff hηs.continuous.measurable hη hηc hu
  have hF := memLp_high_physical_time_cutoff hηs.continuous.measurable hη hηc hf
  have hloc (t : ℝ) (ht : t ∈ Ioo a b) (x : Space) :
      (fun s ↦ U (s, x)) =ᶠ[𝓝 t] fun s ↦ u (s, x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [U, hη₁ s hs, one_smul]
  have hd' (x : Space) (t : ℝ) (ht : t ∈ Ioo a b) :
      DifferentiableAt ℝ (fun s ↦ U (s, x)) t :=
    (hd x t ⟨ha.trans ht.1, ht.2.trans hb⟩).congr_of_eventuallyEq (hloc t ht x)
  let S : Set FT := Prod.fst ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioo
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have htₑ : Tendsto e atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ?_⟩
    intro n
    exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hDm : Measurable (S.indicator (fun p : FT ↦ deriv (fun s ↦ U (s, p.2)) p.1)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n ↦ S.indicator (fun p : FT ↦ (e n)⁻¹ • (U (p.1 + e n, p.2) - U p)))
    · intro n
      exact ((measurable_const (a := (e n)⁻¹)).smul
        ((hUm.comp ((measurable_fst.add_const (e n)).prodMk measurable_snd)).sub hUm)).indicator hS
    · apply tendsto_pi_nhds.mpr
      intro p
      by_cases hp : p ∈ S
      · simpa only [indicator_of_mem hp, Function.comp_def] using
          ((hd' p.2 p.1 hp).hasDerivAt.tendsto_slope_zero_right.comp htₑ)
      · simp only [indicator_of_notMem hp, tendsto_const_nhds]
  have hE : MeasurableSet {p : FT | p.1 ∈ Ioo a b →
      deriv (fun s ↦ U (s, p.2)) p.1 = F p} := by
    convert hS.imp (measurableSet_eq_fun hDm hFm) using 1
    ext p
    change (_ → _) ↔ p ∈ S → _
    exact ⟨fun h hp ↦ (indicator_of_mem hp _).trans (h hp),
      fun h hp ↦ (indicator_of_mem hp _).symm.trans (h hp)⟩
  have he' : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioo a b → deriv (fun s ↦ U (s, x)) t = F (t, x) := by
    apply (Measure.ae_ae_comm hE).mp
    refine .of_forall fun t ↦ ?_
    by_cases ht : t ∈ Ioo a b
    · filter_upwards [he t ⟨ha.trans ht.1, ht.2.trans hb⟩] with x hx _
      rw [(hloc t ht x).deriv_eq, hx]
      simp only [F, hη₁ t ht, one_smul]
    · exact .of_forall fun _ h ↦ (ht h).elim
  obtain ⟨hUl, hUr, _⟩ := memLp_jointSpatialSlice hU
  obtain ⟨hFl, hFr, _⟩ := memLp_jointSpatialSlice hF
  refine ⟨jointSpatialSlice U, jointSpatialSlice F, hUl, hFl, ?_,
    high_physical_weak_time_row_of_slice_deriv hU hF hd' he'⟩
  filter_upwards [ae_restrict_of_ae (s := Ioo a b) hUr, ae_restrict_of_ae (s := Ioo a b) hFr,
    ae_restrict_mem measurableSet_Ioo] with t ht hs htab
  exact ⟨by simpa only [U, hη₁ t htab, one_smul] using ht,
    by simpa only [F, hη₁ t htab, one_smul] using hs⟩


/-- The velocity row before upper truncation. The reciprocal composition
acts on the actual high displacement and leaves its second-order remainder.
The metric error, cutoff commutators, residual and lower potential stay separate. -/
theorem ae_high_physical_velocity_row
    {μ σ : Measure Space} [SFinite μ]
    {χ : ℝ → ℝ} {h δ t : ℝ} (hχ : Differentiable ℝ χ)
    (d q : ℝ → Space → Space → ℂ) (p : Space → Space → ℂ)
    (w v : ℝ → Space → ℂ)
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (L : Space → ℂ) (a : Space → 𝓢(Space, ℂ))
    (u u₁ : 𝓢(Space, ℂ)) (c V : ℂ) (g : Space → ℂ)
    (hu : ∀ x, w t x = unitaryAngularFourier u x)
    (hu₁ : ∀ x, unitaryAngularFourier u₁ x =
      (carrierP χ (carrierScale h δ t) x : ℂ) * unitaryAngularFourier u x)
    (hv : ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (h₀ : ∀ x, Integrable (fun z ↦ d t z (x - (1 / 2 : ℝ) • z) * v t (x - z)) σ)
    (h₁ : ∀ x, Integrable (fun z ↦ d t z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ t) (x - z) : ℂ) * v t (x - z))) σ)
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ)
    (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds (q t) 1)
    (hatom : ∀ ξ, q t 0 ξ = L ξ)
    (hdensity : ∀ z ≠ 0, ∀ ξ, ρ z • q t z ξ =
      (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) * unitaryAngularFourier (a ξ) z)
    (hconstant : ∀ ξ, L ξ ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3,
      b₀ i j * (ξ i : ℂ) * (ξ j : ℂ))
    (hsquare : ∀ ξ y : Space, (L ξ + a ξ y) ^ 2 = L ξ ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((ξ i : ℂ) * (ξ j : ℂ)) * b i j y) :
    let ν : Measure Space := Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Integrable (fun z ↦ (2 * J z) ^ (6 : ℕ)) ν →
    Integrable (weylPairMoment (-2) (-2)) μ →
    Integrable (weylPairMoment (-2) (-2)) ν →
    Measurable (Function.uncurry (weylPairTaylorAmplitude p (q t))) →
    (∃ B : Space × Space → ℝ, Measurable B ∧ Integrable B (μ.prod ν) ∧
      ∀ z x, ‖weylPairTaylorAmplitude p (q t) z x‖ ≤ B z) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y z * p z ξ) μ) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y z * q t z ξ) ν) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude p (q t) z ξ) (μ.prod ν)) →
    (∀ y ξ, weylShiftSymbol μ p y ξ * weylShiftSymbol ν (q t) y ξ = 1) →
    (∀ y ξ, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p (q t)) y ξ = 0) →
    let H := carrierScale h δ t
    let V₂ := V * ((H : ℂ) ^ 2)⁻¹
    let Z := fun s ↦ positiveFrequencyState ν (q s) χ (carrierScale h δ s) (w s) (v s)
    let f := fun x ↦ weylFourierDrift σ d v t x + (2 * c) * v t x +
      unitaryAngularFourier (positiveMetricDivergence b₀ b u) x + V₂ * w t x + g x
    (fun x ↦ deriv (fun s ↦ (Z s).2 x) t) =ᵐ[volume]
      fun x ↦ -weylFourierOp ν (q t) (Z t).1 x - V₂ * weylFourierOp μ p (Z t).1 x -
        Complex.I * weylFourierOp σ (d t) (Z t).2 x - (2 * c) * (Z t).2 x +
        (weylPairIntegral ν ν (weylSquareRemainderAmplitude (q t)) (unitaryAngularFourier u₁) x -
          positiveMetricFourierCorrection b (unitaryAngularFourier u₁) x) +
        V₂ * weylPairIntegral μ ν (weylPairRemainderAmplitude p (q t)) (unitaryAngularFourier u₁) x +
        (carrierP χ H x : ℂ) * f x - (carrierP χ H x : ℂ) * g x +
        positiveCutoffDrift σ H δ χ (d t) (v t) x +
        ∑ i : Fin 3, ∑ j : Fin 3, lowCarrierCommutator volume H χ
          (lowCarrierMetricAmplitude (b i j) i j) (unitaryAngularFourier u) x := by
  intro ν hν hμmom hνmom hm hB hpI hqI hBI hrec hbr H V₂ Z f
  obtain ⟨B, hBm, hBi, hAB⟩ := hB
  have : IsFiniteMeasure (volume.withDensity (fun z : Space ↦ ENNReal.ofReal (ρ z))) :=
    isFiniteMeasure_withDensity_ofReal hρi.hasFiniteIntegral
  have : IsFiniteMeasure ν := by
    change IsFiniteMeasure (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    infer_instance
  have hz : (Z t).1 = weylFourierOp ν (q t) (unitaryAngularFourier u₁) := by
    change weylFourierOp ν (q t) (fun x ↦ carrierP χ H x • w t x) = _
    congr 1
    funext x
    rw [hu₁, hu, Complex.real_smul]
  have hR := ae_weyl_reciprocal_comp_sub_memLp (unitaryAngularFourier u₁).continuous.measurable
    ((unitaryAngularFourier u₁).memLp 2 (by norm_num) volume)
    hp hq hμmom hνmom hm hBm hBi hAB hpI hqI hBI hrec hbr
  filter_upwards [hR] with x hx
  have hM := fourier_positiveMetric_sub_weyl_square b₀ b a L u₁ x hq hρ hρ₀ hρi
    hν hatom hdensity hconstant hsquare
  have hrow := positiveFrequencyState_velocity_physical_row (μ := σ) (ν := ν)
    hχ d q w v b₀ b u u₁ c V g hu hu₁ x (hv x) (h₀ x) (h₁ x)
  have htime : deriv (fun s ↦ (Z s).2 x) t =
      weylFourierDrift σ d (fun s ↦ (Z s).2) t x -
        Complex.I * weylFourierOp σ (d t) (Z t).2 x := by
    rw [weylFourierDrift, add_sub_cancel_right]
  dsimp only at hrow ⊢
  rw [htime, hrow, hz, positiveMetricFourierCorrection_eq_slice]
  change weylFourierOp μ p (weylFourierOp ν (q t) (unitaryAngularFourier u₁)) x -
    unitaryAngularFourier u₁ x = _ at hx
  change unitaryAngularFourier (positiveMetricDivergence b₀ b u₁) x -
    weylFourierOp ν (q t) (weylFourierOp ν (q t) (unitaryAngularFourier u₁)) x = _ at hM
  linear_combination -hM + V₂ * hx


/-- The signed balance for slice rates on a time slab. Each projected
Hilbert vector represents the cutoff of the original Fourier field or rate
on the interval of the evaluated test. -/
theorem integral_high_signed_current_of_physical_slices
    {a₀ a b b₀ R B : ℝ} {A : ℝ → L² →L[ℂ] L²} {u₁ u₂ f₁ f₂ : FT → ℂ}
    {χ : ℝ → ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hu₁m : Measurable u₁) (hu₂m : Measurable u₂)
    (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hu₁ : MemLp u₁ 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hu₂ : MemLp u₂ 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf₁ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f₁ p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f₂ p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hd₁ : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u₁ (s, x)) t)
    (hd₂ : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u₂ (s, x)) t)
    (he₁ : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u₁ (s, x)) t = f₁ (t, x))
    (he₂ : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u₂ (s, x)) t = f₂ (t, x)) :
    let P := highSignedUpperCutoff hR hB hχm hχ hzero 1
    ∃ z₁ z₂ g₁ g₂ : ℝ → L²,
      (∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        (P (z₁ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • u₁ (t, x)) ∧
        (P (z₂ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • u₂ (t, x)) ∧
        (P (g₁ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • f₁ (t, x)) ∧
        (P (g₂ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • f₂ (t, x))) ∧
      (∫ t, (⟪P (z₁ t), deriv A t (P (z₂ t))⟫_ℂ).im +
        (⟪P (z₁ t), A t (P (g₂ t))⟫_ℂ).im +
        (⟪P (g₁ t), A t (P (z₂ t))⟫_ℂ).im) = 0 := by
  intro P
  let a' := (a₀ + a) / 2
  let b' := (b + b₀) / 2
  have ha₀ : a₀ < a' := by dsimp [a']; linarith only [ha]
  have ha' : a' < a := by dsimp [a']; linarith only [ha]
  have hb₀ : b' < b₀ := by dsimp [b']; linarith only [hb]
  have hb' : b < b' := by dsimp [b']; linarith only [hb]
  have hab' := ha'.le.trans (hab.trans hb'.le)
  let W (v : FT → ℂ) (p : FT) := (J p.2)⁻¹ • v p
  have hWm {v : FT → ℂ} (hv : Measurable v) : Measurable (W v) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv).smul hv
  have hD {v : FT → ℂ}
      (h : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t) :
      ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ W v (s, x)) t :=
    fun x t ht ↦ (h x t ht).const_smul ((J x)⁻¹)
  have hE {v f : FT → ℂ}
      (hd : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
      (he : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
        deriv (fun s ↦ v (s, x)) t = f (t, x)) :
      ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
        deriv (fun s ↦ W v (s, x)) t = W f (t, x) := by
    intro t ht
    filter_upwards [he t ht] with x hx
    exact (((hd x t ht).hasDerivAt.const_smul (J x)⁻¹).deriv).trans
      (congrArg ((J x)⁻¹ • ·) hx)
  obtain ⟨z₁, g₁, hz₁, hg₁, hr₁, hw₁⟩ :=
    exists_high_physical_weighted_weak_row ha₀ hab' hb₀ (hWm hu₁m) (hWm hf₁m)
      (memLp_high_physical_weight hu₁) hf₁ (hD hd₁) (hE hd₁ he₁)
  obtain ⟨z₂, g₂, hz₂, hg₂, hr₂, hw₂⟩ :=
    exists_high_physical_weighted_weak_row ha₀ hab' hb₀ (hWm hu₂m) (hWm hf₂m)
      (memLp_high_physical_weight hu₂) hf₂ (hD hd₂) (hE hd₂ he₂)
  refine ⟨z₁, z₂, g₁, g₂, ?_,
    integral_high_signed_current_of_weighted_weak_rows 1 hR hB hχm hχ hzero
      hab ha' hb' hA hAs hz₁ hz₂ hg₁ hg₂ hw₁ hw₂⟩
  have hsub : Ioo a b ⊆ Ioo a' b' := Ioo_subset_Ioo ha'.le hb'.le
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hr₁,
    ae_mono (Measure.restrict_mono hsub le_rfl) hr₂] with t ht₁ ht₂
  have hproj {v : L²} {f : Space → ℂ} (hv : v =ᵐ[volume] fun x ↦ (J x)⁻¹ • f x) :
      P v =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • f x :=
    highSignedUpperCutoff_of_weighted_slice hR hB hχm hχ hzero 1
      (by simpa only [pow_one] using hv)
  exact ⟨hproj ht₁.1, hproj ht₂.1, hproj ht₁.2, hproj ht₂.2⟩


/-- A time multiplier bounded on the slab preserves joint spatial
square integrability. -/
theorem memLp_high_physical_time_multiplier {τ : Measure ℝ} [SFinite τ]
    {u : FT → ℂ} {c : ℝ → ℂ} {C : ℝ}
    (hu : MemLp u 2 (τ.prod volume)) (hcm : Measurable c)
    (hc : ∀ᵐ t ∂τ, ‖c t‖ ≤ C) (hC : 0 ≤ C) :
    MemLp (fun p : FT ↦ c p.1 * u p) 2 (τ.prod volume) := by
  refine (hu.const_smul C).mono
    ((hcm.comp measurable_fst).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with p hp
  change ‖c p.1 * u p‖ ≤ ‖C • u p‖
  rw [norm_mul, norm_smul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

local notation "negWeight" => spatialFourierWeight (-1 : ℝ)

/-- Joint spatial L² bounds for the full generator in order-minus-one
coordinates. The order-one dispersion and drift, the reciprocal potential,
the logarithmic metric rate, and the constant damping all act on uncut
state components. Each forcing profile enters additively. -/
theorem memLp_high_physical_graph_generator
    {τ : Measure ℝ} [SFinite τ] {μ : Fin 4 → Measure Space} [∀ i, SFinite (μ i)]
    {amp : Fin 4 → ℝ × Space × Space → ℂ} {M : Fin 4 → Space → ℝ}
    {z₁ z₂ F₁ F₂ : FT → ℂ} {V₂ : ℝ → ℂ} {c : ℂ} {C : ℝ}
    (ham : ∀ i, Measurable (amp i))
    (henv : ∀ i, ∀ᵐ t ∂τ, ∀ᵐ z ∂(μ i), ∀ x, ‖amp i (t, z, x)‖ ≤ M i z * J x)
    (hmom : ∀ i, Integrable (fun z ↦ M i z * (2 * J z) ^ (2 : ℕ)) (μ i))
    (hz₁m : Measurable z₁) (hz₂m : Measurable z₂)
    (hz₁ : MemLp z₁ 2 (τ.prod volume)) (hz₂ : MemLp z₂ 2 (τ.prod volume))
    (hV₂m : Measurable V₂) (hV₂ : ∀ᵐ t ∂τ, ‖V₂ t‖ ≤ C) (hC : 0 ≤ C)
    (hF₁ : MemLp F₁ 2 (τ.prod volume)) (hF₂ : MemLp F₂ 2 (τ.prod volume)) :
    let drift := timeWeylShiftIntegral (μ 0) (amp 0)
    let dispersion := timeWeylShiftIntegral (μ 1) (amp 1)
    let rate := timeWeylShiftIntegral (μ 2) (amp 2)
    let reciprocal := timeWeylShiftIntegral (μ 3) (amp 3)
    MemLp (negWeight (fun p ↦
      dispersion z₂ p - Complex.I * drift z₁ p + rate z₁ p + F₁ p)) 2 (τ.prod volume) ∧
    MemLp (negWeight (fun p ↦
      -dispersion z₁ p - V₂ p.1 * reciprocal z₁ p -
      Complex.I * drift z₂ p - (2 * c) * z₂ p + F₂ p)) 2 (τ.prod volume) := by
  intro drift dispersion rate reciprocal
  have hOp (i : Fin 4) {v : FT → ℂ} (hvm : Measurable v) (hv : MemLp v 2 (τ.prod volume)) :
      MemLp (negWeight (timeWeylShiftIntegral (μ i) (amp i) v)) 2 (τ.prod volume) := by
    have hi := (memLp_high_physical_order_one (τ := τ) (μ := μ i)
      (q := fun t z x ↦ amp i (t, z, x)) (ham i) (henv i) (hmom i) hvm hv).1
    have he : negWeight (timeWeylShiftIntegral (μ i) (amp i) v) =
        fun p ↦ (J p.2)⁻¹ • timeWeylShiftIntegral (μ i) (amp i) v p := by
      funext p
      rw [spatialFourierWeight, Real.rpow_neg_one]
    rwa [he]
  have hF {f : FT → ℂ} (hf : MemLp f 2 (τ.prod volume)) :
      MemLp (negWeight f) 2 (τ.prod volume) :=
    (memLp_spatialFourierWeight_of_nonpos (by norm_num) hf).1
  have hV := memLp_high_physical_time_multiplier (hOp 3 hz₁m hz₁) hV₂m hV₂ hC
  have h₁ := (((hOp 1 hz₂m hz₂).sub ((hOp 0 hz₁m hz₁).const_smul Complex.I)).add
    (hOp 2 hz₁m hz₁)).add (hF hF₁)
  have h₂ := ((((hOp 1 hz₁m hz₁).neg.sub hV).sub
    ((hOp 0 hz₂m hz₂).const_smul Complex.I)).sub ((hF hz₂).const_smul (2 * c))).add (hF hF₂)
  constructor
  · refine MemLp.ae_eq (.of_forall fun p ↦ ?_) h₁
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, spatialFourierWeight,
      smul_eq_mul, Complex.real_smul, drift, dispersion, rate]
    ring
  · refine MemLp.ae_eq (.of_forall fun p ↦ ?_) h₂
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, spatialFourierWeight,
      smul_eq_mul, Complex.real_smul, drift, dispersion, reciprocal]
    ring


/-- Angular Weyl drift on a compact physical test realizes the exact
symmetrized transport, including the half-divergence term. -/
theorem weylFourierDrift_high_physical_profile
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hbc : ∀ i t, HasCompactSupport (b₁ i ∘ scalarSliceMap t))
    {u : ScalarCoordinates 3 → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (t : ℝ) (x : Space) :
    let B := fun i y ↦ b₀ i y.1 + b₁ i y
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let d := fun s z ξ ↦ -Complex.I * q s (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm ξ)
    weylFourierDrift (Measure.map adjointAngularFrequency adjointTransportShiftMeasure)
      d (fun s ξ ↦ physicalCarrierAngularProfile u (s, ξ)) t x =
        physicalCarrierAngularProfile (scalarTransport B u) (t, x) := by
  intro B q d
  obtain ⟨ξ, rfl⟩ := adjointAngularFrequency.surjective x
  have he := weylFourierDrift_physicalCarrierAngularProfile_low
    (χ := fun _ ↦ 1) (h := 1) (δ := 0) (differentiable_const 1) hu huc
    adjointTransportShiftMeasure q t ξ
  have hD := congrFun (scalarSpatialFourier_scalarTransport_eq_weyl hb₀ hb₁ hbc hu huc) (t, ξ)
  simp only [carrierP, one_smul] at he
  rw [he, physicalCarrierAngularProfile, Pi.smul_apply, adjointAngularProfile, Function.comp_apply]
  change _ = Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
    scalarSpatialFourier (scalarTransport B u) (adjointAngularCoordinates.symm
      (adjointAngularCoordinates (t, ξ)))
  rw [MeasurableEquiv.symm_apply_apply]
  have hconst : adjointLowFourier (fun _ ↦ 1) (carrierScale 1 0) u = scalarSpatialFourier u := by
    funext z
    simp only [adjointLowFourier, one_smul]
  have ht : adjointLowFourierTime (fun _ ↦ 1) 1 0 u (t, ξ) =
      scalarSpatialFourier (scalarTimeDeriv u) (t, ξ) := by
    simp [adjointLowFourierTime, adjointLowFourier]
  rw [hconst, ht, hD]
  rfl

/-- The physical adjoint residual in angular Fourier variables. The divergence
term and the multiplication by the full lower potential stay in separate
pairings, and damping acts on the actual transport velocity. -/
theorem high_physical_angular_adjoint_residual
    {b₀ : Fin 3 → ℝ → ℝ} {b₁ : Fin 3 → ScalarCoordinates 3 → ℝ}
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hb₁ : ∀ i, ContDiff ℝ ∞ (b₁ i))
    (hbc : ∀ i t, HasCompactSupport (b₁ i ∘ scalarSliceMap t))
    {g : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    {V : ScalarCoordinates 3 → ℝ} (hV : Continuous V)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (c t : ℝ) (x : Space) :
    let B := fun i y ↦ b₀ i y.1 + b₁ i y
    let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ b₁)
    let d := fun s z ξ ↦ -Complex.I * q s (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm ξ)
    let μ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    let v := scalarTransport B w
    physicalCarrierAngularProfile (scalarShiftedOperator B g V c w) (t, x) =
      weylFourierDrift μ d (fun s ξ ↦ physicalCarrierAngularProfile v (s, ξ)) t x +
        (2 * c) • physicalCarrierAngularProfile v (t, x) +
        physicalCarrierAngularProfile (scalarDivergenceOperator g w) (t, x) +
        physicalCarrierAngularProfile (fun y ↦ (V y + c ^ 2) • w y) (t, x) := by
  intro B q d μ v
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) := ((hb₀ i).comp contDiff_fst).add (hb₁ i)
  have hv : IsTest v := isTest_transport hB ⟨hw, hc⟩
  have hdv := isTest_transport hB hv
  have hM := isTest_divergence hg (show IsTest w from ⟨hw, hc⟩)
  let G := fun y ↦ (V y + c ^ 2) • w y
  have hGc : Continuous G := (hV.add continuous_const).smul hw.continuous
  have hGs : HasCompactSupport G := by
    change HasCompactSupport ((fun y ↦ V y + c ^ 2) • w)
    exact hc.smul_left
  have hsplit : scalarShiftedOperator B g V c w =
      scalarTransport B v + (2 * c) • v + scalarDivergenceOperator g w + G := by
    ext y
    have h := scalarTransport_add_at
      (fun i ↦ (hB i).differentiable (by simp) y) (hv.1.differentiable (by simp) y)
      ((hw.const_smul c).differentiable (by simp) y)
    change scalarTransport B (v + c • w) y = _ at h
    change (scalarTransport B (v + c • w) + c • (v + c • w) +
      scalarDivergenceOperator g w + V • w) y = _
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, h,
      show (fun y ↦ c • w y) = c • w from rfl, scalarTransport_smul_const]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', G, smul_add, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    dsimp only [v]
    ring
  have hvc : ContDiff ℝ ∞ ((2 * c) • v) := by
    change ContDiff ℝ ∞ (fun y ↦ (2 * c) • v y)
    exact hv.1.const_smul (2 * c)
  have hvs : HasCompactSupport ((2 * c) • v) := hv.2.smul_left
  have hsb : IsTest (scalarTransport B v + (2 * c) • v) := hdv.add ⟨hvc, hvs⟩
  have htime := spatial_fourier_time_smul (fun _ ↦ 2 * c) v
  change scalarSpatialFourier ((2 * c) • v) = (2 * c) • scalarSpatialFourier v at htime
  have hf : scalarSpatialFourier (scalarShiftedOperator B g V c w) =
      scalarSpatialFourier (scalarTransport B v) + (2 * c) • scalarSpatialFourier v +
        scalarSpatialFourier (scalarDivergenceOperator g w) + scalarSpatialFourier G := by
    rw [hsplit, spatial_fourier_add (hsb.1.continuous.add hM.1.continuous) (hsb.2.add hM.2) hGc hGs,
      spatial_fourier_add hsb.1.continuous hsb.2 hM.1.continuous hM.2,
      spatial_fourier_add hdv.1.continuous hdv.2 hvc.continuous hvs,
      htime]
  rw [weylFourierDrift_high_physical_profile hb₀ hb₁ hbc hv.1 hv.2]
  simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply,
    Function.comp_apply, hf, Pi.add_apply, smul_add, smul_comm _ (2 * c), G, B]


/-- Local coefficient jets and a bounded input jet differentiate the
uncut midpoint integral, using one absolute shift moment. -/
theorem hasDerivAt_high_physical_order_one_slice
    {ν : Measure Space} {q qt : ℝ → Space → Space → ℂ} {v vt : ℝ → Space → ℂ}
    {t : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 t)
    {A : Space → ℝ} {M : ℝ}
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hqm : ∀ s, Measurable (Function.uncurry (q s)))
    (hqtm : Measurable (Function.uncurry (qt t)))
    (hvm : ∀ s, Measurable (v s)) (hvtm : Measurable (vt t))
    (hv : ∀ s ∈ I, ∀ x, ‖v s x‖ ≤ M ∧ ‖vt s x‖ ≤ M ∧
      HasDerivAt (fun r ↦ v r x) (vt s x) s)
    (hq : ∀ᵐ z ∂ν, ∀ s ∈ I, ∀ x,
      ‖q s z x‖ ≤ A z * J x ∧ ‖qt s z x‖ ≤ A z * J x ∧
      HasDerivAt (fun r ↦ q r z x) (qt s z x) s) (x : Space) :
    HasDerivAt (fun s ↦ weylFourierOp ν (q s) (v s) x)
      (weylFourierOp ν (qt t) (v t) x + weylFourierOp ν (q t) (vt t) x) t := by
  let mid (z : Space) := x - (1 / 2 : ℝ) • z
  have hm : Measurable (fun z ↦ (z, mid z)) :=
    measurable_id.prodMk (measurable_const.sub (measurable_id.fun_const_smul (1 / 2 : ℝ)))
  have hs : Measurable (fun z : Space ↦ x - z) := measurable_const.sub measurable_id
  have hshift (z : Space) : J (mid z) ≤ (2 * J z) * J x := by
    simpa only [mid, sub_eq_add_neg, neg_smul, Real.rpow_one, abs_one] using
      japaneseBracket_add_smul_rpow_le x z (s := -(1 / 2)) (by norm_num) 1
  have hb {z : Space} {a b : ℂ} (ha : ‖a‖ ≤ A z * J (mid z)) (hb : ‖b‖ ≤ M) :
      ‖a * b‖ ≤ (J x * M) * (A z * (2 * J z)) := by
    have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ha) (japaneseBracket_pos _)
    rw [norm_mul]
    exact (mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left (hshift z) hA₀)) hb
      (norm_nonneg _) (mul_nonneg hA₀
        (mul_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le)
          (japaneseBracket_pos x).le))).trans_eq (by ring)
  have ht := mem_of_mem_nhds hI
  have hi {k : Space → ℂ} (hkm : Measurable k) (hk : ∀ x, ‖k x‖ ≤ M) :
      Integrable (fun z ↦ q t z (mid z) * k (x - z)) ν :=
    (hAi.const_mul (J x * M)).mono' (((hqm t).comp hm).mul
      (hkm.comp hs)).aestronglyMeasurable (hq.mono fun z hz ↦ hb (hz t ht _).1 (hk _))
  refine hasDerivAt_weylFourierOp hI x
    (hq.mono fun z hz s hst ↦ (hz s hst _).2.2)
    (.of_forall fun z s hst ↦ (hv s hst (x - z)).2.2)
    (.of_forall fun s ↦ (((hqm s).comp hm).mul ((hvm s).comp hs)).aestronglyMeasurable)
    (hi (hvm t) (fun y ↦ (hv t ht y).1))
    (((hqtm.comp hm).mul ((hvm t).comp hs)).add
      (((hqm t).comp hm).mul (hvtm.comp hs))).aestronglyMeasurable
    ?_ ((hAi.const_mul (J x * M)).add (hAi.const_mul (J x * M)))
    (hi hvtm (fun y ↦ (hv t ht y).2.1))
  filter_upwards [hq] with z hz s hst
  exact (norm_add_le _ _).trans
    (add_le_add (hb (hz s hst _).2.1 (hv s hst _).1) (hb (hz s hst _).1 (hv s hst _).2.1))

/-- Both constructions of the angular Fourier transform of a compact
physical slab give the same representative. -/
theorem high_physical_compact_angular_profile
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (t : ℝ) (x : Space) :
    compactPhysicalAngularFourierSlice hw hc t x = physicalCarrierAngularProfile w (t, x) := by
  rw [compactPhysicalAngularFourierSlice_apply, physicalCarrierAngularProfile,
    adjointAngularProfile, Pi.smul_apply, Function.comp_apply, Complex.real_smul]
  rfl

/-- The projected physical velocity is differentiable in time at each
spatial covector. The unprojected time jet is the Fourier transform of
the physical time derivative of the transport velocity. -/
theorem hasDerivAt_high_physical_projected_velocity
    {B : Fin 3 → ScalarCoordinates 3 → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (h δ t : ℝ) (x : Space) :
    let H := carrierScale h δ
    let v := scalarTransport B w
    HasDerivAt (fun s ↦ carrierP χ (H s) x • physicalCarrierAngularProfile v (s, x))
      (carrierP χ (H t) x • physicalCarrierAngularProfile
        (fun y ↦ fderiv ℝ v y (1, 0)) (t, x) +
        (deriv χ (H t * J x) * (-δ * (H t * J x))) • physicalCarrierAngularProfile v (t, x)) t := by
  intro H v
  have hv : IsTest v := isTest_transport hB ⟨hw, hc⟩
  have hs : Differentiable ℝ H := by
    unfold H carrierScale
    fun_prop
  have hp : DifferentiableAt ℝ (fun s ↦ carrierP χ (H s) x) t :=
    (hχ _).comp t ((hs t).mul_const (J x))
  have hV := hasDerivAt_compactPhysicalAngularFourierSlice hv.1 hv.2 t x
  simp_rw [high_physical_compact_angular_profile] at hV
  have hjet := hp.hasDerivAt.fun_smul hV
  dsimp only [H] at hjet ⊢
  rwa [deriv_carrierP hχ h δ t x] at hjet

/-- A compact physical displacement gives a bounded time jet for its moving
high-frequency projection on every compact time interval. The upper
frequency tail remains in the projected input. -/
theorem exists_high_physical_cutoff_input_jet
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {χ H : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hH : ContDiff ℝ 1 H)
    {C a b : ℝ} (hab : a ≤ b) (hχb : ∀ s, ‖χ s‖ ≤ 1) (hχd : ∀ s, ‖deriv χ s‖ ≤ C) :
    let u := fun t x ↦ compactPhysicalAngularFourierSlice hw hwc t x
    let U := fun t x ↦ (carrierP χ (H t) x : ℂ) * u t x
    ∃ M : ℝ, ∃ vt : ℝ → Space → ℂ, (∀ t, Measurable (vt t)) ∧
      ∀ t ∈ Icc a b, ∀ x, ‖U t x‖ ≤ M ∧ ‖vt t x‖ ≤ M ∧
        HasDerivAt (fun s ↦ U s x) (vt t x) t := by
  intro u U
  let e : FT ≃L[ℝ] ScalarCoordinates 3 := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
  have hs := hw.comp e.contDiff
  have hsc : HasCompactSupport (w ∘ e) := hwc.comp_homeomorph e.toHomeomorph
  let f : 𝓢(FT, ℂ) := (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) •
    highCrossRadianFourierTest hsc hs
  have hfu (t : ℝ) (x : Space) : f (t, x) = u t x := by
    change f (t, x) = compactPhysicalAngularFourierSlice hw hwc t x
    rw [show f = _ • highCrossRadianFourierTest hsc hs from rfl, smul_apply,
      high_cross_radian_fourier_test_apply, high_physical_compact_angular_profile,
      physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply, Function.comp_apply,
      Complex.real_smul]
    rfl
  let ft := highCrossSchwartzTimeDerivative f
  let vt := fun t x ↦ carrierP χ (H t) x • ft (t, x) +
    (deriv χ (H t * J x) * (deriv H t * J x)) • f (t, x)
  obtain ⟨B, hB, hf⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le f 1
  obtain ⟨D, hD, hft⟩ := exists_japaneseBracket_pow_norm_joint_schwartz_le ft 0
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
    (hH.continuous_deriv le_rfl).norm.continuousOn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hχd 0)
  let M := B + (D + C * ‖deriv H s‖ * B)
  refine ⟨M, vt, ?_, fun t ht x ↦ ⟨?_, ?_, ?_⟩⟩
  · intro t
    have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
    exact (((hχ.continuous.comp (hJ.const_mul (H t))).smul
      (ft.continuous.comp (continuous_const.prodMk continuous_id))).add
      ((((hχ.continuous_deriv le_rfl).comp (hJ.const_mul (H t))).mul
        (hJ.const_mul (deriv H t))).smul
          (f.continuous.comp (continuous_const.prodMk continuous_id)))).measurable
  · rw [show U t x = carrierP χ (H t) x • f (t, x) by rw [hfu]; rfl, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans
      ((le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket x)).trans ?_)
    exact (by simpa only [pow_one] using hf t x : J x * ‖f (t, x)‖ ≤ B).trans
      (le_add_of_nonneg_right (add_nonneg hD (mul_nonneg (mul_nonneg hC (norm_nonneg _)) hB)))
  · have h₁ : ‖carrierP χ (H t) x • ft (t, x)‖ ≤ D := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb _)).trans
        (by simpa only [pow_zero, one_mul] using hft t x)
    have h₂ : ‖(deriv χ (H t * J x) * (deriv H t * J x)) • f (t, x)‖ ≤ C * ‖deriv H s‖ * B := by
      rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (japaneseBracket_pos x).le]
      calc
        _ = (‖deriv χ (H t * J x)‖ * ‖deriv H t‖) * (J x * ‖f (t, x)‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (hχd _) (hmax ht) (norm_nonneg _) hC)
          (by simpa only [pow_one] using hf t x) (mul_nonneg (japaneseBracket_pos x).le
            (norm_nonneg _)) (mul_nonneg hC (norm_nonneg _))
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans (le_add_of_nonneg_left hB)
  · have hp := ((hχ.differentiable (by decide) (H t * J x)).hasDerivAt).comp t
      ((hH.differentiable (by decide) t).hasDerivAt.mul_const (J x))
    simpa only [U, vt, carrierP, Function.comp_def, hfu, Complex.real_smul, add_comm] using
      hp.fun_smul (hasDerivAt_high_cross_schwartz_slice f t x)

/-- The two separated rates in the first row are the moving cutoff acted
on by the dispersion and the remainder in factoring the metric drift.
The slice jet is obtained from local bounds on the unregularized inputs. -/
theorem ae_high_physical_displacement_row
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {t : ℝ} {d q qt : ℝ → Space → Space → ℂ} {r : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ l b : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, χ s ∈ Icc (0 : ℝ) 1)
    (hz : ∀ s ≤ l, χ s = 0) (ho : ∀ s ≥ b, χ s = 1)
    {w : ScalarCoordinates 3 → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hd : WeylAmplitudeBounds (d t) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q t) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ)
    (hν : Integrable (weylPairMoment 0 0) ν)
    (hrRec : ∀ ξ y, weylShiftSymbol ρ r y ξ = metricLogRateSymbol μ ν (d t) (q t) (qt t) y ξ)
    (hqNonzero : ∀ ξ y, weylShiftSymbol ν (q t) y ξ ≠ 0)
    {R C : ℝ} (hR : 0 < R) {A : Space → ℝ}
    (hAi : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hqm : ∀ s, Measurable (Function.uncurry (q s)))
    (hqtm : Measurable (Function.uncurry (qt t)))
    (hqt : ∀ z x, ‖qt t z x‖ ≤ C * J x)
    (hqj : ∀ᵐ z ∂ν, ∀ s ∈ Icc (t - R) (t + R), ∀ x, ‖q s z x‖ ≤ A z * J x ∧
      ‖qt s z x‖ ≤ A z * J x ∧ HasDerivAt (fun u ↦ q u z x) (qt s z x) s) :
    let u := fun s x ↦ compactPhysicalAngularFourierSlice hw hwc s x
    let U := fun s x ↦ (carrierP χ (carrierScale h δ s) x : ℂ) * u s x
    let Z := fun s ↦ positiveFrequencyState ν (q s) χ (carrierScale h δ s) (u s)
      (weylFourierDrift μ d u s)
    (∀ x, DifferentiableAt ℝ (fun s ↦ (Z s).1 x) t) ∧
    (fun x ↦ deriv (fun s ↦ (Z s).1 x) t) =ᵐ[volume]
      fun x ↦ weylFourierOp ν (q t) (Z t).2 x - Complex.I * weylFourierOp μ (d t) (Z t).1 x +
        weylFourierOp ρ r (Z t).1 x +
        weylFourierOp ν (q t) (positiveCutoffDrift μ (carrierScale h δ t) δ χ (d t) (u t)) x +
        metricDriftFactorRemainder μ ρ ν (d t) r (q t) (U t) x := by
  intro u U Z
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ hχb hz ho
  have hH : ContDiff ℝ 1 (carrierScale h δ) := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hχnorm (s : ℝ) : ‖χ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχb s).1]
    exact (hχb s).2
  have hI : Icc (t - R) (t + R) ∈ 𝓝 t :=
    Icc_mem_nhds (sub_lt_self _ hR) (lt_add_of_pos_right _ hR)
  obtain ⟨M, vt, hvtm, hU⟩ := exists_high_physical_cutoff_input_jet hw hwc
    (hχ.of_le (by simp)) hH (by linarith only [hR] : t - R ≤ t + R)
    hχnorm (fun s ↦ norm_deriv_le_of_lipschitz hL)
  have hJ : Continuous (J : Space → ℝ) := lipschitzWith_japaneseBracket.continuous
  have hUm (s : ℝ) : Measurable (U s) :=
    ((Complex.continuous_ofReal.comp (hχ.continuous.comp (hJ.const_mul _))).mul
      (compactPhysicalAngularFourierSlice hw hwc s).continuous).measurable
  have ht (x : Space) :=
    hasDerivAt_high_physical_order_one_slice hI hAi hqm hqtm hUm (hvtm t) hU hqj x
  have hf (x : Space) : HasDerivAt (fun s ↦ weylFourierOp ν (q s) (U s) x)
      (weylFourierOp ν (qt t) (U t) x +
        weylFourierOp ν (q t) (fun y ↦ deriv (fun s ↦ U s y) t) x) t := by
    have hvte : (fun y ↦ deriv (fun s ↦ U s y) t) = vt t := by
      funext y
      exact (hU t (mem_of_mem_nhds hI) y).2.2.deriv
    rw [hvte]
    exact ht x
  refine ⟨fun x ↦ ?_, ?_⟩
  · have he (s : ℝ) : (Z s).1 = weylFourierOp ν (q s) (U s) := by
      simp only [Z, positiveFrequencyState, U, Complex.real_smul]
    simpa only [he] using (hf x).differentiableAt
  · have he := ae_positiveFrequencyState_displacement_drift_of_compact_test
      (h := h) (δ := δ) (a := t) hχ hχb hz ho hw hwc hd hr hq hμ hρ hν hf
      hrRec hqNonzero hqtm hqt
    filter_upwards [he] with x hx
    change weylFourierDrift μ d (fun s ↦ (Z s).1) t x =
      weylFourierOp ν (q t) (Z t).2 x + weylFourierOp ρ r (Z t).1 x +
        (weylFourierOp ν (q t) (positiveCutoffDrift μ (carrierScale h δ t) δ χ (d t) (u t)) x +
          metricDriftFactorRemainder μ ρ ν (d t) r (q t) (U t) x) at hx
    rw [weylFourierDrift] at hx
    linear_combination hx


/-- The metric and reciprocal parts of the physical velocity error are
individually square integrable. Their constants retain the distinct
displacement norms and the inverse-square potential scaling. -/
theorem memLp_high_physical_velocity_remainders
    {τ : Measure ℝ} [SFinite τ] {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {p q : ℝ → Space → Space → ℂ} {u : FT → ℂ}
    {H : ℝ → ℝ} {V : ℝ → ℂ} {a ε C K : ℝ}
    (b : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)) (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (ha : 0 < a) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ ε)
    (hν₆ : Integrable (fun z ↦ (2 * J z) ^ (6 : ℕ)) ν)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hM : ∀ᵐ t ∂τ, positiveMetricErrorConstant ν (b t) (hq t) ≤ C)
    (hP : ∀ᵐ t ∂τ, ‖V t‖ * (positiveReciprocalErrorConstant μ ν (hp t) (hq t) / a ^ 2) ≤ K)
    (hum : Measurable u) (hu : MemLp u 2 (τ.prod volume))
    (hu₁ : MemLp (fun z : FT ↦ J z.2 • u z) 2 (τ.prod volume))
    (hs : ∀ᵐ t ∂τ, ∀ x, H t * J x < a → u (t, x) = 0) :
    let Rm := fun z : FT ↦
      weylPairIntegral ν ν (weylSquareRemainderAmplitude (q z.1)) (fun y ↦ u (z.1, y)) z.2 -
        positiveMetricFourierCorrection (b z.1) (fun y ↦ u (z.1, y)) z.2
    let Rp := fun z : FT ↦ V z.1 • ((H z.1 ^ 2)⁻¹ •
      weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1))
        (fun y ↦ u (z.1, y)) z.2)
    Measurable Rm → Measurable Rp →
    (MemLp Rm 2 (τ.prod volume) ∧ lpNorm Rm 2 (τ.prod volume) ≤
      (C * (ε / a)) * lpNorm (fun z : FT ↦ J z.2 • u z) 2 (τ.prod volume)) ∧
    (MemLp Rp 2 (τ.prod volume) ∧ lpNorm Rp 2 (τ.prod volume) ≤
      K * lpNorm u 2 (τ.prod volume)) := by
  intro Rm Rp hRm hRp
  exact ⟨memLp_positive_metric_remainder_joint b hq ha hε hC
      (hH.mono fun _ h ↦ ⟨h.1.le, h.2⟩) hν₆ hM hum hu₁ hs hRm,
    memLp_positive_reciprocal_remainder_joint hp hq ha hK
      (hH.mono fun _ h ↦ h.1) hμ hν hP hum hu hs hRp⟩


/-- The weighted premises of the signed balance for the full Fourier
graph generator. The time equation enters through the uncut slice
derivatives, with the forcing square integrable in ordinary spatial L². -/
theorem integral_high_signed_current_of_graph_slices
    {a₀ a b b₀ R B : ℝ} {A : ℝ → L² →L[ℂ] L²}
    {χ : ℝ → ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hχm : Measurable χ) (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hzero : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    {μ : Fin 4 → Measure Space} [∀ i, SFinite (μ i)]
    {amp : Fin 4 → ℝ × Space × Space → ℂ} {M : Fin 4 → Space → ℝ}
    {u₁ u₂ F₁ F₂ : FT → ℂ} {V₂ : ℝ → ℂ} {c : ℂ} {C : ℝ}
    (ham : ∀ i, Measurable (amp i))
    (hmom : ∀ i, Integrable (fun z ↦ M i z * (2 * J z) ^ (2 : ℕ)) (μ i))
    (hu₁m : Measurable u₁) (hu₂m : Measurable u₂)
    (hF₁m : Measurable F₁) (hF₂m : Measurable F₂) (hV₂m : Measurable V₂)
    (hC : 0 ≤ C) :
    let τ := (volume : Measure ℝ).restrict (Ioo a₀ b₀)
    let drift := timeWeylShiftIntegral (μ 0) (amp 0)
    let dispersion := timeWeylShiftIntegral (μ 1) (amp 1)
    let rate := timeWeylShiftIntegral (μ 2) (amp 2)
    let reciprocal := timeWeylShiftIntegral (μ 3) (amp 3)
    let f₁ := fun p ↦ dispersion u₂ p - Complex.I * drift u₁ p + rate u₁ p + F₁ p
    let f₂ := fun p : FT ↦ -dispersion u₁ p - V₂ p.1 * reciprocal u₁ p -
      Complex.I * drift u₂ p - (2 * c) * u₂ p + F₂ p
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ z ∂(μ i), ∀ x, ‖amp i (t, z, x)‖ ≤ M i z * J x) →
    (∀ᵐ t ∂τ, ‖V₂ t‖ ≤ C) →
    MemLp u₁ 2 (τ.prod volume) → MemLp u₂ 2 (τ.prod volume) →
    MemLp F₁ 2 (τ.prod volume) → MemLp F₂ 2 (τ.prod volume) →
    (∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u₁ (s, x)) t) →
    (∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u₂ (s, x)) t) →
    (∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ u₁ (s, x)) t = f₁ (t, x)) →
    (∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ u₂ (s, x)) t = f₂ (t, x)) →
    let P := highSignedUpperCutoff hR hB hχm hχ hzero 1
    ∃ z₁ z₂ g₁ g₂ : ℝ → L²,
      (∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        (P (z₁ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • u₁ (t, x)) ∧
        (P (z₂ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • u₂ (t, x)) ∧
        (P (g₁ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • f₁ (t, x)) ∧
        (P (g₂ t) =ᵐ[volume] fun x ↦ carrierP χ R⁻¹ x • f₂ (t, x))) ∧
      (∫ t, (⟪P (z₁ t), deriv A t (P (z₂ t))⟫_ℂ).im +
        (⟪P (z₁ t), A t (P (g₂ t))⟫_ℂ).im +
        (⟪P (g₁ t), A t (P (z₂ t))⟫_ℂ).im) = 0 := by
  intro τ drift dispersion rate reciprocal f₁ f₂ henv hV₂ hu₁ hu₂ hF₁ hF₂ hd₁ hd₂ he₁ he₂
  have hOp (i : Fin 4) {u : FT → ℂ} (hu : Measurable u) :
      Measurable (timeWeylShiftIntegral (μ i) (amp i) u) :=
    measurable_timeWeylShiftIntegral (ham i) hu
  have hf₁m : Measurable f₁ :=
    (((hOp 1 hu₂m).sub (measurable_const.mul (hOp 0 hu₁m))).add (hOp 2 hu₁m)).add hF₁m
  have hf₂m : Measurable f₂ :=
    (((((hOp 1 hu₁m).neg.sub ((hV₂m.comp measurable_fst).mul (hOp 3 hu₁m))).sub
      (measurable_const.mul (hOp 0 hu₂m))).sub (measurable_const.mul hu₂m)).add hF₂m)
  obtain ⟨hf₁, hf₂⟩ := memLp_high_physical_graph_generator ham henv hmom hu₁m hu₂m
    hu₁ hu₂ hV₂m hV₂ hC (c := c) hF₁ hF₂
  have hW (f : FT → ℂ) : negWeight f = fun p ↦ (J p.2)⁻¹ • f p := by
    funext p
    rw [spatialFourierWeight, Real.rpow_neg_one]
  rw [hW] at hf₁ hf₂
  exact integral_high_signed_current_of_physical_slices hR hB hχm hχ hzero hab ha hb hA hAs
    hu₁m hu₂m hf₁m hf₂m hu₁ hu₂ hf₁ hf₂ hd₁ hd₂ he₁ he₂


/-- The inverse-square coefficient is bounded on each compact time slab
when the carrier scale is nonzero. This bound is local in time. -/
theorem exists_high_physical_inverse_square_bound
    {H V : ℝ → ℝ} (hH : Continuous H) (hH₀ : ∀ t, H t ≠ 0)
    (hV : Continuous V) {a b : ℝ} (hab : a ≤ b) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc a b, ‖V t * (H t ^ 2)⁻¹‖ ≤ C := by
  have h : Continuous (fun t ↦ ‖V t * (H t ^ 2)⁻¹‖) :=
    (hV.mul ((hH.pow 2).inv₀ (fun t ↦ pow_ne_zero _ (hH₀ t)))).norm
  obtain ⟨t, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ h.continuousOn
  exact ⟨_, norm_nonneg _, hmax⟩


end NLW
