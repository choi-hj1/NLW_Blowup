module

public import NLW.Scalar.JoinTruncationSum
public import NLW.Scalar.HermitianField

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.JoinErrorReal
import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.JoinSplit
import NLW.Scalar.TemporalProducts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! # Linearity and reality of the joining truncation commutator

The cutoff and coefficient arrays are fixed. The transport and spatial brackets
have absolutely integrable shift sections on the weighted Fourier data. All
five terms act jointly real-linearly on the field and its time derivative
almost everywhere, and preserve joint Hermitian symmetry before the outer cutoff.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "E[" ρ "," h "," δ "]" => (fun x : ST ↦ joinError ρ h δ (Prod.fst x) (Prod.snd x))
local notation "D[" ρ "," h "," δ "]" =>
  (fun x : ST ↦ deriv (fun a ↦ joinError ρ h δ a (Prod.snd x)) (Prod.fst x))

/-- Absolute convergence of the shift sections in the five truncation terms
at one time and output frequency. The pure time terms are pointwise products. -/
structure JoinTruncationIntegrableAt (ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (w wDt : ST → ℂ) (x : ST) : Prop where
  /-- The density convolution in every first-order transport summand. -/
  transport : ∀ i, Integrable (fun z ↦ c₁ i (x.1, z) *
    (D[ρ, h, δ] (x.1, x.2 - z) * (joinTransportSymbol i (x.2 - z) * w (x.1, x.2 - z))))
  /-- Both density convolutions in every first-order spatial bracket. -/
  bracket₁ : ∀ i, Integrable (fun z ↦ c₁ i (x.1, z) *
    (E[ρ, h, δ] (x.1, x.2 - z) * (joinT1Symbol i (x.2 - z) * wDt (x.1, x.2 - z)))) ∧
    Integrable (fun z ↦ c₁ i (x.1, z) * (joinT1Symbol i (x.2 - z) * wDt (x.1, x.2 - z)))
  /-- Both density convolutions in every second-order spatial bracket. -/
  bracket₂ : ∀ i, Integrable (fun z ↦ c₂ i (x.1, z) *
    (E[ρ, h, δ] (x.1, x.2 - z) * (joinT2Symbol i (x.2 - z) * w (x.1, x.2 - z)))) ∧
    Integrable (fun z ↦ c₂ i (x.1, z) * (joinT2Symbol i (x.2 - z) * w (x.1, x.2 - z)))

private theorem t1_eq_transport (i : I₁) : joinT1Symbol i = joinTransportSymbol i := rfl

private theorem t2_bounds (i : I₂) :
    Measurable (joinT2Symbol i) ∧ ∀ ξ, ‖joinT2Symbol i ξ‖ ≤ lam ξ ^ (2 : ℕ) := by
  rcases i with _ | (i | ⟨i, j⟩)
  · exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT2Symbol, Option.elim_none, norm_one] using
        (one_le_pow₀ (one_le_japaneseBracket ξ) : 1 ≤ lam ξ ^ (2 : ℕ))⟩
  · change Measurable (joinT1Symbol (some i)) ∧
      ∀ ξ, ‖joinT1Symbol (some i) ξ‖ ≤ lam ξ ^ (2 : ℕ)
    simp only [t1_eq_transport]
    exact ⟨measurable_joinTransportSymbol _, fun ξ ↦
      (norm_joinTransportSymbol_le _ ξ).trans
        (le_self_pow₀ (one_le_japaneseBracket ξ) (by decide : (2 : ℕ) ≠ 0))⟩
  · simp only [joinT2Symbol, Option.elim_some, Sum.elim_inr, t1_eq_transport]
    exact ⟨(measurable_joinTransportSymbol _).mul (measurable_joinTransportSymbol _),
      fun ξ ↦ by
        rw [norm_mul, pow_two]
        exact mul_le_mul (norm_joinTransportSymbol_le _ _) (norm_joinTransportSymbol_le _ _)
          (norm_nonneg _) (japaneseBracket_pos _).le⟩

private theorem ae_integrable_truncation_convolution {ν : Measure ℝ} [SFinite ν]
    {c u e : ST → ℂ} {r : Space → ℂ} {d s : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hc : Measurable c) (hu : Measurable u) (hr : Measurable r)
    (he : AEStronglyMeasurable e (ν.prod volume))
    (heSlice : ∀ᵐ a ∂ν, Measurable (fun ξ ↦ e (a, ξ)) ∧ ∀ ξ, ‖e (a, ξ)‖ ≤ C)
    (hrBound : ∀ ξ, ‖r ξ‖ ≤ lam ξ ^ d)
    (hm : ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ s)⁻¹ • u (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), Integrable (fun z ↦
      c (x.1, z) * (e (x.1, x.2 - z) * (r (x.2 - z) * u (x.1, x.2 - z)))) := by
  apply ae_integrable_temporal_convolution hc.aestronglyMeasurable
    (he.mul ((hr.comp measurable_snd).aestronglyMeasurable.mul hu.aestronglyMeasurable))
  filter_upwards [heSlice, hm, hs] with a ha ham has
  have hk := ae_integrable_join_spatial_shift (d := d) (s := s)
    (r := fun _ ξ ↦ e (a, ξ) * r ξ) hC
    (hc.comp measurable_prodMk_left).aestronglyMeasurable
    (fun _ ↦ ha.1.mul hr)
    (fun ξ η ↦ by
      rw [norm_mul]
      exact mul_le_mul (ha.2 η)
        ((hrBound η).trans
          (pow_le_pow_left₀ (japaneseBracket_pos η).le (le_max_right _ _) d))
        (norm_nonneg _) hC) ham has
  exact hk.mono fun ξ hξ ↦ by simpa only [Pi.mul_apply, Function.comp_apply, mul_assoc, mul_left_comm] using hξ

private theorem ae_integrable_truncation_plain_convolution {ν : Measure ℝ} [SFinite ν]
    {c u : ST → ℂ} {r : Space → ℂ} {d s : ℕ}
    (hc : Measurable c) (hu : Measurable u) (hr : Measurable r)
    (hrBound : ∀ ξ, ‖r ξ‖ ≤ lam ξ ^ d)
    (hm : ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ s)⁻¹ • u (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), Integrable
      (fun z ↦ c (x.1, z) * (r (x.2 - z) * u (x.1, x.2 - z))) := by
  simpa only [one_mul] using ae_integrable_truncation_convolution
    (e := fun _ ↦ 1) zero_le_one hc hu hr aestronglyMeasurable_const
    (.of_forall fun _ ↦ ⟨measurable_const, fun _ ↦ le_of_eq norm_one⟩) hrBound hm hs

/-- On the open logarithmic tail, second coefficient moments, order-zero
field slices, and order-minus-one time-derivative slices give absolute
convergence for every shift section of the actual truncation commutator. -/
theorem ae_joinTruncationIntegrableAt_of_slices {ν : Measure ℝ} [SFinite ν]
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ : ℝ} (hh : 0 < h)
    (ha : ∀ᵐ a ∂ν, 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {w wDt : ST → ℂ}
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hw : Measurable w) (hwDt : Measurable wDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume)
    (hsDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • wDt (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), JoinTruncationIntegrableAt ρ h δ c₁ c₂ w wDt x := by
  obtain ⟨C₀, hC₀, hbound₀⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ 0 0 0
  obtain ⟨C₁, hC₁, hbound₁⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ 1 0 0
  have he := measurable_joinError ρ h δ
  have heSlice : ∀ᵐ a ∂ν, Measurable (fun ξ ↦ E[ρ, h, δ] (a, ξ)) ∧
      ∀ ξ, ‖E[ρ, h, δ] (a, ξ)‖ ≤ C₀ := ha.mono fun a ha' ↦
    ⟨he.comp measurable_prodMk_left, fun ξ ↦ by
      simpa only [iteratedDeriv_zero, pow_zero, inv_one, mul_one] using hbound₀ h a hh ha' ξ⟩
  have heDt : AEStronglyMeasurable D[ρ, h, δ] (ν.prod volume) := by
    simpa only [iteratedDeriv_one] using aestronglyMeasurable_iteratedDeriv_joinError
      (δ := δ) ρ hh (quasiMeasurePreserving_fst.ae ha) 1
  have heDtSlice : ∀ᵐ a ∂ν, Measurable (fun ξ ↦ D[ρ, h, δ] (a, ξ)) ∧
      ∀ ξ, ‖D[ρ, h, δ] (a, ξ)‖ ≤ C₁ := ha.mono fun a ha' ↦
    ⟨(hasTemperateGrowth_deriv_joinError ρ hh ha').1.continuous.measurable, fun ξ ↦ by
      simpa only [iteratedDeriv_one, pow_zero, inv_one, mul_one] using hbound₁ h a hh ha' ξ⟩
  have hs₀ : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ (0 : ℕ))⁻¹ • w (a, ξ)) 2 volume := by
    simpa only [pow_zero, inv_one, one_smul] using hs
  have hs₁ : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ (1 : ℕ))⁻¹ • wDt (a, ξ)) 2 volume := by
    simpa only [pow_one] using hsDt
  have htransport (i : I₁) := ae_integrable_truncation_convolution (d := 1) (s := 0)
    hC₁ (hc₁ i) hw (measurable_joinTransportSymbol i) heDt heDtSlice
    (fun ξ ↦ by simpa only [pow_one] using norm_joinTransportSymbol_le i ξ)
    ((hm₁ i).mono fun a hm ↦ by
      apply hm.mono' (((lipschitzWith_japaneseBracket.continuous.measurable.pow_const
        (1 + 0 : ℕ)).mul ((hc₁ i).comp measurable_prodMk_left).norm).aestronglyMeasurable)
      exact .of_forall fun z ↦ by
        change ‖lam z ^ (1 + 0 : ℕ) * ‖c₁ i (a, z)‖‖ ≤ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide)) (norm_nonneg _)) hs₀
  have hbracket₁ (i : I₁) := by
    have hr := t1_eq_transport i ▸ measurable_joinTransportSymbol i
    have hrB (ξ : Space) : ‖joinT1Symbol i ξ‖ ≤ lam ξ ^ (1 : ℕ) := by
      rw [t1_eq_transport, pow_one]
      exact norm_joinTransportSymbol_le i ξ
    exact (ae_integrable_truncation_convolution (d := 1) (s := 1) hC₀ (hc₁ i) hwDt
      hr he.aestronglyMeasurable heSlice hrB (hm₁ i) hs₁).and
      (ae_integrable_truncation_plain_convolution (d := 1) (s := 1) (hc₁ i) hwDt
        hr hrB (hm₁ i) hs₁)
  have hbracket₂ (i : I₂) :=
    (ae_integrable_truncation_convolution (d := 2) (s := 0) hC₀ (hc₂ i) hw
      (t2_bounds i).1 he.aestronglyMeasurable heSlice (t2_bounds i).2 (hm₂ i) hs₀).and
    (ae_integrable_truncation_plain_convolution (d := 2) (s := 0) (hc₂ i) hw
      (t2_bounds i).1 (t2_bounds i).2 (hm₂ i) hs₀)
  filter_upwards [ae_all_iff.mpr htransport, ae_all_iff.mpr hbracket₁, ae_all_iff.mpr hbracket₂]
    with x ht h₁ h₂
  exact ⟨ht, h₁, h₂⟩

private theorem ae_memLp_slices_of_time_weight {ν : Measure ℝ} [SFinite ν]
    {k : ℝ → ℝ} {u : ST → ℂ} (hk : Measurable k) (hkn : ∀ a, k a ≠ 0) (hu : Measurable u)
    (hku : MemLp (fun x ↦ k x.1 • u x) 2 (ν.prod volume)) :
    ∀ᵐ a ∂ν, MemLp (fun ξ ↦ u (a, ξ)) 2 volume := by
  have hs := (memLp_slice_two_and_lpNorm_eq_of_prod
    ((hk.comp measurable_fst).smul hu) hku).1
  filter_upwards [hs] with a ha
  change MemLp (fun ξ ↦ k a • u (a, ξ)) 2 volume at ha
  have hs' := ha.const_smul (k a)⁻¹
  change MemLp (fun ξ ↦ (k a)⁻¹ • (k a • u (a, ξ))) 2 volume at hs'
  simpa only [inv_smul_smul₀ (hkn a)] using hs'

/-- The joint baseline weights in the truncation comparison estimate give
absolute convergence of all shift sections almost everywhere. Only second
absolute moments of the normalized coefficient densities are needed here. -/
theorem ae_joinTruncationIntegrableAt_of_weighted {ν : Measure ℝ} [SFinite ν]
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ γ : ℝ} (hh : 0 < h)
    (ha : ∀ᵐ a ∂ν, 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {w wDt : ST → ℂ}
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hw : Measurable w) (hwDt : Measurable wDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖))
    (hV : MemLp (fun x ↦ Real.exp (γ * x.1) • w x) 2 (ν.prod volume))
    (hVDt : MemLp (fun x ↦ (Real.exp (γ * x.1) *
      (sourceScheduleScale h δ x.1 * (lam x.2)⁻¹)) • wDt x) 2 (ν.prod volume)) :
    ∀ᵐ x ∂(ν.prod volume), JoinTruncationIntegrableAt ρ h δ c₁ c₂ w wDt x := by
  have hExp : Measurable (fun a : ℝ ↦ Real.exp (γ * a)) :=
    (measurable_const.mul measurable_id).exp
  have hScale : Measurable (sourceScheduleScale h δ) := by
    unfold sourceScheduleScale
    fun_prop
  have hFreq : Measurable (fun x : ST ↦ (lam x.2)⁻¹) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv
  refine ae_joinTruncationIntegrableAt_of_slices ρ hρ hh ha hc₁ hc₂ hw hwDt hm₁ hm₂
    (ae_memLp_slices_of_time_weight hExp (fun a ↦ (Real.exp_pos (γ * a)).ne') hw hV) ?_
  apply ae_memLp_slices_of_time_weight (hExp.mul hScale)
    (fun a ↦ mul_ne_zero (Real.exp_pos (γ * a)).ne'
      (mul_ne_zero hh.ne' (Real.exp_pos _).ne')) (hFreq.smul hwDt)
  change MemLp (fun x : ST ↦ (Real.exp (γ * x.1) * sourceScheduleScale h δ x.1) •
    ((lam x.2)⁻¹ • wDt x)) 2 (ν.prod volume)
  simpa only [smul_smul, mul_assoc] using hVDt

private theorem convolution_linear_combination_at (r s : ℝ) {c u v : Space → ℂ} {ξ : Space}
    (hu : Integrable (fun z ↦ c z * u (ξ - z)))
    (hv : Integrable (fun z ↦ c z * v (ξ - z))) :
    complexConvolution c (fun η ↦ r • u η + s • v η) ξ =
      r • complexConvolution c u ξ + s • complexConvolution c v ξ := by
  simp only [complexConvolution, mul_add, mul_smul_comm]
  have hadd := integral_add (hu.smul r) (hv.smul s)
  simpa only [Pi.smul_apply, integral_smul] using hadd

private theorem transport_linear_combination_at (r s : ℝ) {e c u v : ST → ℂ}
    {b : ℝ → ℝ} {p : Space → ℂ} {x : ST}
    (hu : Integrable (fun z ↦ c (x.1, z) * (e (x.1, x.2 - z) * (p (x.2 - z) * u (x.1, x.2 - z)))))
    (hv : Integrable (fun z ↦ c (x.1, z) * (e (x.1, x.2 - z) * (p (x.2 - z) * v (x.1, x.2 - z))))) :
    joinTruncationTransport e b c p (r • u + s • v) x =
      r • joinTruncationTransport e b c p u x + s • joinTruncationTransport e b c p v x := by
  simp only [joinTruncationTransport, Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm,
    convolution_linear_combination_at r s (ξ := x.2) (c := fun z ↦ c (x.1, z))
      (u := fun η ↦ e (x.1, η) * (p η * u (x.1, η)))
      (v := fun η ↦ e (x.1, η) * (p η * v (x.1, η))) hu hv, smul_add]
  abel

private theorem bracket_linear_combination_at (r s : ℝ) {e c p u v : ST → ℂ} {x : ST}
    (hu : Integrable (fun z ↦ c (x.1, z) * (e (x.1, x.2 - z) * (p (x.1, x.2 - z) * u (x.1, x.2 - z)))) ∧
      Integrable (fun z ↦ c (x.1, z) * (p (x.1, x.2 - z) * u (x.1, x.2 - z))))
    (hv : Integrable (fun z ↦ c (x.1, z) * (e (x.1, x.2 - z) * (p (x.1, x.2 - z) * v (x.1, x.2 - z)))) ∧
      Integrable (fun z ↦ c (x.1, z) * (p (x.1, x.2 - z) * v (x.1, x.2 - z)))) :
    joinTruncationBracket e c p (r • u + s • v) x =
      r • joinTruncationBracket e c p u x + s • joinTruncationBracket e c p v x := by
  simp only [joinTruncationBracket, Pi.add_apply, Pi.smul_apply, mul_add, mul_smul_comm,
    convolution_linear_combination_at r s (ξ := x.2) (c := fun z ↦ c (x.1, z))
      (u := fun η ↦ e (x.1, η) * (p (x.1, η) * u (x.1, η)))
      (v := fun η ↦ e (x.1, η) * (p (x.1, η) * v (x.1, η))) hu.1 hv.1,
    convolution_linear_combination_at r s (ξ := x.2) (c := fun z ↦ c (x.1, z))
      (u := fun η ↦ p (x.1, η) * u (x.1, η))
      (v := fun η ↦ p (x.1, η) * v (x.1, η)) hu.2 hv.2, smul_sub]
  abel

/-- The five terms are jointly real-linear in the field and time derivative
where the shift sections of both input pairs are integrable. -/
theorem joinTruncationCommutator_ae_linear_combination {μ : Measure ST}
    (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℝ) (r s : ℝ) {u uDt v vDt : ST → ℂ}
    (hu : ∀ᵐ x ∂μ, JoinTruncationIntegrableAt ρ h δ c₁ c₂ u uDt x)
    (hv : ∀ᵐ x ∂μ, JoinTruncationIntegrableAt ρ h δ c₁ c₂ v vDt x) :
    joinTruncationCommutator ρ h δ c₁ c₂ b₁ (r • u + s • v) (r • uDt + s • vDt) =ᵐ[μ]
      r • joinTruncationCommutator ρ h δ c₁ c₂ b₁ u uDt +
      s • joinTruncationCommutator ρ h δ c₁ c₂ b₁ v vDt := by
  filter_upwards [hu, hv] with x hx hy
  have ht (i : I₁) := transport_linear_combination_at (x := x) (b := b₁ i)
    (e := D[ρ, h, δ]) (c := c₁ i) (p := joinTransportSymbol i) (u := u) (v := v)
    r s (hx.transport i) (hy.transport i)
  have h₁ (i : I₁) := bracket_linear_combination_at (x := x)
    (e := E[ρ, h, δ]) (c := c₁ i) (p := fun y ↦ joinT1Symbol i y.2) (u := uDt) (v := vDt)
    r s (hx.bracket₁ i) (hy.bracket₁ i)
  have h₂ (i : I₂) := bracket_linear_combination_at (x := x)
    (e := E[ρ, h, δ]) (c := c₂ i) (p := fun y ↦ joinT2Symbol i y.2) (u := u) (v := v)
    r s (hx.bracket₂ i) (hy.bracket₂ i)
  simp only [joinTruncationCommutator, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    ht, h₁, h₂, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_add, mul_smul_comm]
  abel

private theorem transport_symbol_reflect (i : I₁) (ξ : Space) :
    joinTransportSymbol i (-ξ) = conj (joinTransportSymbol i ξ) := by
  cases i with
  | none => simp only [joinTransportSymbol, Option.elim_none, map_one]
  | some j => simp only [joinTransportSymbol, Option.elim_some, PiLp.neg_apply,
      Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul]

private theorem t2_symbol_reflect (i : I₂) (ξ : Space) :
    joinT2Symbol i (-ξ) = conj (joinT2Symbol i ξ) := by
  rcases i with _ | (i | ⟨i, j⟩)
  · simp only [joinT2Symbol, Option.elim_none, map_one]
  · exact transport_symbol_reflect (some i) ξ
  · simp only [joinT2Symbol, Option.elim_some, Sum.elim_inr, t1_eq_transport,
      transport_symbol_reflect, map_mul]

private theorem joint_hermitian_mul {μ : Measure ST} {u v : ST → ℂ}
    (hu : joint_hermitian_ae μ u) (hv : joint_hermitian_ae μ v) :
    joint_hermitian_ae μ (u * v) := by
  filter_upwards [hu, hv] with x hux hvx
  simp only [Pi.mul_apply, hux, hvx, map_mul]

private theorem convolution_reflect_at {c v : Space → ℂ} (hc : hermitian_ae c)
    (hv : hermitian_ae v) (ξ : Space) :
    complexConvolution c v (-ξ) = conj (complexConvolution c v ξ) := by
  have hneg := (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  have hshift := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hv
  unfold complexConvolution
  rw [← hneg.integral_comp measurableEmbedding_neg (fun z ↦ c z * v (-ξ - z)), ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hc, hshift] with z hcz hvz
  change v (-(ξ - z)) = conj (v (ξ - z)) at hvz
  change c (-z) * v (-ξ - (-z)) = conj (c z * v (ξ - z))
  rw [neg_sub_neg, ← neg_sub ξ z, hcz, hvz, map_mul]

private theorem joint_hermitian_convolution {ν : Measure ℝ} {c v : ST → ℂ}
    (hc : joint_hermitian_ae (ν.prod volume) c)
    (hv : joint_hermitian_ae (ν.prod volume) v) :
    joint_hermitian_ae (ν.prod volume)
      (fun x : ST ↦ complexConvolution (fun z ↦ c (x.1, z)) (fun η ↦ v (x.1, η)) x.2) := by
  have htime : ∀ᵐ a ∂ν,
      hermitian_ae (fun z ↦ c (a, z)) ∧ hermitian_ae (fun η ↦ v (a, η)) :=
    (ae_ae_of_ae_prod hc).and (ae_ae_of_ae_prod hv)
  exact (quasiMeasurePreserving_fst.ae htime).mono fun x hx ↦
    convolution_reflect_at hx.1 hx.2 x.2

private theorem joint_hermitian_sum {ι : Type*} [Fintype ι] {μ : Measure ST}
    {f : ι → ST → ℂ} (hf : ∀ i, joint_hermitian_ae μ (f i)) :
    joint_hermitian_ae μ (∑ i, f i) := by
  simpa only [one_smul] using
    joint_hermitian_ae.sum_smul Finset.univ (fun _ ↦ 1) f (fun i _ ↦ hf i)

/-- The spatial truncation bracket preserves joint Hermitian symmetry when its
error profile, density, symbol, and field are Hermitian. -/
theorem joint_hermitian_ae.joinTruncationBracket {ν : Measure ℝ} {e c p u : ST → ℂ}
    (he : joint_hermitian_ae (ν.prod volume) e)
    (hc : joint_hermitian_ae (ν.prod volume) c)
    (hp : joint_hermitian_ae (ν.prod volume) p)
    (hu : joint_hermitian_ae (ν.prod volume) u) :
    joint_hermitian_ae (ν.prod volume) (NLW.joinTruncationBracket e c p u) := by
  have hpu := joint_hermitian_mul hp hu
  exact (joint_hermitian_convolution hc (joint_hermitian_mul he hpu)).sub
    (joint_hermitian_mul he (joint_hermitian_convolution hc hpu))

/-- The first-order truncation transport preserves joint Hermitian symmetry
with a real spatially constant coefficient and a Hermitian density. -/
theorem joint_hermitian_ae.joinTruncationTransport {ν : Measure ℝ} {e c u : ST → ℂ}
    (he : joint_hermitian_ae (ν.prod volume) e)
    (hc : joint_hermitian_ae (ν.prod volume) c)
    (hu : joint_hermitian_ae (ν.prod volume) u) (b : ℝ → ℝ) (i : I₁) :
    joint_hermitian_ae (ν.prod volume) (NLW.joinTruncationTransport e b c (joinTransportSymbol i) u) := by
  have hb : joint_hermitian_ae (ν.prod volume) (fun x : ST ↦ (b x.1 : ℂ)) :=
    .of_forall fun _ ↦ (Complex.conj_ofReal _).symm
  have hp : joint_hermitian_ae (ν.prod volume) (fun x : ST ↦ joinTransportSymbol i x.2) :=
    .of_forall fun x ↦ transport_symbol_reflect i x.2
  have hv := joint_hermitian_mul he (joint_hermitian_mul hp hu)
  exact (joint_hermitian_mul hb hv).add (joint_hermitian_convolution hc hv)

private theorem joint_hermitian_truncation_jet {μ : Measure ST} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ y, (ρ y).im = 0) (h δ : ℝ) (k : ℕ) :
    joint_hermitian_ae μ (fun x : ST ↦ iteratedDeriv k (fun a ↦ joinError ρ h δ a x.2) x.1) := by
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  have hreflect := even_iteratedDeriv_joinError he k h δ x.1 x.2
  dsimp only at hreflect
  rw [hreflect, iteratedDeriv_joinError_eq_ofReal_iteratedDeriv_re he hr k x.2, Complex.conj_ofReal]

/-- The two pure time terms of the actual truncation commutator preserve
joint Hermitian symmetry. -/
theorem joinTruncationTimeTerms_hermitian {μ : Measure ST} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ y, (ρ y).im = 0) (h δ : ℝ) {w wDt : ST → ℂ}
    (hw : joint_hermitian_ae μ w) (hwDt : joint_hermitian_ae μ wDt) :
    joint_hermitian_ae μ (fun x ↦ 2 * D[ρ, h, δ] x * wDt x) ∧
    joint_hermitian_ae μ (fun x ↦ iteratedDeriv 2 (fun a ↦ joinError ρ h δ a x.2) x.1 * w x) := by
  have hDt : joint_hermitian_ae μ D[ρ, h, δ] := by
    simpa only [iteratedDeriv_one] using joint_hermitian_truncation_jet (μ := μ) he hr h δ 1
  have hTwo : joint_hermitian_ae μ (fun _ : ST ↦ (2 : ℂ)) :=
    .of_forall fun _ ↦ (map_ofNat conj 2).symm
  exact ⟨joint_hermitian_mul (joint_hermitian_mul hTwo hDt) hwDt,
    joint_hermitian_mul (joint_hermitian_truncation_jet he hr h δ 2) hw⟩

/-- All five terms of the actual truncation commutator preserve joint
Hermitian symmetry for a real, even physical cutoff and Hermitian densities.
The constant coefficients are real by their type. -/
theorem joinTruncationCommutator_hermitian {ν : Measure ℝ} {ρ : 𝓢(Space, ℂ)}
    (he : Function.Even ρ) (hr : ∀ y, (ρ y).im = 0) (h δ : ℝ)
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} (b₁ : I₁ → ℝ → ℝ) {w wDt : ST → ℂ}
    (hc₁ : ∀ i, joint_hermitian_ae (ν.prod volume) (c₁ i))
    (hc₂ : ∀ i, joint_hermitian_ae (ν.prod volume) (c₂ i))
    (hw : joint_hermitian_ae (ν.prod volume) w)
    (hwDt : joint_hermitian_ae (ν.prod volume) wDt) :
    joint_hermitian_ae (ν.prod volume) (joinTruncationCommutator ρ h δ c₁ c₂ b₁ w wDt) := by
  have hE : joint_hermitian_ae (ν.prod volume) E[ρ, h, δ] := by
    simpa only [iteratedDeriv_zero] using
      joint_hermitian_truncation_jet (μ := ν.prod volume) he hr h δ 0
  have hD : joint_hermitian_ae (ν.prod volume) D[ρ, h, δ] := by
    simpa only [iteratedDeriv_one] using
      joint_hermitian_truncation_jet (μ := ν.prod volume) he hr h δ 1
  obtain ⟨hTime₁, hTime₂⟩ := joinTruncationTimeTerms_hermitian he hr h δ hw hwDt
  have hTransport := joint_hermitian_sum fun i ↦ hD.joinTruncationTransport (hc₁ i) hw (b₁ i) i
  have hBracket₁ := joint_hermitian_sum fun (i : I₁) ↦
    hE.joinTruncationBracket (p := fun x ↦ joinT1Symbol i x.2) (hc₁ i) (.of_forall fun x ↦ by
      simpa only [t1_eq_transport] using transport_symbol_reflect i x.2) hwDt
  have hBracket₂ := joint_hermitian_sum fun (i : I₂) ↦
    hE.joinTruncationBracket (p := fun x ↦ joinT2Symbol i x.2)
      (hc₂ i) (.of_forall fun x ↦ t2_symbol_reflect i x.2) hw
  exact ((hTime₁.add hTime₂).add hTransport).add (hBracket₁.add hBracket₂)

end NLW
