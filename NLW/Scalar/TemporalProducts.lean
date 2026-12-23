module

public import NLW.Scalar.TemporalYoung

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacetime estimates for the temporal equation's spatial products -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal NNReal

local notation "dx" => (volume : Measure Space)
local notation "H" => sourceScheduleScale

private theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℂ} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ ^ (2 : ℕ) = ∫⁻ z, ‖u z‖ₑ ^ (2 : ℕ) ∂μ := by
  simp_rw [← ENNReal.rpow_natCast]
  exact eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu

/-- Fubini for the squared spatial Fourier norm, expressed with extended norms
so it applies before finiteness of the spacetime norm is known. -/
theorem spacetime_eLpNorm_sq_eq_lintegral {ν : Measure ℝ} [SFinite ν]
    {f : ℝ × Space → ℂ} (hf : AEStronglyMeasurable f (ν.prod dx)) :
    eLpNorm f 2 (ν.prod dx) ^ (2 : ℕ) =
      ∫⁻ a, eLpNorm (fun x ↦ f (a, x)) 2 dx ^ (2 : ℕ) ∂ν := by
  rw [eLpNorm_two_sq hf, lintegral_prod _ (hf.eNorm.pow_const _)]
  exact lintegral_congr_ae (hf.prodMk_left.mono fun _ ha ↦ (eLpNorm_two_sq ha).symm)

private theorem spacetime_memLp_slices {ν : Measure ℝ} [SFinite ν]
    {f : ℝ × Space → ℂ} (hf : MemLp f 2 (ν.prod dx)) :
    ∀ᵐ a ∂ν, MemLp (fun x ↦ f (a, x)) 2 dx := by
  have hi : Integrable (fun z ↦ ‖f z‖ ^ (2 : ℝ)) (ν.prod dx) :=
    hf.integrable_norm_rpow (by norm_num) (by norm_num)
  filter_upwards [hi.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with a ha ham
  exact (integrable_norm_rpow_iff ham (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).1 (by simpa only [ENNReal.toReal_ofNat] using ha)

/-- A uniform spatial norm bound at almost every time gives the same bound
on the product measure. -/
theorem spacetime_memLp_two_of_slice_bound {ν : Measure ℝ} [SFinite ν]
    {f g : ℝ × Space → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : MemLp f 2 (ν.prod dx)) (hg : AEStronglyMeasurable g (ν.prod dx))
    (h : ∀ᵐ a ∂ν, MemLp (fun x ↦ f (a, x)) 2 dx →
      MemLp (fun x ↦ g (a, x)) 2 dx ∧
        lpNorm (fun x ↦ g (a, x)) 2 dx ≤ C * lpNorm (fun x ↦ f (a, x)) 2 dx) :
    MemLp g 2 (ν.prod dx) ∧ lpNorm g 2 (ν.prod dx) ≤ C * lpNorm f 2 (ν.prod dx) := by
  have hfin := spacetime_memLp_slices hf
  have hpow : eLpNorm g 2 (ν.prod dx) ^ (2 : ℕ) ≤
      (ENNReal.ofReal C * eLpNorm f 2 (ν.prod dx)) ^ (2 : ℕ) := by
    rw [spacetime_eLpNorm_sq_eq_lintegral hg, mul_pow,
      spacetime_eLpNorm_sq_eq_lintegral hf.aestronglyMeasurable, ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono_ae
    filter_upwards [h, hfin] with a ha hfa
    obtain ⟨hga, hn⟩ := ha hfa
    rw [← mul_pow]
    apply pow_le_pow_left _ 2
    rw [← ofReal_lpNorm hga, ← ofReal_lpNorm hfa, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hn
  have hn : eLpNorm g 2 (ν.prod dx) ≤ ENNReal.ofReal C * eLpNorm f 2 (ν.prod dx) :=
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp (by
      simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat] using hpow)
  have htop : ENNReal.ofReal C * eLpNorm f 2 (ν.prod dx) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have hgLp : MemLp g 2 (ν.prod dx) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 (hn.trans_lt htop)
  refine ⟨hgLp, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hn

/-- The spatial Fourier multiplier with diagonal coefficient and a
convolution kernel, applied after a spatial differentiation symbol. -/
@[expose] noncomputable def temporalFourierProduct
    (c₀ : ℝ → ℂ) (c p v : ℝ × Space → ℂ) (z : ℝ × Space) : ℂ :=
  c₀ z.1 * (p z * v z) +
    complexConvolution (fun y ↦ c (z.1, y)) (fun y ↦ p (z.1, y) * v (z.1, y)) z.2

private theorem aestronglyMeasurable_temporal_convolution_integrand {ν : Measure ℝ} [SFinite ν]
    {c v : ℝ × Space → ℂ} (hc : AEStronglyMeasurable c (ν.prod dx))
    (hv : AEStronglyMeasurable v (ν.prod dx)) :
    AEStronglyMeasurable (fun q : (ℝ × Space) × Space ↦ c (q.1.1, q.2) * v (q.1.1, q.1.2 - q.2))
      ((ν.prod dx).prod dx) := by
  let Fc := fun q : (ℝ × Space) × Space ↦ (q.1.1, q.2)
  let Fv := fun q : (ℝ × Space) × Space ↦ (q.1.1, q.1.2 - q.2)
  have hFc : QuasiMeasurePreserving Fc ((ν.prod dx).prod dx) (ν.prod dx) := by
    exact (((MeasurePreserving.id ν).quasiMeasurePreserving).prodMap
      (Measure.quasiMeasurePreserving_snd (μ := dx) (ν := dx))).comp
        (measurePreserving_prodAssoc ν dx dx).quasiMeasurePreserving
  have hFv : QuasiMeasurePreserving Fv ((ν.prod dx).prod dx) (ν.prod dx) := by
    apply QuasiMeasurePreserving.prod_of_left
      (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).aemeasurable)
    exact .of_forall fun y ↦ by
      change QuasiMeasurePreserving (fun ax : ℝ × Space ↦ (ax.1, ax.2 - y))
        (ν.prod dx) (ν.prod dx)
      simp_rw [sub_eq_add_neg]
      exact ((MeasurePreserving.id ν).prod
        (measurePreserving_add_right dx (-y))).quasiMeasurePreserving
  exact (hc.comp_quasiMeasurePreserving hFc).mul (hv.comp_quasiMeasurePreserving hFv)

/-- Joint almost-everywhere strong measurability of the actual convolution
integral, with Lebesgue measure in both spatial variables. -/
theorem aestronglyMeasurable_temporal_convolution {ν : Measure ℝ} [SFinite ν]
    {c v : ℝ × Space → ℂ} (hc : AEStronglyMeasurable c (ν.prod dx))
    (hv : AEStronglyMeasurable v (ν.prod dx)) :
    AEStronglyMeasurable (fun z : ℝ × Space ↦
      complexConvolution (fun y ↦ c (z.1, y)) (fun y ↦ v (z.1, y)) z.2) (ν.prod dx) :=
  (aestronglyMeasurable_temporal_convolution_integrand hc hv).integral_prod_right'

/-- For a jointly measurable Fourier integrand modulo null sets, iterated
almost-everywhere absolute convergence gives absolute convergence almost
everywhere in spacetime. -/
theorem ae_integrable_temporal_convolution {ν : Measure ℝ} [SFinite ν]
    {c v : ℝ × Space → ℂ} (hc : AEStronglyMeasurable c (ν.prod dx))
    (hv : AEStronglyMeasurable v (ν.prod dx))
    (hi : ∀ᵐ a ∂ν, ∀ᵐ x : Space, Integrable (fun z ↦ c (a, z) * v (a, x - z))) :
    ∀ᵐ ax ∂(ν.prod dx), Integrable (fun z ↦ c (ax.1, z) * v (ax.1, ax.2 - z)) := by
  let f := fun q : (ℝ × Space) × Space ↦ c (q.1.1, q.2) * v (q.1.1, q.1.2 - q.2)
  have hf : AEStronglyMeasurable f ((ν.prod dx).prod dx) :=
    aestronglyMeasurable_temporal_convolution_integrand hc hv
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hm : MeasurableSet {ax : ℝ × Space | Integrable (fun z ↦ g (ax, z)) dx} := by
    have hg' (ax : ℝ × Space) : StronglyMeasurable (fun z ↦ g (ax, z)) :=
      hg.comp_measurable measurable_prodMk_left
    simp_rw [Integrable, (hg' _).aestronglyMeasurable, true_and, hasFiniteIntegral_iff_eNorm]
    exact measurableSet_lt (Measurable.lintegral_prod_right hg.measurable.eNorm) measurable_const
  have hfg := Measure.ae_ae_of_ae_prod hf.ae_eq_mk
  have hga : ∀ᵐ ax ∂(ν.prod dx), Integrable (fun z ↦ g (ax, z)) dx := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hi, Measure.ae_ae_of_ae_prod hfg] with a ha he
    filter_upwards [ha, he] with x hx heq
    exact (integrable_congr heq).1 hx
  filter_upwards [hga, hfg] with ax hax heq
  exact (integrable_congr heq).2 hax

/-- Joint almost-everywhere strong measurability of the sum of the diagonal
and convolution parts of the multiplier. -/
theorem aestronglyMeasurable_temporalFourierProduct {ν : Measure ℝ} [SFinite ν]
    {c₀ : ℝ → ℂ} {c p v : ℝ × Space → ℂ}
    (hc₀ : AEStronglyMeasurable c₀ ν) (hc : AEStronglyMeasurable c (ν.prod dx))
    (hp : AEStronglyMeasurable p (ν.prod dx)) (hv : AEStronglyMeasurable v (ν.prod dx)) :
    AEStronglyMeasurable (temporalFourierProduct c₀ c p v) (ν.prod dx) :=
  ((hc₀.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul (hp.mul hv)).add
    (aestronglyMeasurable_temporal_convolution hc (hp.mul hv))

/-- The common polynomial factors are jointly measurable for a measurable
choice of the spatial scale. -/
theorem measurable_temporalSpatialFactor_spacetime {σ : ℝ → ℝ} (hσ : Measurable σ)
    (k : ℕ) (r q : ℝ) :
    Measurable (fun z : ℝ × Space ↦ temporalSpatialFactor (σ z.1) k r q z.2) := by
  have hσ' := hσ.comp (measurable_fst : Measurable (Prod.fst : ℝ × Space → ℝ))
  have hbr := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × Space → Space))
  unfold temporalSpatialFactor temporalMu thresholdD4
  exact (((((hσ'.pow_const (5 : ℕ)).mul hbr).pow_const (4 : ℕ)).const_add 1).pow_const k
    |>.mul (hbr.pow_const r)).mul ((hbr.add hσ'.inv).pow_const q)

variable {A t K : ℕ → ℝ}
variable (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "W" => smoothScheduleWeight hB t K
local notation "S" => sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB

/-- The spacetime Fourier weight with the common polynomial factors and an
optional inverse temporal power, evaluated at a possibly frozen time. -/
@[expose] noncomputable def temporalProductWeight (t K : ℕ → ℝ)
    (γ h δ s : ℝ) (τ : ℝ → ℝ) (k : ℕ) (r q : ℝ) (m : ℕ) (z : ℝ × Space) : ℝ :=
  smoothScheduleWeight hB t K γ h δ s (τ z.1) (japaneseBracket z.2) *
    temporalSpatialFactor (H h δ (τ z.1)) k r q z.2 *
      (temporalMu (H h δ (τ z.1)) z.2 ^ m)⁻¹

/-- The product weight is jointly measurable, including at a frozen time. -/
theorem measurable_temporalProductWeight {γ h δ s : ℝ} {τ : ℝ → ℝ}
    (ht : ∀ i, 0 < t i) (hτ : Measurable τ) (k : ℕ) (r q : ℝ) (m : ℕ) :
    Measurable (temporalProductWeight hB t K γ h δ s τ k r q m) := by
  have hσ : Measurable (fun a ↦ H h δ (τ a)) :=
    (((measurable_const.mul hτ).exp).const_mul h)
  have hW := (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s).1.comp
    ((hτ.comp measurable_fst).prodMk measurable_snd)
  have hμ : Measurable (fun z : ℝ × Space ↦ temporalMu (H h δ (τ z.1)) z.2) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).add
      ((hσ.comp measurable_fst).inv)
  exact (hW.mul (measurable_temporalSpatialFactor_spacetime hσ k r q)).mul (hμ.pow_const m).inv

private theorem temporalProductWeight_pos {γ h δ s : ℝ} {τ : ℝ → ℝ}
    (hh : 0 < h) (k : ℕ) (r q : ℝ) (m : ℕ) (z : ℝ × Space) :
    0 < temporalProductWeight hB t K γ h δ s τ k r q m z := by
  have hσ : 0 < H h δ (τ z.1) := mul_pos hh (Real.exp_pos _)
  exact mul_pos (mul_pos (Real.exp_pos _) (mul_pos (mul_pos (pow_pos (thresholdD4_pos _ _) k)
    (Real.rpow_pos_of_pos (japaneseBracket_pos _) _))
    (Real.rpow_pos_of_pos (add_pos (japaneseBracket_pos _) (inv_pos.mpr hσ)) _)))
    (inv_pos.mpr (pow_pos (add_pos (japaneseBracket_pos _) (inv_pos.mpr hσ)) _))

private theorem temporalFourierProduct_spacetime_of_young {ν : Measure ℝ} [SFinite ν]
    {γ h δ s s' κ B C : ℝ} {τ : ℝ → ℝ} {k m : ℕ} {r q : ℝ}
    {c₀ : ℝ → ℂ} {c p v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hτ : Measurable τ) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hs : s ≤ s') (hκ : 0 < κ) (hK : ∀ i, κ ≤ K i) (hB₀ : 0 ≤ B) (hC : 0 ≤ C)
    (hc₀ : AEStronglyMeasurable c₀ ν) (hc : Measurable c) (hp : Measurable p)
    (hpoint : ∀ᵐ a ∂ν, ‖c₀ a‖ ≤ B ∧ ∀ x, ‖p (a, x)‖ ≤ japaneseBracket x ^ m)
    (hyoung : ∀ᵐ a ∂ν,
      let U := fun x : Space ↦ temporalProductWeight hB t K γ h δ s τ k r q 0 (a, x)
      let V := fun x : Space ↦ temporalProductWeight hB t K γ h δ s' τ k r q m (a, x)
      let F := fun x : Space ↦ complexConvolution (fun y ↦ c (a, y))
        (fun y ↦ p (a, y) * v (a, y)) x
      MemLp (fun x ↦ U x • v (a, x)) 2 dx →
        (∀ᵐ x : Space, Integrable (fun z ↦ c (a, z) * (p (a, x - z) * v (a, x - z)))) ∧
        MemLp (fun x ↦ V x • F x) 2 dx ∧
        lpNorm (fun x ↦ V x • F x) 2 dx ≤ C * lpNorm (fun x ↦ U x • v (a, x)) 2 dx) :
    let U := temporalProductWeight hB t K γ h δ s τ k r q 0
    let V := temporalProductWeight hB t K γ h δ s' τ k r q m
    MemLp (fun z ↦ U z • v z) 2 (ν.prod dx) →
      (∀ᵐ ax ∂(ν.prod dx),
        Integrable (fun z ↦ c (ax.1, z) * (p (ax.1, ax.2 - z) * v (ax.1, ax.2 - z)))) ∧
      MemLp (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ≤
        (B + C) * lpNorm (fun z ↦ U z • v z) 2 (ν.prod dx) := by
  intro U V hv
  have hU : Measurable U := measurable_temporalProductWeight hB ht hτ k r q 0
  have hV : Measurable V := measurable_temporalProductWeight hB ht hτ k r q m
  have hv' : AEStronglyMeasurable v (ν.prod dx) := by
    refine (hU.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
    exact inv_smul_smul₀ (temporalProductWeight_pos hB hh k r q 0 z).ne' (v z)
  refine ⟨?_, spacetime_memLp_two_of_slice_bound (add_nonneg hB₀ hC) hv
    (hV.aestronglyMeasurable.smul
      (aestronglyMeasurable_temporalFourierProduct hc₀ hc.aestronglyMeasurable hp.aestronglyMeasurable hv')) ?_⟩
  · apply ae_integrable_temporal_convolution hc.aestronglyMeasurable (hp.aestronglyMeasurable.mul hv')
    filter_upwards [hyoung, spacetime_memLp_slices hv] with a ha hfa
    exact (ha hfa).1
  · filter_upwards [hpoint, hyoung] with a ha hya
    intro hfa
    obtain ⟨_, hy, hyN⟩ := hya hfa
    let D := fun x : Space ↦ V (a, x) • (c₀ a * (p (a, x) * v (a, x)))
    let F := fun x : Space ↦ V (a, x) • complexConvolution (fun y ↦ c (a, y))
      (fun y ↦ p (a, y) * v (a, y)) x
    have hH : 0 < H h δ (τ a) := mul_pos hh (Real.exp_pos _)
    obtain ⟨hD, hDN⟩ := smoothScheduleWeight_constant_symbol hB ht hδ hs
      (fun i ↦ hκ.le.trans (hK i)) hH (hp.comp measurable_prodMk_left) ha.2
      (by simpa only [U, temporalProductWeight, pow_zero, inv_one, mul_one] using hfa)
    change MemLp D 2 dx at hD
    change MemLp F 2 dx at hy
    have hsum : (fun x ↦ V (a, x) • temporalFourierProduct c₀ c p v (a, x)) = D + F := by
      funext x
      simp only [temporalFourierProduct, smul_add, Pi.add_apply, D, F]
    rw [hsum]
    refine ⟨hD.add hy, (lpNorm_add_le hD (by norm_num)).trans ?_⟩
    have hb : lpNorm D 2 dx ≤ B * lpNorm (fun x ↦ U (a, x) • v (a, x)) 2 dx := by
      refine (show lpNorm D 2 dx ≤ ‖c₀ a‖ * lpNorm (fun x ↦ U (a, x) • v (a, x)) 2 dx from
        by simpa only [D, U, V, temporalProductWeight, pow_zero, inv_one, mul_one, Function.comp_apply] using hDN).trans ?_
      exact mul_le_mul_of_nonneg_right ha.1 lpNorm_nonneg
    rw [add_mul]
    exact add_le_add hb hyN

/-- Spacetime Young estimate for a spatially constant coefficient plus a
compact coefficient remainder in Fourier variables. The threshold gap
specifies the tail region. A symbol of order m is absorbed by the output
power of the inverse temporal scale. The result applies in particular
to orders zero, one and two in the temporal equation. -/
theorem smoothScheduleWeight_temporal_product {ν : Measure ℝ} [SFinite ν]
    {γ h δ s s' κ B M R : ℝ} {k m : ℕ} {r q : ℝ}
    {c₀ : ℝ → ℂ} {c p v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ)
    (hs : s < s') (hκ : 0 < κ) (hK : ∀ i, κ ≤ K i)
    (hk : k ≤ 1) (hrq : |r| + |q| ≤ 4)
    (hB₀ : 0 ≤ B) (hM₀ : 0 ≤ M) (hR₀ : 0 ≤ R)
    (hc₀ : AEStronglyMeasurable c₀ ν) (hc : Measurable c) (hp : Measurable p)
    (hpoint : ∀ᵐ a ∂ν, 0 ≤ a ∧ ‖c₀ a‖ ≤ B ∧ ∀ x, ‖p (a, x)‖ ≤ japaneseBracket x ^ m)
    (hcoeff : ∀ᵐ a ∂ν,
      let Q := fun z : Space ↦ japaneseBracket z ^ (8 + m) * ‖c (a, z)‖
      Integrable Q ∧ (∫ z, Q z) ≤ M ∧
        (H h δ a) ^ (-((S a).card : ℝ) / 32) *
          (∫ z in {z : Space | (s' - s) * κ / H h δ a ≤ ‖z‖}, Q z) ≤ R) :
    let U := temporalProductWeight hB t K γ h δ s id k r q 0
    let V := temporalProductWeight hB t K γ h δ s' id k r q m
    MemLp (fun z ↦ U z • v z) 2 (ν.prod dx) →
      (∀ᵐ ax ∂(ν.prod dx),
        Integrable (fun z ↦ c (ax.1, z) * (p (ax.1, ax.2 - z) * v (ax.1, ax.2 - z)))) ∧
      MemLp (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ≤
        (B + (2 : ℝ) ^ (8 + m) * (M + R)) * lpNorm (fun z ↦ U z • v z) 2 (ν.prod dx) := by
  apply temporalFourierProduct_spacetime_of_young hB ht measurable_id hh hδ hs.le hκ hK
    hB₀ (by positivity) hc₀ hc hp (hpoint.mono fun _ ha ↦ ha.2)
  filter_upwards [hpoint, hcoeff] with a ha hca
  intro U V F hv
  have hH : 0 < H h δ a := mul_pos hh (Real.exp_pos _)
  have hY := smoothScheduleWeight_young hB (γ := γ) (v := fun x ↦ v (a, x)) ht hA hh hh₁ hδ ha.1 hs.le hK hH hk hrq
    (show Measurable (fun x : Space ↦ c (a, x)) from hc.comp measurable_prodMk_left)
    (show Measurable (fun x : Space ↦ p (a, x)) from hp.comp measurable_prodMk_left) ha.2.2
    hca.1 hca.2.1 hca.2.2
  simpa only [U, V, F, temporalProductWeight, id_eq, pow_zero, inv_one, mul_one] using
    hY (by simpa only [U, temporalProductWeight, id_eq, pow_zero, inv_one, mul_one] using hv)

/-- The same spacetime estimate with the schedule and polynomial scale frozen
at the left endpoint of each short cell. The coefficients still depend on the
actual time. The two intermediate threshold factors leave room for the
comparisons from the frozen schedule to the live schedule and back. -/
theorem exists_smoothScheduleWeight_temporal_product_frozen
    {γ h δ s s₁ s₂ s' κ r q : ℝ} {k m : ℕ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs : 0 < s) (hs₁ : s < s₁) (hs₂ : s₁ < s₂) (hs' : s₂ < s')
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hK₀ : 1 ≤ K 0) (hK : ∀ i, 2 * K i ≤ K (i + 1))
    (hκ : 0 < κ) (hmin : ∀ i, κ ≤ K i)
    (hcap : ∀ i a, A i - Real.sqrt (A i) ≤ a →
      K i ≤ Real.log (H h δ a)⁻¹ ^ (1 / 16 : ℝ))
    (hk : k ≤ 1) (hrq : |r| + |q| ≤ 4) :
    ∃ T : ℝ, ∀ {ν : Measure ℝ} [SFinite ν] {τ : ℝ → ℝ} {B M R : ℝ}
      {c₀ : ℝ → ℂ} {c p v : ℝ × Space → ℂ},
      Measurable τ →
      (∀ᵐ a ∂ν, T ≤ τ a ∧ a ∈ Icc (τ a) (τ a + 2 * H h δ (τ a))) →
      0 ≤ B → 0 ≤ M → 0 ≤ R →
      AEStronglyMeasurable c₀ ν → Measurable c → Measurable p →
      (∀ᵐ a ∂ν, ‖c₀ a‖ ≤ B ∧ ∀ x, ‖p (a, x)‖ ≤ japaneseBracket x ^ m) →
      (∀ᵐ a ∂ν,
        let Q := fun z : Space ↦ japaneseBracket z ^ (8 + m) * ‖c (a, z)‖
        Integrable Q ∧ (∫ z, Q z) ≤ M ∧
          (H h δ a) ^ (-((S a).card : ℝ) / 32) *
            (∫ z in {z : Space | (s₂ - s₁) * κ / H h δ a ≤ ‖z‖}, Q z) ≤ R) →
      let U := temporalProductWeight hB t K γ h δ s τ k r q 0
      let V := temporalProductWeight hB t K γ h δ s' τ k r q m
      MemLp (fun z ↦ U z • v z) 2 (ν.prod dx) →
        (∀ᵐ ax ∂(ν.prod dx),
          Integrable (fun z ↦ c (ax.1, z) * (p (ax.1, ax.2 - z) * v (ax.1, ax.2 - z)))) ∧
        MemLp (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ∧
        lpNorm (fun z ↦ V z • temporalFourierProduct c₀ c p v z) 2 (ν.prod dx) ≤
          (B + (2 : ℝ) ^ (9 + m) * (M + R)) * lpNorm (fun z ↦ U z • v z) 2 (ν.prod dx) := by
  obtain ⟨T, hY⟩ := exists_smoothScheduleWeight_frozen_young hB (γ := γ) (m := m)
    hh hh₁ hδ hγ hs hs₁ hs₂ hs' ht hA hgap hK₀ hK hmin hcap hk hrq
  refine ⟨T, ?_⟩
  intro ν _ τ B M R c₀ c p v hτ hcell hB₀ hM₀ hR₀ hc₀ hc hp hpoint hcoeff
  apply temporalFourierProduct_spacetime_of_young hB ht hτ hh hδ.le
    (hs₁.trans (hs₂.trans hs')).le hκ hmin hB₀ (by positivity) hc₀ hc hp hpoint
  filter_upwards [hcell, hpoint, hcoeff] with a hca ha hcoef
  intro U V F hv
  have hy := hY (τ a) hca.1 a hca.2 (v := fun x ↦ v (a, x))
    (show Measurable (fun x : Space ↦ c (a, x)) from hc.comp measurable_prodMk_left)
    (show Measurable (fun x : Space ↦ p (a, x)) from hp.comp measurable_prodMk_left) ha.2
    hcoef.1 hcoef.2.1 hcoef.2.2
  simpa only [U, V, F, temporalProductWeight, pow_zero, inv_one, mul_one] using
    hy (by simpa only [U, temporalProductWeight, pow_zero, inv_one, mul_one] using hv)

/-- An inverse temporal power may be carried as a common factor through a
subsequent order-zero multiplication, such as the spatial cutoff. -/
theorem temporalProductWeight_move_order {γ h δ s r q : ℝ} (hh : 0 < h)
    (τ : ℝ → ℝ) (k m n : ℕ) (z : ℝ × Space) :
    temporalProductWeight hB t K γ h δ s τ k r q (m + n) z =
      temporalProductWeight hB t K γ h δ s τ k r (q - (m : ℝ)) n z := by
  have hH : 0 < H h δ (τ z.1) := mul_pos hh (Real.exp_pos _)
  have hμ : 0 < temporalMu (H h δ (τ z.1)) z.2 :=
    add_pos (japaneseBracket_pos _) (inv_pos.mpr hH)
  rw [temporalProductWeight, temporalProductWeight, temporalSpatialFactor, temporalSpatialFactor,
    Real.rpow_sub hμ, Real.rpow_natCast, div_eq_mul_inv, pow_add, mul_inv]
  ring

private theorem temporal_memLp_transfer {ν : Measure ℝ} {U V : ℝ × Space → ℝ}
    {v : ℝ × Space → ℂ} {C : ℝ}
    (hU : Measurable U) (hV : Measurable V) (hU₀ : ∀ z, 0 < U z)
    (hC : 0 ≤ C) (hle : ∀ z, |V z| ≤ C * U z)
    (hv : MemLp (fun z ↦ U z • v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ V z • v z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ V z • v z) 2 (ν.prod dx) ≤
        C * lpNorm (fun z ↦ U z • v z) 2 (ν.prod dx) := by
  have ha : AEStronglyMeasurable v (ν.prod dx) := by
    refine (hU.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
    exact inv_smul_smul₀ (hU₀ z).ne' (v z)
  let f := fun z ↦ V z • v z
  let g := fun z ↦ C • (U z • v z)
  have hf : AEStronglyMeasurable f (ν.prod dx) := hV.aestronglyMeasurable.smul ha
  have hg : MemLp g 2 (ν.prod dx) := hv.const_smul C
  have hfg (z : ℝ × Space) : ‖f z‖ ≤ ‖g z‖ := by
    simp only [f, g, norm_smul, Real.norm_eq_abs (V z), Real.norm_of_nonneg (hU₀ z).le,
      Real.norm_of_nonneg hC, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle z) (norm_nonneg _)
  refine ⟨hg.of_le hf (.of_forall hfg), ?_⟩
  calc
    lpNorm f 2 (ν.prod dx) ≤ lpNorm (fun z ↦ ‖g z‖) 2 (ν.prod dx) :=
      lpNorm_mono_real hg.norm hfg
    _ = _ := by
      rw [lpNorm_norm hg.aestronglyMeasurable]
      change lpNorm (C • (fun z ↦ U z • v z)) 2 (ν.prod dx) = _
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]

/-- Increasing the inverse temporal order is contractive since the temporal
scale is at least one. In particular an order-one term can be used in the
order-two right-hand side of the temporal equation. -/
theorem temporalProductWeight_memLp_of_le_order {ν : Measure ℝ} {γ h δ s r q : ℝ}
    {τ : ℝ → ℝ} {k m n : ℕ} {v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hτ : Measurable τ) (hmn : m ≤ n)
    (hv : MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q m z • v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q n z • v z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q n z • v z) 2 (ν.prod dx) ≤
        lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q m z • v z) 2 (ν.prod dx) := by
  have hle (z : ℝ × Space) : temporalProductWeight hB t K γ h δ s τ k r q n z ≤
      1 * temporalProductWeight hB t K γ h δ s τ k r q m z := by
    rw [one_mul]
    have hH : 0 < H h δ (τ z.1) := mul_pos hh (Real.exp_pos _)
    have hμ : 1 ≤ temporalMu (H h δ (τ z.1)) z.2 :=
      (one_le_japaneseBracket _).trans (le_add_of_nonneg_right (inv_nonneg.mpr hH.le))
    unfold temporalProductWeight
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hμ) m) (pow_le_pow_right₀ hμ hmn)
    · simpa only [temporalProductWeight, pow_zero, inv_one, mul_one] using
        (temporalProductWeight_pos (t := t) (K := K) (γ := γ) (δ := δ) (s := s)
          (τ := τ) hB hh k r q 0 z).le
  simpa only [one_mul] using temporal_memLp_transfer
    (measurable_temporalProductWeight hB ht hτ k r q m)
    (measurable_temporalProductWeight hB ht hτ k r q n)
    (temporalProductWeight_pos hB hh k r q m)
    zero_le_one (fun z ↦ (abs_of_pos (temporalProductWeight_pos hB hh k r q n z)).symm ▸ hle z) hv

private theorem temporalProductWeight_plain {γ h δ s : ℝ} (τ : ℝ → ℝ) (m : ℕ)
    (z : ℝ × Space) :
    temporalProductWeight hB t K γ h δ s τ 0 0 0 m z =
      W γ h δ s (τ z.1) (japaneseBracket z.2) *
        (temporalMu (H h δ (τ z.1)) z.2 ^ m)⁻¹ := by
  simp only [temporalProductWeight, temporalSpatialFactor, pow_zero, Real.rpow_zero, mul_one]

/-- A source in the cutoff estimate with a bracket inverse also lies in the
output space for the order-two time equation, with constant one. -/
theorem temporalProductWeight_source_memLp {ν : Measure ℝ} {γ h δ s : ℝ}
    {τ : ℝ → ℝ} {F : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hτ : Measurable τ)
    (hF : MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s τ 0 (-1) 0 0 z • F z)
      2 (ν.prod dx)) :
    MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s τ 0 0 0 2 z • F z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s τ 0 0 0 2 z • F z) 2 (ν.prod dx) ≤
        lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s τ 0 (-1) 0 0 z • F z) 2 (ν.prod dx) := by
  have hle (z : ℝ × Space) :
      temporalProductWeight hB t K γ h δ s τ 0 0 0 2 z ≤
        1 * temporalProductWeight hB t K γ h δ s τ 0 (-1) 0 0 z := by
    rw [one_mul, temporalProductWeight_plain]
    have hH : 0 < H h δ (τ z.1) := mul_pos hh (Real.exp_pos _)
    have hb : japaneseBracket z.2 ≤ temporalMu (H h δ (τ z.1)) z.2 :=
      le_add_of_nonneg_right (inv_nonneg.mpr hH.le)
    have hμ : 1 ≤ temporalMu (H h δ (τ z.1)) z.2 := (one_le_japaneseBracket _).trans hb
    have hsq : temporalMu (H h δ (τ z.1)) z.2 ≤ temporalMu (H h δ (τ z.1)) z.2 ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (zero_le_one.trans hμ) hμ
    simpa only [temporalProductWeight, temporalSpatialFactor, pow_zero, Real.rpow_zero,
      mul_one, one_mul, inv_one, Real.rpow_neg_one] using
      mul_le_mul_of_nonneg_left (inv_anti₀ (japaneseBracket_pos z.2) (hb.trans hsq))
        (show 0 ≤ W γ h δ s (τ z.1) (japaneseBracket z.2) from (Real.exp_pos _).le)
  simpa only [one_mul] using temporal_memLp_transfer
    (measurable_temporalProductWeight hB ht hτ 0 (-1) 0 0)
    (measurable_temporalProductWeight hB ht hτ 0 0 0 2)
    (temporalProductWeight_pos hB hh 0 (-1) 0 0)
    zero_le_one (fun z ↦ (abs_of_pos (temporalProductWeight_pos hB hh 0 0 0 2 z)).symm ▸ hle z) hF

/-- The spatially constant potential scaled by the inverse square of the
live spatial scale is absorbed by the order-two inverse temporal factor. -/
theorem temporalProductWeight_potential_memLp {ν : Measure ℝ} {γ h δ s B : ℝ}
    {b : ℝ → ℝ} {v : ℝ × Space → ℂ}
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hb : Measurable b) (hB₀ : 0 ≤ B)
    (hb₀ : ∀ a, |b a| ≤ B)
    (hv : MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s id 0 0 0 0 z • v z)
      2 (ν.prod dx)) :
    let P := fun z : ℝ × Space ↦ ((H h δ z.1 ^ (2 : ℕ))⁻¹ * b z.1) • v z
    MemLp (fun z ↦ temporalProductWeight hB t K γ h δ s id 0 0 0 2 z • P z) 2 (ν.prod dx) ∧
      lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s id 0 0 0 2 z • P z) 2 (ν.prod dx) ≤
        B * lpNorm (fun z ↦ temporalProductWeight hB t K γ h δ s id 0 0 0 0 z • v z) 2 (ν.prod dx) := by
  intro P
  let V := temporalProductWeight hB t K γ h δ s id 0 0 0 2
  let U := temporalProductWeight hB t K γ h δ s id 0 0 0 0
  let Q := fun z : ℝ × Space ↦ V z * ((H h δ z.1 ^ (2 : ℕ))⁻¹ * b z.1)
  have hH : Measurable (fun z : ℝ × Space ↦ H h δ z.1) :=
    ((measurable_const.mul measurable_fst).exp).const_mul h
  have hQ : Measurable Q := (measurable_temporalProductWeight hB ht measurable_id 0 0 0 2).mul
    ((hH.pow_const (2 : ℕ)).inv.mul (hb.comp measurable_fst))
  have hle (z : ℝ × Space) : |Q z| ≤ B * U z := by
    let H₀ := H h δ z.1
    let μ := temporalMu H₀ z.2
    have hH₀ : 0 < H₀ := mul_pos hh (Real.exp_pos _)
    have hμ : H₀⁻¹ ≤ μ := le_add_of_nonneg_left (japaneseBracket_pos _).le
    have hμ₀ : 0 < μ := add_pos (japaneseBracket_pos _) (inv_pos.mpr hH₀)
    have hratio : (μ ^ (2 : ℕ))⁻¹ * (H₀ ^ (2 : ℕ))⁻¹ ≤ 1 := by
      rw [mul_comm, ← inv_pow H₀ 2, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hμ₀ 2), one_mul]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hH₀.le) hμ 2
    have hw : 0 ≤ W γ h δ s z.1 (japaneseBracket z.2) := (Real.exp_pos _).le
    change |V z * ((H₀ ^ (2 : ℕ))⁻¹ * b z.1)| ≤ B * U z
    rw [abs_mul, abs_mul, abs_of_pos (temporalProductWeight_pos hB hh 0 0 0 2 z),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hH₀.le 2))]
    dsimp only [V, U]
    rw [temporalProductWeight_plain, temporalProductWeight_plain]
    simp only [id_eq, pow_zero, inv_one, mul_one]
    calc
      _ = W γ h δ s z.1 (japaneseBracket z.2) *
          ((μ ^ (2 : ℕ))⁻¹ * (H₀ ^ (2 : ℕ))⁻¹ * |b z.1|) := by dsimp only [μ, H₀]; ring
      _ ≤ W γ h δ s z.1 (japaneseBracket z.2) * B := by
        apply mul_le_mul_of_nonneg_left _ hw
        simpa only [one_mul] using mul_le_mul hratio (hb₀ z.1) (abs_nonneg _) zero_le_one
      _ = _ := mul_comm _ _
  simpa only [V, U, Q, P, mul_smul] using temporal_memLp_transfer
    (measurable_temporalProductWeight hB ht measurable_id 0 0 0 0) hQ
    (temporalProductWeight_pos hB hh 0 0 0 0) hB₀ hle hv

/-- Combine the finitely many Fourier terms of a time-equation right-hand
side. Each term may start at its own inverse temporal order, up to the
order at which the sum is measured. -/
theorem temporalProductWeight_memLp_finsetSum {ν : Measure ℝ} {γ h δ s r q : ℝ}
    {τ : ℝ → ℝ} {k n : ℕ} {ι : Type*} (J : Finset ι) {m : ι → ℕ}
    {v : ι → ℝ × Space → ℂ} {C : ι → ℝ}
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hτ : Measurable τ)
    (hm : ∀ j ∈ J, m j ≤ n)
    (hv : ∀ j ∈ J,
      let f := fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q (m j) z • v j z
      MemLp f 2 (ν.prod dx) ∧ lpNorm f 2 (ν.prod dx) ≤ C j) :
    let f := fun z ↦ temporalProductWeight hB t K γ h δ s τ k r q n z • ∑ j ∈ J, v j z
    MemLp f 2 (ν.prod dx) ∧ lpNorm f 2 (ν.prod dx) ≤ ∑ j ∈ J, C j := by
  intro f
  let g := fun j z ↦ temporalProductWeight hB t K γ h δ s τ k r q n z • v j z
  have hmem (j : ι) (hj : j ∈ J) :
      MemLp (g j) 2 (ν.prod dx) ∧ lpNorm (g j) 2 (ν.prod dx) ≤ C j := by
    obtain ⟨hi, hn⟩ := temporalProductWeight_memLp_of_le_order hB ht hh hτ (hm j hj) (hv j hj).1
    exact ⟨hi, hn.trans (hv j hj).2⟩
  have hf : f = ∑ j ∈ J, g j := by
    funext z
    simp only [f, Finset.smul_sum, Finset.sum_apply, g]
  rw [hf]
  exact ⟨memLp_finsetSum' J (fun j hj ↦ (hmem j hj).1),
    (lpNorm_sum_le (fun j hj ↦ (hmem j hj).1) (by norm_num)).trans
      (Finset.sum_le_sum fun j hj ↦ (hmem j hj).2)⟩

end NLW
