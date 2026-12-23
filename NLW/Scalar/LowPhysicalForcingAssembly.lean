module

public import NLW.Scalar.LowVelocityTransition
public import NLW.Scalar.LowCarrierCubicDefect
public import NLW.Scalar.LowSignedWeylEvolution

import Mathlib.Tactic.Ring

/-! # Physical forcing for the two low carrier rows

The projected equations retain the metric cutoff commutator, the time derivative
of the moving projection, the logarithmic dispersion rate, and the Weyl power
defects in angular Fourier coordinates.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology SchwartzMap

noncomputable section

local notation "FT" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "J" => japaneseBracket
local notation "N" => fun (τ : Measure ℝ) (v : FT → ℂ) ↦ lpNorm v 2 (τ.prod dx)

/-- The common-midpoint quantization of the square of the dispersion symbol. -/
@[expose] def lowCarrierSquarePrincipal (μ : Measure Space) (q : Space → Space → ℂ)
    (v : Space → ℂ) : Space → ℂ :=
  weylPairIntegral μ μ (fun z ξ ↦ q z.1 ξ * q z.2 ξ) v

/-- The explicit quadratic Weyl defect on a time-dependent Fourier field. -/
@[expose] def lowCarrierSquareDefect (μ : Measure Space) (q : ℝ → Space → Space → ℂ)
    (v : FT → ℂ) (ax : FT) : ℂ :=
  weylPairIntegral μ μ (weylSquareRemainderAmplitude (q ax.1)) (fun x ↦ v (ax.1, x)) ax.2

/-- The squared dispersion is its principal Weyl square plus the quadratic defect. -/
theorem low_carrier_square_eq_principal_add_defect {μ : Measure Space} [IsFiniteMeasure μ]
    {q : ℝ → Space → Space → ℂ} {v : FT → ℂ} {a : ℝ} {B : ℝ}
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (fun z ↦ (2 * J z) ^ (6 : ℕ)) μ)
    (hv : Measurable (fun x ↦ v (a, x))) (hB : ∀ x, ‖v (a, x)‖ ≤ B) (x : Space) :
    weylFourierOp μ (q a) (weylFourierOp μ (q a) (fun y ↦ v (a, y))) x =
      lowCarrierSquarePrincipal μ (q a) (fun y ↦ v (a, y)) x +
        lowCarrierSquareDefect μ q v (a, x) := by
  exact (weyl_fourier_op_square_eq_principal_add_remainder hq hμ hv hB x).2

/-- The full remainder of the two projected rows. The source is the projected
lower forcing, the metric correction is the order-zero differential correction,
and the transition is the metric cutoff commutator in the order `[M,P₀]`.
The drift term uses the explicit defect of factoring out the logarithmic rate. -/
@[expose] def lowPhysicalForcing (σ ν ρ : Measure Space) (χ : ℝ → ℝ) (h δ : ℝ)
    (d q r : ℝ → Space → Space → ℂ) (g ℓ E : ℝ → ℝ)
    (u v : ℝ → Space → ℂ) (U Z V source correction transition : FT → ℂ)
    (ax : FT) : ℂ × ℂ :=
  let H := carrierScale h δ
  let L := weylFourierOp ν (q ax.1)
  let W := fun t : FT ↦ g t.1 • U t + (H t.1 * ℓ t.1) • V t
  let regular := fun t ↦ source t + correction t - lowCarrierSquareDefect ν q W t
  let upper := (ℓ ax.1 / E ax.1) • L (fun x ↦ H ax.1 • regular (ax.1, x)) ax.2 -
    (ℓ ax.1 / E ax.1) • L (fun x ↦ H ax.1 • transition (ax.1, x)) ax.2 +
    L (fun x ↦ lowVelocityCutoffError σ χ h δ d u (ax.1, x)) ax.2 +
    metricDriftFactorRemainder σ ρ ν (d ax.1) (r ax.1) (q ax.1) (fun x ↦ U (ax.1, x)) ax.2 +
    (H ax.1 * ℓ ax.1 * g ax.1 / E ax.1) • lowCarrierSquareDefect ν q Z ax +
    lowCarrierCubicDefect ν q H (fun a ↦ ℓ a ^ 2 / E a) V ax
  let lower := (-(g ax.1 / E ax.1)) • regular ax +
    (g ax.1 / E ax.1) • transition ax +
    lowVelocityCutoffError σ χ h δ d v ax +
    (-(H ax.1 * ℓ ax.1 * g ax.1 / E ax.1)) • lowCarrierSquareDefect ν q V ax
  (upper, lower)

private theorem low_physical_weyl_combine {ν : Measure Space}
    (q : Space → Space → ℂ) (f g : Space → ℂ) (a b : ℝ) (x : Space)
    (hf : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * f (x - z)) ν)
    (hg : Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) * g (x - z)) ν) :
    weylFourierOp ν q (fun y ↦ a • f y + b • g y) x =
      a • weylFourierOp ν q f x + b • weylFourierOp ν q g x := by
  simp only [weylFourierOp, mul_add, mul_smul_comm]
  rw [integral_add (hf.fun_smul a) (hg.fun_smul b), integral_smul, integral_smul]

/-- The two angular Fourier rows of the low system after the projected metric
and drift identities are substituted. The first diagonal entry is the
quantized logarithmic rate minus `c + δ / 2`. -/
theorem low_physical_forcing_rows
    {σ ν ρ : Measure Space} [IsFiniteMeasure ν]
    {χ : ℝ → ℝ} {h c δ : ℝ} {d q r : ℝ → Space → Space → ℂ} {g ℓ E : ℝ → ℝ}
    {u v : ℝ → Space → ℂ} {source correction transition : FT → ℂ}
    (a : ℝ) (x : Space)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hν : Integrable (fun z ↦ (2 * J z) ^ (6 : ℕ)) ν) :
    let H := carrierScale h δ
    let L := weylFourierOp ν (q a)
    let U := fun t y ↦ carrierP χ (H t) y • u t y
    let V := fun t y ↦ carrierP χ (H t) y • v t y
    let Z := fun t y ↦ weylFourierOp ν (q t) (U t) y
    let W := fun t : FT ↦ g t.1 • U t.1 t.2 + (H t.1 * ℓ t.1) • V t.1 t.2
    let R := fun y ↦ L (L (fun z ↦ W (a, z))) y + source (a, y) + correction (a, y) -
      lowCarrierSquareDefect ν q W (a, y) - transition (a, y)
    let T := fun s y ↦ lowVelocityCutoffError σ χ h δ d s (a, y)
    let D := weylFourierDrift σ d
    let F := lowPhysicalForcing σ ν ρ χ h δ d q r g ℓ E u v
      (Function.uncurry U) (Function.uncurry Z) (Function.uncurry V) source correction transition (a, x)
    (∀ y, D U a y + (c + δ / 2) • U a y =
      V a y + (H a * (ℓ a / E a)) • R y + T u y) →
    (D V a x + (c - δ / 2) • V a x =
      (-(g a / E a)) • R x + T v x) →
    (D Z a x = L (fun y ↦ D U a y + (c + δ / 2) • U a y) x +
      (weylFourierOp ρ (r a) (Z a) x - (c + δ / 2) • Z a x) +
      metricDriftFactorRemainder σ ρ ν (d a) (r a) (q a) (U a) x) →
    (∀ f ∈ ({V a, L (Z a), L (L (V a)),
        fun y ↦ H a • (source (a, y) + correction (a, y) -
          lowCarrierSquareDefect ν q W (a, y)),
        fun y ↦ H a • transition (a, y), T u} : Set (Space → ℂ)),
      Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * f (x - z)) ν) →
    (∀ y, ∀ f ∈ ({U a, V a, Z a, L (V a)} : Set (Space → ℂ)),
      Integrable (fun z ↦ q a z (y - (1 / 2 : ℝ) • z) * f (y - z)) ν) →
    Measurable (Z a) → (∃ B, ∀ y, ‖Z a y‖ ≤ B) →
    Measurable (V a) → (∃ B, ∀ y, J y ^ 3 * ‖V a y‖ ≤ B) →
    (D Z a x =
      L (V a) x +
      (H a * ℓ a * g a / E a) • lowCarrierSquarePrincipal ν (q a) (Z a) x +
      (H a ^ 2 * ℓ a ^ 2 / E a) • weylCubePrincipal ν (q a) (V a) x +
      (weylFourierOp ρ (r a) (Z a) x - (c + δ / 2) • Z a x) + F.1) ∧
    (D V a x =
      (-(g a ^ 2 / E a)) • L (Z a) x +
      (-(H a * ℓ a * g a / E a)) • lowCarrierSquarePrincipal ν (q a) (V a) x -
      (c - δ / 2) • V a x + F.2) := by
  intro H L U V Z W R T D F hU hV hD hi hWi hZm hZb hVm hVb
  have hW₁ : L (fun z ↦ W (a, z)) = fun y ↦ g a • Z a y + (H a * ℓ a) • L (V a) y := by
    funext y
    exact low_physical_weyl_combine (q a) (U a) (V a) (g a) (H a * ℓ a) y
      (hWi y (U a) (by simp)) (hWi y (V a) (by simp))
  have hW (y : Space) :
      L (L (fun z ↦ W (a, z))) y = g a • L (Z a) y + (H a * ℓ a) • L (L (V a)) y := by
    rw [hW₁]
    exact low_physical_weyl_combine (q a) (Z a) (L (V a)) (g a) (H a * ℓ a) y
      (hWi y (Z a) (by simp)) (hWi y (L (V a)) (by simp))
  obtain ⟨BZ, hBZ⟩ := hZb
  obtain ⟨BV, hBV⟩ := hVb
  have hVbound (y : Space) : ‖V a y‖ ≤ BV := calc
    _ ≤ J y ^ 3 * ‖V a y‖ := le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (one_le_japaneseBracket y))
    _ ≤ _ := hBV y
  have hz := low_carrier_square_eq_principal_add_defect (v := Function.uncurry Z)
    hq hν hZm hBZ x
  have hv := low_carrier_square_eq_principal_add_defect (v := Function.uncurry V)
    hq hν hVm hVbound x
  have hm₃ : Integrable (fun z : Space ↦ J z ^ (3 : ℕ)) ν := by
    refine integrable_japaneseBracket_pow_of_le (show Integrable (fun z : Space ↦ J z ^ (6 : ℕ)) ν from ?_)
      (by decide)
    refine hν.mono' (lipschitzWith_japaneseBracket.continuous.measurable.pow_const _).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos z).le _)]
    exact pow_le_pow_left₀ (japaneseBracket_pos z).le (by linarith [japaneseBracket_pos z]) _
  have hc₀ : 0 ≤ hq.C₀ := by
    have hh := (norm_nonneg _).trans (hq.norm_le 0 0)
    exact nonneg_of_mul_nonneg_left hh (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hc := lowCarrierCubicDefect_eq_weyl_cube_sub_principal_of_moment (μ := ν) q H
    (fun t ↦ ℓ t ^ 2 / E t) (Function.uncurry V) a x hq.measurable hVm hc₀
    (fun z y ↦ by simpa only [Real.rpow_one] using hq.norm_le z y) hBV hm₃
  let I (f : Space → ℂ) := fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * f (x - z)
  let S := fun y ↦ H a • (source (a, y) + correction (a, y) - lowCarrierSquareDefect ν q W (a, y))
  let M := fun y ↦ H a • transition (a, y)
  have i₁ : Integrable (I (V a)) ν := hi _ (by simp)
  have i₂ : Integrable (I (L (Z a))) ν := hi _ (by simp)
  have i₃ : Integrable (I (L (L (V a)))) ν := hi _ (by simp)
  have iS : Integrable (I S) ν := hi _ (by simp [S])
  have iM : Integrable (I M) ν := hi _ (by simp [M])
  have iT : Integrable (I (T u)) ν := hi _ (by simp)
  have hin :
      L (fun y ↦ D U a y + (c + δ / 2) • U a y) x =
        L (V a) x + (H a * ℓ a * g a / E a) • L (L (Z a)) x +
        (H a ^ 2 * ℓ a ^ 2 / E a) • L (L (L (V a))) x +
        (ℓ a / E a) • L S x - (ℓ a / E a) • L M x + L (T u) x := by
    let b := H a * ℓ a * g a / E a
    let k := H a ^ 2 * ℓ a ^ 2 / E a
    let e := ℓ a / E a
    change (∫ z, I (fun y ↦ D U a y + (c + δ / 2) • U a y) z ∂ν) = _
    calc
      _ = ∫ z, I (V a) z + b • I (L (Z a)) z + k • I (L (L (V a))) z +
          e • I S z - e • I M z + I (T u) z ∂ν := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by
          simp only [I]
          rw [hU]
          dsimp only [R]
          rw [hW]
          simp only [S, M, b, k, e, Complex.real_smul]
          push_cast
          ring
      _ = _ := by
        have e₂ := integral_add i₁ (i₂.fun_smul b)
        have e₃ := integral_add (i₁.add (i₂.fun_smul b)) (i₃.fun_smul k)
        have eS := integral_add ((i₁.add (i₂.fun_smul b)).add (i₃.fun_smul k)) (iS.fun_smul e)
        have eM := integral_sub (((i₁.add (i₂.fun_smul b)).add (i₃.fun_smul k)).add
          (iS.fun_smul e)) (iM.fun_smul e)
        have eT := integral_add ((((i₁.add (i₂.fun_smul b)).add (i₃.fun_smul k)).add
          (iS.fun_smul e)).sub (iM.fun_smul e)) iT
        simp only [Pi.add_apply, Pi.sub_apply] at e₂ e₃ eS eM eT
        rw [eT, eM, eS, e₃, e₂]
        simp only [integral_smul]
        rfl
  have hc' : lowCarrierCubicDefect ν q H (fun t ↦ ℓ t ^ 2 / E t) (Function.uncurry V) (a, x) =
      (H a ^ 2 * (ℓ a ^ 2 / E a)) • (L (L (L (V a))) x - weylCubePrincipal ν (q a) (V a) x) := hc
  have hF₁ : F.1 = (ℓ a / E a) • L S x - (ℓ a / E a) • L M x + L (T u) x +
      metricDriftFactorRemainder σ ρ ν (d a) (r a) (q a) (U a) x +
      (H a * ℓ a * g a / E a) • lowCarrierSquareDefect ν q (Function.uncurry Z) (a, x) +
      lowCarrierCubicDefect ν q H (fun t ↦ ℓ t ^ 2 / E t) (Function.uncurry V) (a, x) := rfl
  have hF₂ : F.2 = (-(g a / E a)) • (source (a, x) + correction (a, x) -
      lowCarrierSquareDefect ν q W (a, x)) + (g a / E a) • transition (a, x) + T v x +
      (-(H a * ℓ a * g a / E a)) • lowCarrierSquareDefect ν q (Function.uncurry V) (a, x) := rfl
  constructor
  · rw [hD, hin, hF₁, hc']
    change L (L (Z a)) x = lowCarrierSquarePrincipal ν (q a) (Z a) x + _ at hz
    rw [hz]
    simp only [Complex.real_smul]
    push_cast
    ring
  · rw [show D V a x = (-(g a / E a)) • R x + T v x - (c - δ / 2) • V a x by
      exact eq_sub_of_add_eq hV, hF₂]
    dsimp only [R]
    rw [hW]
    change L (L (V a)) x = lowCarrierSquarePrincipal ν (q a) (V a) x + _ at hv
    rw [hv]
    simp only [Complex.real_smul]
    push_cast
    ring

/-- The moving cutoff derivative in the forcing is taken at fixed physical
covector. In particular it contains the factor `-δ H ⟨ξ⟩`. -/
theorem low_physical_cutoff_time_multiplier {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) (h δ a : ℝ) (x : Space) :
    lowVelocityTimeMultiplier χ h δ a x =
      ((deriv χ (carrierScale h δ a * J x) * (-δ * (carrierScale h δ a * J x)) : ℝ) : ℂ) := by
  rw [lowVelocityTimeMultiplier, deriv_carrierP hχ]

private theorem ae_integrable_low_physical_left {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℝ × Space × Space → ℂ} {F : FT → ℂ}
    (hpm : Measurable p) (hp : ∀ a z x, ‖p (a, z, x)‖ ≤ 1)
    (hF : Measurable F) (hF₂ : MemLp F 2 (τ.prod dx)) :
    ∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ p (ax.1, z, ax.2 - (1 / 2 : ℝ) • z) *
      F (ax.1, ax.2 - z)) κ := by
  let K (ax : FT) (z : Space) := p (ax.1, z, ax.2 - (1 / 2 : ℝ) • z) * F (ax.1, ax.2 - z)
  have hKm : Measurable (Function.uncurry K) := by
    dsimp only [Function.uncurry, K]
    fun_prop
  have hKset : MeasurableSet {ax | Integrable (K ax) κ} := by
    have he : {ax | Integrable (K ax) κ} = {ax | (∫⁻ z, ‖K ax z‖ₑ ∂κ) < (∞ : ℝ≥0∞)} := by
      ext ax
      exact and_iff_right (hKm.comp (measurable_prodMk_left (x := ax))).aestronglyMeasurable
    rw [he]
    exact measurableSet_lt hKm.eNorm.lintegral_prod_right' measurable_const
  apply (Measure.ae_prod_iff_ae_ae hKset).2
  filter_upwards [hF₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide) |>.prod_right_ae] with a ha
  have hfa := hF.comp (measurable_prodMk_left (x := a))
  have hf₂ : MemLp (fun x ↦ F (a, x)) 2 dx :=
    (memLp_two_iff_integrable_sq_norm hfa.aestronglyMeasurable).mpr ha
  have hpa : Measurable (Function.uncurry (fun z x ↦ p (a, z, x))) :=
    hpm.comp (measurable_const.prodMk measurable_id)
  exact (memLp_integral_of_norm_le_parametric_shift (σ := κ) (s := id)
    (K := fun x z ↦ K (a, x) z) (B := fun _ ↦ 1) (g := fun x ↦ F (a, x))
    measurable_id (hKm.comp (measurable_const.prodMk measurable_fst |>.prodMk measurable_snd))
    measurable_const (integrable_const _) (fun _ ↦ zero_le_one) hfa hf₂
    (fun x z ↦ by
      simp only [K, id_eq, norm_mul]
      exact mul_le_mul_of_nonneg_right (hp _ _ _) (norm_nonneg _))).1

/-- Left quantization distributes over the sum of two jointly square-integrable
forcing terms, including when either term is only globally bounded before
localization. -/
theorem ae_low_physical_left_add {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℝ × Space × Space → ℂ} {F G : FT → ℂ}
    (hpm : Measurable p) (hp : ∀ a z x, ‖p (a, z, x)‖ ≤ 1)
    (hF : Measurable F) (hG : Measurable G)
    (hF₂ : MemLp F 2 (τ.prod dx)) (hG₂ : MemLp G 2 (τ.prod dx)) :
    timeWeylShiftIntegral κ p (F + G) =ᵐ[τ.prod dx]
      timeWeylShiftIntegral κ p F + timeWeylShiftIntegral κ p G := by
  filter_upwards [ae_integrable_low_physical_left (κ := κ) hpm hp hF hF₂,
    ae_integrable_low_physical_left (κ := κ) hpm hp hG hG₂] with ax hf hg
  simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply, mul_add]
  exact integral_add hf hg

/-- A real time-dependent coefficient commutes with the left Weyl operator
because its shifts act only in the spatial Fourier variable. -/
theorem low_physical_left_time_smul {κ : Measure Space} (p : ℝ × Space × Space → ℂ)
    (b : ℝ → ℝ) (F : FT → ℂ) (ax : FT) :
    timeWeylShiftIntegral κ p (fun t ↦ b t.1 • F t) ax =
      b ax.1 • timeWeylShiftIntegral κ p F ax := by
  simp only [timeWeylShiftIntegral, weylShiftIntegral, mul_smul_comm, integral_smul]

private theorem low_physical_lpNorm_congr {τ : Measure ℝ} {F G : FT → ℂ}
    (he : F =ᵐ[τ.prod dx] G) : N τ F = N τ G := by
  simp only [← toReal_eLpNorm, eLpNorm_congr_ae he]

private theorem low_physical_bounded_of_tendsto {τ : Measure ℝ} {F : ℕ → FT → ℂ}
    (hF : Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ n, N τ (F n) ≤ B := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hF).bddAbove
  exact ⟨B, fun n ↦ hB (mem_range_self n)⟩

/-- Combining a transition term and a globally vanishing term preserves
both the global bound and the plateau decay under the exact left quantization. -/
theorem low_physical_forcing_add_bounds {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℕ → ℝ × Space × Space → ℂ}
    {F G : ℕ → FT → ℂ}
    (hpm : ∀ n, Measurable (p n)) (hp : ∀ n a z x, ‖p n (a, z, x)‖ ≤ 1)
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hF₂ : ∀ n, MemLp (F n) 2 (τ.prod dx)) (hG₂ : ∀ n, MemLp (G n) 2 (τ.prod dx))
    (hFB : ∃ B : ℝ, ∀ n, N τ (F n) ≤ B) (hGB : ∃ B : ℝ, ∀ n, N τ (G n) ≤ B)
    (hFl : Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (F n))) atTop (𝓝 0))
    (hGl : Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (G n))) atTop (𝓝 0)) :
    (∀ n, MemLp (F n + G n) 2 (τ.prod dx)) ∧
      (∃ B : ℝ, ∀ n, N τ (F n + G n) ≤ B) ∧
      (∀ n, MemLp (timeWeylShiftIntegral κ (p n) (F n + G n)) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (F n + G n))) atTop (𝓝 0) := by
  obtain ⟨BF, hBF⟩ := hFB
  obtain ⟨BG, hBG⟩ := hGB
  have hOp {S : FT → ℂ} (n : ℕ) (hm : Measurable S) (h₂ : MemLp S 2 (τ.prod dx)) :=
    (memLp_low_signed_order_zero (μ := κ) (hpm n) hm h₂
      (.of_forall fun a ↦ .of_forall (hp n a)) (integrable_const (1 : ℝ))
      (fun _ ↦ zero_le_one)).1
  refine ⟨fun n ↦ (hF₂ n).add (hG₂ n), ⟨BF + BG, fun n ↦
    (lpNorm_add_le (hF₂ n) (by norm_num)).trans (add_le_add (hBF n) (hBG n))⟩,
    fun n ↦ hOp n ((hF n).add (hG n)) ((hF₂ n).add (hG₂ n)), ?_⟩
  have hEq (n : ℕ) := low_physical_lpNorm_congr
    (ae_low_physical_left_add (κ := κ) (hpm n) (hp n) (hF n) (hG n) (hF₂ n) (hG₂ n))
  simp_rw [hEq]
  exact (memLp_add_and_tendsto_lpNorm_zero (fun n ↦ hOp n (hF n) (hF₂ n))
    (fun n ↦ hOp n (hG n) (hG₂ n)) hFl hGl).2

/-- One outer dispersion is bounded by one input bracket in spacetime.
This also applies when the input already contains the time factor `H`. -/
theorem memLp_low_physical_outer_dispersion {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν] {q : ℝ × Space × Space → ℂ}
    {v : FT → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hq : Measurable q) (hv : Measurable v)
    (hb : ∀ a z x, ‖q (a, z, x)‖ ≤ A * J x)
    (hν : Integrable (fun z ↦ 2 * J z) ν)
    (hv₁ : MemLp (fun ax ↦ J ax.2 • v ax) 2 (τ.prod dx)) :
    MemLp (timeWeylShiftIntegral ν q v) 2 (τ.prod dx) ∧
      N τ (timeWeylShiftIntegral ν q v) ≤ (∫ z, A * (2 * J z) ∂ν) *
        N τ (fun ax ↦ J ax.2 • v ax) := by
  have hM := hν.const_mul A
  have hC : 0 ≤ ∫ z, A * (2 * J z) ∂ν :=
    integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
  have he : spatialFourierWeight 1 v = (fun ax ↦ J ax.2 • v ax) := by
    funext ax
    rw [spatialFourierWeight, Real.rpow_one]
  have h := memLp_timeWeylShiftIntegral (τ := τ) (ν := ν) 1 1 hq hv
    (A := fun _ ↦ A) (.of_forall fun a ↦ .of_forall fun z x ↦ by
      simpa only [Real.rpow_one] using hb a z x)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hM) hC
    (by simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, le_refl])
    (by simpa only [he] using hv₁)
  simpa only [sub_self, spatialFourierWeight_zero, he] using h

private theorem low_physical_memLp_of_bound {τ : Measure ℝ}
    {F G : FT → ℂ} {C : ℝ} (hC : 0 ≤ C) (hm : Measurable F)
    (hG : MemLp G 2 (τ.prod dx)) (hb : ∀ᵐ ax ∂(τ.prod dx), ‖F ax‖ ≤ C * ‖G ax‖) :
    MemLp F 2 (τ.prod dx) ∧ N τ F ≤ C * N τ G := by
  have hCG := hG.const_smul C
  have hle : ∀ᵐ ax ∂(τ.prod dx), ‖F ax‖ ≤ ‖(C • G) ax‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using hb
  refine ⟨hCG.of_le hm.aestronglyMeasurable hle, ?_⟩
  calc
    _ ≤ N τ (C • G) :=
      ENNReal.toReal_mono hCG.eLpNorm_ne_top (eLpNorm_mono_ae hm.aestronglyMeasurable hle)
    _ = _ := by
      dsimp only
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]

/-- The physical source is projected before the scaled dispersion in the
top row. The cutoff support makes that composition bounded on the
unweighted Fourier L² norm of the source. -/
theorem memLp_low_physical_projected_source {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν] {q : ℝ × Space × Space → ℂ}
    {H χ : ℝ → ℝ} {f : FT → ℂ} {K A : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hH : Measurable H) (hχ : Measurable χ)
    (hq : Measurable q) (hf : Measurable f)
    (hh : ∀ᵐ a ∂τ, 0 ≤ H a) (hχb : ∀ s, |χ s| ≤ 1)
    (hχz : ∀ s, 2 * K ≤ s → χ s = 0)
    (hb : ∀ a z x, ‖q (a, z, x)‖ ≤ A * J x)
    (hν : Integrable (fun z ↦ 2 * J z) ν)
    (hf₂ : MemLp f 2 (τ.prod dx)) :
    let P := fun ax : FT ↦ carrierP χ (H ax.1) ax.2 • f ax
    let S := timeWeylShiftIntegral ν q (fun ax ↦ H ax.1 • P ax)
    (MemLp P 2 (τ.prod dx) ∧ N τ P ≤ N τ f) ∧
      (MemLp S 2 (τ.prod dx) ∧ N τ S ≤ ((∫ z, A * (2 * J z) ∂ν) * (2 * K)) * N τ f) := by
  intro P S
  have hHm := hH.comp (measurable_fst : Measurable (Prod.fst : FT → ℝ))
  have hJm := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : FT → Space))
  have hPm : Measurable P := (hχ.comp (hHm.mul hJm)).smul hf
  have hP := low_physical_memLp_of_bound zero_le_one hPm hf₂ (.of_forall fun ax ↦ by
    simp only [P, norm_smul, carrierP, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχb _) (norm_nonneg (f ax)))
  have hQ := low_physical_memLp_of_bound (F := fun ax ↦ J ax.2 • (H ax.1 • P ax)) (show 0 ≤ 2 * K by positivity)
    (hJm.smul (hHm.smul hPm)) hf₂ (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with ax ha
      by_cases hcut : 2 * K ≤ H ax.1 * J ax.2
      · simp only [P, carrierP, hχz _ hcut, zero_smul, smul_zero, norm_zero]
        exact mul_nonneg (by positivity) (norm_nonneg _)
      · simp only [P, norm_smul, carrierP, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_pos (japaneseBracket_pos _)]
        calc
          _ = (H ax.1 * J ax.2) * (|χ (H ax.1 * J ax.2)| * ‖f ax‖) := by ring
          _ ≤ (2 * K) * ‖f ax‖ := mul_le_mul (le_of_not_ge hcut)
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχb _) (norm_nonneg (f ax)))
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by positivity))
  have hs := memLp_low_physical_outer_dispersion hA hq (hHm.smul hPm) hb hν hQ.1
  have hI : 0 ≤ ∫ z, A * (2 * J z) ∂ν :=
    integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
  refine ⟨⟨hP.1, by simpa only [one_mul] using hP.2⟩, hs.1, ?_⟩
  rw [mul_assoc]
  exact hs.2.trans (mul_le_mul_of_nonneg_left hQ.2 hI)

private theorem memLp_low_physical_shift_kernel {τ : Measure ℝ} [SFinite τ]
    {ν : Measure (Space × Space)} [SFinite ν]
    {K : FT → Space × Space → ℂ} {g : FT → ℂ} {B : Space × Space → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hg : Measurable g)
    (hB : Measurable B) (hBi : Integrable B ν) (hB₀ : ∀ z, 0 ≤ B z)
    (hg₂ : MemLp g 2 (τ.prod dx))
    (hdom : ∀ a x (z : Space × Space), ‖K (a, x) z‖ ≤ B z * ‖g (a, x - (z.1 + z.2))‖) :
    MemLp (fun ax ↦ ∫ z, K ax z ∂ν) 2 (τ.prod dx) ∧
      N τ (fun ax ↦ ∫ z, K ax z ∂ν) ≤ (∫ z, B z ∂ν) * N τ g := by
  have hm : AEStronglyMeasurable (fun ax ↦ ∫ z, K ax z ∂ν) (τ.prod dx) :=
    hKm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine spacetime_memLp_two_of_slice_bound (integral_nonneg hB₀) hg₂ hm
    (.of_forall fun a ha ↦ ?_)
  have hMap : Measurable (fun t : Space × (Space × Space) ↦ ((a, t.1), t.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hKa : Measurable (Function.uncurry (fun x z ↦ K (a, x) z)) :=
    hKm.comp hMap
  exact (memLp_integral_of_norm_le_parametric_shift (σ := ν) (s := fun z ↦ z.1 + z.2)
    (K := fun x z ↦ K (a, x) z) (B := B) (g := fun x ↦ g (a, x))
    (measurable_fst.add measurable_snd) hKa hB hBi hB₀
    (hg.comp measurable_prodMk_left) ha (hdom a)).2

/-- A fixed shift envelope gives a spacetime bound for the square defect
with either zero or one output bracket. The first moment of the envelope
is needed when the output carries the bracket. -/
theorem memLp_low_carrier_square_defect_weighted {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν] {q : ℝ → Space → Space → ℂ}
    {v : FT → ℂ} {A : Space × Space → ℝ} (j : ℕ)
    (hqm : Measurable (fun t : ℝ × (Space × Space) × Space ↦
      weylSquareRemainderAmplitude (q t.1) t.2.1 t.2.2))
    (hA : Measurable A) (hA₀ : ∀ z, 0 ≤ A z)
    (hAi : Integrable (fun z ↦ A z * (2 * J (z.1 + z.2)) ^ j) (ν.prod ν))
    (hb : ∀ a z x, ‖weylSquareRemainderAmplitude (q a) z x‖ ≤ A z)
    (hv : Measurable v)
    (hvj : MemLp (fun ax ↦ J ax.2 ^ j • v ax) 2 (τ.prod dx)) :
    let F := fun ax : FT ↦ J ax.2 ^ j • lowCarrierSquareDefect ν q v ax
    MemLp F 2 (τ.prod dx) ∧ N τ F ≤
      (∫ z, A z * (2 * J (z.1 + z.2)) ^ j ∂(ν.prod ν)) * N τ (fun ax ↦ J ax.2 ^ j • v ax) := by
  intro F
  let B := fun z : Space × Space ↦ A z * (2 * J (z.1 + z.2)) ^ j
  have hB : Measurable B := by
    have hj := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
    exact hA.mul ((measurable_const.mul (hj.comp (measurable_fst.add measurable_snd))).pow_const j)
  have hB₀ (z) : 0 ≤ B z := mul_nonneg (hA₀ z) (by positivity [japaneseBracket_pos (z.1 + z.2)])
  let K (ax : FT) (z : Space × Space) :=
    (J ax.2 ^ j) • (weylSquareRemainderAmplitude (q ax.1) z (ax.2 - (1 / 2 : ℝ) • (z.1 + z.2)) *
      v (ax.1, ax.2 - (z.1 + z.2)))
  have hKm : Measurable (Function.uncurry K) := by
    have hj := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
    let Z := fun p : FT × (Space × Space) ↦ p.2.1 + p.2.2
    have hZ : Measurable Z := measurable_snd.fst.add measurable_snd.snd
    have hmid := measurable_fst.snd.sub (hZ.fun_const_smul (1 / 2 : ℝ))
    have harg := measurable_fst.fst.prodMk (measurable_snd.prodMk hmid)
    have hvin := measurable_fst.fst.prodMk (measurable_fst.snd.sub hZ)
    exact ((hj.comp measurable_fst.snd).pow_const j).smul ((hqm.comp harg).mul (hv.comp hvin))
  have hEq : F = fun ax ↦ ∫ z, K ax z ∂(ν.prod ν) := by
    funext ax
    simp only [F, K, lowCarrierSquareDefect, weylPairIntegral, integral_smul]
  have hGm : Measurable (fun ax : FT ↦ J ax.2 ^ j • v ax) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const j).smul hv
  rw [hEq]
  refine memLp_low_physical_shift_kernel (ν := ν.prod ν) (B := B) hKm hGm hB hAi hB₀ hvj ?_
  intro a x z
  let y := x - (z.1 + z.2)
  have hj : J x ≤ 2 * J (z.1 + z.2) * J y := by
    have hh := japaneseBracket_add_le_mul y (z.1 + z.2)
    rw [show y + (z.1 + z.2) = x by dsimp only [y]; abel] at hh
    simpa only [mul_comm (J y), mul_assoc] using hh
  simp only [K, B, norm_smul, norm_mul, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _)]
  calc
    _ ≤ (2 * J (z.1 + z.2) * J y) ^ j * (A z * ‖v (a, y)‖) :=
      mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos _).le hj j)
        (mul_le_mul_of_nonneg_right (hb _ _ _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (japaneseBracket_pos _).le) (japaneseBracket_pos _).le) _)
    _ = _ := by rw [mul_pow]; ring

/-- Time multiplication commutes with the exact two-shift square defect. -/
theorem low_carrier_square_defect_time_smul (ν : Measure Space)
    (q : ℝ → Space → Space → ℂ) (b : ℝ → ℝ) (v : FT → ℂ) (ax : FT) :
    lowCarrierSquareDefect ν q (fun t ↦ b t.1 • v t) ax =
      b ax.1 • lowCarrierSquareDefect ν q v ax := by
  simp only [lowCarrierSquareDefect, weylPairIntegral, mul_smul_comm, integral_smul]

private theorem low_physical_left_of_global_decay {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℕ → ℝ × Space × Space → ℂ}
    {F : ℕ → FT → ℂ}
    (hpm : ∀ n, Measurable (p n)) (hp : ∀ n a z x, ‖p n (a, z, x)‖ ≤ 1)
    (hm : ∀ n, Measurable (F n)) (h₂ : ∀ n, MemLp (F n) 2 (τ.prod dx))
    (hl : Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (F n))) atTop (𝓝 0) :=
  (low_signed_weyl_transformed_error_bounds hpm hm h₂
    (fun n ↦ .of_forall fun a ↦ .of_forall (hp n a)) (integrable_const (1 : ℝ))
    (fun _ ↦ zero_le_one)).2.2 hl

private theorem low_physical_time_coefficient_bounds {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} {p : ℕ → ℝ × Space × Space → ℂ} {F : ℕ → FT → ℂ}
    {b : ℕ → ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hbm : ∀ n, Measurable (b n)) (hb : ∀ n a, |b n a| ≤ A)
    (hm : ∀ n, Measurable (F n)) (h₂ : ∀ n, MemLp (F n) 2 (τ.prod dx))
    (hB : ∀ n, N τ (F n) ≤ B)
    (hpm : ∀ n, Measurable (p n)) [SFinite κ]
    (hL₂ : ∀ n, MemLp (timeWeylShiftIntegral κ (p n) (F n)) 2 (τ.prod dx))
    (hLl : Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (F n))) atTop (𝓝 0)) :
    let G := fun n (ax : FT) ↦ b n ax.1 • F n ax
    (∀ n, Measurable (G n)) ∧ (∀ n, MemLp (G n) 2 (τ.prod dx)) ∧
      (∀ n, N τ (G n) ≤ A * B) ∧
      Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (G n))) atTop (𝓝 0) := by
  intro G
  have hG (n : ℕ) := low_physical_memLp_of_bound hA
    (((hbm n).comp measurable_fst).smul (hm n)) (h₂ n) (.of_forall fun ax ↦ by
      change ‖b n ax.1 • F n ax‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb n ax.1) (norm_nonneg _))
  refine ⟨fun n ↦ ((hbm n).comp measurable_fst).smul (hm n), fun n ↦ (hG n).1,
    fun n ↦ (hG n).2.trans (mul_le_mul_of_nonneg_left (hB n) hA), ?_⟩
  refine tendsto_lpNorm_metric_remainder_zero (C := A) (.of_forall fun n ↦ ?_) hLl
  have hh := low_physical_memLp_of_bound hA
    (((hbm n).comp measurable_fst).smul (measurable_timeWeylShiftIntegral (hpm n) (hm n)))
    (hL₂ n) (.of_forall fun ax ↦ by
      change ‖b n ax.1 • timeWeylShiftIntegral κ (p n) (F n) ax‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb n ax.1) (norm_nonneg _))
  have he : timeWeylShiftIntegral κ (p n) (G n) =
      (fun ax ↦ b n ax.1 • timeWeylShiftIntegral κ (p n) (F n) ax) :=
    funext (low_physical_left_time_smul (p n) (b n) (F n))
  rw [he]
  exact hh.2

/-- The metric transition is bounded without localization in both rows and
vanishes after left quantization on a plateau separated by a positive
scaled bracket margin from the projection transition. The upper estimate
includes the scaled exterior dispersion. -/
theorem low_physical_metric_transition_bounds
    {τ : Measure ℝ} [SFinite τ] {κ ν σ : Measure Space}
    [IsFiniteMeasure κ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {K B : ℝ} {χ : ℝ → ℝ} {Lip : ℝ≥0} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p q m : ℕ → ℝ → Space → Space → ℂ} {w : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hLip : LipschitzWith Lip χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hHm : ∀ n, Measurable (H n))
    (hκ : Integrable (fun z ↦ J z ^ (7 : ℕ)) κ)
    (hν : Integrable (fun z ↦ J z ^ (7 : ℕ)) ν)
    (hσ : Integrable (fun z ↦ J z ^ (7 : ℕ)) σ)
    (hsupp : ∀ n a z x, K / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ J x)
    (hm : ∀ n a z x, ‖m n a z x‖ ≤ J x ^ (2 : ℕ))
    (hpm : ∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2))
    (hqm : ∀ n, Measurable (fun t : FT × Space ↦ q n t.1.1 t.1.2 t.2))
    (hmm : ∀ n, Measurable (fun t : FT × Space ↦ m n t.1.1 t.1.2 t.2))
    (hwm : ∀ n, Measurable (Function.uncurry (w n)))
    (hw₂ : ∀ n, MemLp (fun ax : FT ↦ J ax.2 • w n ax.1 ax.2) 2 (τ.prod dx))
    (hwB : ∀ n, N τ (fun ax : FT ↦ J ax.2 • w n ax.1 ax.2) ≤ B) :
    let M := fun n (ax : FT) ↦ lowCarrierCommutator σ (H n ax.1) χ (m n ax.1) (w n ax.1) ax.2
    let L := fun n ↦ timeWeylShiftIntegral ν (fun t ↦ q n t.1 t.2.1 t.2.2)
    let Q := fun n ↦ timeWeylShiftIntegral κ (fun t ↦ p n t.1 t.2.1 t.2.2)
    let E := fun n ↦ L n (fun ax ↦ H n ax.1 • M n ax)
    (∀ n, MemLp (M n) 2 (τ.prod dx) ∧ MemLp (E n) 2 (τ.prod dx)) ∧
      (∃ C : ℝ, ∀ n, N τ (M n) + N τ (E n) ≤ C * B) ∧
      (∀ n, MemLp (Q n (M n)) 2 (τ.prod dx) ∧ MemLp (Q n (E n)) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (Q n (M n)) + N τ (Q n (E n))) atTop (𝓝 0) := by
  intro M L Q E
  have hσ₅ := integrable_japaneseBracket_pow_of_le hσ (by decide : 5 ≤ 7)
  have hν₁ : Integrable (fun z : Space ↦ 2 * J z) ν := by
    have h := (integrable_japaneseBracket_pow_of_le hν (by decide : 1 ≤ 7)).const_mul (2 : ℝ)
    simpa only [pow_one] using h
  obtain ⟨C, hC, _, _, hb⟩ := memLp_low_metric_cutoff_error (τ := τ) hK hLip hzero hσ₅
  obtain ⟨D, hD, ht⟩ := memLp_low_carrier_scaled_metric_transition (τ := τ)
    hK hLip hzero hσ₅ hν₁
  have hrange (n : ℕ) : ∀ᵐ a ∂τ, H n a ∈ Icc (0 : ℝ) 1 :=
    (hH n).mono fun _ ha ↦ ⟨ha.1.le, ha.2.2⟩
  have hM n := (hb (hHm n) (hrange n) (hmm n) (hm n) (hwm n) (hw₂ n)).1
  have hE n := ht (hHm n) (hrange n) (hmm n) (hqm n) (hm n) (hq n) (hwm n) (hw₂ n)
  let μ : Fin 2 → Measure Space := ![κ, σ]
  let ρ : Fin 3 → Measure Space := ![κ, ν, σ]
  let : ∀ i, IsFiniteMeasure (μ i) := by intro i; fin_cases i <;> dsimp [μ] <;> infer_instance
  let : ∀ i, IsFiniteMeasure (ρ i) := by intro i; fin_cases i <;> dsimp [ρ] <;> infer_instance
  have hμ (i : Fin 2) : Integrable (fun z ↦ J z ^ (1 + 1 + 2 + 1)) (μ i) := by
    fin_cases i
    · exact integrable_japaneseBracket_pow_of_le hκ (by decide)
    · exact hσ₅
  have hρ (i : Fin 3) : Integrable (fun z ↦ J z ^ (7 : ℕ)) (ρ i) := by
    fin_cases i
    · exact hκ
    · exact hν
    · exact hσ
  obtain ⟨hML, hMLl⟩ := tendsto_lpNorm_low_carrier_direct_transition (μ := μ) 1
    hK hLip hone hzero hh hh₀ hH hHm hμ hsupp hp hm hpm hmm hwm
    (by simpa only [pow_one] using hw₂) (by simpa only [pow_one] using hwB)
  obtain ⟨hEL, hELl⟩ := tendsto_lpNorm_low_carrier_scaled_metric_transition (μ := ρ)
    hK hLip hone hzero hh hh₀ hH hHm hρ hsupp hp hq hm hpm hqm hmm hwm hw₂ hwB
  refine ⟨fun n ↦ ⟨(hM n).1, (hE n).1⟩, ⟨C + D, fun n ↦ ?_⟩,
    fun n ↦ ⟨hML n, hEL n⟩, ?_⟩
  · rw [add_mul]
    exact add_le_add ((hM n).2.trans (mul_le_mul_of_nonneg_left (hwB n) hC))
      ((hE n).2.trans (mul_le_mul_of_nonneg_left (hwB n) hD))
  · change Tendsto (fun n ↦ N τ (Q n (M n))) atTop (𝓝 0) at hMLl
    change Tendsto (fun n ↦ N τ (Q n (E n))) atTop (𝓝 0) at hELl
    simpa only [add_zero] using hMLl.add hELl

/-- The explicit first-row rate factorization defect is small with the
unweighted projected displacement, using only the shift moments and the
uniform order-one and order-zero symbol bounds. -/
theorem tendsto_low_physical_rate_defect {τ : Measure ℝ} [SFinite τ]
    {σ ρ ν : Measure Space} [IsFiniteMeasure σ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {d r q : ℕ → ℝ → Space → Space → ℂ} {U : ℕ → FT → ℂ} {A : ℝ}
    (hA : 0 ≤ A)
    (hd : ∀ n a, WeylAmplitudeBounds (d n a) 1)
    (hr : ∀ n a, WeylAmplitudeBounds (r n a) 0)
    (hq : ∀ n a, WeylAmplitudeBounds (q n a) 1)
    (hb : ∀ n a, (hd n a).C₀ ∈ Icc 0 A ∧ (hd n a).C₁ ∈ Icc 0 A ∧
      (hd n a).C₂ ∈ Icc 0 A ∧ (hr n a).C₀ ∈ Icc 0 A ∧ (hr n a).C₁ ∈ Icc 0 A ∧
      (hq n a).C₀ ∈ Icc 0 A ∧ (hq n a).C₁ ∈ Icc 0 A ∧ (hq n a).C₂ ∈ Icc 0 A)
    (hσ : Integrable (weylPairMoment 0 0) σ) (hρ : Integrable (weylPairMoment 0 0) ρ)
    (hν : Integrable (weylPairMoment 0 0) ν)
    (hUc : ∀ n a, Continuous (fun x ↦ U n (a, x)))
    (hUs : ∀ n a, HasCompactSupport (fun x ↦ U n (a, x)))
    (hU : ∀ n, MemLp (U n) 2 (τ.prod dx))
    (hUl : Tendsto (fun n ↦ N τ (U n)) atTop (𝓝 0)) :
    let F := fun n (ax : FT) ↦ metricDriftFactorRemainder σ ρ ν
      (d n ax.1) (r n ax.1) (q n ax.1) (fun x ↦ U n (ax.1, x)) ax.2
    (∀ n, Measurable (F n)) →
    (∀ n, MemLp (F n) 2 (τ.prod dx)) ∧ Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0) := by
  intro F hF
  let W := weylPairMoment 0 0
  let C := 2 * (((A * A + A * A) / 8 + A * A / 4) *
    ((∫ z, W z ∂σ) * (∫ z, W z ∂ν))) +
      (A * A + A * A) * ((∫ z, W z ∂ρ) * (∫ z, W z ∂ν))
  have hW (z : Space) : 0 ≤ W z := by
    unfold W weylPairMoment
    positivity [japaneseBracket_pos z]
  have hσ₀ : 0 ≤ ∫ z, W z ∂σ := integral_nonneg hW
  have hρ₀ : 0 ≤ ∫ z, W z ∂ρ := integral_nonneg hW
  have hν₀ : 0 ≤ ∫ z, W z ∂ν := integral_nonneg hW
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h (n : ℕ) : MemLp (F n) 2 (τ.prod dx) ∧ N τ (F n) ≤ C * N τ (U n) := by
    apply memLp_metric_remainder_of_slice_bound hC (hU n) (hF n)
    exact .of_forall fun a ↦ by
      obtain ⟨h₀, h₁, h₂, hr₀, hr₁, hq₀, hq₁, hq₂⟩ := hb n a
      obtain ⟨hm, hn⟩ := memLp_metricDriftFactorRemainder (hd n a) (hr n a) (hq n a)
        hσ hρ hν (hUc n a) (hUs n a)
      refine ⟨hm, hn.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
      change _ ≤ C
      dsimp only [C]
      have hmul {x y : ℝ} (hx : x ∈ Icc 0 A) (hy : y ∈ Icc 0 A) : x * y ≤ A * A :=
        mul_le_mul hx.2 hy.2 hy.1 hA
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hσ₀ hν₀)
        exact add_le_add
          (div_le_div_of_nonneg_right (add_le_add (hmul h₂ hq₀) (hmul h₀ hq₂)) (by norm_num))
          (div_le_div_of_nonneg_right (hmul h₁ hq₁) (by norm_num))
      · exact mul_le_mul_of_nonneg_right (add_le_add (hmul hr₁ hq₀) (hmul hr₀ hq₁))
          (mul_nonneg hρ₀ hν₀)
  exact ⟨fun n ↦ (h n).1, tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (h n).2) hUl⟩

private structure LowPhysicalControl (τ : Measure ℝ) (κ : Measure Space)
    (p : ℕ → ℝ × Space × Space → ℂ) (F : ℕ → FT → ℂ) : Prop where
  measurable : ∀ n, Measurable (F n)
  mem : ∀ n, MemLp (F n) 2 (τ.prod dx)
  bounded : ∃ B : ℝ, ∀ n, N τ (F n) ≤ B
  decay : Tendsto (fun n ↦ N τ (timeWeylShiftIntegral κ (p n) (F n))) atTop (𝓝 0)

private theorem LowPhysicalControl.add {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℕ → ℝ × Space × Space → ℂ}
    {F G : ℕ → FT → ℂ} (hF : LowPhysicalControl τ κ p F) (hG : LowPhysicalControl τ κ p G)
    (hpm : ∀ n, Measurable (p n)) (hp : ∀ n a z x, ‖p n (a, z, x)‖ ≤ 1) :
    LowPhysicalControl τ κ p (fun n ↦ F n + G n) := by
  obtain ⟨h₂, hB, _, hl⟩ := low_physical_forcing_add_bounds hpm hp hF.measurable hG.measurable
    hF.mem hG.mem hF.bounded hG.bounded hF.decay hG.decay
  exact ⟨fun n ↦ (hF.measurable n).add (hG.measurable n), h₂, hB, hl⟩

private theorem low_physical_control_of_global_decay {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℕ → ℝ × Space × Space → ℂ}
    {F : ℕ → FT → ℂ} (hpm : ∀ n, Measurable (p n)) (hp : ∀ n a z x, ‖p n (a, z, x)‖ ≤ 1)
    (hFm : ∀ n, Measurable (F n)) (hF₂ : ∀ n, MemLp (F n) 2 (τ.prod dx))
    (hFl : Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0)) : LowPhysicalControl τ κ p F :=
  ⟨hFm, hF₂, low_physical_bounded_of_tendsto hFl,
    low_physical_left_of_global_decay hpm hp hFm hF₂ hFl⟩

private theorem LowPhysicalControl.time_smul {τ : Measure ℝ} [SFinite τ]
    {κ : Measure Space} [IsFiniteMeasure κ] {p : ℕ → ℝ × Space × Space → ℂ}
    {F : ℕ → FT → ℂ} {b : ℕ → ℝ → ℝ} {A : ℝ}
    (hF : LowPhysicalControl τ κ p F) (hpm : ∀ n, Measurable (p n))
    (hp : ∀ n a z x, ‖p n (a, z, x)‖ ≤ 1) (hA : 0 ≤ A)
    (hbm : ∀ n, Measurable (b n)) (hb : ∀ n a, |b n a| ≤ A) :
    LowPhysicalControl τ κ p (fun n ax ↦ b n ax.1 • F n ax) := by
  obtain ⟨B, hB⟩ := hF.bounded
  have hL (n : ℕ) :=
    (memLp_low_signed_order_zero (μ := κ) (hpm n) (hF.measurable n) (hF.mem n)
      (.of_forall fun a ↦ .of_forall (hp n a)) (integrable_const (1 : ℝ)) (fun _ ↦ zero_le_one)).1
  obtain ⟨hm, h₂, hbnd, hl⟩ := low_physical_time_coefficient_bounds hA hbm hb
    hF.measurable hF.mem hB hpm hL hF.decay
  exact ⟨hm, h₂, ⟨A * B, hbnd⟩, hl⟩

/-- Joint spacetime assembly of the physical forcing. The inputs are the
individual cutoff, source, metric, and Weyl power contributions. Uniform
transition bounds precede left quantization, and the regular terms carry
their global decay into the exact left quantization. -/
theorem low_physical_forcing_spacetime
    {τ : Measure ℝ} [SFinite τ] {σ ν ρ κ : Measure Space}
    [SFinite ν] [IsFiniteMeasure κ]
    {χ : ℝ → ℝ} {h : ℕ → ℝ} {δ : ℝ}
    {d q r p : ℕ → ℝ → Space → Space → ℂ} {g ℓ E : ℕ → ℝ → ℝ}
    {u v : ℕ → ℝ → Space → ℂ} {U Z V source correction transition : ℕ → FT → ℂ}
    {A C : ℝ} (hA : 0 ≤ A)
    (hpm : ∀ n, Measurable (fun t : ℝ × Space × Space ↦ p n t.1 t.2.1 t.2.2))
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hqm : ∀ n, Measurable (fun t : ℝ × Space × Space ↦ q n t.1 t.2.1 t.2.2))
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ A * J x)
    (hν : Integrable (fun z ↦ 2 * J z) ν)
    (hC : 0 ≤ C) :
    let H := fun n ↦ carrierScale (h n) δ
    let L := fun n ↦ timeWeylShiftIntegral ν (fun t ↦ q n t.1 t.2.1 t.2.2)
    let Q := fun n ↦ timeWeylShiftIntegral κ (fun t ↦ p n t.1 t.2.1 t.2.2)
    let W := fun n (ax : FT) ↦ g n ax.1 • U n ax + (H n ax.1 * ℓ n ax.1) • V n ax
    let M := fun n ↦ L n (fun ax ↦ H n ax.1 • transition n ax)
    let T := fun s n ↦ lowVelocityCutoffError σ χ (h n) δ (d n) (s n)
    let R := fun n (ax : FT) ↦ metricDriftFactorRemainder σ ρ ν (d n ax.1) (r n ax.1)
      (q n ax.1) (fun x ↦ U n (ax.1, x)) ax.2
    let S := fun n ↦ lowCarrierSquareDefect ν (q n) (W n)
    let X := fun n ax ↦ H n ax.1 • lowCarrierSquareDefect ν (q n) (Z n) ax
    let Y := fun n ax ↦ H n ax.1 • lowCarrierSquareDefect ν (q n) (V n) ax
    let K := fun n ↦ lowCarrierCubicDefect ν (q n) (H n) (fun a ↦ ℓ n a ^ 2 / E n a) (V n)
    let F := fun n ↦ lowPhysicalForcing σ ν ρ χ (h n) δ (d n) (q n) (r n) (g n) (ℓ n)
      (E n) (u n) (v n) (U n) (Z n) (V n) (source n) (correction n) (transition n)
    (∀ b ∈ ({fun n a ↦ ℓ n a / E n a, fun n a ↦ g n a / E n a,
        fun n a ↦ ℓ n a * g n a / E n a} : Set (ℕ → ℝ → ℝ)),
      (∀ n, Measurable (b n)) ∧ ∀ n a, |b n a| ≤ C) →
    (∀ f ∈ ({source, correction, S} : Set (ℕ → FT → ℂ)),
      (∀ n, Measurable (f n)) ∧
      (∀ n, MemLp (f n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (f n)) atTop (𝓝 0) ∧
      (∀ n, MemLp (fun ax ↦ J ax.2 • (H n ax.1 • f n ax)) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (fun ax ↦ J ax.2 • (H n ax.1 • f n ax))) atTop (𝓝 0)) →
    (∀ f ∈ ({R, X, Y, K} : Set (ℕ → FT → ℂ)),
      (∀ n, Measurable (f n)) ∧ (∀ n, MemLp (f n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (f n)) atTop (𝓝 0)) →
    (∀ f ∈ ({transition, M, fun n ↦ L n (T u n), T v} : Set (ℕ → FT → ℂ)),
      (∀ n, Measurable (f n)) ∧ (∀ n, MemLp (f n) 2 (τ.prod dx)) ∧
      (∃ B : ℝ, ∀ n, N τ (f n) ≤ B) ∧
      Tendsto (fun n ↦ N τ (Q n (f n))) atTop (𝓝 0)) →
    (∀ n, MemLp (fun ax ↦ (F n ax).1) 2 (τ.prod dx) ∧
      MemLp (fun ax ↦ (F n ax).2) 2 (τ.prod dx)) ∧
    (∃ B : ℝ, ∀ n, N τ (fun ax ↦ (F n ax).1) + N τ (fun ax ↦ (F n ax).2) ≤ B) ∧
    Tendsto (fun n ↦ N τ (Q n (fun ax ↦ (F n ax).1)) + N τ (Q n (fun ax ↦ (F n ax).2)))
      atTop (𝓝 0) := by
  intro H L Q W M T R S X Y K F hb hsource hsmall htransition
  let P := fun n (t : ℝ × Space × Space) ↦ p n t.1 t.2.1 t.2.2
  have hp' (n a z x) : ‖P n (a, z, x)‖ ≤ 1 := hp n a z x
  have hFsmall f (hf : f ∈ ({R, X, Y, K} : Set (ℕ → FT → ℂ))) :
      LowPhysicalControl τ κ P f :=
    low_physical_control_of_global_decay hpm hp' (hsmall f hf).1 (hsmall f hf).2.1 (hsmall f hf).2.2
  have hFtrans f (hf : f ∈ ({transition, M, fun n ↦ L n (T u n), T v} : Set (ℕ → FT → ℂ))) :
      LowPhysicalControl τ κ P f := by
    obtain ⟨hm, h₂, hB, hl⟩ := htransition f hf
    exact ⟨hm, h₂, hB, hl⟩
  have hSrc f (hf : f ∈ ({source, correction, S} : Set (ℕ → FT → ℂ))) :
      LowPhysicalControl τ κ P f :=
    low_physical_control_of_global_decay hpm hp' (hsource f hf).1 (hsource f hf).2.1
      (hsource f hf).2.2.1
  let B := fun n ax ↦ source n ax + correction n ax - S n ax
  let G := fun n ax ↦ H n ax.1 • B n ax
  have hBm (n : ℕ) : Measurable (B n) :=
    (((hsource source (by simp)).1 n).add ((hsource correction (by simp)).1 n)).sub
      ((hsource S (by simp)).1 n)
  have hHm (n : ℕ) : Measurable (H n) := by change Measurable (carrierScale (h n) δ); unfold carrierScale; fun_prop
  have hGm (n : ℕ) : Measurable (G n) := ((hHm n).comp measurable_fst).smul (hBm n)
  have hwEq (n : ℕ) : (fun ax ↦ J ax.2 • G n ax) =
      (fun ax ↦ J ax.2 • (H n ax.1 • source n ax)) +
      (fun ax ↦ J ax.2 • (H n ax.1 • correction n ax)) +
      -(fun ax ↦ J ax.2 • (H n ax.1 • S n ax)) := by
    funext ax
    simp only [G, B, Pi.add_apply, Pi.neg_apply, smul_add, smul_neg, sub_eq_add_neg]
  have hsg := hsource source (by simp)
  have hcg := hsource correction (by simp)
  have hdg := hsource S (by simp)
  have hneg (n : ℕ) : N τ (-(fun ax ↦ J ax.2 • (H n ax.1 • S n ax))) =
      N τ (fun ax ↦ J ax.2 • (H n ax.1 • S n ax)) := by
    dsimp only
    rw [lpNorm_neg]
  have hdl : Tendsto (fun n ↦ N τ (-(fun ax ↦ J ax.2 • (H n ax.1 • S n ax)))) atTop (𝓝 0) := by
    simpa only [hneg] using hdg.2.2.2.2
  obtain ⟨hsc, hscl⟩ := memLp_add_and_tendsto_lpNorm_zero hsg.2.2.2.1 hcg.2.2.2.1
    hsg.2.2.2.2 hcg.2.2.2.2
  obtain ⟨hw₂, hwl⟩ := memLp_add_and_tendsto_lpNorm_zero hsc
    (fun n ↦ (hdg.2.2.2.1 n).neg) hscl hdl
  have hL (n : ℕ) := memLp_low_physical_outer_dispersion hA (hqm n) (hGm n)
    (hq n) hν (by rw [hwEq]; exact hw₂ n)
  have hLl : Tendsto (fun n ↦ N τ (L n (G n))) atTop (𝓝 0) :=
    tendsto_lpNorm_metric_remainder_zero (.of_forall fun n ↦ (hL n).2)
      (by simpa only [hwEq] using hwl)
  have hLG := low_physical_control_of_global_decay (κ := κ) hpm hp'
    (fun n ↦ measurable_timeWeylShiftIntegral (hqm n) (hGm n)) (fun n ↦ (hL n).1) hLl
  let b₁ := fun n a ↦ ℓ n a / E n a
  let b₂ := fun n a ↦ g n a / E n a
  let b₃ := fun n a ↦ ℓ n a * g n a / E n a
  obtain ⟨hb₁m, hb₁⟩ := hb b₁ (by simp [b₁])
  obtain ⟨hb₂m, hb₂⟩ := hb b₂ (by simp [b₂])
  obtain ⟨hb₃m, hb₃⟩ := hb b₃ (by simp [b₃])
  have hupper := (hLG.time_smul hpm hp' hC hb₁m hb₁).add
    ((hFtrans M (by simp)).time_smul hpm hp' hC (fun n ↦ (hb₁m n).neg)
      (fun n a ↦ by simpa only [Pi.neg_apply, abs_neg] using hb₁ n a)) hpm hp'
  have hupper := (hupper.add (hFtrans (fun n ↦ L n (T u n)) (by simp)) hpm hp').add
    (hFsmall R (by simp)) hpm hp'
  have hupper := (hupper.add ((hFsmall X (by simp)).time_smul hpm hp' hC hb₃m hb₃) hpm hp').add
    (hFsmall K (by simp)) hpm hp'
  have hSneg := (hSrc S (by simp)).time_smul hpm hp' zero_le_one
    (fun _ ↦ measurable_const (a := (-1 : ℝ))) (fun _ _ ↦ by norm_num)
  have hB₀ : LowPhysicalControl τ κ P B := by
    have ht := ((hSrc source (by simp)).add (hSrc correction (by simp)) hpm hp').add hSneg hpm hp'
    simpa only [B, Pi.add_def, neg_one_smul, sub_eq_add_neg] using ht
  have hlower := (hB₀.time_smul hpm hp' hC (fun n ↦ (hb₂m n).neg)
    (fun n a ↦ by simpa only [Pi.neg_apply, abs_neg] using hb₂ n a)).add
      ((hFtrans transition (by simp)).time_smul hpm hp' hC hb₂m hb₂) hpm hp'
  have hlower := (hlower.add (hFtrans (T v) (by simp)) hpm hp').add
    ((hFsmall Y (by simp)).time_smul hpm hp' hC (fun n ↦ (hb₃m n).neg)
      (fun n a ↦ by simpa only [Pi.neg_apply, abs_neg] using hb₃ n a)) hpm hp'
  have hUpper : LowPhysicalControl τ κ P (fun n ax ↦ (F n ax).1) := by
    convert hupper using 1
    funext n ax
    simp only [F, lowPhysicalForcing, L, G, B, S, M, T, R, X, K, W, H, b₁, b₃,
      Pi.add_apply, Pi.neg_apply, timeWeylShiftIntegral, weylShiftIntegral, weylFourierOp,
      Complex.real_smul]
    push_cast
    ring
  have hLower : LowPhysicalControl τ κ P (fun n ax ↦ (F n ax).2) := by
    convert hlower using 1
    funext n ax
    simp only [F, lowPhysicalForcing, B, S, T, Y, W, H, b₂, b₃, Pi.add_apply, Pi.neg_apply, Complex.real_smul]
    push_cast
    ring
  obtain ⟨BU, hBU⟩ := hUpper.bounded
  obtain ⟨BV, hBV⟩ := hLower.bounded
  exact ⟨fun n ↦ ⟨hUpper.mem n, hLower.mem n⟩,
    ⟨BU + BV, fun n ↦ add_le_add (hBU n) (hBV n)⟩,
    by simpa only [add_zero] using hUpper.decay.add hLower.decay⟩

/-- The ordinary Fourier cutoff commutator in the projected physical rows
is precisely the differentiated cutoff plus the angular spatial
commutator used in the forcing bounds. -/
theorem low_physical_cutoff_error_eq_projected
    (σ : Measure Space) (q : ℝ → Space → Space → ℂ) (χ : ℝ → ℝ) (h δ : ℝ)
    (u : ScalarCoordinates 3 → ℂ) (a : ℝ) (ξ : Space) :
    let d := fun t z x ↦ -Complex.I * q t (adjointAngularFrequency.symm z)
      (adjointAngularFrequency.symm x)
    let c₃ := Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)
    lowVelocityCutoffError (Measure.map adjointAngularFrequency σ) χ h δ d
      (fun t x ↦ physicalCarrierAngularProfile u (t, x)) (a, adjointAngularFrequency ξ) =
      c₃ • physicalLowDriftCommutator σ q χ h δ u (a, ξ) := by
  intro d c₃
  let H := carrierScale h δ
  let m := fun y : Space ↦ χ (H a * scalarBracketFrequency y)
  have hu (y : Space) : physicalCarrierAngularProfile u (a, adjointAngularFrequency y) =
      c₃ • scalarSpatialFourier u (a, y) := by
    rw [← adjointAngularCoordinates_apply (a, y)]
    simp only [physicalCarrierAngularProfile, adjointAngularProfile, Pi.smul_apply,
      Function.comp_apply, MeasurableEquiv.symm_apply_apply, c₃]
  have htime :
      lowVelocityTimeMultiplier χ h δ a (adjointAngularFrequency ξ) =
        ((deriv (fun t ↦ χ (H t * scalarBracketFrequency ξ)) a : ℝ) : ℂ) := by
    simp only [lowVelocityTimeMultiplier, carrierP, japaneseBracket_adjointAngularFrequency, H]
  have hsp :
      Complex.I * lowCarrierCommutator (Measure.map adjointAngularFrequency σ)
        (H a) χ (d a) (fun x ↦ physicalCarrierAngularProfile u (a, x)) (adjointAngularFrequency ξ) =
      c₃ • weylFourierOp σ (adjointMultiplierCommutatorAmplitude (q a) m)
        (fun x ↦ scalarSpatialFourier u (a, x)) ξ := by
    simp only [lowCarrierCommutator, weylFourierOp, integral_map_equiv adjointAngularFrequency,
      Complex.real_smul, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      have h₁ : ξ - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = ξ - z := by module
      have h₂ : ξ - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = ξ := sub_add_cancel _ _
      simp only [highCutoffCommutatorKernel]
      rw [← (adjoint_angular_weyl_arguments ξ z).1,
        ← (adjoint_angular_weyl_arguments ξ z).2]
      simp only [d, MeasurableEquiv.symm_apply_apply, carrierP,
        japaneseBracket_adjointAngularFrequency, adjointMultiplierCommutatorAmplitude,
        h₁, h₂, m, hu, Complex.real_smul, Complex.ofReal_one, one_mul]
      rw [show Complex.I * (-Complex.I *
          q a z (ξ - (1 / 2 : ℝ) • z) *
          ↑(χ (H a * scalarBracketFrequency (ξ - z)) - χ (H a * scalarBracketFrequency ξ)) *
          ((c₃ : ℂ) * scalarSpatialFourier u (a, ξ - z))) =
          (-Complex.I * Complex.I) * q a z (ξ - (1 / 2 : ℝ) • z) *
          ↑(χ (H a * scalarBracketFrequency (ξ - z)) - χ (H a * scalarBracketFrequency ξ)) *
          ((c₃ : ℂ) * scalarSpatialFourier u (a, ξ - z)) by ring,
        neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul]
      ring
  rw [lowVelocityCutoffError, htime, hu, hsp, physicalLowDriftCommutator]
  simp only [smul_add, Complex.real_smul, H, m]
  ring

/-- The cubic forcing in the first row has joint strong decay with the
physical oscillator coefficient and the original velocity energy. -/
theorem tendsto_low_physical_cubic_forcing
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [IsFiniteMeasure ν]
    {p : ℕ} {P g χ : ℝ → ℝ} {θ : ℕ → ℝ → ℝ}
    {q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ScalarCoordinates 3 → ℂ}
    {h : ℕ → ℝ} {A K δ B : ℝ}
    (hp : 1 < p) (ho : Odd p) (hP : ∀ a, HasDerivAt P (g a) a)
    (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    (hθ : ∀ n, Measurable (θ n))
    (hqm : ∀ n, Measurable (fun t : ℝ × Space × Space ↦ q n t.1 t.2.1 t.2.2))
    (hq : ∀ n a, WeylAmplitudeBounds (q n a) 1) (hA : 0 ≤ A)
    (hq₀ : ∀ n a, (hq n a).C₀ ≤ A) (hq₁ : ∀ n a, (hq n a).C₁ ≤ A)
    (hq₂ : ∀ n a, (hq n a).C₂ ≤ A)
    (hv : ∀ n, Continuous (v n)) (hv₀ : ∀ n (x : ScalarCoordinates 3), x.1 < 0 → v n x = 0)
    (hv₂ : ∀ n, MemLp (physicalCarrierAngularProfile (v n)) 2 (τ.prod dx))
    (hvB : ∀ n, N τ (physicalCarrierAngularProfile (v n)) ≤ B)
    (hν : Integrable (fun z ↦ J z ^ (5 : ℕ)) ν)
    (hK : 0 ≤ K) (hχ : Measurable χ) (hχb : ∀ s, |χ s| ≤ 1)
    (hχz : ∀ s, 2 * K ≤ s → χ s = 0)
    (hh₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0)) (hδ : 0 ≤ δ) :
    let H := fun n ↦ carrierScale (h n) δ
    let c := fun n a ↦ (oscillatorAlpha p * P (θ n a)) ^ 2 / smallHillEnergy p P g
    let V := fun n (ax : FT) ↦ carrierP χ (H n ax.1) ax.2 • physicalCarrierAngularProfile (v n) ax
    let F := fun n ↦ lowCarrierCubicDefect ν (q n) (H n) (c n) (V n)
    (∀ n, Measurable (F n)) ∧ (∀ n, MemLp (F n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0) := by
  intro H c V F
  have hH (n : ℕ) : Measurable (H n) := by change Measurable (carrierScale (h n) δ); unfold carrierScale; fun_prop
  have hdP : Differentiable ℝ P := fun a ↦ (hP a).differentiableAt
  have hc (n : ℕ) : Measurable (c n) :=
    (((hdP.continuous.measurable.comp (hθ n)).const_mul _).pow_const _).div_const _
  have hL (n a) : |c n a| ≤ oscillatorAlpha p ^ 2 / smallHillEnergy p P g + oscillatorAlpha p :=
    abs_smallHill_cubic_coefficient_le hp ho hP hg h₀ (θ n a)
  have hL₀ := (abs_nonneg _).trans (hL 0 0)
  have hu (n : ℕ) := physicalCarrierAngularProfile_cubic_input (hv n) (hv₀ n) (hh₀ n) hδ
  obtain ⟨hF₂, hFl, _⟩ := tendsto_lpNorm_lowCarrierCubicDefect_projected hqm hq hA hq₀ hq₁ hq₂
    hH hc hL₀ (fun n ↦ .of_forall (hL n)) (fun n ↦ (hu n).1) hv₂ hvB hν hK hχ hχb hχz
    hh₀ hh (fun n ↦ .of_forall (hu n).2)
  have hVm (n : ℕ) : Measurable (V n) := by
    have hj := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : FT → Space))
    exact (hχ.comp (((hH n).comp measurable_fst).mul hj)).smul (hu n).1
  exact ⟨fun n ↦ measurable_lowCarrierCubicDefect (hqm n) (hH n) (hc n) (hVm n), hF₂, hFl⟩

/-- The quadratic principal action in the two rows synthesizes the square
of the dispersion symbol used in the low Hill generator. -/
theorem low_carrier_square_principal_symbol {ν : Measure Space} [SFinite ν]
    (q : Space → Space → ℂ) (y ξ : Space) :
    weylPairShiftSymbol ν ν (fun z x ↦ q z.1 x * q z.2 x) y ξ =
      (weylShiftSymbol ν q y ξ) ^ 2 := by
  simp only [weylPairShiftSymbol, weylShiftSymbol, radianPhase_add, mul_mul_mul_comm, pow_two]
  exact integral_prod_mul (f := fun z ↦ radianPhase y z * q z ξ)
    (g := fun z ↦ radianPhase y z * q z ξ)

/-- If the dispersion is read along the transport curve, the first
diagonal coefficient is the logarithmic derivative minus `c + δ / 2`.
The second diagonal coefficient is `-c + δ / 2`. -/
theorem low_physical_diagonal_rate {σ ν ρ : Measure Space}
    {d q qt r : Space → Space → ℂ} {y ξ : Space} {f : ℝ → ℝ} {a f' : ℝ}
    (hderiv : HasDerivAt f f' a) (hp : 0 < f a)
    (hq : weylShiftSymbol ν q y ξ = (f a : ℂ))
    (ht : weylShiftSymbol ν qt y ξ +
      weylPairShiftSymbol σ ν (weylPairPoissonAmplitude d q) y ξ = (f' : ℂ))
    (hr : weylShiftSymbol ρ r y ξ = metricLogRateSymbol σ ν d q qt y ξ) (c δ : ℝ) :
    (weylShiftSymbol ρ r y ξ - ((c + δ / 2 : ℝ) : ℂ), ((-c + δ / 2 : ℝ) : ℂ)) =
      (((deriv (fun t ↦ Real.log (f t)) a - c - δ / 2 : ℝ) : ℂ), ((-c + δ / 2 : ℝ) : ℂ)) := by
  rw [hr, metric_log_rate_eq_deriv_log hderiv hp hq ht]
  congr 1
  push_cast
  ring

/-- The bottom velocity cutoff, with its time derivative included, is
uniformly bounded by the unprojected velocity energy. Its left Weyl
quantization vanishes on the separated plateau. -/
theorem low_physical_velocity_transition_bounds
    {τ : Measure ℝ} [SFinite τ] {κ σ : Measure Space}
    [IsFiniteMeasure κ] [IsFiniteMeasure σ]
    {K B δ : ℝ} {χ : ℝ → ℝ} {Lip : ℝ≥0} {h : ℕ → ℝ}
    {p d : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith Lip χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hκ : Integrable (fun z ↦ J z ^ (5 : ℕ)) κ)
    (hσ : Integrable (fun z ↦ J z ^ (4 : ℕ)) σ)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < carrierScale (h n) δ a ∧
      carrierScale (h n) δ a ≤ h n ∧ carrierScale (h n) δ a ≤ 1)
    (hs : ∀ n a z x, K / 2 < carrierScale (h n) δ a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hd : ∀ n a z x, ‖d n a z x‖ ≤ J x)
    (hpm : ∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2))
    (hdm : ∀ n, Measurable (fun t : FT × Space ↦ d n t.1.1 t.1.2 t.2))
    (hvm : ∀ n, Measurable (Function.uncurry (v n)))
    (hv₂ : ∀ n, MemLp (Function.uncurry (v n)) 2 (τ.prod dx))
    (hvB : ∀ n, N τ (Function.uncurry (v n)) ≤ B) :
    let F := fun n ↦ lowVelocityCutoffError σ χ (h n) δ (d n) (v n)
    let Q := fun n ↦ timeWeylShiftIntegral κ (fun t ↦ p n t.1 t.2.1 t.2.2)
    (∀ n, MemLp (F n) 2 (τ.prod dx)) ∧
      (∃ C : ℝ, ∀ n, N τ (F n) ≤ C * B) ∧
      (∀ n, MemLp (Q n (F n)) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (Q n (F n))) atTop (𝓝 0) := by
  intro F Q
  obtain ⟨C, hC, hT⟩ := memLp_low_velocity_cutoff_error (τ := τ) (δ := δ)
    hK hχ hLip hone hzero (integrable_japaneseBracket_pow_of_le hσ (by decide : 3 ≤ 4))
  have hF n := hT (hh₀ n) ((hH n).mono fun _ ha ↦ ha.2.2) (hdm n) (hd n) (hvm n) (hv₂ n)
  have hB : 0 ≤ B := lpNorm_nonneg.trans (hvB 0)
  have hzeroD (n : ℕ) : Measurable (fun _ : FT × Space ↦ (0 : ℂ)) := measurable_const
  have hzeroW (n : ℕ) : Measurable (Function.uncurry (fun (_ : ℝ) (_ : Space) ↦ (0 : ℂ))) :=
    measurable_const
  obtain ⟨hQ₂, hQl⟩ := tendsto_lpNorm_low_carrier_bottom_transition (τ := τ)
    (ν := Measure.dirac 0) (d := fun _ _ _ _ ↦ 0) (w := fun _ _ _ ↦ 0)
    hK hχ hLip hone hzero hh hh₀ hκ hσ (integrable_dirac (by simp)) hH hs hp hd
    (fun _ _ _ x ↦ by simpa only [norm_zero] using pow_nonneg (japaneseBracket_pos x).le 2)
    hpm hdm hzeroD hvm hzeroW hv₂
    (fun _ ↦ by simp only [smul_zero]; exact MemLp.zero) hvB
    (fun _ ↦ by simpa only [smul_zero, ← Pi.zero_def, lpNorm_zero] using hB)
  have hzeroM (a : ℝ) (x : Space) (n : ℕ) :
      lowCarrierCommutator (Measure.dirac 0) (carrierScale (h n) δ a) χ
        (fun _ _ ↦ 0) (fun _ ↦ 0) x = 0 := by
    simp only [lowCarrierCommutator, highCutoffCommutatorKernel, zero_mul, mul_zero, integral_zero]
  refine ⟨fun n ↦ (hF n).1, ⟨C, fun n ↦ (hF n).2.trans
    (mul_le_mul_of_nonneg_left (hvB n) hC)⟩, ?_, ?_⟩
  · simp only [hzeroM, add_zero] at hQ₂
    exact hQ₂
  · simp only [hzeroM, add_zero] at hQl
    exact hQl

/-- The upper cutoff drift, including the derivative of the moving
cutoff, costs only the saturated displacement energy after the exterior
dispersion. The constant is uniform in the carrier scale. -/
theorem memLp_low_physical_displacement_transition
    {τ : Measure ℝ} [SFinite τ] {ν σ : Measure Space} [SFinite ν] [SFinite σ]
    {χ : ℝ → ℝ} {K δ A : ℝ} {Lip : ℝ≥0}
    (hK : 0 < K) (hA : 0 ≤ A) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith Lip χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hν : Integrable (fun z ↦ 2 * J z) ν)
    (hσ : Integrable (fun z ↦ J z ^ (4 : ℕ)) σ) :
    ∃ C ≥ 0, ∀ {h : ℝ} {q d : ℝ → Space → Space → ℂ} {u : ℝ → Space → ℂ},
      let H := carrierScale h δ
      let T := lowVelocityCutoffError σ χ h δ d u
      let G := fun ax : FT ↦ carrierQ (H ax.1) ax.2 • u ax.1 ax.2
      let F := timeWeylShiftIntegral ν (fun t ↦ q t.1 t.2.1 t.2.2) T
      0 ≤ h → (∀ᵐ a ∂τ, H a ≤ 1) →
      Measurable (fun t : ℝ × Space × Space ↦ q t.1 t.2.1 t.2.2) →
      (∀ a, Measurable (Function.uncurry (d a))) →
      (∀ a, Measurable (u a)) → Measurable T →
      (∀ a z x, ‖q a z x‖ ≤ A * J x) → (∀ a z x, ‖d a z x‖ ≤ A * J x) →
      MemLp G 2 (τ.prod dx) →
      MemLp F 2 (τ.prod dx) ∧ N τ F ≤ C * N τ G := by
  obtain ⟨B, hB, hb⟩ := exists_lowCarrier_time_saturated_bounds hK hχ hone hzero
  let C₁ := B * Real.sqrt (1 + (2 * K) ^ 2) * |δ|
  let C₂ := A * 2 * ((Lip : ℝ) * (2 + 2 * K) * Real.sqrt 2 * (2 * K + 1)) *
      ∫ z, J z ^ (4 : ℕ) ∂σ
  have hCs : 0 ≤ C₁ + C₂ := by
    dsimp only [C₁, C₂]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _))
  let C₃ := ∫ z, A * (2 * J z) ∂ν
  have hC₃ : 0 ≤ C₃ := integral_nonneg fun z ↦ by positivity [japaneseBracket_pos z]
  refine ⟨C₃ * (C₁ + C₂), mul_nonneg hC₃ hCs, ?_⟩
  intro h q d u H T G F hh hH hqm hdm hum hTm hq hd hG
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have ht : MemLp (fun ax : FT ↦ J ax.2 • T ax) 2 (τ.prod dx) ∧
      N τ (fun ax : FT ↦ J ax.2 • T ax) ≤ (C₁ + C₂) * N τ G := by
    apply spacetime_memLp_two_of_slice_bound hCs hG
      ((hJ.comp measurable_snd).smul hTm).aestronglyMeasurable
    filter_upwards [hH] with a ha
    intro hGa
    let T₁ := fun x ↦ J x • (lowVelocityTimeMultiplier χ h δ a x * u a x)
    let T₂ := fun x ↦ J x • lowCarrierCommutator σ (H a) χ (d a) (u a) x
    have hT₁m : Measurable T₁ := by
      have hdχ : Continuous (deriv χ) := hχ.continuous_deriv (by norm_num)
      have htχ : Measurable (fun x ↦ lowVelocityTimeMultiplier χ h δ a x) := by
        simp_rw [low_physical_cutoff_time_multiplier
          (hχ.differentiable (by norm_num))]
        exact Complex.continuous_ofReal.measurable.comp
          ((hdχ.measurable.comp (hJ.const_mul (H a))).mul
            ((hJ.const_mul (H a)).const_mul (-δ)))
      exact hJ.smul (htχ.mul (hum a))
    have hbound (x : Space) : ‖T₁ x‖ ≤ C₁ * ‖G (a, x)‖ := by
      have hx := (hb h δ a hh x).2.1
      simp only [T₁, G, lowVelocityTimeMultiplier, norm_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (japaneseBracket_pos _),
        abs_of_pos (carrierQ_pos_le_bracket (H a) x).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hGt := hGa.const_smul C₁
    have hle : ∀ᵐ x ∂dx, ‖T₁ x‖ ≤ ‖(C₁ • fun x ↦ G (a, x)) x‖ := by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC₁] using
        (Filter.Eventually.of_forall hbound : ∀ᵐ x ∂dx, ‖T₁ x‖ ≤ C₁ * ‖G (a, x)‖)
    have hT₁ := hGt.of_le hT₁m.aestronglyMeasurable hle
    have hn₁ : lpNorm T₁ 2 dx ≤ C₁ * lpNorm (fun x ↦ G (a, x)) 2 dx := by
      have hn := ENNReal.toReal_mono hGt.eLpNorm_ne_top (eLpNorm_mono_ae hT₁m.aestronglyMeasurable hle)
      change lpNorm T₁ 2 dx ≤ lpNorm (C₁ • fun x ↦ G (a, x)) 2 dx at hn
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC₁] at hn
      exact hn
    obtain ⟨hT₂, hn₂⟩ := memLp_lowCarrierCommutator_displacement
      (q := d a) (u := u a) (mul_nonneg hh (Real.exp_pos _).le) ha
      (show 0 ≤ 2 * K by positivity) hA hLip hzero (hdm a) (hum a) (hd a) hσ hGa
    have he : (fun x ↦ J x • T (a, x)) = T₁ + Complex.I • T₂ := by
      funext x
      simp only [T, T₁, T₂, lowVelocityCutoffError, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    change MemLp (fun x ↦ J x • T (a, x)) 2 dx ∧
      lpNorm (fun x ↦ J x • T (a, x)) 2 dx ≤ (C₁ + C₂) * lpNorm (fun x ↦ G (a, x)) 2 dx
    rw [he, add_mul]
    refine ⟨hT₁.add (hT₂.const_smul Complex.I), (lpNorm_add_le hT₁ (by norm_num)).trans ?_⟩
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
    exact add_le_add hn₁ hn₂
  have hF := memLp_low_physical_outer_dispersion hA hqm hTm hq hν ht.1
  refine ⟨hF.1, ?_⟩
  rw [mul_assoc]
  exact hF.2.trans (mul_le_mul_of_nonneg_left ht.2 hC₃)

/-- The separated displacement drift estimate applies to the exact
composition of the left quantization and the exterior dispersion on
the cutoff commutator. The two integrability premises justify splitting
the time and spatial cutoff terms at the two successive shift integrals. -/
theorem tendsto_low_physical_displacement_transition
    {τ : Measure ℝ} [SFinite τ] {κ ν σ : Measure Space}
    [IsFiniteMeasure κ] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {χ : ℝ → ℝ} {K B δ : ℝ} {Lip : ℝ≥0} {h : ℕ → ℝ}
    {p q d : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith Lip χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hκ : Integrable (fun z ↦ J z ^ (6 : ℕ)) κ)
    (hν : Integrable (fun z ↦ J z ^ (6 : ℕ)) ν)
    (hσ : Integrable (fun z ↦ J z ^ (6 : ℕ)) σ) :
    let H := fun n ↦ carrierScale (h n) δ
    let m := fun n a x ↦ lowVelocityTimeMultiplier χ (h n) δ a x
    let G := fun n (ax : FT) ↦ carrierQ (H n ax.1) ax.2 • u n ax.1 ax.2
    let S := fun n (t : FT × (Fin 3 → Space)) ↦
      lowCarrierLocalizedKernel (H n t.1.1) 1 χ (p n t.1.1) (q n t.1.1) (d n t.1.1)
        (u n t.1.1) t.1.2 t.2
    let T := fun n (t : FT × (Fin 2 → Space)) ↦
      lowCarrierTimeLocalizedKernel (p n t.1.1) (q n t.1.1) (m n t.1.1)
        (u n t.1.1) t.1.2 t.2
    let L := fun n ↦ timeWeylShiftIntegral ν (fun t ↦ q n t.1 t.2.1 t.2.2)
    let Q := fun n ↦ timeWeylShiftIntegral κ (fun t ↦ p n t.1 t.2.1 t.2.2)
    let Fs := fun n (ax : FT) ↦ lowCarrierCommutator σ (H n ax.1) χ (d n ax.1) (u n ax.1) ax.2
    let Ft := fun n (ax : FT) ↦ m n ax.1 ax.2 * u n ax.1 ax.2
    let F := fun n ↦ lowVelocityCutoffError σ χ (h n) δ (d n) (u n)
    (∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1) →
    (∀ n a z x, K / 2 < H n a * J x → p n a z x = 0) →
    (∀ n a z x, ‖p n a z x‖ ≤ 1) → (∀ n a z x, ‖q n a z x‖ ≤ J x) →
    (∀ n a z x, ‖d n a z x‖ ≤ J x) →
    (∀ n, Measurable (S n)) → (∀ n, Measurable (T n)) →
    (∀ n, Measurable (G n)) → (∀ n, MemLp (G n) 2 (τ.prod dx)) → (∀ n, N τ (G n) ≤ B) →
    (∀ n (ax : FT), ∀ f ∈ ({Fs n, Ft n} : Set (FT → ℂ)),
      Integrable (fun z ↦ q n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * f (ax.1, ax.2 - z)) ν) →
    (∀ n, ∀ᵐ ax ∂(τ.prod dx), ∀ f ∈ ({L n (Fs n), L n (Ft n)} : Set (FT → ℂ)),
      Integrable (fun z ↦ p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * f (ax.1, ax.2 - z)) κ) →
    (∀ n, MemLp (Q n (L n (F n))) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (Q n (L n (F n)))) atTop (𝓝 0) := by
  intro H m G S T L Q Fs Ft F hH hs hp hq hd hSm hTm hGm hG₂ hGB hi ho
  let μ : Fin 3 → Measure Space := ![κ, ν, σ]
  let : ∀ i, IsFiniteMeasure (μ i) := by intro i; fin_cases i <;> dsimp [μ] <;> infer_instance
  have hμ (i : Fin 3) : Integrable (fun z ↦ J z ^ (6 : ℕ)) (μ i) := by
    fin_cases i
    · exact hκ
    · exact hν
    · exact hσ
  let E := fun n ax ↦ Complex.I * Q n (L n (Fs n)) ax + Q n (L n (Ft n)) ax
  have hEl : (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) :=
    tendsto_lpNorm_low_carrier_localized_displacement_drift (μ := μ)
      hK hχ hLip hone hzero hh hh₀ hμ hH hs hp hq hd hSm hTm hGm hG₂ hGB
  have hinner (n : ℕ) :
      L n (F n) = fun ax ↦ L n (Ft n) ax + Complex.I * L n (Fs n) ax := by
    funext ax
    have ht := hi n ax (Ft n) (by simp)
    have hs' := hi n ax (Fs n) (by simp)
    change (∫ z, q n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) *
      (Ft n (ax.1, ax.2 - z) + Complex.I * Fs n (ax.1, ax.2 - z)) ∂ν) = _
    simp only [mul_add, mul_left_comm _ Complex.I]
    rw [integral_add ht (hs'.const_mul Complex.I), integral_const_mul]
    rfl
  have he (n : ℕ) : Q n (L n (F n)) =ᵐ[τ.prod dx] E n := by
    filter_upwards [ho n] with ax ha
    have ht := ha (L n (Ft n)) (by simp)
    have hs' := ha (L n (Fs n)) (by simp)
    rw [hinner]
    change (∫ z, p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) *
      (L n (Ft n) (ax.1, ax.2 - z) + Complex.I * L n (Fs n) (ax.1, ax.2 - z)) ∂κ) = _
    simp only [mul_add, mul_left_comm _ Complex.I]
    rw [integral_add ht (hs'.const_mul Complex.I), integral_const_mul]
    exact add_comm _ _
  refine ⟨fun n ↦ (memLp_congr_ae (he n)).mpr (hEl.1 n), ?_⟩
  simp_rw [low_physical_lpNorm_congr (he _)]
  exact hEl.2

end

end NLW
