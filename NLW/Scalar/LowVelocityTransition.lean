module

public import NLW.Scalar.LowCarrierPhysicalEvolution

import NLW.Scalar.TemporalProducts
import NLW.Scalar.JoinCycleData
import NLW.Scalar.FourierField
import NLW.Scalar.AnnularSeparation
import all NLW.Scalar.AdjointLowRealization
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity and metric cutoff terms in the low carrier system -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology SchwartzMap FourierTransform

noncomputable section

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "dx" => (volume : Measure Space)
local notation "N" => fun (τ : Measure ℝ) (f : FT → ℂ) ↦ lpNorm f 2 (τ.prod dx)

/-- The time multiplier of the moving projection in angular Fourier coordinates. -/
@[expose] def lowVelocityTimeMultiplier (χ : ℝ → ℝ) (h δ a : ℝ) (x : Space) : ℂ :=
  (deriv (fun t ↦ carrierP χ (carrierScale h δ t) x) a : ℝ)

/-- The velocity component of the moving projection commutator. -/
@[expose] def lowVelocityCutoffError (σ : Measure Space) (χ : ℝ → ℝ) (h δ : ℝ)
    (q : ℝ → Space → Space → ℂ) (v : ℝ → Space → ℂ) (ax : FT) : ℂ :=
  lowVelocityTimeMultiplier χ h δ ax.1 ax.2 * v ax.1 ax.2 +
    Complex.I * lowCarrierCommutator σ (carrierScale h δ ax.1) χ (q ax.1) (v ax.1) ax.2

/-- The differentiated cutoff is supported in the closed transition band. -/
theorem lowVelocityTimeMultiplier_eq_zero {χ : ℝ → ℝ} {h δ K a : ℝ} {x : Space}
    (hχ : ContDiff ℝ 2 χ) (hone : ∀ t, t ≤ K → χ t = 1)
    (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hx : carrierScale h δ a * J x < K ∨ 2 * K < carrierScale h δ a * J x) :
    lowVelocityTimeMultiplier χ h δ a x = 0 := by
  exact Complex.ofReal_eq_zero.mpr ((timeDerivs_carrierP_eq_zero hχ hone hzero hx).1)

/-- Outside a fixed enlargement of the transition, a shift shorter than
the scaled margin contributes neither to the drift nor to the metric
cutoff commutator. -/
theorem low_carrier_spatial_cutoff_kernel_eq_zero {H K c : ℝ}
    {χ : ℝ → ℝ} {q : Space → Space → ℂ} {v : Space → ℂ} {x z : Space}
    (hH : 0 < H) (hc : 0 ≤ c)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hx : H * J x ≤ K - c ∨ 2 * K + c ≤ H * J x)
    (hz : ‖z‖ < c / H) :
    highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v x z = 0 := by
  rcases hx with hx | hx
  · exact highCutoffCommutatorKernel_eq_zero_of_low_output hH hone hx hz
  · have hdiff := abs_japaneseBracket_add_sub_le (x - z) z
    rw [sub_add_cancel] at hdiff
    have hgap := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).2 hH.le
    have hz' := (lt_div_iff₀ hH).mp hz
    have hin : 2 * K ≤ H * J (x - z) := by
      rw [mul_sub] at hgap
      linarith only [hx, hgap, hz']
    have hout : 2 * K ≤ H * J x := by linarith only [hx, hc]
    simp only [highCutoffCommutatorKernel, carrierP, hzero _ hin, hzero _ hout,
      sub_self, Complex.ofReal_zero, mul_zero, zero_mul]

/-- The exact commutator for the physically projected velocity in the
bottom carrier equation. -/
theorem physical_low_velocity_cutoff_error
    {σ : Measure Space} {q : ℝ → Space → Space → ℂ}
    {v : ScalarCoordinates 3 → ℂ} {χ : ℝ → ℝ} {h δ a : ℝ} {x : Space}
    (hχ : Differentiable ℝ χ) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    let H := carrierScale h δ
    let F := fun t ξ ↦ physicalCarrierAngularProfile v (t, ξ)
    let V := fun t ξ ↦ carrierP χ (H t) ξ • F t ξ
    Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * F a (x - z)) σ →
    Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) * V a (x - z)) σ →
    weylFourierDrift σ q V a x - carrierP χ (H a) x • weylFourierDrift σ q F a x =
      lowVelocityCutoffError σ χ h δ q F (a, x) := by
  intro H F V hF hV
  simpa only [H, F, V, lowVelocityCutoffError, lowVelocityTimeMultiplier, Complex.real_smul] using
    weylFourierDrift_physical_carrier_cutoff_commutator hχ hv hvc hF hV

/-- The metric cutoff acts on the original displacement in the bottom
row. The coefficient is positive in the commutator order displayed on
the right. -/
theorem low_carrier_bottom_metric_cutoff
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (g E H : ℝ) (χ : ℝ → ℝ) (w w₀ : 𝓢(Space, ℂ))
    (hw₀ : ∀ x, unitaryAngularFourier w₀ x = (carrierP χ H x : ℂ) *
      unitaryAngularFourier w x) (x : Space) :
    (-(g / E)) • ((carrierP χ H x : ℂ) *
        unitaryAngularFourier (positiveMetricDivergence b₀ b w) x -
      unitaryAngularFourier (positiveMetricDivergence b₀ b w₀) x) =
      (g / E) • (∑ i : Fin 3, ∑ j : Fin 3,
        lowCarrierCommutator dx H χ (lowCarrierMetricAmplitude (b i j) i j)
          (unitaryAngularFourier w) x) := by
  rw [fourier_positiveMetricDivergence_carrierP_sub b₀ b H χ w w₀ hw₀,
    neg_smul, smul_neg, neg_neg]

private theorem measurable_transition_amplitude {q : ℝ → Space → Space → ℂ}
    (hq : Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2)) (a : ℝ) :
    Measurable (Function.uncurry (q a)) :=
  hq.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem measurable_transition_kernel {H : ℝ → ℝ} {χ : ℝ → ℝ}
    {q : ℝ → Space → Space → ℂ} {v : ℝ → Space → ℂ}
    (hH : Measurable H) (hχ : Measurable χ)
    (hq : Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2))
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun p : FT × Space ↦
      highCutoffCommutatorKernel (H p.1.1) χ (fun _ ↦ 1) (q p.1.1) (v p.1.1) p.1.2 p.2) := by
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  simp only [highCutoffCommutatorKernel, carrierP, Complex.ofReal_one, one_mul]
  apply Measurable.mul
  · apply Measurable.mul
    · exact hq.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        (measurable_fst.snd.sub (measurable_snd.fun_const_smul (1 / 2 : ℝ))))
    · exact Complex.continuous_ofReal.measurable.comp
        ((hχ.comp ((hH.comp (measurable_fst.comp measurable_fst)).mul
          (hJ.comp (measurable_fst.snd.sub measurable_snd)))).sub
        (hχ.comp ((hH.comp (measurable_fst.comp measurable_fst)).mul
          (hJ.comp measurable_fst.snd))))
  · exact hv.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))

private theorem measurable_lowCarrierCommutator_joint {σ : Measure Space} [SFinite σ]
    {H : ℝ → ℝ} {χ : ℝ → ℝ} {q : ℝ → Space → Space → ℂ} {v : ℝ → Space → ℂ}
    (hH : Measurable H) (hχ : Measurable χ)
    (hq : Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2))
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun ax : FT ↦ lowCarrierCommutator σ (H ax.1) χ (q ax.1) (v ax.1) ax.2) :=
  (measurable_transition_kernel hH hχ hq hv).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_lowVelocityTimeMultiplier {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (h δ : ℝ) :
    Measurable (fun ax : FT ↦ lowVelocityTimeMultiplier χ h δ ax.1 ax.2) := by
  simp only [lowVelocityTimeMultiplier, deriv_carrierP (hχ.differentiable (by norm_num))]
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hscale : Measurable (carrierScale h δ) := by unfold carrierScale; fun_prop
  exact Complex.continuous_ofReal.measurable.comp
    ((hχ.continuous_deriv (by norm_num)).measurable.comp ((hscale.comp measurable_fst).mul
      (hJ.comp measurable_snd)) |>.mul
      (measurable_const.mul ((hscale.comp measurable_fst).mul (hJ.comp measurable_snd))))

private theorem memLp_bound_of_pointwise {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ C * lpNorm g 2 μ := by
  have hmajor : MemLp (C • fun x ↦ ‖g x‖) 2 μ := hg.norm.const_smul C
  refine ⟨hmajor.mono' hf (.of_forall h), (lpNorm_mono_real hmajor h).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC, lpNorm_norm hg.aestronglyMeasurable]

/-- The full velocity cutoff error is bounded jointly in time and space
by the unprojected velocity norm. -/
theorem memLp_low_velocity_cutoff_error {τ : Measure ℝ} [SFinite τ]
    {σ : Measure Space} [SFinite σ] {χ : ℝ → ℝ} {K δ : ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hM : Integrable (fun z ↦ J z ^ (3 : ℕ)) σ) :
    ∃ C ≥ 0, ∀ {h : ℝ} {q : ℝ → Space → Space → ℂ} {v : ℝ → Space → ℂ},
      0 ≤ h → (∀ᵐ a ∂τ, carrierScale h δ a ≤ 1) →
      Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2) →
      (∀ a z x, ‖q a z x‖ ≤ J x) → Measurable (Function.uncurry v) →
      MemLp (Function.uncurry v) 2 (τ.prod dx) →
      MemLp (lowVelocityCutoffError σ χ h δ q v) 2 (τ.prod dx) ∧
        N τ (lowVelocityCutoffError σ χ h δ q v) ≤ C * N τ (Function.uncurry v) := by
  obtain ⟨A, hA, hAχ⟩ := exists_low_carrier_time_multiplier_bound hχ hone hzero
  let C := 1 * 2 * ((L : ℝ) * (2 + 2 * K) * Real.sqrt 2) * ∫ z, J z ^ (3 : ℕ) ∂σ
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun z ↦
    pow_nonneg (japaneseBracket_pos z).le _)
  refine ⟨A * |δ| + C, add_nonneg (mul_nonneg hA (abs_nonneg _)) hC, ?_⟩
  intro h q v hh hscale hqm hq hvm hv
  have hH : Measurable (carrierScale h δ) := by unfold carrierScale; fun_prop
  have hm := measurable_lowVelocityTimeMultiplier hχ h δ
  have hs := measurable_lowCarrierCommutator_joint (σ := σ) hH hχ.continuous.measurable hqm hvm
  apply spacetime_memLp_two_of_slice_bound (add_nonneg (mul_nonneg hA (abs_nonneg _)) hC)
    hv (((hm.mul hvm).add (measurable_const.mul hs)).aestronglyMeasurable)
  filter_upwards [hscale] with a ha
  intro hva
  let H := carrierScale h δ a
  let T := fun x ↦ lowVelocityTimeMultiplier χ h δ a x * v a x
  let S := lowCarrierCommutator σ H χ (q a) (v a)
  have hH₀ : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
  have hvam : Measurable (v a) := hvm.comp measurable_prodMk_left
  have hR : Measurable (fun x : Space ↦ carrierR H x) := by
    have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
    unfold carrierR carrierQ
    exact (continuous_const.mul (hJ.div
      (Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.mul hJ).pow 2)))
      (fun x ↦ (Real.sqrt_pos.2 (by positivity : 0 < 1 + (H * J x) ^ 2)).ne'))).measurable
  obtain ⟨hvR, hvRn⟩ := memLp_bound_of_pointwise zero_le_one
    (f := fun x ↦ carrierR H x • v a x)
    ((hR.smul hvam).aestronglyMeasurable) hva (fun x ↦ by
      have hR₀ : 0 ≤ carrierR H x := mul_nonneg hH₀ (carrierQ_pos_le_bracket H x).1.le
      rw [norm_smul, Real.norm_of_nonneg hR₀, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((carrierR_compare hH₀ x).2.trans (min_le_left _ _)))
  obtain ⟨hS, hSn⟩ := memLp_lowCarrierCommutator_velocity (A := 1) hH₀ ha
    (show 0 ≤ 2 * K by positivity) zero_le_one hLip hzero
    (measurable_transition_amplitude hqm a) hvam
    (fun z x ↦ by simpa only [one_mul] using hq a z x) hM hvR
  obtain ⟨hT, hTn⟩ := memLp_bound_of_pointwise (mul_nonneg hA (abs_nonneg δ))
    (((hm.comp measurable_prodMk_left).mul hvam).aestronglyMeasurable) hva (fun x ↦ by
      change ‖T x‖ ≤ _
      rw [norm_mul, lowVelocityTimeMultiplier, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hAχ h δ a hh x).1 (norm_nonneg _))
  change MemLp (T + Complex.I • S) 2 dx ∧ lpNorm (T + Complex.I • S) 2 dx ≤ _
  refine ⟨hT.add (hS.const_smul Complex.I), (lpNorm_add_le hT (by norm_num)).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul, add_mul]
  exact add_le_add hTn (hSn.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hvRn) hC))

/-- Both metric cutoff estimates are controlled by the original
displacement's spatial energy, jointly in time and space. The second
estimate includes one scaled output bracket. -/
theorem memLp_low_metric_cutoff_error {τ : Measure ℝ} [SFinite τ]
    {σ : Measure Space} [SFinite σ] {χ : ℝ → ℝ} {K : ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hLip : LipschitzWith L χ) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hM : Integrable (fun z ↦ J z ^ (5 : ℕ)) σ) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ {H : ℝ → ℝ} {q : ℝ → Space → Space → ℂ} {w : ℝ → Space → ℂ},
      Measurable H → (∀ᵐ a ∂τ, H a ∈ Icc 0 1) →
      Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2) →
      (∀ a z x, ‖q a z x‖ ≤ J x ^ (2 : ℕ)) → Measurable (Function.uncurry w) →
      let G := fun ax : FT ↦ J ax.2 • w ax.1 ax.2
      let E := fun ax : FT ↦ lowCarrierCommutator σ (H ax.1) χ (q ax.1) (w ax.1) ax.2
      let F := fun ax : FT ↦ (H ax.1 * J ax.2) • E ax
      MemLp G 2 (τ.prod dx) →
      (MemLp E 2 (τ.prod dx) ∧ N τ E ≤ C * N τ G) ∧
      (MemLp F 2 (τ.prod dx) ∧ N τ F ≤ D * N τ G) := by
  let A := (L : ℝ) * (2 + 2 * K) * Real.sqrt 2
  let C := 1 * 2 ^ (2 : ℕ) * A * ∫ z, J z ^ (4 : ℕ) ∂σ
  let D := 1 * 2 ^ (2 : ℕ) * (A * (2 * K + 1)) * ∫ z, J z ^ (5 : ℕ) ∂σ
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun z ↦
    pow_nonneg (japaneseBracket_pos z).le _)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (integral_nonneg fun z ↦
    pow_nonneg (japaneseBracket_pos z).le _)
  refine ⟨C, hC, D, hD, ?_⟩
  intro H q w hH hrange hqm hq hwm G E F hG
  have hE : Measurable E := measurable_lowCarrierCommutator_joint hH hLip.continuous.measurable hqm hwm
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hF : Measurable F := ((hH.comp measurable_fst).mul (hJ.comp measurable_snd)).smul hE
  have hs := fun a (ha : H a ∈ Icc 0 1) (hga : MemLp (fun x ↦ G (a, x)) 2 dx) ↦
    memLp_lowCarrierCommutator_metric (A := 1) ha.1 ha.2
      (show 0 ≤ 2 * K by positivity) zero_le_one hLip hzero
      (measurable_transition_amplitude hqm a) (hwm.comp measurable_prodMk_left)
      (fun z x ↦ by simpa only [one_mul] using hq a z x) hM hga
  exact ⟨spacetime_memLp_two_of_slice_bound hC hG hE.aestronglyMeasurable
      (hrange.mono fun a ha hga ↦ (hs a ha hga).1),
    spacetime_memLp_two_of_slice_bound hD hG hF.aestronglyMeasurable
      (hrange.mono fun a ha hga ↦ (hs a ha hga).2)⟩

private theorem memLp_and_tendsto_norm_of_ae_eq {τ : Measure ℝ} {E F : ℕ → FT → ℂ}
    (heq : ∀ n, E n =ᵐ[τ.prod dx] F n)
    (hE : ∀ n, MemLp (E n) 2 (τ.prod dx))
    (hlim : Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0)) :
    (∀ n, MemLp (F n) 2 (τ.prod dx)) ∧ Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (memLp_congr_ae (heq n)).mp (hE n), ?_⟩
  exact hlim.congr (fun n ↦ by simp only [← toReal_eLpNorm, eLpNorm_congr_ae (heq n)])

/-- Direct left localization of an order-one drift or order-two metric
cutoff commutator decays in joint L². The localization may be nonzero at
zero scaled frequency. The two-shift kernel vanishes below total shift
size K / (4 H). -/
theorem tendsto_lpNorm_low_carrier_direct_transition {τ : Measure ℝ} [SFinite τ]
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)] (r : ℕ)
    {K B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hHm : ∀ n, Measurable (H n))
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (r + 1 + 2 + 1)) (μ i))
    (hsupp : ∀ n a z x, K / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ J x ^ (r + 1))
    (hpm : ∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2))
    (hqm : ∀ n, Measurable (fun t : FT × Space ↦ q n t.1.1 t.1.2 t.2))
    (hvm : ∀ n, Measurable ((fun ax : FT ↦ v n ax.1 ax.2))) :
    let G := fun n (ax : FT) ↦ J ax.2 ^ r • v n ax.1 ax.2
    let E := fun n (ax : FT) ↦ weylShiftIntegral (μ 0) (p n ax.1)
      (lowCarrierCommutator (μ 1) (H n ax.1) χ (q n ax.1) (v n ax.1)) ax.2
    (∀ n, MemLp (G n) 2 (τ.prod dx)) → (∀ n, N τ (G n) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) := by
  intro G E hG hB
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hGm (n) : Measurable (G n) := ((hJ.comp measurable_snd).pow_const r).smul (hvm n)
  have hm (n) : Measurable (fun t : FT × (Fin 2 → Space) ↦
      lowCarrierDirectLocalizedKernel (H n t.1.1) χ
        (p n t.1.1) (q n t.1.1) (v n t.1.1) t.1.2 t.2) := by
    unfold lowCarrierDirectLocalizedKernel
    have hz (i : Fin 2) : Measurable (fun t : FT × (Fin 2 → Space) ↦ t.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    apply Measurable.mul
    · exact (hpm n).comp ((measurable_fst.fst.prodMk (hz 0)).prodMk
        (measurable_fst.snd.sub ((hz 0).fun_const_smul (1 / 2 : ℝ))))
    · exact (measurable_transition_kernel (hHm n) hLip.continuous.measurable (hqm n) (hvm n)).comp
        ((measurable_fst.fst.prodMk (measurable_fst.snd.sub (hz 0))).prodMk (hz 1))
  obtain ⟨_, heq, he, hlim⟩ :=
    tendsto_lpNorm_lowCarrierDirectLocalized_measure (μ := μ) (p := p) (q := q) (v := v)
      false r hK hLip hone hzero hh hh₀ hH hM hsupp hp hq hm
      (by simpa only [Bool.false_eq_true, ite_false, mul_one] using hGm)
      (by simpa only [Bool.false_eq_true, ite_false, mul_one] using hG)
      (by simpa only [Bool.false_eq_true, ite_false, mul_one] using hB)
  exact memLp_and_tendsto_norm_of_ae_eq heq he hlim

/-- The differentiated velocity cutoff decays after left localization
through zero. The identity at the intermediate shift is represented by
the atom at zero. -/
theorem tendsto_lpNorm_low_velocity_time_localized
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [IsFiniteMeasure ν]
    {χ : ℝ → ℝ} {K B δ : ℝ} {h : ℕ → ℝ}
    {p : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < carrierScale (h n) δ a ∧ carrierScale (h n) δ a ≤ h n)
    (hM : Integrable (fun z ↦ J z) ν)
    (hsupp : ∀ n a z x, K / 2 < carrierScale (h n) δ a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hpm : ∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2))
    (hvm : ∀ n, Measurable ((fun ax : FT ↦ v n ax.1 ax.2)))
    (hv : ∀ n, MemLp ((fun ax : FT ↦ v n ax.1 ax.2)) 2 (τ.prod dx))
    (hB : ∀ n, N τ ((fun ax : FT ↦ v n ax.1 ax.2)) ≤ B) :
    let E := fun n (ax : FT) ↦ weylShiftIntegral ν (p n ax.1)
      (fun x ↦ lowVelocityTimeMultiplier χ (h n) δ ax.1 x * v n ax.1 x) ax.2
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) := by
  intro E
  let μ : Fin 2 → Measure Space := ![ν, Measure.dirac 0]
  let : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    fin_cases i <;> dsimp [μ] <;> infer_instance
  let m := fun n ↦ lowVelocityTimeMultiplier χ (h n) δ
  obtain ⟨A, hA, hbound⟩ := exists_low_carrier_time_multiplier_bound hχ hone hzero
  have hm (n) : Measurable (Function.uncurry (m n)) := measurable_lowVelocityTimeMultiplier hχ (h n) δ
  have hk (n) : Measurable (fun t : FT × (Fin 2 → Space) ↦
      lowCarrierTimeLocalizedKernel (p n t.1.1) (fun _ _ ↦ 1) (m n t.1.1)
        (v n t.1.1) t.1.2 t.2) := by
    have hz (i : Fin 2) : Measurable (fun t : FT × (Fin 2 → Space) ↦ t.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    let mid (t : FT × (Fin 2 → Space)) : FT × Space :=
      ((t.1.1, t.2 0), t.1.2 - (1 / 2 : ℝ) • t.2 0)
    let input (t : FT × (Fin 2 → Space)) : FT := (t.1.1, t.1.2 - t.2 0 - t.2 1)
    have hmid : Measurable mid := (measurable_fst.fst.prodMk (hz 0)).prodMk
      (measurable_fst.snd.sub ((hz 0).fun_const_smul (1 / 2 : ℝ)))
    have hin : Measurable input := measurable_fst.fst.prodMk
      ((measurable_fst.snd.sub (hz 0)).sub (hz 1))
    have hmv : Measurable (fun ax : FT ↦ m n ax.1 ax.2 * v n ax.1 ax.2) :=
      (hm n).mul (hvm n)
    have ht := ((hpm n).comp hmid).mul (hmv.comp hin)
    convert ht using 1
    funext t
    simp only [lowCarrierTimeLocalizedKernel, mul_one, Function.comp_def, mid, input, Pi.mul_apply]
  have hmoment (i : Fin 2) : Integrable (fun z ↦ J z ^ (0 + 1 : ℕ)) (μ i) := by
    fin_cases i
    · change Integrable (fun z : Space ↦ J z ^ (0 + 1 : ℕ)) ν
      simpa only [Nat.zero_add, pow_one] using hM
    · exact integrable_dirac (by simp)
  obtain ⟨_, heq, he, hlim⟩ :=
    tendsto_lpNorm_lowCarrierTimeLocalized_measure (μ := μ) (p := p)
      (H := fun n ↦ carrierScale (h n) δ) (v := v) (m := m)
      (l := fun _ _ _ _ ↦ 1) (w := fun _ _ _ ↦ 1) 0 hK
      (mul_nonneg hA (abs_nonneg δ)) hh hh₀ hH hmoment hsupp
      (fun n a x hx ↦ lowVelocityTimeMultiplier_eq_zero hχ hone hzero (Or.inl hx))
      hp (fun _ _ _ _ ↦ by simp only [norm_one, pow_zero, le_refl])
      (fun _ ↦ .of_forall fun _ _ ↦ zero_le_one)
      (fun n ↦ .of_forall fun a x ↦ by
        simpa only [m, lowVelocityTimeMultiplier, Complex.norm_real, Real.norm_eq_abs,
          pow_zero, one_mul, mul_one] using (hbound (h n) δ a (hh₀ n) x).1)
      hk (by simpa only [one_smul] using hvm)
      (by simpa only [one_smul] using hv) (by simpa only [one_smul] using hB)
  apply memLp_and_tendsto_norm_of_ae_eq (E := _) _ he hlim
  intro n
  filter_upwards [heq n] with ax hx
  rw [hx]
  have hinner (y : Space) :
      weylShiftIntegral (Measure.dirac 0) (fun _ _ ↦ 1)
        (fun x ↦ m n ax.1 x * v n ax.1 x) y = m n ax.1 y * v n ax.1 y := by
    simp only [weylShiftIntegral, integral_dirac, sub_zero, one_mul]
  change weylShiftIntegral ν (p n ax.1)
    (weylShiftIntegral (Measure.dirac 0) (fun _ _ ↦ 1) _) ax.2 = E n ax
  rw [funext hinner]

/-- Addition of localized cutoff terms preserves joint square
integrability and decay. -/
theorem memLp_add_and_tendsto_lpNorm_zero {τ : Measure ℝ} {E F : ℕ → FT → ℂ}
    (hE : ∀ n, MemLp (E n) 2 (τ.prod dx))
    (hF : ∀ n, MemLp (F n) 2 (τ.prod dx))
    (he : Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0))
    (hf : Tendsto (fun n ↦ N τ (F n)) atTop (𝓝 0)) :
    (∀ n, MemLp (E n + F n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ N τ (E n + F n)) atTop (𝓝 0) :=
  ⟨fun n ↦ (hE n).add (hF n),
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ lpNorm_add_le (hE n) (by norm_num))
      (by simpa only [add_zero] using he.add hf)⟩

local notation "c₃" => Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)

private theorem bracket_le_angular_rescale (z : Space) :
    J z ≤ (2 * Real.pi) * J ((2 * Real.pi)⁻¹ • z) := by
  let s := 2 * Real.pi
  have hs : 0 < s := Real.two_pi_pos
  have hpi := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hpi
  have hs₁ : 1 ≤ s := by dsimp only [s]; linarith only [hpi]
  have he (x : Space) : J x ^ (2 : ℕ) = 1 + ‖x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity [japaneseBracket_pos (s⁻¹ • z)])
  change J z ^ (2 : ℕ) ≤ (s * J (s⁻¹ • z)) ^ (2 : ℕ)
  rw [mul_pow, he z, he (s⁻¹ • z), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    mul_add, mul_one]
  have hz : s ^ (2 : ℕ) * (s⁻¹ * ‖z‖) ^ (2 : ℕ) = ‖z‖ ^ (2 : ℕ) := by
    rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [hz]
  exact add_le_add_left (one_le_pow₀ hs₁) _

/-- Uniform compact spatial jets of metric entries control their angular
Fourier amplitudes. The midpoint divergence correction spends two
powers of shift decay. -/
theorem exists_low_metric_amplitude_envelope_of_compact_jets
    {K : Set Space} (hK : IsCompact K) (m : ℕ) :
    ∃ C ≥ 0, ∀ (b : 𝓢(Space, ℂ)) {B : ℝ}, 0 ≤ B →
      (∀ y ∉ K, b y = 0) →
      (∀ k ≤ m + 2, ∀ y, ‖iteratedFDeriv ℝ k (b : Space → ℂ) y‖ ≤ B) →
      ∀ i j z ξ, ‖lowCarrierMetricAmplitude b i j z ξ‖ ≤
        (C * B * J z ^ (-(m : ℤ))) * J ξ ^ (2 : ℕ) := by
  obtain ⟨D, hD, hbound⟩ := exists_joinCycleDensity_pointwise_le hK 0 (m + 2)
  let s := 2 * Real.pi
  refine ⟨c₃ * c₃ * (D * s ^ (m + 2)), by positivity, ?_⟩
  intro b B hB hsupp hjet i j z ξ
  have hraw : ‖𝓕 (b : Space → ℂ) (s⁻¹ • z)‖ ≤
      D * B * J (s⁻¹ • z) ^ (-((m + 2 : ℕ) : ℤ)) := by
    simpa only [joinCycleDensity, pow_zero, one_smul, sub_zero, Pi.zero_apply] using
      hbound (U := fun _ ↦ (b : Space → ℂ)) (b := 0) (a := 0) hB
        (b.smooth (m + 2 : ℕ)) hsupp hjet (s⁻¹ • z)
  have hpow : J (s⁻¹ • z) ^ (-((m + 2 : ℕ) : ℤ)) ≤
      s ^ (m + 2) * J z ^ (-((m + 2 : ℕ) : ℤ)) := by
    simp only [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    rw [le_div_iff₀ (pow_pos (japaneseBracket_pos z) _), mul_comm (J (s⁻¹ • z) ^ (m + 2))⁻¹, ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos (japaneseBracket_pos (s⁻¹ • z)) _), ← mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos z).le (bracket_le_angular_rescale z) _
  have hFourier : ‖unitaryAngularFourier b z‖ ≤
      c₃ * (D * B * (s ^ (m + 2) * J z ^ (-((m + 2 : ℕ) : ℤ)))) := by
    rw [unitaryAngularFourier_apply, angularFourier, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (hraw.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hD hB))) (Real.sqrt_nonneg _)
  have hz : 1 + (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ J z ^ (2 : ℕ) := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ‖z‖]
  refine (norm_lowCarrierMetricAmplitude_le b i j z ξ).trans ?_
  calc
    _ ≤ c₃ * J z ^ (2 : ℕ) *
        (c₃ * (D * B * (s ^ (m + 2) * J z ^ (-((m + 2 : ℕ) : ℤ))))) * J ξ ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)) hFourier
        (norm_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by
      have hcancel : J z ^ (2 : ℕ) * J z ^ (-((m + 2 : ℕ) : ℤ)) = J z ^ (-(m : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
        congr 1
        norm_num
      rw [show c₃ * J z ^ (2 : ℕ) *
          (c₃ * (D * B * (s ^ (m + 2) * J z ^ (-((m + 2 : ℕ) : ℤ))))) =
          (c₃ * c₃ * (D * s ^ (m + 2)) * B) *
            (J z ^ (2 : ℕ) * J z ^ (-((m + 2 : ℕ) : ℤ))) by ring, hcancel]

/-- A positive density transfers a cutoff commutator to the fixed
shift measure used in the transition estimates. -/
theorem lowCarrierCommutator_withDensity_rescale {ρ : Space → ℝ≥0}
    (hρ : Measurable ρ) (hρpos : ∀ z, 0 < ρ z) (H : ℝ) (χ : ℝ → ℝ)
    (q : Space → Space → ℂ) (w : Space → ℂ) (x : Space) :
    lowCarrierCommutator ((volume : Measure Space).withDensity fun z ↦ (ρ z : ℝ≥0∞)) H χ
      (fun z ξ ↦ ((ρ z : ℝ)⁻¹) • q z ξ) w x =
      lowCarrierCommutator dx H χ q w x := by
  simp only [lowCarrierCommutator, integral_withDensity_eq_integral_smul hρ]
  congr 1
  funext z
  have hp : (ρ z : ℝ) ≠ 0 := by exact_mod_cast (hρpos z).ne'
  simp only [highCutoffCommutatorKernel, NNReal.smul_def, Complex.real_smul,
    Complex.ofReal_inv]
  have hmul : (ρ z : ℂ) * (ρ z : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp)
  calc
    _ = ((ρ z : ℂ) * (ρ z : ℂ)⁻¹) *
        highCutoffCommutatorKernel H χ (fun _ ↦ 1) q w x z := by
      simp only [highCutoffCommutatorKernel]
      ring
    _ = _ := by rw [hmul, one_mul, highCutoffCommutatorKernel]

/-- A fixed positive polynomial density has the absolute shift moments
needed for the separated tails. -/
theorem exists_low_transition_shift_density (m : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ ρ : Space → ℝ≥0, Measurable ρ ∧ (∀ z, 0 < ρ z) ∧
      (∀ z, (ρ z : ℝ) = A * J z ^ (-((m + 4 : ℕ) : ℤ))) ∧
      Integrable (fun z ↦ J z ^ m) ((volume : Measure Space).withDensity fun z ↦ (ρ z : ℝ≥0∞)) := by
  let ρ (z : Space) : ℝ≥0 := ⟨A * J z ^ (-((m + 4 : ℕ) : ℤ)),
    mul_nonneg hA.le (zpow_nonneg (japaneseBracket_pos z).le _)⟩
  have hm : Measurable ρ := by
    apply Measurable.nnreal_mk
    simp only [zpow_neg, zpow_natCast]
    have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
    exact measurable_const.mul ((hJ.pow_const (m + 4)).inv)
  refine ⟨ρ, hm, fun z ↦ mul_pos hA (zpow_pos (japaneseBracket_pos z) _),
    fun _ ↦ rfl, (integrable_withDensity_iff_integrable_coe_smul hm).2 ?_⟩
  refine (integrable_japaneseBracket_neg_four.const_mul A).congr (.of_forall fun z ↦ ?_)
  change A * J z ^ (-4 : ℤ) = (A * J z ^ (-((m + 4 : ℕ) : ℤ))) * J z ^ m
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
  congr 2
  norm_num

/-- The spatial-energy input for the metric transition agrees with the
physical carrier energy in the ordinary Fourier convention. -/
theorem physical_low_metric_spatial_energy (w : ScalarCoordinates 3 → ℂ) :
    let W := fun ax : FT ↦ J ax.2 • physicalCarrierAngularProfile w ax
    let F := fun ax : FT ↦ scalarBracketFrequency ax.2 • scalarSpatialFourier w ax
    (MemLp W 2 (volume : Measure FT) ↔ MemLp F 2 volume) ∧
      lpNorm W 2 volume = lpNorm F 2 volume := by
  simpa only [japaneseBracket_adjointAngularFrequency] using
    physicalCarrierAngularProfile_weight w (fun _ x ↦ J x)

/-- A bounded time coefficient in a carrier row can be included in the
shift amplitude without changing the order of the cutoff commutator. -/
theorem lowCarrierCommutator_smul_amplitude
    (σ : Measure Space) (H : ℝ) (χ : ℝ → ℝ) (k : ℝ)
    (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    lowCarrierCommutator σ H χ (fun z ξ ↦ k • q z ξ) v x =
      k • lowCarrierCommutator σ H χ q v x := by
  rw [lowCarrierCommutator, lowCarrierCommutator, ← integral_smul]
  congr 1
  funext z
  simp only [highCutoffCommutatorKernel, Complex.real_smul]
  ring

/-- Joint bottom-row transition bound. The metric amplitude may include
the time coefficient from the carrier reconstruction. -/
theorem memLp_low_carrier_bottom_transition {τ : Measure ℝ} [SFinite τ]
    {σ ν : Measure Space} [SFinite σ] [SFinite ν]
    {χ : ℝ → ℝ} {K δ : ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hσ : Integrable (fun z ↦ J z ^ (3 : ℕ)) σ)
    (hν : Integrable (fun z ↦ J z ^ (5 : ℕ)) ν) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ {h : ℝ} {q d : ℝ → Space → Space → ℂ} {v w : ℝ → Space → ℂ},
      0 ≤ h → (∀ᵐ a ∂τ, carrierScale h δ a ≤ 1) →
      Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2) →
      Measurable (fun p : FT × Space ↦ d p.1.1 p.1.2 p.2) →
      (∀ a z x, ‖q a z x‖ ≤ J x) → (∀ a z x, ‖d a z x‖ ≤ J x ^ (2 : ℕ)) →
      Measurable (Function.uncurry v) → Measurable (Function.uncurry w) →
      let G := fun ax : FT ↦ J ax.2 • w ax.1 ax.2
      let F := fun ax : FT ↦ lowVelocityCutoffError σ χ h δ q v ax +
        lowCarrierCommutator ν (carrierScale h δ ax.1) χ (d ax.1) (w ax.1) ax.2
      MemLp (Function.uncurry v) 2 (τ.prod dx) → MemLp G 2 (τ.prod dx) →
      MemLp F 2 (τ.prod dx) ∧ N τ F ≤ C * N τ (Function.uncurry v) + D * N τ G := by
  obtain ⟨C, hC, hvbound⟩ := memLp_low_velocity_cutoff_error (τ := τ) (δ := δ)
    hK hχ hLip hone hzero hσ
  obtain ⟨D, hD, _, _, hwbound⟩ := memLp_low_metric_cutoff_error (τ := τ) hK hLip hzero hν
  refine ⟨C, hC, D, hD, ?_⟩
  intro h q d v w hh hH hqm hdm hq hd hvm hwm G F hv hw
  have hHm : Measurable (carrierScale h δ) := by unfold carrierScale; fun_prop
  obtain ⟨hv₂, hvn⟩ := hvbound hh hH hqm hq hvm hv
  obtain ⟨hw₂, hwn⟩ :=
    (hwbound hHm (hH.mono fun a ha ↦ ⟨mul_nonneg hh (Real.exp_pos (-δ * a)).le, ha⟩)
      hdm hd hwm hw).1
  exact ⟨hv₂.add hw₂, (lpNorm_add_le hv₂ (by norm_num)).trans (add_le_add hvn hwn)⟩

private theorem ae_integrable_localization {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [IsFiniteMeasure ν] {p : ℝ → Space → Space → ℂ} {F : FT → ℂ}
    (hpm : Measurable (fun t : FT × Space ↦ p t.1.1 t.1.2 t.2))
    (hp : ∀ a z x, ‖p a z x‖ ≤ 1) (hF : Measurable F) (hF₂ : MemLp F 2 (τ.prod dx)) :
    ∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ p ax.1 z (ax.2 - (1 / 2 : ℝ) • z) *
      F (ax.1, ax.2 - z)) ν := by
  let K (ax : FT) (z : Space) :=
    p ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * F (ax.1, ax.2 - z)
  have hKm : Measurable (Function.uncurry K) :=
    (hpm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      (measurable_fst.snd.sub (measurable_snd.fun_const_smul (1 / 2 : ℝ))))).mul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  have hKset : MeasurableSet {ax | Integrable (K ax) ν} := by
    have he : {ax | Integrable (K ax) ν} = {ax | (∫⁻ z, ‖K ax z‖ₑ ∂ν) < (∞ : ℝ≥0∞)} := by
      ext ax
      exact and_iff_right (hKm.comp (measurable_prodMk_left (x := ax))).aestronglyMeasurable
    rw [he]
    exact measurableSet_lt (hKm.eNorm.lintegral_prod_right') measurable_const
  apply (Measure.ae_prod_iff_ae_ae hKset).2
  have hi := (memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂
  filter_upwards [hi.prod_right_ae] with a ha'
  have ha := (memLp_two_iff_integrable_sq_norm
    (hF.comp measurable_prodMk_left).aestronglyMeasurable).mpr ha'
  have hn : Integrable (fun z : Space ↦ (1 : ℝ) * (2 * J z) ^ (|(0 : ℝ) - 0| + |(0 : ℝ)|)) ν := by
    simp only [sub_zero, abs_zero, zero_add, Real.rpow_zero, mul_one]
    exact integrable_const _
  exact (memLp_weylShiftIntegral (v := fun x ↦ F (a, x)) 0 0
    (measurable_transition_amplitude hpm a)
    (.of_forall fun z x ↦ by simpa only [Real.rpow_zero, mul_one] using hp a z x)
    hn (by simpa only [Real.rpow_zero, one_smul, Function.comp_def] using ha)).1

/-- The entire bottom-row transition decays after left localization
through zero. The inputs are the unprojected velocity and the
first spatial energy of the original displacement. -/
theorem tendsto_lpNorm_low_carrier_bottom_transition
    {τ : Measure ℝ} [SFinite τ]
    {σ ν κ : Measure Space} [IsFiniteMeasure σ] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    {χ : ℝ → ℝ} {K B δ : ℝ} {L : ℝ≥0} {h : ℕ → ℝ}
    {p q d : ℕ → ℝ → Space → Space → ℂ} {v w : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hχ : ContDiff ℝ 2 χ) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hκ : Integrable (fun z ↦ J z ^ (5 : ℕ)) κ)
    (hσ : Integrable (fun z ↦ J z ^ (4 : ℕ)) σ)
    (hν : Integrable (fun z ↦ J z ^ (5 : ℕ)) ν) :
    let H := fun n ↦ carrierScale (h n) δ
    let G := fun n (ax : FT) ↦ J ax.2 • w n ax.1 ax.2
    let F := fun n (ax : FT) ↦
      lowVelocityCutoffError σ χ (h n) δ (q n) (v n) ax +
        lowCarrierCommutator ν (H n ax.1) χ (d n ax.1) (w n ax.1) ax.2
    let E := fun n (ax : FT) ↦
      weylShiftIntegral κ (p n ax.1) (fun x ↦ F n (ax.1, x)) ax.2
    (∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1) →
    (∀ n a z x, K / 2 < H n a * J x → p n a z x = 0) →
    (∀ n a z x, ‖p n a z x‖ ≤ 1) →
    (∀ n a z x, ‖q n a z x‖ ≤ J x) →
    (∀ n a z x, ‖d n a z x‖ ≤ J x ^ (2 : ℕ)) →
    (∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2)) →
    (∀ n, Measurable (fun t : FT × Space ↦ q n t.1.1 t.1.2 t.2)) →
    (∀ n, Measurable (fun t : FT × Space ↦ d n t.1.1 t.1.2 t.2)) →
    (∀ n, Measurable ((fun ax : FT ↦ v n ax.1 ax.2))) →
    (∀ n, Measurable (Function.uncurry (w n))) →
    (∀ n, MemLp ((fun ax : FT ↦ v n ax.1 ax.2)) 2 (τ.prod dx)) →
    (∀ n, MemLp (G n) 2 (τ.prod dx)) →
    (∀ n, N τ ((fun ax : FT ↦ v n ax.1 ax.2)) ≤ B) → (∀ n, N τ (G n) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧ Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) := by
  intro H G F E hH hs hp hq hd hpm hqm hdm hvm hwm hv hw hvB hwB
  have hHm (n) : Measurable (H n) := by change Measurable (carrierScale (h n) δ); unfold carrierScale; fun_prop
  let μ : Fin 2 → Measure Space := ![κ, σ]
  let ρ : Fin 2 → Measure Space := ![κ, ν]
  let : ∀ i, IsFiniteMeasure (μ i) := by intro i; fin_cases i <;> dsimp [μ] <;> infer_instance
  let : ∀ i, IsFiniteMeasure (ρ i) := by intro i; fin_cases i <;> dsimp [ρ] <;> infer_instance
  have hμ (i : Fin 2) : Integrable (fun z ↦ J z ^ (0 + 1 + 2 + 1)) (μ i) := by
    fin_cases i
    · exact integrable_japaneseBracket_pow_of_le hκ (by decide)
    · exact hσ
  have hρ (i : Fin 2) : Integrable (fun z ↦ J z ^ (1 + 1 + 2 + 1)) (ρ i) := by
    fin_cases i
    · exact hκ
    · exact hν
  obtain ⟨hT, hTl⟩ := tendsto_lpNorm_low_velocity_time_localized hK hχ hone hzero hh hh₀
    (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
    ((integrable_japaneseBracket_pow_of_le hκ (show 1 ≤ 5 by decide)).congr
      (.of_forall fun _ ↦ pow_one _)) hs hp hpm hvm hv hvB
  obtain ⟨hS, hSl⟩ := tendsto_lpNorm_low_carrier_direct_transition (μ := μ) 0
    hK hLip hone hzero hh hh₀ hH hHm hμ hs hp
    (by simpa only [Nat.zero_add, pow_one] using hq) hpm hqm hvm
    (by simpa only [pow_zero, one_smul] using hv) (by simpa only [pow_zero, one_smul] using hvB)
  obtain ⟨hM, hMl⟩ := tendsto_lpNorm_low_carrier_direct_transition (μ := ρ) 1
    hK hLip hone hzero hh hh₀ hH hHm hρ hs hp hd hpm hdm hwm
    (by simpa only [pow_one] using hw) (by simpa only [pow_one] using hwB)
  let T (n) (ax : FT) := lowVelocityTimeMultiplier χ (h n) δ ax.1 ax.2 * v n ax.1 ax.2
  let S (n) (ax : FT) := lowCarrierCommutator σ (H n ax.1) χ (q n ax.1) (v n ax.1) ax.2
  let M (n) (ax : FT) := lowCarrierCommutator ν (H n ax.1) χ (d n ax.1) (w n ax.1) ax.2
  have hTm (n) : Measurable (T n) := (measurable_lowVelocityTimeMultiplier hχ _ _).mul (hvm n)
  have hSm (n) : Measurable (S n) :=
    measurable_lowCarrierCommutator_joint (hHm n) hχ.continuous.measurable (hqm n) (hvm n)
  have hMm (n) : Measurable (M n) :=
    measurable_lowCarrierCommutator_joint (hHm n) hχ.continuous.measurable (hdm n) (hwm n)
  obtain ⟨A, hA, hAb⟩ := exists_low_carrier_time_multiplier_bound hχ hone hzero
  have hT₂ (n) : MemLp (T n) 2 (τ.prod dx) :=
    (memLp_bound_of_pointwise (mul_nonneg hA (abs_nonneg δ))
      (hTm n).aestronglyMeasurable (hv n) (fun ax ↦ by
        rw [show ‖T n ax‖ = |deriv (fun t ↦ carrierP χ (H n t) ax.2) ax.1| *
          ‖v n ax.1 ax.2‖ by simp only [T, norm_mul, lowVelocityTimeMultiplier, Complex.norm_real, Real.norm_eq_abs, H]]
        exact mul_le_mul_of_nonneg_right (hAb (h n) δ ax.1 (hh₀ n) ax.2).1 (norm_nonneg _))).1
  obtain ⟨_, _, hV₂⟩ := memLp_low_velocity_cutoff_error (τ := τ) (δ := δ)
    hK hχ hLip hone hzero (integrable_japaneseBracket_pow_of_le hσ (by decide : 3 ≤ 4))
  have hS₂ (n) : MemLp (S n) 2 (τ.prod dx) := by
    have he :=
      (hV₂ (hh₀ n) ((hH n).mono fun _ ha ↦ ha.2.2) (hqm n) (hq n) (hvm n) (hv n)).1
    have hsub := ((he.sub (hT₂ n)).const_smul (-Complex.I))
    refine (memLp_congr_ae (.of_forall fun ax ↦ ?_)).mp hsub
    change (-Complex.I) * (T n ax + Complex.I * S n ax - T n ax) = S n ax
    rw [add_sub_cancel_left, ← mul_assoc, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul]
  obtain ⟨_, _, _, _, hmetric⟩ := memLp_low_metric_cutoff_error (τ := τ) hK hLip hzero hν
  have hM₂ (n) : MemLp (M n) 2 (τ.prod dx) :=
    (hmetric (hHm n) ((hH n).mono fun _ ha ↦ ⟨ha.1.le, ha.2.2⟩)
      (hdm n) (hd n) (hwm n) (hw n)).1.1
  obtain ⟨hTS, hTSl⟩ := memLp_add_and_tendsto_lpNorm_zero hT
    (fun n ↦ (hS n).const_smul Complex.I) hTl
    (by simpa only [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul] using hSl)
  obtain ⟨hTSM, hTSMl⟩ := memLp_add_and_tendsto_lpNorm_zero hTS hM hTSl hMl
  apply memLp_and_tendsto_norm_of_ae_eq (E := _) _ hTSM hTSMl
  intro n
  filter_upwards [ae_integrable_localization (ν := κ) (hpm n) (hp n) (hTm n) (hT₂ n),
    ae_integrable_localization (ν := κ) (hpm n) (hp n) (hSm n) (hS₂ n),
    ae_integrable_localization (ν := κ) (hpm n) (hp n) (hMm n) (hM₂ n)] with ax ht hs' hm'
  change weylShiftIntegral κ (p n ax.1) (fun x ↦ T n (ax.1, x)) ax.2 +
      Complex.I * weylShiftIntegral κ (p n ax.1) (fun x ↦ S n (ax.1, x)) ax.2 +
      weylShiftIntegral κ (p n ax.1) (fun x ↦ M n (ax.1, x)) ax.2 =
    weylShiftIntegral κ (p n ax.1)
      (fun x ↦ T n (ax.1, x) + Complex.I * S n (ax.1, x) + M n (ax.1, x)) ax.2
  simp only [weylShiftIntegral, mul_add, mul_left_comm _ Complex.I]
  symm
  calc
    _ = (∫ z, (p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * T n (ax.1, ax.2 - z) +
          Complex.I * (p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * S n (ax.1, ax.2 - z))) ∂κ) +
        (∫ z, p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * M n (ax.1, ax.2 - z) ∂κ) :=
      integral_add (ht.add (hs'.const_mul Complex.I)) hm'
    _ = _ := by
      rw [show (∫ z, (p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * T n (ax.1, ax.2 - z) +
              Complex.I * (p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * S n (ax.1, ax.2 - z))) ∂κ) =
            (∫ z, p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * T n (ax.1, ax.2 - z) ∂κ) +
            (∫ z, Complex.I * (p n ax.1 z (ax.2 - (1 / 2 : ℝ) • z) * S n (ax.1, ax.2 - z)) ∂κ)
          from integral_add ht (hs'.const_mul Complex.I), integral_const_mul]

/-- Compact metric jets supply one reference shift density for all
matrix entries and all family members. The normalized amplitude has
order two and represents exactly the original commutator. -/
theorem exists_low_metric_reference_density_of_compact_jets
    {ι : Type*} {K : Set Space} (hK : IsCompact K) (m : ℕ)
    (b : ι → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ a i j y, y ∉ K → b a i j y = 0)
    (hb : ∀ a i j k, k ≤ m + 6 → ∀ y,
      ‖iteratedFDeriv ℝ k (b a i j : Space → ℂ) y‖ ≤ B) :
    ∃ ρ : Space → ℝ≥0, Measurable ρ ∧
      let ν := (volume : Measure Space).withDensity fun z ↦ (ρ z : ℝ≥0∞)
      let q := fun a i j z ξ ↦ ((ρ z : ℝ)⁻¹) • lowCarrierMetricAmplitude (b a i j) i j z ξ
      IsFiniteMeasure ν ∧ Integrable (fun z ↦ J z ^ m) ν ∧
        (∀ a i j z ξ, ‖q a i j z ξ‖ ≤ J ξ ^ (2 : ℕ)) ∧
        ∀ a i j H χ w x, lowCarrierCommutator ν H χ (q a i j) w x =
          lowCarrierCommutator dx H χ (lowCarrierMetricAmplitude (b a i j) i j) w x := by
  obtain ⟨C, hC, hCb⟩ := exists_low_metric_amplitude_envelope_of_compact_jets hK (m + 4)
  let A := C * B + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (mul_nonneg hC hB) zero_lt_one
  obtain ⟨ρ, hρ, hpos, hform, hI⟩ := exists_low_transition_shift_density m hA
  refine ⟨ρ, hρ, ?_⟩
  intro ν q
  have hmass : Integrable (fun z : Space ↦ (1 : ℝ)) ν := by
    simpa only [pow_zero] using integrable_japaneseBracket_pow_of_le hI (Nat.zero_le m)
  refine ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp hmass, hI, ?_, ?_⟩
  · intro a i j z ξ
    have hp : 0 < (ρ z : ℝ) := by exact_mod_cast hpos z
    have hraw := hCb (b a i j) hB (fun y ↦ hs a i j y)
      (fun k hk y ↦ hb a i j k hk y) i j z ξ
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul,
      div_le_iff₀ hp, mul_comm _ (ρ z : ℝ), hform]
    exact hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (zpow_nonneg (japaneseBracket_pos z).le _)) (sq_nonneg _))
  · intro a i j H χ w x
    exact lowCarrierCommutator_withDensity_rescale hρ hpos H χ _ w x

/-- The metric cutoff also decays after the scaled outer dispersion
of the first row and then left localization. -/
theorem tendsto_lpNorm_low_carrier_scaled_metric_transition
    {τ : Measure ℝ} [SFinite τ] {μ : Fin 3 → Measure Space}
    [∀ i, IsFiniteMeasure (μ i)]
    {K B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p l q : ℕ → ℝ → Space → Space → ℂ} {w : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K) (hLip : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K → χ t = 1) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hHm : ∀ n, Measurable (H n))
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (7 : ℕ)) (μ i))
    (hsupp : ∀ n a z x, K / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hl : ∀ n a z x, ‖l n a z x‖ ≤ J x)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ J x ^ (2 : ℕ))
    (hpm : ∀ n, Measurable (fun t : FT × Space ↦ p n t.1.1 t.1.2 t.2))
    (hlm : ∀ n, Measurable (fun t : FT × Space ↦ l n t.1.1 t.1.2 t.2))
    (hqm : ∀ n, Measurable (fun t : FT × Space ↦ q n t.1.1 t.1.2 t.2))
    (hwm : ∀ n, Measurable (Function.uncurry (w n))) :
    let G := fun n (ax : FT) ↦ J ax.2 • w n ax.1 ax.2
    let E := fun n (ax : FT) ↦ weylShiftIntegral (μ 0) (p n ax.1)
      (weylShiftIntegral (μ 1) (l n ax.1) (fun x ↦ H n ax.1 •
        lowCarrierCommutator (μ 2) (H n ax.1) χ (q n ax.1) (w n ax.1) x)) ax.2
    (∀ n, MemLp (G n) 2 (τ.prod dx)) → (∀ n, N τ (G n) ≤ B) →
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧ Tendsto (fun n ↦ N τ (E n)) atTop (𝓝 0) := by
  intro G E hG hB
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hGm (n) : Measurable (G n) := (hJ.comp measurable_snd).smul (hwm n)
  have hm (n) : Measurable (fun t : FT × (Fin 3 → Space) ↦
      lowCarrierLocalizedKernel (H n t.1.1) (H n t.1.1) χ
        (p n t.1.1) (l n t.1.1) (q n t.1.1) (w n t.1.1) t.1.2 t.2) := by
    unfold lowCarrierLocalizedKernel
    have hz (i : Fin 3) : Measurable (fun t : FT × (Fin 3 → Space) ↦ t.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have h₀ := (hpm n).comp ((measurable_fst.fst.prodMk (hz 0)).prodMk
      (measurable_fst.snd.sub ((hz 0).fun_const_smul (1 / 2 : ℝ))))
    have h₁ := (hlm n).comp ((measurable_fst.fst.prodMk (hz 1)).prodMk
      ((measurable_fst.snd.sub (hz 0)).sub ((hz 1).fun_const_smul (1 / 2 : ℝ))))
    have h₂ := (measurable_transition_kernel (hHm n) hLip.continuous.measurable (hqm n) (hwm n)).comp
      ((measurable_fst.fst.prodMk ((measurable_fst.snd.sub (hz 0)).sub (hz 1))).prodMk (hz 2))
    exact (h₀.mul h₁).mul (((hHm n).comp measurable_fst.fst).smul h₂)
  obtain ⟨_, _, heq, he, hlim⟩ :=
    tendsto_lpNorm_lowCarrierLocalized_measure (μ := μ) (p := p) (l := l) (q := q) (v := w)
      true 1 hK hLip hone hzero hh hh₀ hH hM hsupp hp hl hq
      (by simpa only [ite_true] using hm)
      (by simpa only [ite_true, mul_one, pow_one] using hGm)
      (by simpa only [ite_true, mul_one, pow_one] using hG)
      (by simpa only [ite_true, mul_one, pow_one] using hB)
  exact memLp_and_tendsto_norm_of_ae_eq heq he hlim

/-- The scaled outer dispersion on the metric cutoff is jointly bounded
by the first spatial energy of the displacement. -/
theorem memLp_low_carrier_scaled_metric_transition
    {τ : Measure ℝ} [SFinite τ] {σ ν : Measure Space} [SFinite σ] [SFinite ν]
    {K : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hLip : LipschitzWith L χ) (hzero : ∀ t, 2 * K ≤ t → χ t = 0)
    (hσ : Integrable (fun z ↦ J z ^ (5 : ℕ)) σ)
    (hν : Integrable (fun z ↦ 2 * J z) ν) :
    ∃ C ≥ 0, ∀ {H : ℝ → ℝ} {q l : ℝ → Space → Space → ℂ} {w : ℝ → Space → ℂ},
      Measurable H → (∀ᵐ a ∂τ, H a ∈ Icc 0 1) →
      Measurable (fun p : FT × Space ↦ q p.1.1 p.1.2 p.2) →
      Measurable (fun p : FT × Space ↦ l p.1.1 p.1.2 p.2) →
      (∀ a z x, ‖q a z x‖ ≤ J x ^ (2 : ℕ)) → (∀ a z x, ‖l a z x‖ ≤ J x) →
      Measurable (Function.uncurry w) →
      let G := fun ax : FT ↦ J ax.2 • w ax.1 ax.2
      let E := fun ax : FT ↦ weylShiftIntegral ν (l ax.1) (fun x ↦ H ax.1 •
        lowCarrierCommutator σ (H ax.1) χ (q ax.1) (w ax.1) x) ax.2
      MemLp G 2 (τ.prod dx) → MemLp E 2 (τ.prod dx) ∧ N τ E ≤ C * N τ G := by
  obtain ⟨_, _, D, hD, hmetric⟩ := memLp_low_metric_cutoff_error (τ := τ) hK hLip hzero hσ
  let A := ∫ z, 2 * J z ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x ↦ by positivity [japaneseBracket_pos x]
  refine ⟨A * D, mul_nonneg hA hD, ?_⟩
  intro H q l w hHm hH hqm hlm hq hl hwm G E hG
  let F := fun ax : FT ↦ H ax.1 • lowCarrierCommutator σ (H ax.1) χ (q ax.1) (w ax.1) ax.2
  have hF : Measurable F := (hHm.comp measurable_fst).smul
    (measurable_lowCarrierCommutator_joint hHm hLip.continuous.measurable hqm hwm)
  have hEm : Measurable E := by
    have hK' : Measurable (fun p : FT × Space ↦
        l p.1.1 p.2 (p.1.2 - (1 / 2 : ℝ) • p.2) * F (p.1.1, p.1.2 - p.2)) :=
      (hlm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        (measurable_fst.snd.sub (measurable_snd.fun_const_smul (1 / 2 : ℝ))))).mul
        (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
    exact hK'.stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun ax : FT ↦ J ax.2 • F ax) = fun ax ↦ (H ax.1 * J ax.2) •
      lowCarrierCommutator σ (H ax.1) χ (q ax.1) (w ax.1) ax.2 := by
    funext ax
    simp only [F, smul_smul, mul_comm (J ax.2)]
  obtain ⟨hF₂, hFn⟩ := (hmetric hHm hH hqm hq hwm hG).2
  rw [← he] at hF₂ hFn
  have hout := spacetime_memLp_two_of_slice_bound hA hF₂ hEm.aestronglyMeasurable
    (.of_forall fun a ha ↦ by
      have hb := memLp_lowCarrier_outer_dispersion
        (A := fun _ ↦ 1) (measurable_transition_amplitude hlm a)
        (.of_forall fun z x ↦ by simpa only [one_mul] using hl a z x)
        (by simpa only [one_mul] using hν) ha
      simpa only [A, E, F, one_mul] using hb)
  exact ⟨hout.1, hout.2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFn hA)⟩

/-- The physical drift amplitude in angular Fourier units has a uniform
order-one bound from the compact drift jets. The shift measure has the
fourth absolute moment needed by direct velocity localization. -/
theorem physical_low_velocity_drift_shift_bound
    {K : Set Space} (hK : IsCompact K)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → ScalarCoordinates 3 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hb₀ : ∀ i, Measurable (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hs : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ K) (hb : ∀ i a, |b₀ i a| ≤ B)
    (hj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ B) :
    let q := fun a z ξ ↦ -Complex.I *
      adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d) a
        (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm ξ)
    let σ := Measure.map adjointAngularFrequency adjointTransportShiftMeasure
    Integrable (fun z ↦ J z ^ (4 : ℕ)) σ ∧
      Measurable (fun t : FT × Space ↦ q t.1.1 t.1.2 t.2) ∧
      ∃ C ≥ 0, ∀ a z ξ, ‖q a z ξ‖ ≤ C * J ξ := by
  intro q σ
  have hmoment : Integrable (fun z : Space ↦ J z ^ (4 : ℕ)) adjointTransportShiftMeasure := by
    apply (integrable_dirac (by simp)).add_measure
    have htop : ∀ᵐ z ∂dx, ENNReal.ofReal (adjointTransportShiftWeight z) < (∞ : ℝ≥0∞) :=
      .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    apply (integrable_withDensity_iff_integrable_smul'
      measurable_adjointTransportShiftWeight.ennreal_ofReal htop).2
    refine integrable_japaneseBracket_neg_four.congr (.of_forall fun z ↦ ?_)
    change J z ^ (-4 : ℤ) = (ENNReal.ofReal (adjointTransportShiftWeight z)).toReal • J z ^ (4 : ℕ)
    rw [ENNReal.toReal_ofReal (adjointTransportShiftWeight_pos z).le, smul_eq_mul,
      adjointTransportShiftWeight, ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
    norm_num
  have hσ : Integrable (fun z ↦ J z ^ (4 : ℕ)) σ := by
    apply (integrable_map_equiv adjointAngularFrequency _).2
    have ha (z : Space) : J (adjointAngularFrequency z) ≤ (2 * Real.pi) * J z := by
      have ht := bracket_le_angular_rescale (adjointAngularFrequency z)
      rw [adjointAngularFrequency_apply, inv_smul_smul₀ Real.two_pi_pos.ne'] at ht
      rw [adjointAngularFrequency_apply]
      exact ht
    refine (hmoment.const_mul ((2 * Real.pi) ^ (4 : ℕ))).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
        adjointAngularFrequency.measurable).pow_const 4).aestronglyMeasurable
    · change ‖J (adjointAngularFrequency z) ^ (4 : ℕ)‖ ≤ _
      rw [Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _), ← mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos _).le (ha z) _
  refine ⟨hσ, ?_, ?_⟩
  · unfold q adjointTransportWeylAmplitude
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have hm : Measurable (fun t : FT × Space ↦
        adjointTransportShiftDensity b₀ d i t.1.1 (adjointAngularFrequency.symm t.1.2)) :=
      (measurable_shiftDensity hb₀ (fun i ↦ (hd i).continuous) i).comp
        (measurable_fst.fst.prodMk (adjointAngularFrequency.symm.measurable.comp measurable_fst.snd))
    have hc : Continuous (adjointSpatialDerivativeSymbol i) := by
      unfold adjointSpatialDerivativeSymbol
      fun_prop
    exact hm.mul (hc.measurable.comp (adjointAngularFrequency.symm.measurable.comp measurable_snd))
  · let D := max B (compactFourierDecayConstant 4 K * B)
    have hD : 0 ≤ D := hB.trans (le_max_left _ _)
    refine ⟨3 * (2 * Real.pi) * D, by positivity, fun a z ξ ↦ ?_⟩
    have hbnd := transport_amplitude_bound hD (norm_shiftDensity_le hK hd hs hb hj)
      a (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm ξ)
    have hJ : J (adjointAngularFrequency.symm ξ) ≤ J ξ := by
      obtain ⟨x, rfl⟩ := adjointAngularFrequency.surjective ξ
      rw [MeasurableEquiv.symm_apply_apply, adjointAngularFrequency_apply, japaneseBracket, japaneseBracket]
      apply Real.sqrt_le_sqrt
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      have hπ := Real.sin_lt Real.pi_div_two_pos
      rw [Real.sin_pi_div_two] at hπ
      have hπ₂ : 1 ≤ 2 * Real.pi := by linarith only [hπ]
      exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg x)
        (le_mul_of_one_le_left (norm_nonneg x) hπ₂) 2) 1
    simp only [q, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hbnd.trans (mul_le_mul_of_nonneg_left hJ (by positivity))

end

end NLW
