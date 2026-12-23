module

public import NLW.Scalar.HighSignedGenerator
public import NLW.Scalar.LowFourierTransport
public import NLW.Scalar.WeylCompactLimit

import NLW.Scalar.FieldIntegrability
import NLW.Scalar.FourierField
import NLW.Scalar.HighSignedReconstruction
import NLW.Scalar.LowDenominator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! # Slow time differentiation of nonzero low harmonic tests -/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

/-- Joint Weyl action of a physical symbol in the radian shift convention. -/
@[expose] noncomputable def lowTimeWeylAction {T : Type*}
    (f : T → Space → Space → ℂ) (u : T × Space → ℂ) : T × Space → ℂ :=
  timeWeylShiftIntegral radianShiftMeasure
    (fun w ↦ 𝓕 (fun y ↦ f w.1 y w.2.2) ((2 * Real.pi : ℝ)⁻¹ • w.2.1)) u

private theorem integrable_low_radian_decay {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun z : Space ↦ M * japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ))
      radianShiftMeasure := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he : MeasurableEmbedding (fun x : Space ↦ (2 * Real.pi : ℝ) • x) :=
    (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi : ℝ) hc).toMeasurableEquiv.measurableEmbedding
  have hW : Integrable (fun z : Space ↦ M * japaneseBracket z ^ (-8 : ℤ)) := by
    refine (integrable_japaneseBracket_neg_four.const_mul M).mono'
      (continuous_const.mul
        (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
          (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hM (zpow_nonneg (japaneseBracket_pos z).le _))]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)) hM
  unfold radianShiftMeasure
  apply he.integrable_map_iff.mpr
  simpa only [Function.comp_def, inv_smul_smul₀ hc] using hW

/-- Synthesis in radians recovers the symbol used by the joint Weyl action. -/
theorem weylShiftSymbol_low_radian_density {q : Space → Space → ℂ} (y ξ : Space)
    (hq : ContDiff ℝ 8 (fun x ↦ q x ξ)) (hs : HasCompactSupport (fun x ↦ q x ξ)) :
    weylShiftSymbol radianShiftMeasure
        (fun z η ↦ 𝓕 (fun x ↦ q x η) ((2 * Real.pi : ℝ)⁻¹ • z)) y ξ = q y ξ :=
  (weylShiftSymbol_radian_window_fourier y ξ hq hs).2

private theorem contDiff_low_spatial_slice
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {F : P × Space → ℂ}
    (hK : IsClosed K) (hF : ∀ w ∈ A ×ˢ K, ContDiffAt ℝ ∞ F w)
    (hs : ∀ p ∈ A, tsupport (fun y ↦ F (p, y)) ⊆ K)
    {p : P} (hp : p ∈ A) :
    ContDiff ℝ ∞ (fun y ↦ F (p, y)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ K
  · exact (hF (p, y) ⟨hp, hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
  · have hz : ContDiffAt ℝ ∞ (fun _ : Space ↦ (0 : ℂ)) y := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with x hx
    exact image_eq_zero_of_notMem_tsupport (f := fun y ↦ F (p, y))
      (fun h ↦ hx (hs p hp h))

/-- Compact parameters and a common spatial support give one joint (L^2) bound
for every evaluation of the family, including parameters depending on the covector. -/
theorem exists_lpNorm_lowTimeWeylAction_of_compact_parameters
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {A : Set P} {K : Set Space} {F : P × Space → ℂ}
    (hA : IsCompact A) (hK : IsCompact K)
    (hF : ∀ w ∈ A ×ˢ K, ContDiffAt ℝ ∞ F w) (hm : Measurable F)
    (hs : ∀ p ∈ A, tsupport (fun y ↦ F (p, y)) ⊆ K) :
    ∃ C ≥ 0, ∀ {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
      {p : T × Space → P}, Measurable p → (∀ x, p x ∈ A) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      let V := lowTimeWeylAction (fun t y ξ ↦ F (p (t, ξ), y)) u
      MemLp V 2 (τ.prod volume) ∧ lpNorm V 2 (τ.prod volume) ≤
        C * lpNorm u 2 (τ.prod volume) := by
  obtain ⟨D, hD, hjet⟩ := exists_uniform_spatial_jet_of_compact_parameters hA hK hF hs 8
  let M := compactFourierDecayConstant 4 K * D
  let W (z : Space) := M * japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)
  have hM : 0 ≤ M := mul_nonneg (by unfold compactFourierDecayConstant; positivity) hD
  have hW (z : Space) : 0 ≤ W z :=
    mul_nonneg hM (zpow_nonneg (japaneseBracket_pos _).le _)
  refine ⟨∫ z, W z ∂radianShiftMeasure, integral_nonneg hW, ?_⟩
  intro T _ τ _ p hp hpA u hu hu₂
  let Fp (w : (T × Space) × Space) := F (p w.1, w.2)
  have hFp : Measurable Fp := hm.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  let a (w : T × Space × Space) := 𝓕 (fun y ↦ F (p (w.1, w.2.2), y))
    ((2 * Real.pi : ℝ)⁻¹ • w.2.1)
  have ha : Measurable a := by
    change Measurable (spatialFourierSlices Fp ∘
      (fun w : T × Space × Space ↦ ((w.1, w.2.2), (2 * Real.pi : ℝ)⁻¹ • w.2.1)))
    exact (measurable_spatialFourierSlices hFp).comp
      ((measurable_fst.prodMk measurable_snd.snd).prodMk (measurable_snd.fst.fun_const_smul _))
  have hreg (t : T) (ξ : Space) : ContDiff ℝ 8 (fun y ↦ F (p (t, ξ), y)) :=
    (contDiff_low_spatial_slice hK.isClosed hF hs (hpA (t, ξ))).of_le (by simp)
  have haW (t : T) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ W z :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hreg t ξ)
      (hs _ (hpA (t, ξ))) (hjet _ (hpA (t, ξ))) _
  have h := memLp_timeWeylShiftIntegral (τ := τ) (ν := radianShiftMeasure) (A := W)
    (C := ∫ z, W z ∂radianShiftMeasure) 0 0 ha hu
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using haW t z ξ)
    (by simpa only [sub_self, abs_zero, zero_add, Real.rpow_zero, mul_one] using integrable_low_radian_decay hM)
    (integral_nonneg hW) (by simp only [sub_self, abs_zero, zero_add, Real.rpow_zero, mul_one, le_refl])
    (by simpa only [spatialFourierWeight_zero] using hu₂)
  simpa only [lowTimeWeylAction, a, sub_self, spatialFourierWeight_zero] using h

/-- Conjugation of a physical symbol reflects and conjugates its spatial
Fourier density, as required by the midpoint adjoint formula. -/
theorem low_fourier_conjugate_symbol (f : Space → ℂ) (z : Space) :
    𝓕 (fun y ↦ conj (f y)) z = conj (𝓕 f (-z)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, inner_neg_right, mul_neg,
      Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]

/-- Spatial Fourier transformation commutes with a local time derivative
of a spatially compact symbol at fixed physical covector. -/
theorem hasDerivAt_low_spatial_fourier
    {K : Set Space} (hK : IsCompact K) {f df : ℝ → Space → ℂ}
    {a : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 a) {M : ℝ} (z : Space)
    (hf : ∀ t, Measurable (f t)) (hdf : Measurable (df a))
    (hKf : ∀ y ∉ K, f a y = 0) (hKdf : ∀ t ∈ U, ∀ y ∉ K, df t y = 0)
    (hBf : ∀ y, ‖f a y‖ ≤ M) (hBdf : ∀ t ∈ U, ∀ y, ‖df t y‖ ≤ M)
    (hder : ∀ t ∈ U, ∀ y, HasDerivAt (fun b ↦ f b y) (df t y) t) :
    HasDerivAt (fun t ↦ 𝓕 (f t) z) (𝓕 (df a) z) a := by
  let e (y : Space) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪y, z⟫_ℝ) : ℂ) * Complex.I)
  have he (y : Space) : ‖e y‖ = 1 := by
    simp [e, Complex.norm_exp, Complex.mul_re]
  have hem : Measurable e := by unfold e; fun_prop
  let B : Space → ℝ := K.indicator (fun _ ↦ M)
  have hB : Integrable B := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const (hK.measure_ne_top (μ := volume))
  have hdom {g : Space → ℂ} (hKg : ∀ y ∉ K, g y = 0)
      (hMg : ∀ y, ‖g y‖ ≤ M) (y : Space) : ‖e y * g y‖ ≤ B y := by
    rw [norm_mul, he, one_mul]
    by_cases hy : y ∈ K
    · simpa only [B, indicator_of_mem hy] using hMg y
    · simp only [B, indicator_of_notMem hy, hKg y hy, norm_zero, le_rfl]
  have hm (t : ℝ) := (hem.mul (hf t)).aestronglyMeasurable (μ := volume)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y ↦ e y * f t y) (F' := fun t y ↦ e y * df t y)
    hU (.of_forall hm) (hB.mono' (hm a) (.of_forall (hdom hKf hBf)))
    (hem.mul hdf).aestronglyMeasurable
    (.of_forall fun y t ht ↦ hdom (hKdf t ht) (hBdf t ht) y) hB
    (.of_forall fun y t ht ↦ (hder t ht y).const_mul (e y))
  simpa only [Real.fourier_eq', smul_eq_mul, e] using h.2

/-- On an input frozen in time, the physical Weyl shift derivative is the
shift integral of the differentiated spatial Fourier amplitude. The shift
majorant is obtained from the compact support and the eight spatial jets. -/
theorem hasDerivAt_lowTimeWeylAction_frozen
    {K : Set Space} (hK : IsCompact K) {f df : ℝ → Space → Space → ℂ}
    {v : Space → ℂ} (hv : Measurable v) {Rv : ℝ} (hvB : ∀ ξ, ‖v ξ‖ ≤ Rv)
    {a : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 a) {M : ℝ} (hM : 0 ≤ M)
    (hf : Measurable (fun w : (ℝ × Space) × Space ↦ f w.1.1 w.2 w.1.2))
    (hdf : Measurable (fun w : (ℝ × Space) × Space ↦ df w.1.1 w.2 w.1.2))
    (hreg : ∀ t ξ, ContDiff ℝ 8 (fun y ↦ f t y ξ) ∧ ContDiff ℝ 8 (fun y ↦ df t y ξ))
    (hsupp : ∀ t ξ, tsupport (fun y ↦ f t y ξ) ⊆ K ∧ tsupport (fun y ↦ df t y ξ) ⊆ K)
    (hjet : ∀ t ∈ U, ∀ ξ m, m ≤ 8 → ∀ y,
      ‖iteratedFDeriv ℝ m (fun y ↦ f t y ξ) y‖ ≤ M ∧
      ‖iteratedFDeriv ℝ m (fun y ↦ df t y ξ) y‖ ≤ M)
    (hder : ∀ t y ξ, HasDerivAt (fun b ↦ f b y ξ) (df t y ξ) t) (x : Space) :
    HasDerivAt (fun b ↦ lowTimeWeylAction f (fun p ↦ v p.2) (b, x))
      (lowTimeWeylAction df (fun p ↦ v p.2) (a, x)) a := by
  let k (t : ℝ) (z ξ : Space) := 𝓕 (fun y ↦ f t y ξ) ((2 * Real.pi : ℝ)⁻¹ • z)
  let dk (t : ℝ) (z ξ : Space) := 𝓕 (fun y ↦ df t y ξ) ((2 * Real.pi : ℝ)⁻¹ • z)
  have hperm (t : ℝ) :
      Measurable (fun w : Space × Space ↦ ((t, w.2), (2 * Real.pi : ℝ)⁻¹ • w.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk (measurable_fst.fun_const_smul _)
  have hm (t : ℝ) : Measurable (Function.uncurry (k t)) := by
    change Measurable (spatialFourierSlices
      (fun w : (ℝ × Space) × Space ↦ f w.1.1 w.2 w.1.2) ∘
        (fun w : Space × Space ↦ ((t, w.2), (2 * Real.pi : ℝ)⁻¹ • w.1)))
    exact (measurable_spatialFourierSlices hf).comp (hperm t)
  have hdm (t : ℝ) : Measurable (Function.uncurry (dk t)) := by
    change Measurable (spatialFourierSlices
      (fun w : (ℝ × Space) × Space ↦ df w.1.1 w.2 w.1.2) ∘
        (fun w : Space × Space ↦ ((t, w.2), (2 * Real.pi : ℝ)⁻¹ • w.1)))
    exact (measurable_spatialFourierSlices hdf).comp (hperm t)
  let A (z : Space) :=
    compactFourierDecayConstant 4 K * M * japaneseBracket ((2 * Real.pi : ℝ)⁻¹ • z) ^ (-8 : ℤ)
  have hA₀ : 0 ≤ compactFourierDecayConstant 4 K * M :=
    mul_nonneg (by unfold compactFourierDecayConstant; positivity) hM
  have hA : Integrable A radianShiftMeasure := integrable_low_radian_decay hA₀
  have haU := mem_of_mem_nhds hU
  have hk (z ξ : Space) : ‖k a z ξ‖ ≤ A z :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hreg a ξ).1 (hsupp a ξ).1
      (fun m hm y ↦ (hjet a haU ξ m hm y).1) _
  have hdk (t : ℝ) (ht : t ∈ U) (z ξ : Space) : ‖dk t z ξ‖ ≤ A z :=
    norm_fourier_le_compact_derivative_bound (n := 4) hK (hreg t ξ).2 (hsupp t ξ).2
      (fun m hm y ↦ (hjet t ht ξ m hm y).2) _
  have hkd (t : ℝ) (ht : t ∈ interior U) (z ξ : Space) :
      HasDerivAt (fun b ↦ k b z ξ) (dk t z ξ) t := by
    apply hasDerivAt_low_spatial_fourier hK (isOpen_interior.mem_nhds ht) ((2 * Real.pi : ℝ)⁻¹ • z)
      (M := M) (f := fun b y ↦ f b y ξ) (df := fun b y ↦ df b y ξ)
    · intro b
      exact hf.comp (measurable_const (a := (b, ξ)) |>.prodMk measurable_id)
    · exact hdf.comp (measurable_const (a := (t, ξ)) |>.prodMk measurable_id)
    · exact fun y hy ↦ image_eq_zero_of_notMem_tsupport (f := fun y ↦ f t y ξ)
        (fun h ↦ hy ((hsupp t ξ).1 h))
    · exact fun b _ y hy ↦ image_eq_zero_of_notMem_tsupport (f := fun y ↦ df b y ξ)
        (fun h ↦ hy ((hsupp b ξ).2 h))
    · intro y
      simpa only [norm_iteratedFDeriv_zero] using (hjet t (interior_subset ht) ξ 0 (by decide) y).1
    · intro b hb y
      simpa only [norm_iteratedFDeriv_zero] using (hjet b (interior_subset hb) ξ 0 (by decide) y).2
    · exact fun b _ y ↦ hder b y ξ
  let p (z : Space) : Space × Space := (z, x - (1 / 2 : ℝ) • z)
  let w (z : Space) := v (x - z)
  have hp : Measurable p := by unfold p; fun_prop
  have hw : Measurable w := hv.comp (measurable_const.sub measurable_id)
  have hbound {q : Space → Space → ℂ} (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z) (z : Space) :
      ‖q z (p z).2 * w z‖ ≤ A z * Rv := by
    rw [norm_mul]
    exact mul_le_mul (hb z (p z).2) (hvB _) (norm_nonneg _)
      ((norm_nonneg (q z (p z).2)).trans (hb z (p z).2))
  have hmeas (t : ℝ) := (((hm t).comp hp).mul hw).aestronglyMeasurable (μ := radianShiftMeasure)
  have hmaj := hA.mul_const Rv
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ k t z (p z).2 * w z) (F' := fun t z ↦ dk t z (p z).2 * w z)
    (interior_mem_nhds.mpr hU)
    (.of_forall hmeas) (hmaj.mono' (hmeas a) (.of_forall (hbound hk)))
    (((hdm a).comp hp).mul hw).aestronglyMeasurable
    (.of_forall fun z t ht ↦ hbound (hdk t (interior_subset ht)) z) hmaj
    (.of_forall fun z t ht ↦ (hkd t ht z (p z).2).mul_const (w z))).2

/-- The compactified scaled frequency has this derivative when the physical
covector is fixed and the scale has logarithmic rate `r`. -/
theorem hasDerivAt_low_compact_frequency {H : ℝ → ℝ} {a r L : ℝ}
    (hH : HasDerivAt H (r * H a) a) (hpos : 0 ≤ H a * L) :
    let s := H a * L / (1 + H a * L)
    HasDerivAt (fun t ↦ H t * L / (1 + H t * L)) (r * s * (1 - s)) a := by
  intro s
  have hn : 1 + H a * L ≠ 0 := (by linarith : 0 < 1 + H a * L).ne'
  convert (hH.mul_const L).div ((hH.mul_const L).const_add 1) hn using 1
  dsimp [s]
  field_simp

/-- The normalized positive metric factor on the compactified covector. -/
@[expose] noncomputable def lowNormalizedMetric {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (p : P) (y : Space) (w : ℝ × Space) : ℝ :=
  Real.sqrt (w.1 ^ 2 + ⟪w.2, B (p, y) w.2⟫_ℝ)

/-- A slow test divided by the nonzero-harmonic gap. The phase and the
slow test use the compact coordinate `k / (1 + k)`. -/
@[expose] noncomputable def lowDividedFamily {P : Type*}
    (B : P × Space → Space →L[ℝ] Space) (χ : Space → ℂ)
    (Q : P × Space × Space × ℝ → ℂ) (β : ℝ → ℝ) (n : ℤ) (j t : ℝ)
    (x : ((P × ℝ) × Space × (ℝ × Space)) × Space) : ℂ :=
  let p := x.1.1.1
  let d := x.1.2.1
  let y := x.2
  let k := compactScaleMul x.1.1.2 (lowNormalizedMetric B p y x.1.2.2)
  χ y * Q (p, y, d, k) / (((n : ℝ) + (j - t) * β k : ℝ) : ℂ)

private def unitCovector : Set (ℝ × Space) := {w | w.1 ^ 2 + ‖w.2‖ ^ 2 = 1}

private theorem isCompact_unitCovector : IsCompact unitCovector := by
  have hc : IsClosed unitCovector :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Space) 1)).of_isClosed_subset hc ?_
  intro w hw
  change w.1 ^ 2 + ‖w.2‖ ^ 2 = 1 at hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · nlinarith only [hw, sq_nonneg ‖w.2‖]
  · rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith only [hw, sq_nonneg w.1, norm_nonneg w.2]

private theorem unitCovector_mem (ξ : Space) :
    ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ) ∈ unitCovector := by
  have hs : japaneseBracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
    rw [japaneseBracket, Real.sq_sqrt (by positivity)]
  change (japaneseBracket ξ)⁻¹ ^ 2 + ‖(japaneseBracket ξ)⁻¹ • ξ‖ ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos ξ).le)]
  field_simp
  rw [← hs, div_self (pow_ne_zero _ (japaneseBracket_pos ξ).ne')]

private theorem low_metric_radical_pos {P : Type*}
    {B : P × Space → Space →L[ℝ] Space} {p : P} {y : Space}
    {w : ℝ × Space} {c : ℝ} (hc : 0 < c) (hw : w ∈ unitCovector)
    (hell : c * ‖w.2‖ ^ 2 ≤ ⟪w.2, B (p, y) w.2⟫_ℝ) :
    0 < w.1 ^ 2 + ⟪w.2, B (p, y) w.2⟫_ℝ := by
  change w.1 ^ 2 + ‖w.2‖ ^ 2 = 1 at hw
  by_cases hz : ‖w.2‖ = 0
  · rw [hz, zero_pow (by decide), add_zero] at hw
    rw [hw]
    exact add_pos_of_pos_of_nonneg zero_lt_one ((mul_nonneg hc.le (sq_nonneg _)).trans hell)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      ((mul_pos hc (sq_pos_of_ne_zero hz)).trans_le hell)

private theorem compactScaleMul_mem_Icc {s r : ℝ} (hs : s ∈ Icc 0 1) (hr : 0 < r) :
    compactScaleMul s r ∈ Icc 0 1 := by
  have hd := compactScaleMul_pos_denominator hs hr
  exact ⟨div_nonneg (mul_nonneg hs.1 hr.le) hd.le,
    (div_le_one hd).2 (by linarith only [hs.2])⟩

private theorem contDiffAt_lowDividedFamily {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B : P × Space → Space →L[ℝ] Space} {χ : Space → ℂ}
    {Q : P × Space × Space × ℝ → ℂ} {β : ℝ → ℝ} {n : ℤ} {j t c : ℝ}
    {x : ((P × ℝ) × Space × (ℝ × Space)) × Space}
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hQ : ContDiff ℝ ∞ Q) (hβ : ContDiff ℝ ∞ β)
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : ∀ k ∈ Icc 0 1, |2 * β k| < 1 / 2)
    (hs : x.1.1.2 ∈ Icc 0 1) (hw : x.1.2.2 ∈ unitCovector)
    (hc : 0 < c) (hell : c * ‖x.1.2.2.2‖ ^ 2 ≤
      ⟪x.1.2.2.2, B (x.1.1.1, x.2) x.1.2.2.2⟫_ℝ) :
    ContDiffAt ℝ ∞ (lowDividedFamily B χ Q β n j t) x := by
  let r (v : ((P × ℝ) × Space × (ℝ × Space)) × Space) :=
    lowNormalizedMetric B v.1.1.1 v.2 v.1.2.2
  have hrad := low_metric_radical_pos hc hw hell
  have hr : 0 < r x := Real.sqrt_pos.2 hrad
  have hd : ContDiffAt ℝ ∞ r x := by
    dsimp [r, lowNormalizedMetric]
    have harg : ContDiff ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦
        B (v.1.1.1, v.2) v.1.2.2.2) := by fun_prop
    have hv : ContDiff ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦
        v.1.2.2.2) := by fun_prop
    have hsq : ContDiff ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦
        v.1.2.2.1 ^ 2) := by fun_prop
    exact (hsq.add (hv.inner ℝ harg)).contDiffAt.sqrt hrad.ne'
  let k (v : ((P × ℝ) × Space × (ℝ × Space)) × Space) := compactScaleMul v.1.1.2 (r v)
  have hk : ContDiffAt ℝ ∞ k x := by
    have hu : ContDiffAt ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦ v.1.1.2) x :=
      by fun_prop
    exact (hu.mul hd).div ((contDiffAt_const.sub hu).add (hu.mul hd))
      (compactScaleMul_pos_denominator hs hr).ne'
  have hden : (n : ℝ) + (j - t) * β (k x) ≠ 0 := by
    have h := half_abs_int_le_abs_low_denominator hn hj ht (hsmall _ (compactScaleMul_mem_Icc hs hr))
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    exact abs_pos.mp ((div_pos (abs_pos.mpr hn') (by norm_num)).trans_le h)
  change ContDiffAt ℝ ∞ (fun v ↦ χ v.2 * Q (v.1.1.1, v.2, v.1.2.1, k v) /
    (((n : ℝ) + (j - t) * β (k v) : ℝ) : ℂ)) x
  have hcast : ContDiff ℝ ∞ (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hnum : ContDiffAt ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦
      χ v.2 * Q (v.1.1.1, v.2, v.1.2.1, k v)) x := by fun_prop
  have hd' : ContDiffAt ℝ ∞ (fun v : ((P × ℝ) × Space × (ℝ × Space)) × Space ↦
      (((n : ℝ) + (j - t) * β (k v) : ℝ) : ℂ)) x :=
    hcast.contDiffAt.comp x (contDiffAt_const.add
      (contDiffAt_const.mul (hβ.contDiffAt.comp x hk)))
  simpa only [div_eq_mul_inv] using hnum.mul (hd'.fun_inv (Complex.ofReal_ne_zero.mpr hden))


/-- Moving a time-only scalar through spatial Weyl quantization. -/
theorem lowTimeWeylAction_time_smul {T : Type*} (H : T → ℂ)
    (f : T → Space → Space → ℂ) (u : T × Space → ℂ) (p : T × Space) :
    lowTimeWeylAction (fun a y ξ ↦ H a • f a y ξ) u p =
      H p.1 • lowTimeWeylAction f u p := by
  unfold lowTimeWeylAction timeWeylShiftIntegral weylShiftIntegral
  have hFourier (ξ z : Space) :
      𝓕 (fun y ↦ H p.1 * f p.1 y ξ) z = H p.1 * 𝓕 (fun y ↦ f p.1 y ξ) z := by
    simp only [Real.fourier_eq', smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by ring
  simp only [smul_eq_mul, hFourier, mul_assoc, integral_const_mul]

private theorem memLp_lowTimeWeylAction_scaled
    {τ : Measure ℝ} [SFinite τ] {H : ℝ → ℝ} {h C : ℝ}
    {f : ℝ → Space → Space → ℂ} {u : ℝ × Space → ℂ}
    (hH : Measurable H) (hh : 0 ≤ h) (hbound : ∀ᵐ a ∂τ, |H a| ≤ h)
    (hV : MemLp (lowTimeWeylAction f u) 2 (τ.prod volume))
    (hVn : lpNorm (lowTimeWeylAction f u) 2 (τ.prod volume) ≤ C * lpNorm u 2 (τ.prod volume)) :
    MemLp (lowTimeWeylAction (fun a y ξ ↦ (H a : ℂ) • f a y ξ) u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction (fun a y ξ ↦ (H a : ℂ) • f a y ξ) u)
        2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) := by
  have he : lowTimeWeylAction (fun a y ξ ↦ (H a : ℂ) • f a y ξ) u =
      (fun p ↦ (H p.1 : ℂ) • lowTimeWeylAction f u p) :=
    funext (lowTimeWeylAction_time_smul (fun a ↦ (H a : ℂ)) f u)
  rw [he]
  let v := lowTimeWeylAction f u
  let w := fun p : ℝ × Space ↦ (H p.1 : ℂ) • v p
  have hw : AEStronglyMeasurable w (τ.prod (volume : Measure Space)) :=
    ((Complex.continuous_ofReal.measurable.comp (hH.comp measurable_fst)).aestronglyMeasurable.smul
      hV.aestronglyMeasurable)
  have hdom : ∀ᵐ p ∂(τ.prod (volume : Measure Space)), ‖w p‖ ≤ ‖(h • v) p‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbound] with p hp
    rw [show w p = (H p.1 : ℂ) • v p from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Pi.smul_apply, norm_smul, Real.norm_of_nonneg hh]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hm := hV.const_smul h
  refine ⟨hm.mono hw hdom, ?_⟩
  have hle := ENNReal.toReal_mono hm.eLpNorm_ne_top
    (eLpNorm_mono_ae (p := 2) hw hdom)
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hh] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left hVn hh).trans_eq (mul_assoc _ _ _).symm)

private abbrev LowTestParameter (P : Type*) := (P × ℝ) × Space × (ℝ × Space)

private noncomputable def lowDividedDerivativeFamily {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : LowTestParameter P × Space → ℂ) (r : ℝ)
    (x : (LowTestParameter P × P) × Space) : ℂ :=
  let w := (x.1.1, x.2)
  let s := w.1.1.2
  r • F w + fderiv ℝ F w (((x.1.2, r * s * (1 - s)), 0, 0), 0)

private theorem contDiffAt_lowDividedDerivativeFamily {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : LowTestParameter P × Space → ℂ} {r : ℝ}
    {x : (LowTestParameter P × P) × Space}
    (hF : ContDiffAt ℝ ∞ F (x.1.1, x.2)) :
    ContDiffAt ℝ ∞ (lowDividedDerivativeFamily F r) x := by
  have hf := hF.fderiv_right (m := ∞) (by simp)
  unfold lowDividedDerivativeFamily
  dsimp only
  fun_prop

private theorem lowDividedDerivativeFamily_eq_zero {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set Space} {F : LowTestParameter P × Space → ℂ} {r : ℝ}
    {x : (LowTestParameter P × P) × Space}
    (hK : IsClosed K) (hF : ∀ p y, y ∉ K → F (p, y) = 0) (hx : x.2 ∉ K) :
    lowDividedDerivativeFamily F r x = 0 := by
  have he : F =ᶠ[𝓝 (x.1.1, x.2)] (fun _ ↦ 0) := by
    filter_upwards [continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds hx)] with z hz
    exact hF z.1 z.2 hz
  simp [lowDividedDerivativeFamily, hF _ _ hx, he.fderiv_eq]

/-- The nonzero divided test has a slow time derivative at fixed physical
covector. Both the applied scaled test and its full coefficient derivative
are in joint (L^2), with bounds uniform in the scale and the diagonal field.
The coefficient derivative includes the derivative of the outer factor `H`. -/
theorem exists_lpNorm_low_harmonic_divided_time
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {A A' : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × ℝ → ℂ} {β : ℝ → ℝ}
    {n : ℤ} {j t c r : ℝ}
    (hA : IsCompact A) (hA' : IsCompact A') (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hβ : ContDiff ℝ ∞ β)
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : ∀ k ∈ Icc 0 1, |2 * β k| < 1 / 2) :
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ] {H : ℝ → ℝ} {h : ℝ}
      {p p' : ℝ → P} {d : Space → Space} {u : ℝ × Space → ℂ},
      (∀ a, HasDerivAt p (p' a) a) → Measurable p' →
      (∀ a, p a ∈ A) → (∀ a, p' a ∈ A') →
      (∀ a, HasDerivAt H (r * H a) a) → (∀ a, 0 ≤ H a) →
      0 ≤ h → (∀ᵐ a ∂τ, |H a| ≤ h) →
      Measurable d → (∀ ξ, ‖d ξ‖ ≤ 1) → Measurable u → MemLp u 2 (τ.prod volume) →
      let k := fun a y (ξ : Space) ↦ H a * Real.sqrt (1 + ⟪ξ, B (p a, y) ξ⟫_ℝ)
      let q := fun a ↦ lowWeylHarmonicTest n j t
        (fun y ξ ↦ β (k a y ξ / (1 + k a y ξ)))
        (fun y ξ ↦ χ y * Q (p a, y, d ξ, k a y ξ / (1 + k a y ξ)))
      let S := fun a y ξ ↦ (H a : ℂ) • q a y ξ
      let D := fun a y ξ ↦ deriv (fun b ↦ S b y ξ) a
      (∀ a y ξ, HasDerivAt (fun b ↦ S b y ξ) (D a y ξ) a) ∧
      (∀ a {v : Space → ℂ}, Measurable v → (∃ M, ∀ ξ, ‖v ξ‖ ≤ M) → ∀ x,
        HasDerivAt (fun b ↦ lowTimeWeylAction S (fun p ↦ v p.2) (b, x))
          (lowTimeWeylAction D (fun p ↦ v p.2) (a, x)) a) ∧
      (∀ a ξ, ContDiff ℝ 8 (fun y ↦ S a y ξ) ∧ ContDiff ℝ 8 (fun y ↦ D a y ξ)) ∧
      (∀ a ξ, tsupport (fun y ↦ S a y ξ) ⊆ K ∧ tsupport (fun y ↦ D a y ξ) ⊆ K) ∧
      (∀ a ξ m, m ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ m (fun y ↦ S a y ξ) y‖ ≤ |H a| * C ∧
        ‖iteratedFDeriv ℝ m (fun y ↦ D a y ξ) y‖ ≤ |H a| * C) ∧
      MemLp (lowTimeWeylAction S u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction S u) 2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) ∧
      MemLp (lowTimeWeylAction (fun a y ξ ↦ conj (S a y ξ)) u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction (fun a y ξ ↦ conj (S a y ξ)) u)
        2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) ∧
      MemLp (lowTimeWeylAction D u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction D u) 2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) := by
  let U : Set (LowTestParameter P) :=
    (A ×ˢ Icc 0 1) ×ˢ (Metric.closedBall (0 : Space) 1 ×ˢ unitCovector)
  let F := lowDividedFamily B χ Q β n j t
  let G := lowDividedDerivativeFamily F r
  have hU : IsCompact U := (hA.prod isCompact_Icc).prod
    ((isCompact_closedBall _ _).prod isCompact_unitCovector)
  have hF : ∀ w ∈ U ×ˢ K, ContDiffAt ℝ ∞ F w := by
    rintro w ⟨⟨⟨hp, hs⟩, _, hw⟩, _⟩
    exact contDiffAt_lowDividedFamily hB hχ hQ hβ hn hj ht hsmall hs hw hc (hEll _ hp _ _)
  have hF0 (p : LowTestParameter P) (y : Space) (hy : y ∉ K) : F (p, y) = 0 := by
    have hzero := image_eq_zero_of_notMem_tsupport (f := χ) (fun h ↦ hy (hχK h))
    simp [F, lowDividedFamily, hzero]
  have hFm : Measurable F := by
    let r₀ (x : LowTestParameter P × Space) :=
      lowNormalizedMetric B x.1.1.1 x.2 x.1.2.2
    have hr₀ : Measurable r₀ := by
      have harg : Continuous (fun x : LowTestParameter P × Space ↦
          B (x.1.1.1, x.2) x.1.2.2.2) := by
        have hb := hB.continuous
        fun_prop
      have hv : Continuous (fun x : LowTestParameter P × Space ↦ x.1.2.2.2) := by fun_prop
      exact Real.continuous_sqrt.measurable.comp
        (((by fun_prop : Continuous (fun x : LowTestParameter P × Space ↦ x.1.2.2.1 ^ 2)).add
          (hv.inner harg)).measurable)
    let k₀ (x : LowTestParameter P × Space) := compactScaleMul x.1.1.2 (r₀ x)
    have hk₀ : Measurable k₀ := by
      unfold k₀ compactScaleMul
      fun_prop
    change Measurable (fun x : LowTestParameter P × Space ↦
      χ x.2 * Q (x.1.1.1, x.2, x.1.2.1, k₀ x) /
        (((n : ℝ) + (j - t) * β (k₀ x) : ℝ) : ℂ))
    have hqm := hQ.continuous.measurable
    have hχm := hχ.continuous.measurable
    have hβm := hβ.continuous.measurable
    exact (hχm.comp measurable_snd |>.mul (hqm.comp
      (measurable_fst.fst.fst.prodMk (measurable_snd.prodMk
        (measurable_fst.snd.fst.prodMk hk₀))))).div
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.add (measurable_const.mul (hβm.comp hk₀))))
  have hFs : ∀ p ∈ U, tsupport (fun y ↦ F (p, y)) ⊆ K := by
    intro p _
    exact closure_minimal (fun y hy ↦ by_contra fun hk ↦ hy (hF0 p y hk)) hK.isClosed
  have hG : ∀ w ∈ (U ×ˢ A') ×ˢ K, ContDiffAt ℝ ∞ G w := fun w hw ↦
    contDiffAt_lowDividedDerivativeFamily (hF (w.1.1, w.2) ⟨hw.1.1, hw.2⟩)
  have hGm : Measurable G := by
    let pr (x : (LowTestParameter P × P) × Space) : LowTestParameter P × Space :=
      (x.1.1, x.2)
    let v (x : (LowTestParameter P × P) × Space) : LowTestParameter P × Space :=
      (((x.1.2, r * x.1.1.1.2 * (1 - x.1.1.1.2)), 0, 0), 0)
    have hpr : Measurable pr := measurable_fst.fst.prodMk measurable_snd
    have hv : Measurable v := by unfold v; fun_prop
    have hEval : Measurable (fun z : (LowTestParameter P × Space) ×
        ((LowTestParameter P × Space) →L[ℝ] ℂ) ↦ z.2 z.1) :=
      (continuous_snd.clm_apply continuous_fst).measurable
    change Measurable (fun x ↦ r • F (pr x) + fderiv ℝ F (pr x) (v x))
    exact ((hFm.comp hpr).const_smul r).add
      (hEval.comp (hv.prodMk ((measurable_fderiv ℝ F).comp hpr)))
  have hGs : ∀ p ∈ U ×ˢ A', tsupport (fun y ↦ G (p, y)) ⊆ K := by
    intro p _
    refine closure_minimal (fun y hy ↦ by_contra fun hk ↦ hy ?_) hK.isClosed
    exact lowDividedDerivativeFamily_eq_zero hK.isClosed hF0 hk
  obtain ⟨C₀, hC₀, htest⟩ :=
    exists_lpNorm_lowTimeWeylAction_of_compact_parameters hU hK hF hFm hFs
  obtain ⟨C₁, hC₁, hdiff⟩ :=
    exists_lpNorm_lowTimeWeylAction_of_compact_parameters (hU.prod hA') hK hG hGm hGs
  let Fadj := fun w : LowTestParameter P × Space ↦ conj (F w)
  have hConj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hFadj (w : LowTestParameter P × Space) (hw : w ∈ U ×ˢ K) :
      ContDiffAt ℝ ∞ Fadj w := hConj.contDiffAt.comp w (hF w hw)
  have hFadjm : Measurable Fadj := Complex.continuous_conj.measurable.comp hFm
  have hFadjs (w : LowTestParameter P) (hw : w ∈ U) :
      tsupport (fun y ↦ Fadj (w, y)) ⊆ K := by
    refine (closure_mono (s := Function.support (fun y ↦ Fadj (w, y)))
      (t := Function.support (fun y ↦ F (w, y))) ?_).trans (hFs w hw)
    intro y hy
    change F (w, y) ≠ 0
    intro hz
    exact hy (by simp [Fadj, hz])
  obtain ⟨C₂, _, hadjoint⟩ :=
    exists_lpNorm_lowTimeWeylAction_of_compact_parameters hU hK hFadj hFadjm hFadjs
  obtain ⟨J₀, _, hJ₀⟩ := exists_uniform_spatial_jet_of_compact_parameters hU hK hF hFs 8
  obtain ⟨J₁, _, hJ₁⟩ := exists_uniform_spatial_jet_of_compact_parameters
    (hU.prod hA') hK hG hGs 8
  let C := max (max (max C₀ C₁) C₂) (max J₀ J₁)
  have hC₀' : C₀ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC₁' : C₁ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hJ₀' : J₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₁' : J₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC₀.trans hC₀', ?_⟩
  intro τ _ H h p p' d u hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁ hu hu₂ k q S D
  let s (a : ℝ) (ξ : Space) := H a * japaneseBracket ξ / (1 + H a * japaneseBracket ξ)
  let e (w : ℝ × Space) : LowTestParameter P :=
    ((p w.1, s w.1 w.2), d w.2, ((japaneseBracket w.2)⁻¹, (japaneseBracket w.2)⁻¹ • w.2))
  have hs (a : ℝ) (ξ : Space) : s a ξ ∈ Icc 0 1 := by
    have hnn := mul_nonneg (hH₀ a) (japaneseBracket_pos ξ).le
    exact ⟨div_nonneg hnn (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  have he (w : ℝ × Space) : e w ∈ U :=
    ⟨⟨hpA w.1, hs w.1 w.2⟩,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hd₁ w.2, unitCovector_mem w.2⟩
  have hHcont : Continuous H := continuous_iff_continuousAt.2 (fun a ↦ (hH a).continuousAt)
  have hHm : Measurable H := hHcont.measurable
  have hpm : Measurable p := (continuous_iff_continuousAt.2
    (fun a ↦ (hp a).continuousAt)).measurable
  have hbr : Measurable (japaneseBracket : Space → ℝ) :=
    lipschitzWith_japaneseBracket.continuous.measurable
  have hem : Measurable e := by
    have hJ : Measurable (fun w : ℝ × Space ↦ japaneseBracket w.2) := hbr.comp measurable_snd
    have hscale : Measurable (fun w : ℝ × Space ↦ s w.1 w.2) := by
      unfold s
      exact ((hHm.comp measurable_fst).mul hJ).div
        (measurable_const.add ((hHm.comp measurable_fst).mul hJ))
    exact ((hpm.comp measurable_fst).prodMk hscale).prodMk
      ((hd.comp measurable_snd).prodMk (hJ.inv.prodMk (hJ.inv.smul measurable_snd)))
  have hq (a : ℝ) (y ξ : Space) : q a y ξ = F (e (a, ξ), y) := by
    have hell : 0 ≤ ⟪ξ, B (p a, y) ξ⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg _)).trans (hEll _ (hpA a) _ _)
    have hr := metric_length_div_japaneseBracket (B (p a, y)) ξ
    have hprod : (H a * japaneseBracket ξ) *
        (Real.sqrt (1 + ⟪ξ, B (p a, y) ξ⟫_ℝ) / japaneseBracket ξ) = k a y ξ := by
      dsimp [k]
      field_simp [(japaneseBracket_pos ξ).ne']
    have hscale : compactScaleMul (s a ξ)
        (lowNormalizedMetric B (p a) y ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ)) =
          k a y ξ / (1 + k a y ξ) := by
      unfold lowNormalizedMetric
      dsimp only [s]
      rw [← hr, compactScaleMul_div_one_add
        (mul_nonneg (hH₀ a) (japaneseBracket_pos ξ).le)
        (div_pos (Real.sqrt_pos.2 (by positivity)) (japaneseBracket_pos ξ)), hprod]
    simp only [q, F, lowDividedFamily, e, lowWeylHarmonicTest, hscale]
  have hS : S = fun a y ξ ↦ (H a : ℂ) • F (e (a, ξ), y) := by
    funext a y ξ
    exact congrArg ((H a : ℂ) • ·) (hq a y ξ)
  have haS (a : ℝ) (y ξ : Space) :
      HasDerivAt (fun b ↦ S b y ξ) ((H a : ℂ) • G ((e (a, ξ), p' a), y)) a := by
    rw [hS]
    by_cases hy : y ∈ K
    · have he' := ((hp a).prodMk
          (hasDerivAt_low_compact_frequency (L := japaneseBracket ξ) (hH a)
            (mul_nonneg (hH₀ a) (japaneseBracket_pos ξ).le))).prodMk
          ((hasDerivAt_const a (d ξ)).prodMk
            (hasDerivAt_const a ((japaneseBracket ξ)⁻¹, (japaneseBracket ξ)⁻¹ • ξ)))
        |>.prodMk (hasDerivAt_const a y)
      have hf := ((hF (e (a, ξ), y) ⟨he (a, ξ), hy⟩).differentiableAt (by simp)).hasFDerivAt
      have hq' := hf.comp_hasDerivAt a he'
      have hap := (hH a).ofReal_comp.smul hq'
      change HasDerivAt (fun b ↦ (H b : ℂ) • F (e (b, ξ), y)) _ a at hap
      convert hap using 1
      simp only [G, lowDividedDerivativeFamily, e, s, Function.comp_apply,
        Complex.ofReal_mul, Complex.real_smul, smul_eq_mul]
      ring
    · have hz (b : ℝ) : F (e (b, ξ), y) = 0 := hF0 _ _ hy
      simpa only [hz, smul_zero, G,
        lowDividedDerivativeFamily_eq_zero (x := ((e (a, ξ), p' a), y)) (r := r)
          hK.isClosed hF0 hy] using (hasDerivAt_const a (0 : ℂ))
  have hD : D = fun a y ξ ↦ (H a : ℂ) • G ((e (a, ξ), p' a), y) :=
    funext fun a ↦ funext fun y ↦ funext fun ξ ↦ (haS a y ξ).deriv
  have hSF (a : ℝ) (ξ : Space) : ContDiff ℝ ∞ (fun y ↦ F (e (a, ξ), y)) :=
    contDiff_low_spatial_slice hK.isClosed hF hFs (he (a, ξ))
  have hDG (a : ℝ) (ξ : Space) : ContDiff ℝ ∞ (fun y ↦ G ((e (a, ξ), p' a), y)) :=
    contDiff_low_spatial_slice hK.isClosed hG hGs ⟨he (a, ξ), hp'A a⟩
  have hJet {f : Space → ℂ} {a : ℝ} {i : ℕ} {y : Space} {J : ℝ}
      (hf : ContDiff ℝ ∞ f) (hb : ‖iteratedFDeriv ℝ i f y‖ ≤ J) (hJ : J ≤ C) :
      ‖iteratedFDeriv ℝ i (fun x ↦ (H a : ℂ) • f x) y‖ ≤ |H a| * C := by
    change ‖iteratedFDeriv ℝ i (fun x ↦ H a • f x) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp))]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb.trans hJ) (abs_nonneg _))
  have hDer (a : ℝ) (y ξ : Space) : HasDerivAt (fun b ↦ S b y ξ) (D a y ξ) a :=
    hD.symm ▸ haS a y ξ
  have hReg (a : ℝ) (ξ : Space) :
      ContDiff ℝ 8 (fun y ↦ S a y ξ) ∧ ContDiff ℝ 8 (fun y ↦ D a y ξ) := by
    rw [hS, hD]
    exact ⟨(hSF a ξ).const_smul (H a : ℂ) |>.of_le (by simp),
      (hDG a ξ).const_smul (H a : ℂ) |>.of_le (by simp)⟩
  have hSupp (a : ℝ) (ξ : Space) :
      tsupport (fun y ↦ S a y ξ) ⊆ K ∧ tsupport (fun y ↦ D a y ξ) ⊆ K := by
    rw [hS, hD]
    constructor
    · exact (tsupport_smul_subset_right _ _).trans (hFs _ (he (a, ξ)))
    · exact (tsupport_smul_subset_right _ _).trans (hGs _ ⟨he (a, ξ), hp'A a⟩)
  have hJets (a : ℝ) (ξ : Space) (i : ℕ) (hi : i ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ i (fun z ↦ S a z ξ) y‖ ≤ |H a| * C ∧
      ‖iteratedFDeriv ℝ i (fun z ↦ D a z ξ) y‖ ≤ |H a| * C := by
    rw [hS, hD]
    exact ⟨hJet (hSF a ξ) (hJ₀ _ (he (a, ξ)) i hi y) hJ₀',
      hJet (hDG a ξ) (hJ₁ _ ⟨he (a, ξ), hp'A a⟩ i hi y) hJ₁'⟩
  refine ⟨hDer, ?_, hReg, hSupp, hJets, ?_⟩
  · intro a v hv ⟨Rv, hvB⟩ x
    let T := {b : ℝ | |H b| < |H a| + 1}
    have hM : 0 ≤ C := hC₀.trans hC₀'
    have hT : T ∈ 𝓝 a := (isOpen_lt hHcont.abs continuous_const).mem_nhds
      (lt_add_of_pos_right _ zero_lt_one)
    have hφ : Measurable (fun w : (ℝ × Space) × Space ↦ (H w.1.1 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hHm.comp measurable_fst.fst)
    have hSm : Measurable (fun w : (ℝ × Space) × Space ↦ S w.1.1 w.2 w.1.2) := by
      rw [hS]
      exact hφ.smul (hFm.comp ((hem.comp measurable_fst).prodMk measurable_snd))
    have hDm : Measurable (fun w : (ℝ × Space) × Space ↦ D w.1.1 w.2 w.1.2) := by
      rw [hD]
      exact hφ.smul (hGm.comp (((hem.comp measurable_fst).prodMk
        (hp'm.comp measurable_fst.fst)).prodMk measurable_snd))
    exact hasDerivAt_lowTimeWeylAction_frozen hK hv hvB hT
      (mul_nonneg (by positivity : 0 ≤ |H a| + 1) hM) hSm hDm hReg hSupp
      (fun b hb ξ i hi y ↦
        let hle := mul_le_mul_of_nonneg_right (show |H b| ≤ |H a| + 1 from le_of_lt hb) hM
        ⟨(hJets b ξ i hi y).1.trans hle, (hJets b ξ i hi y).2.trans hle⟩)
      hDer x
  obtain ⟨hV, hVn⟩ := htest (τ := τ) hem he hu hu₂
  obtain ⟨hVadj, hVadjn⟩ := hadjoint (τ := τ) hem he hu hu₂
  have hSadj : (fun a y ξ ↦ conj (S a y ξ)) =
      (fun a y ξ ↦ (H a : ℂ) • Fadj (e (a, ξ), y)) := by
    funext a y ξ
    rw [hS]
    simp only [Fadj, smul_eq_mul, map_mul, Complex.conj_ofReal]
  obtain ⟨hW, hWn⟩ := hdiff (τ := τ)
    (hem.prodMk (hp'm.comp measurable_fst)) (fun w ↦ ⟨he w, hp'A w.1⟩) hu hu₂
  have h₀ := memLp_lowTimeWeylAction_scaled hHm hh hHh hV
    (hVn.trans (mul_le_mul_of_nonneg_right hC₀' lpNorm_nonneg))
  have h₁ := memLp_lowTimeWeylAction_scaled hHm hh hHh hW
    (hWn.trans (mul_le_mul_of_nonneg_right hC₁' lpNorm_nonneg))
  have h₂ := memLp_lowTimeWeylAction_scaled hHm hh hHh hVadj
    (hVadjn.trans (mul_le_mul_of_nonneg_right hC₂' lpNorm_nonneg))
  exact ⟨hS.symm ▸ h₀.1, hS.symm ▸ h₀.2, hSadj.symm ▸ h₂.1, hSadj.symm ▸ h₂.2,
    hD.symm ▸ h₁.1, hD.symm ▸ h₁.2⟩

/-- At a fixed physical covector the full scaled quotient derivative contains
the scale, numerator, and Bloch-phase contributions. Here `lam'` is the slow
derivative of the elliptic length, with the covector held constant. -/
theorem hasDerivAt_scaled_low_harmonic_quotient
    {H lam β : ℝ → ℝ} {Q : ℝ → ℂ} {a H' lam' : ℝ} {Q' : ℂ}
    {n : ℤ} {j t : ℝ}
    (hH : HasDerivAt H H' a) (hlam : HasDerivAt lam lam' a)
    (hQ : HasDerivAt Q Q' a) (hβ : DifferentiableAt ℝ β (H a * lam a))
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : |2 * β (H a * lam a)| < 1 / 2) :
    let Δ := fun b ↦ (((n : ℝ) + (j - t) * β (H b * lam b) : ℝ) : ℂ)
    HasDerivAt (fun b ↦ (H b : ℂ) * (Q b / Δ b))
      ((H' : ℂ) * (Q a / Δ a) + (H a : ℂ) *
        (Q' * Δ a - Q a * (((j - t) * (deriv β (H a * lam a) *
          (H' * lam a + H a * lam')) : ℝ) : ℂ)) / Δ a ^ 2) a := by
  intro Δ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnΔ : Δ a ≠ 0 := Complex.ofReal_ne_zero.mpr
    (abs_pos.mp ((div_pos (abs_pos.mpr hn') (by norm_num)).trans_le
      (half_abs_int_le_abs_low_denominator hn hj ht hsmall)))
  have hΔ : HasDerivAt Δ
      (((j - t) * (deriv β (H a * lam a) * (H' * lam a + H a * lam')) : ℝ) : ℂ) a :=
    (((hβ.hasDerivAt.comp a (hH.mul hlam)).const_mul (j - t)).const_add (n : ℝ)).ofReal_comp
  have h := hH.ofReal_comp.mul (hQ.div hΔ hnΔ)
  convert h using 1
  simp only [Pi.div_apply]
  ring

/-- Extend a frequency-cutoff profile through the compactified infinite
endpoint. The input profile is identically zero beyond its frequency cutoff. -/
@[expose] noncomputable def lowCompactFrequencyProfile {P E : Type*} [Zero E]
    (f : P × ℝ → E) (x : P × ℝ) : E :=
  if x.2 < 1 then f (x.1, x.2 / (1 - x.2)) else 0

/-- The compact-coordinate profile agrees with the physical frequency profile. -/
theorem lowCompactFrequencyProfile_eval {P E : Type*} [Zero E] (f : P × ℝ → E) (p : P)
    {k : ℝ} (hk : 0 ≤ k) :
    lowCompactFrequencyProfile f (p, k / (1 + k)) = f (p, k) := by
  have h : 0 < 1 + k := by linarith
  have he : k / (1 + k) < 1 := (div_lt_one h).2 (by linarith)
  have huv : k / (1 + k) / (1 - k / (1 + k)) = k := by
    field_simp [h.ne', (sub_pos.mpr he).ne']
    ring
  simp only [lowCompactFrequencyProfile, ite_eq_left he, huv]

/-- A smooth frequency-cutoff profile is smooth on the compact coordinate,
including its infinite endpoint. -/
theorem contDiff_lowCompactFrequencyProfile
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P × ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ p k, R ≤ k → f (p, k) = 0) :
    ContDiff ℝ ∞ (lowCompactFrequencyProfile f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hs : x.2 < 1
  · have hd : ContDiffAt ℝ ∞ (fun y : P × ℝ ↦ y.2 / (1 - y.2)) x :=
      contDiffAt_snd.fun_div (contDiffAt_const.sub contDiffAt_snd) (sub_pos.mpr hs).ne'
    apply (hf.contDiffAt.comp x (contDiffAt_fst.prodMk hd)).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hs)] with z h
    exact ite_eq_left h
  · have h1 : 0 < 1 + R := by linarith
    have hcut : R / (1 + R) < x.2 :=
      ((div_lt_one h1).2 (by linarith)).trans_le (le_of_not_gt hs)
    have hconst : ContDiffAt ℝ ∞ (fun _ : P × ℝ ↦ (0 : E)) x := contDiffAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hcut)] with z h
    by_cases hlt : z.2 < 1
    · have h' : R < z.2 * (1 + R) := (div_lt_iff₀ h1).mp h
      rw [lowCompactFrequencyProfile, ite_eq_left hlt]
      exact hz _ _ ((le_div_iff₀ (sub_pos.mpr hlt)).2 (by linarith only [h']))
    · simp only [lowCompactFrequencyProfile, ite_eq_right hlt]

/-- The full applied slow derivative bound for the physical low harmonic
test with a frequency cutoff. The denominator uses the Bloch phase at
`H(a) * sqrt (1 + ⟪ξ, B(a,y)ξ⟫)`. The uniform constant also bounds the
undifferentiated scaled test. -/
theorem exists_lpNorm_low_harmonic_divided_time_physical
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    {A A' : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℂ} {Q : P × Space × Space × ℝ → ℂ} {β : ℝ → ℝ}
    {n : ℤ} {j t c r R : ℝ}
    (hA : IsCompact A) (hA' : IsCompact A') (hK : IsCompact K)
    (hc : 0 < c) (hEll : ∀ p ∈ A, ∀ y ξ, c * ‖ξ‖ ^ 2 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hβ : ContDiff ℝ ∞ β)
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : ∀ k ≥ 0, |2 * β k| < 1 / 2)
    (hR : 0 ≤ R) (hβR : ∀ k ≥ R, β k = 0)
    (hQR : ∀ p y d k, R ≤ k → Q (p, y, d, k) = 0) :
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ] {H : ℝ → ℝ} {h : ℝ}
      {p p' : ℝ → P} {d : Space → Space} {u : ℝ × Space → ℂ},
      (∀ a, HasDerivAt p (p' a) a) → Measurable p' →
      (∀ a, p a ∈ A) → (∀ a, p' a ∈ A') →
      (∀ a, HasDerivAt H (r * H a) a) → (∀ a, 0 ≤ H a) →
      0 ≤ h → (∀ᵐ a ∂τ, |H a| ≤ h) →
      Measurable d → (∀ ξ, ‖d ξ‖ ≤ 1) → Measurable u → MemLp u 2 (τ.prod volume) →
      let k := fun a y (ξ : Space) ↦ H a * Real.sqrt (1 + ⟪ξ, B (p a, y) ξ⟫_ℝ)
      let q := fun a ↦ lowWeylHarmonicTest n j t
        (fun y ξ ↦ β (k a y ξ))
        (fun y ξ ↦ χ y * Q (p a, y, d ξ, k a y ξ))
      let S := fun a y ξ ↦ (H a : ℂ) • q a y ξ
      let D := fun a y ξ ↦ deriv (fun b ↦ S b y ξ) a
      (∀ a y ξ, HasDerivAt (fun b ↦ S b y ξ) (D a y ξ) a) ∧
      (∀ a {v : Space → ℂ}, Measurable v → (∃ M, ∀ ξ, ‖v ξ‖ ≤ M) → ∀ x,
        HasDerivAt (fun b ↦ lowTimeWeylAction S (fun p ↦ v p.2) (b, x))
          (lowTimeWeylAction D (fun p ↦ v p.2) (a, x)) a) ∧
      (∀ a ξ, ContDiff ℝ 8 (fun y ↦ S a y ξ) ∧ ContDiff ℝ 8 (fun y ↦ D a y ξ)) ∧
      (∀ a ξ, tsupport (fun y ↦ S a y ξ) ⊆ K ∧ tsupport (fun y ↦ D a y ξ) ⊆ K) ∧
      (∀ a ξ m, m ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ m (fun y ↦ S a y ξ) y‖ ≤ |H a| * C ∧
        ‖iteratedFDeriv ℝ m (fun y ↦ D a y ξ) y‖ ≤ |H a| * C) ∧
      MemLp (lowTimeWeylAction S u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction S u) 2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) ∧
      MemLp (lowTimeWeylAction (fun a y ξ ↦ conj (S a y ξ)) u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction (fun a y ξ ↦ conj (S a y ξ)) u)
        2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) ∧
      MemLp (lowTimeWeylAction D u) 2 (τ.prod volume) ∧
      lpNorm (lowTimeWeylAction D u) 2 (τ.prod volume) ≤ (h * C) * lpNorm u 2 (τ.prod volume) := by
  let Qc (x : P × Space × Space × ℝ) :=
    lowCompactFrequencyProfile (fun z : (P × Space × Space) × ℝ ↦
      Q (z.1.1, z.1.2.1, z.1.2.2, z.2)) ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  let βc (s : ℝ) :=
    lowCompactFrequencyProfile (fun z : ℝ × ℝ ↦ β z.2) (0, s)
  have hQc : ContDiff ℝ ∞ Qc := by
    have hf : ContDiff ℝ ∞ (fun z : (P × Space × Space) × ℝ ↦
      Q (z.1.1, z.1.2.1, z.1.2.2, z.2)) := by fun_prop
    exact (contDiff_lowCompactFrequencyProfile hR hf
      (fun z k hk ↦ hQR z.1 z.2.1 z.2.2 k hk)).comp (by fun_prop)
  have hβc : ContDiff ℝ ∞ βc :=
    (contDiff_lowCompactFrequencyProfile hR (hβ.comp contDiff_snd)
      (fun _ k hk ↦ hβR k hk)).comp (contDiff_const.prodMk contDiff_id)
  have hβsmall (s : ℝ) (hs : s ∈ Icc 0 1) : |2 * βc s| < 1 / 2 := by
    by_cases hlt : s < 1
    · simpa only [βc, lowCompactFrequencyProfile, ite_eq_left hlt] using
        hsmall (s / (1 - s)) (div_nonneg hs.1 (sub_pos.mpr hlt).le)
    · simp only [βc, lowCompactFrequencyProfile, ite_eq_right hlt, mul_zero, abs_zero]
      norm_num
  obtain ⟨C, hC, htest⟩ := exists_lpNorm_low_harmonic_divided_time
    (r := r) hA hA' hK hc hEll hB hχ hχK hQc hβc hn hj ht hβsmall
  refine ⟨C, hC, ?_⟩
  intro τ _ H h p p' d u hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁ hu hu₂ k q S D
  have hkk (a : ℝ) (y ξ : Space) : 0 ≤ k a y ξ :=
    mul_nonneg (hH₀ a) (Real.sqrt_nonneg _)
  have hQeq (a : ℝ) (y ξ : Space) :
      Qc (p a, y, d ξ, k a y ξ / (1 + k a y ξ)) = Q (p a, y, d ξ, k a y ξ) :=
    lowCompactFrequencyProfile_eval _ _ (hkk a y ξ)
  have hβeq (a : ℝ) (y ξ : Space) :
      βc (k a y ξ / (1 + k a y ξ)) = β (k a y ξ) :=
    lowCompactFrequencyProfile_eval _ _ (hkk a y ξ)
  have ht := htest (τ := τ) hp hp'm hpA hp'A hH hH₀ hh hHh hd hd₁ hu hu₂
  dsimp only at ht
  simpa only [show ∀ a y ξ, H a * Real.sqrt (1 + ⟪ξ, B (p a, y) ξ⟫_ℝ) = k a y ξ
    from fun _ _ _ ↦ rfl, hQeq, hβeq] using ht

/-- A measurable spatial (L^2)-valued time curve represented by a joint
square-integrable Fourier field has the same temporal and joint (L^2) norms. -/
theorem memLp_low_time_of_joint_fourier_representative
    {τ : Measure ℝ} [SFinite τ] {v : ℝ × Space → ℂ}
    {V : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hv : Measurable v) (hv₂ : MemLp v 2 (τ.prod volume))
    (hV : AEStronglyMeasurable V τ)
    (hrep : ∀ᵐ a ∂τ, (V a : Space → ℂ) =ᵐ[volume] (fun ξ ↦ v (a, ξ))) :
    MemLp V 2 τ ∧ lpNorm V 2 τ = lpNorm v 2 (τ.prod volume) := by
  obtain ⟨_, hg, hgn⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hv hv₂
  have he : (fun a ↦ ‖V a‖) =ᵐ[τ] (fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 volume) := by
    filter_upwards [hrep] with a ha
    rw [Lp.norm_def, ← toReal_eLpNorm, eLpNorm_congr_ae ha, toReal_eLpNorm]
  refine ⟨(memLp_norm_iff hV).mp (hg.ae_eq he.symm), ?_⟩
  rw [← lpNorm_norm hV, ← toReal_eLpNorm, eLpNorm_congr_ae he, toReal_eLpNorm, hgn]

/-- The unit fast harmonic preserves integrability of the pairing of two
joint (L^2) fields. An applied slow derivative bound therefore controls
the integrated coefficient error with the same factor. -/
theorem integrable_low_harmonic_time_error
    {τ : Measure ℝ} [SFinite τ] {D Z : ℝ × Space → ℂ} {W : ℝ → ℂ}
    (hD : MemLp D 2 (τ.prod volume)) (hZ : MemLp Z 2 (τ.prod volume))
    (hW : Measurable W) (hunit : ∀ a, ‖W a‖ = 1) :
    let E := fun p : ℝ × Space ↦ W p.1 * (D p * conj (Z p))
    Integrable E (τ.prod volume) ∧
      ‖∫ p, E p ∂(τ.prod volume)‖ ≤ lpNorm D 2 (τ.prod volume) * lpNorm Z 2 (τ.prod volume) := by
  intro E
  have hZc : MemLp (fun p ↦ conj (Z p)) 2 (τ.prod volume) :=
    hZ.mono (Complex.continuous_conj.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (.of_forall fun p ↦ (Complex.norm_conj (Z p)).le)
  have hbase : Integrable (fun p ↦ D p * conj (Z p)) (τ.prod volume) :=
    hD.integrable_mul (q := 2) hZc
  have hnorm (p : ℝ × Space) : ‖E p‖ = ‖D p‖ * ‖Z p‖ := by
    simp only [E, norm_mul, Complex.norm_conj, hunit, one_mul]
  refine ⟨hbase.mono ((hW.comp measurable_fst).aestronglyMeasurable.mul hbase.aestronglyMeasurable)
    (.of_forall fun p ↦ by rw [hnorm, norm_mul, Complex.norm_conj]), ?_⟩
  have h := norm_integral_le_integral_norm (μ := τ.prod (volume : Measure Space)) E
  simp_rw [hnorm] at h
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hD₂ : MemLp D (ENNReal.ofReal 2) (τ.prod volume) := he.symm ▸ hD
  have hZ₂ : MemLp Z (ENNReal.ofReal 2) (τ.prod volume) := he.symm ▸ hZ
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hD₂ hZ₂
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hD.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hZ.aestronglyMeasurable]
  exact h.trans (by simpa only [ENNReal.toReal_ofNat, one_div] using hh)

/-- The prelimit scale has logarithmic rate `-δ` and is bounded by its
initial value on nonnegative times. -/
theorem hasDerivAt_low_scale_and_bound {h δ a : ℝ} (hh : 0 ≤ h)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    HasDerivAt (fun b ↦ h * Real.exp (-δ * b)) ((-δ) * (h * Real.exp (-δ * a))) a ∧
      |h * Real.exp (-δ * a)| ≤ h := by
  constructor
  · have hd : HasDerivAt (fun b : ℝ ↦ -δ * b) (-δ) a := by
      simpa only [id, mul_one] using (hasDerivAt_id a).const_mul (-δ)
    simpa only [mul_left_comm, mul_comm] using hd.exp.const_mul h
  · have he : Real.exp (-δ * a) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hδ) ha)
    rw [abs_of_nonneg (mul_nonneg hh (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hh he

/-- For the smooth diagonal fields the principal test expression is in joint
(L^2). An order-zero test preserves the one spatial derivative needed by the
order-one generators, and it also acts on their unweighted outputs. -/
theorem memLp_low_harmonic_principal_of_one_spatial_derivative
    {τ : Measure ℝ} [SFinite τ] {μ μj μt : Measure Space}
    [SFinite μ] [SFinite μj] [SFinite μt]
    {q pj pt : ℝ × Space × Space → ℂ} {Y : ℝ × Space → ℂ}
    {A Bj Bt : Space → ℝ} {H : ℝ → ℝ} {h : ℝ} (n : ℤ)
    (hq : Measurable q) (hpj : Measurable pj) (hpt : Measurable pt)
    (hY : Measurable Y) (hY₀ : MemLp Y 2 (τ.prod volume))
    (hY₁ : MemLp (spatialFourierWeight 1 Y) 2 (τ.prod volume))
    (hH : Measurable H) (hHh : ∀ᵐ a ∂τ, |H a| ≤ h)
    (hA : ∀ᵐ a ∂τ, ∀ᵐ z ∂μ, ∀ ξ, ‖q (a, z, ξ)‖ ≤ A z)
    (hBj : ∀ᵐ a ∂τ, ∀ᵐ z ∂μj, ∀ ξ, ‖pj (a, z, ξ)‖ ≤ Bj z * japaneseBracket ξ)
    (hBt : ∀ᵐ a ∂τ, ∀ᵐ z ∂μt, ∀ ξ, ‖pt (a, z, ξ)‖ ≤ Bt z * japaneseBracket ξ)
    (hA₀ : Integrable A μ) (hA₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) μ)
    (hBj₁ : Integrable (fun z ↦ Bj z * (2 * japaneseBracket z)) μj)
    (hBt₁ : Integrable (fun z ↦ Bt z * (2 * japaneseBracket z)) μt) :
    let Q := timeWeylShiftIntegral μ q
    let Pj := timeWeylShiftIntegral μj pj
    let Pt := timeWeylShiftIntegral μt pt
    MemLp (fun a ↦ (n : ℂ) • Q Y a + (H a.1 : ℂ) • (Pt (Q Y) a - Q (Pj Y) a))
      2 (τ.prod volume) := by
  intro Q Pj Pt
  have q₀ {u : ℝ × Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) :
      MemLp (Q u) 2 (τ.prod volume) := by
    have hdom : ∀ᵐ a ∂τ, ∀ᵐ z ∂μ, ∀ ξ, ‖q (a, z, ξ)‖ ≤ A z * japaneseBracket ξ ^ (0 : ℝ) :=
      by simpa only [Real.rpow_zero, mul_one] using hA
    have hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^
        (|(0 : ℝ) - 0| + |(0 : ℝ)|)) μ := by simpa using hA₀
    have hu' : MemLp (spatialFourierWeight 0 u) 2 (τ.prod volume) :=
      by simpa only [spatialFourierWeight_zero] using hu₂
    simpa only [sub_self, spatialFourierWeight_zero] using
      (memLp_timeWeylShiftIntegral 0 0 hq hu hdom hm
        (le_max_right _ 0) (le_max_left _ 0) hu').1
  have hq₁ : MemLp (spatialFourierWeight 1 (Q Y)) 2 (τ.prod volume) := by
    have hA' : ∀ᵐ a ∂τ, ∀ᵐ z ∂μ, ∀ ξ, ‖q (a, z, ξ)‖ ≤ A z * japaneseBracket ξ ^ (0 : ℝ) :=
      by simpa only [Real.rpow_zero, mul_one] using hA
    have hm : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^
        (|(1 : ℝ) - 0| + |(0 : ℝ)|)) μ := by simpa using hA₁
    simpa only [sub_zero] using (memLp_timeWeylShiftIntegral 1 0 hq hY hA' hm
      (le_max_right _ 0) (le_max_left _ 0) hY₁).1
  have order₁ {ν : Measure Space} [SFinite ν] {p : ℝ × Space × Space → ℂ}
      {B : Space → ℝ} (hp : Measurable p)
      (hb : ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖p (a, z, ξ)‖ ≤ B z * japaneseBracket ξ)
      (hB : Integrable (fun z ↦ B z * (2 * japaneseBracket z)) ν)
      {u : ℝ × Space → ℂ} (hu : Measurable u)
      (hu₁ : MemLp (spatialFourierWeight 1 u) 2 (τ.prod volume)) :
      MemLp (timeWeylShiftIntegral ν p u) 2 (τ.prod volume) := by
    have hd : ∀ᵐ a ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖p (a, z, ξ)‖ ≤ B z * japaneseBracket ξ ^ (1 : ℝ) :=
      by simpa only [Real.rpow_one] using hb
    have hm : Integrable (fun z ↦ B z * (2 * japaneseBracket z) ^
        (|(1 : ℝ) - 1| + |(1 : ℝ)|)) ν := by simpa using hB
    simpa only [sub_self, spatialFourierWeight_zero] using
      (memLp_timeWeylShiftIntegral 1 1 hp hu hd hm
        (le_max_right _ 0) (le_max_left _ 0) hu₁).1
  have hleft := order₁ hpt hBt hBt₁ (measurable_timeWeylShiftIntegral hq hY) hq₁
  have hright := q₀ (measurable_timeWeylShiftIntegral hpj hY) (order₁ hpj hBj hBj₁ hY hY₁)
  have hHm : MemLp (fun a : ℝ × Space ↦ (H a.1 : ℂ)) ⊤ (τ.prod volume) := by
    apply memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (hH.comp measurable_fst)).aestronglyMeasurable h
    exact (Measure.quasiMeasurePreserving_fst.ae hHh).mono fun a ha ↦ by
      simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using ha
  exact ((q₀ hY hY₀).const_smul (n : ℂ)).add (hHm.smul (hleft.sub hright))

end NLW
