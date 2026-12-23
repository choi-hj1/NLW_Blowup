module

public import NLW.Scalar.JoinMixedSpectral
public import NLW.Scalar.JoinSpatialSpectral

import NLW.Scalar.TerminalCoefficient
import Mathlib.Tactic.Ring

/-! # Compact tests for the full scalar join commutator

The physical input has spatial order zero and its weak time derivative has
spatial order minus one. The pairing uses the sum of the main and truncation
profiles before the outer spatial cutoff.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "dx" => (volume : Measure Space)
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "bw[" s "]" => (fun x : Space => ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))
local notation "L[" h "," δ "]" => (fun a => Real.log (sourceScheduleScale h δ a)⁻¹)

private theorem full_bessel_continuous (s : ℤ) : Continuous bw[s] := by
  apply Complex.continuous_ofReal.comp
  simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (s : ℝ)

private theorem full_memLp_bounded_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p v : α → ℂ} (hv : MemLp v 2 μ) (hp : AEStronglyMeasurable p μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ z ∂μ, ‖p z‖ ≤ C) :
    MemLp (fun z => p z * v z) 2 μ := by
  refine ((hv.const_mul (C : ℂ)).norm).mono' (hp.mul hv.aestronglyMeasurable) ?_
  filter_upwards [hbound] with z hz
  simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hC] using mul_le_mul_of_nonneg_right hz (norm_nonneg (v z))

private theorem full_pair_integrable {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    (s : ℤ) {v : ST → ℂ} (hv : MemLp (fun z => bw[s] z.2 * v z) 2 (ν.prod dx))
    (f : Tests) : Integrable (fun z => joinSpacetimeFourierTest f z * v z) (ν.prod dx) := by
  refine ((memLp_joinSpacetimeFourierTest (-s) f).integrable_mul hv).congr (.of_forall fun z => ?_)
  change (bw[-s] z.2 * joinSpacetimeFourierTest f z) * (bw[s] z.2 * v z) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos _).ne',
    neg_add_cancel, zpow_zero, Complex.ofReal_one, one_mul]

private theorem full_field_pair {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {w W : ST → ℂ} {v : ℝ → L²}
    (hw : MemLp w 2 (ν.prod dx)) (hW : MemLp W 2 (ν.prod dx))
    (hv : ∀ᵐ t ∂ν, v t =ᵐ[dx] fun x => w (t, x))
    (hF : ∀ᵐ t ∂ν, (𝓕 (v t) : L²) =ᵐ[dx] fun x => W (t, x)) (f : Tests) :
    (∫ z, w z * f.val z ∂(ν.prod dx)) =
      ∫ z, joinSpacetimeFourierTest f z * W z ∂(ν.prod dx) := by
  have hf : MemLp f.val 2 (ν.prod dx) :=
    f.property.1.continuous.memLp_of_hasCompactSupport f.property.2
  have hi : Integrable (fun z => w z * f.val z) (ν.prod dx) := hw.integrable_mul hf
  rw [integral_prod _ hi, integral_prod _
    (full_pair_integrable 0 (by simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hW) f)]
  apply integral_congr_ae
  filter_upwards [hv, hF] with t ht hFt
  let p := joinSpatialTestSlice f t
  have he : (𝓕⁻ ((𝓕 (v t) : L²) : 𝓢'(Space, ℂ))) = (v t : 𝓢'(Space, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourierInv_fourier_eq]
  have hp := congrArg (fun u : 𝓢'(Space, ℂ) => u p) he
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hp
  calc
    (∫ x, w (t, x) * f.val (t, x)) = ∫ x, p x • v t x := by
      exact integral_congr_ae (ht.mono fun x hx => by
        change w (t, x) * p x = p x • v t x
        rw [smul_eq_mul, hx, mul_comm])
    _ = ∫ x, (𝓕⁻ p : S) x • (𝓕 (v t) : L²) x := hp.symm
    _ = _ := integral_congr_ae (hFt.mono fun x hx => by
      change (𝓕⁻ p : S) x • (𝓕 (v t) : L²) x = (𝓕⁻ p : S) x * W (t, x)
      rw [smul_eq_mul, hx])

private theorem full_velocity_pair {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
    {G : ST → ℂ} {g : ℝ → L²} (hG : MemLp G 2 (ν.prod dx))
    (hg : ∀ᵐ t ∂ν, g t =ᵐ[dx] fun x => G (t, x)) (f : Tests) :
    (∫ t, physicalHnegOneSlice (g t) (joinSpatialTestSlice f t) ∂ν) =
      ∫ z, joinSpacetimeFourierTest f z * ((japaneseBracket z.2 : ℂ) * G z) ∂(ν.prod dx) := by
  have hweight (x : Space) : bw[-1] x * (japaneseBracket x : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, zpow_neg_one, inv_mul_cancel₀ (japaneseBracket_pos _).ne',
      Complex.ofReal_one]
  have hV : MemLp (fun z => bw[-1] z.2 * ((japaneseBracket z.2 : ℂ) * G z)) 2 (ν.prod dx) := by
    simpa only [← mul_assoc, hweight, one_mul] using hG
  rw [integral_prod _ (full_pair_integrable (-1) hV f)]
  apply integral_congr_ae
  filter_upwards [hg] with t ht
  have hreal : Function.HasTemperateGrowth (fun x : Space => japaneseBracket x) := by
    simp_rw [japaneseBracket, Real.sqrt_eq_rpow]
    fun_prop
  have hcomplex : (fun x : Space => (japaneseBracket x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hreal
  rw [physicalHnegOneSlice, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (ht.mono fun x hx => by
    dsimp only at hx ⊢
    rw [SchwartzMap.smulLeftCLM_apply_apply hcomplex, hx, smul_eq_mul, smul_eq_mul]
    change ((japaneseBracket x : ℂ) * joinSpacetimeFourierTest f (t, x)) * G (t, x) = _
    ac_rfl)

private theorem full_bracket_time_support (A : JoinDifferentialOperator)
    (k : CompactTimeKernel Space) {T : Set ℝ} (hT : IsClosed T)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T)
    {r : ℝ} (hk : ∀ t, tsupport (fun x => k.toFun (t, x)) ⊆ Metric.closedBall 0 r) :
    Prod.fst '' tsupport (A.bracketOnTests k f : ST → ℂ) ⊆ T := by
  let S₀ := Prod.snd '' tsupport (f : ST → ℂ)
  have hS : IsCompact S₀ := f.property.2.image continuous_snd
  have hfs : tsupport (f : ST → ℂ) ⊆ T ×ˢ S₀ :=
    fun z hz => ⟨hf ⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  rw [JoinDifferentialOperator.bracketOnTests_eq_joinCommutatorTest]
  rintro t ⟨z, hz, rfl⟩
  exact (A.tsupport_joinCommutatorTest_subset hT hS hk hfs hz).1

private theorem full_memLp_symbolDt {h δ : ℝ} (hh : 0 < h) {T : Set ℝ}
    (hT : MeasurableSet T) (hlate : ∀ t ∈ T, 1 < L[h, δ] t)
    {W : ST → ℂ} (hW : MemLp W 2 ((volume.restrict T).prod dx)) :
    MemLp (fun z => (joinSymbolDt h δ z : ℂ) * W z) 2 ((volume.restrict T).prod dx) := by
  let l (z : ST) := L[h, δ] z.1
  let u (z : ST) := Real.log (japaneseBracket z.2)
  have hscale : Continuous (sourceScheduleScale h δ) := by
    unfold sourceScheduleScale
    fun_prop
  have hl : Measurable l := (hscale.measurable.comp measurable_fst).inv.log
  have hu : Measurable u :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).log
  have ht := Measure.quasiMeasurePreserving_fst (μ := volume.restrict T) (ν := dx) |>.ae
    (ae_restrict_mem hT)
  have hm : AEStronglyMeasurable (fun z : ST => (joinSymbolDt h δ z : ℂ))
      ((volume.restrict T).prod dx) := by
    apply (Complex.continuous_ofReal.measurable.comp (((measurable_deriv joinCutoff).comp
      ((hu.div hl).sub_const 4)).mul ((hu.mul_const δ).neg.div (hl.pow_const 2)))).aestronglyMeasurable.congr
    filter_upwards [ht] with z hz
    rw [joinSymbolDt_eq hh (zero_lt_one.trans (hlate z.1 hz)).ne']
    rfl
  obtain ⟨C, hC, hb⟩ := exists_joinSymbol_time_derivative_bounds δ
  apply full_memLp_bounded_mul hW hm hC
  filter_upwards [ht] with z hz
  rw [Complex.norm_real]
  exact ((hb h hh z (hlate z.1 hz).le).1).trans (div_le_self hC (hlate z.1 hz).le)

private theorem full_memLp_lowSymbolDt {h δ : ℝ} (hh : 0 < h) (ρ : S)
    (hρ : HasCompactSupport (ρ : Space → ℂ)) {T : Set ℝ} (hT : IsCompact T)
    (hlate : ∀ t ∈ T, 1 < L[h, δ] t)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : T ⊆ interior {t | χ t = 1})
    {W : ST → ℂ} (hW : MemLp W 2 ((volume.restrict T).prod dx)) :
    MemLp (fun z => joinLowSymbolDt ρ h δ z * W z) 2 ((volume.restrict T).prod dx) := by
  let k := (localizedJoinKernel ρ hρ hh hχ hχs).dt
  let m (z : ST) := 𝓕 (fun x => k.toFun (z.1, x)) z.2
  have ht := Measure.quasiMeasurePreserving_fst (μ := volume.restrict T) (ν := dx) |>.ae
    (ae_restrict_mem hT.isClosed.measurableSet)
  have he : m =ᵐ[(volume.restrict T).prod dx] joinLowSymbolDt ρ h δ := by
    filter_upwards [ht] with z hz
    exact (fourier_localizedJoinKernel_first_jet ρ hρ hh hχ hχs (hlate z.1 hz)
      (mem_interior_iff_mem_nhds.mp (hone hz)) z.2).2
  have hm : Measurable m :=
    measurable_fourier_spatial_slices (u := fun t x => k.toFun (t, x))
      k.contDiff.continuous.measurable
  obtain ⟨D, hD, hb⟩ := exists_joinSymbol_time_derivative_bounds δ
  let q : S := 𝓕 ρ
  apply full_memLp_bounded_mul hW (hm.aestronglyMeasurable.congr he)
    (C := (∫ x : Space, ‖q x‖) * D)
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hD)
  filter_upwards [ht] with z hz
  rw [joinLowSymbolDt_eq_complexConvolution ρ hh z (hlate z.1 hz), complexConvolution]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (q.integrable.norm.mul_const D)
  exact ae_of_all _ fun x => by
    dsimp only
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      ((hb h hh (z.1, z.2 - x) (hlate z.1 hz).le).1.trans (div_le_self hD (hlate z.1 hz).le))
      (norm_nonneg _)

private theorem full_t1_symbol_bound (i : I₁) (x : Space) :
    ‖joinT1Symbol i x‖ ≤ japaneseBracket x ^ (joinT1Monomial i).order := by
  cases i with
  | none => simp [joinT1Symbol, joinT1Monomial, JoinSpatialMonomial.order]
  | some i =>
    change ‖joinTransportSymbol (some i) x‖ ≤ japaneseBracket x ^ 1
    simpa only [pow_one] using norm_joinTransportSymbol_le (some i) x

local notation "P[" b "," c "," i "," V "]" =>
  temporalFourierProduct (fun t => (b i t : ℂ)) (c i) (fun z : ST => joinT1Symbol i (Prod.snd z)) V

private theorem full_transport_slot {ν : Measure ℝ} [SFinite ν]
    (i : I₁) (b : I₁ → ℝ → ℝ) (a : ℝ → S) {c : I₁ → ST → ℂ}
    (ha : ∀ t x, a t x = c i (t, x))
    (hc : AEStronglyMeasurable (c i) (ν.prod dx))
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : AEStronglyMeasurable (b i) ν) (hb₀ : ∀ᵐ t ∂ν, ‖b i t‖ ≤ B)
    (hm : ∀ᵐ t ∂ν, backwardBesselMoment (-((joinT1Monomial i).order : ℤ)) (a t) ≤ M)
    {V : ST → ℂ} (hV : MemLp V 2 (ν.prod dx)) :
    (∀ᵐ z ∂(ν.prod dx), Integrable (fun x =>
      c i (z.1, x) * (joinT1Symbol i (z.2 - x) * V (z.1, z.2 - x)))) ∧
    MemLp (fun z => bw[-((joinT1Monomial i).order : ℤ)] z.2 * P[b,c,i,V] z)
      2 (ν.prod dx) := by
  let s : ℤ := -((joinT1Monomial i).order : ℤ)
  let p (z : ST) := joinT1Symbol i z.2
  let u (z : ST) := p z * V z
  have hp : Continuous p := by
    cases i with
    | none => exact continuous_const
    | some j =>
      change Continuous (fun z : ST => Complex.I * (z.2 j : ℂ))
      have hj : Continuous (fun z : ST => (z.2 j : ℝ)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd
      exact continuous_const.mul (Complex.continuous_ofReal.comp hj)
  have hs (z : ST) : ‖bw[s] z.2 * p z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos _) _).le]
    dsimp only [s]
    rw [zpow_neg, zpow_natCast]
    exact (inv_mul_le_one₀ (pow_pos (japaneseBracket_pos _) _)).2 (full_t1_symbol_bound i z.2)
  have hu : MemLp (fun z => bw[s] z.2 * u z) 2 (ν.prod dx) := by
    simpa only [u, Pi.mul_apply, Function.comp_apply, mul_assoc] using full_memLp_bounded_mul hV
      (((full_bessel_continuous s).comp continuous_snd).mul hp).aestronglyMeasurable
      zero_le_one (ae_of_all _ hs)
  let F (z : ST) := complexConvolution (a z.1) (fun x => u (z.1, x)) z.2
  have hac : AEStronglyMeasurable (fun z : ST => a z.1 z.2) (ν.prod dx) :=
    hc.congr (ae_of_all _ fun z => (ha z.1 z.2).symm)
  have hum := hp.aestronglyMeasurable.mul hV.aestronglyMeasurable
  have hCalc (t : ℝ) (ht : MemLp (fun x => bw[s] x * u (t, x)) 2 dx) :=
    memLp_backwardBesselProductFourier s (a t).continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s (a t)) ht
  have hconv : MemLp (fun z => bw[s] z.2 * F z) 2 (ν.prod dx) := by
    apply (spacetime_memLp_two_of_slice_bound (C := 2 ^ s.natAbs * M)
      (mul_nonneg (pow_nonneg zero_le_two _) hM) hu
      (((full_bessel_continuous s).comp continuous_snd).aestronglyMeasurable.mul
        (aestronglyMeasurable_temporal_convolution hac hum)) ?_).1
    filter_upwards [hm] with t ht htu
    have he (x : Space) :
        backwardBesselProductFourier s (a t) (fun y => bw[s] y * u (t, y)) x =
          bw[s] x * F (t, x) :=
      backwardBesselProductFourier_weighted s (a t) (fun y => u (t, y)) x
    obtain ⟨_, hmLp, hnorm⟩ := hCalc t htu
    rw [funext he] at hmLp hnorm
    exact ⟨hmLp, hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (pow_nonneg zero_le_two _)) lpNorm_nonneg)⟩
  have hi : ∀ᵐ z ∂(ν.prod dx), Integrable (fun x => a z.1 x * u (z.1, z.2 - x)) := by
    apply ae_integrable_temporal_convolution hac hum
    have hsq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
    filter_upwards [hsq.prod_right_ae, hu.aestronglyMeasurable.prodMk_left] with t hsqₜ hmeas
    have ht := (memLp_two_iff_integrable_sq_norm hmeas).2 hsqₜ
    filter_upwards [(hCalc t ht).1] with x hx
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (zpow_pos (japaneseBracket_pos x) s).ne')) _).1
    refine hx.congr (.of_forall fun y => ?_)
    have hb : ((japaneseBracket x ^ s / japaneseBracket (x - y) ^ s : ℝ) : ℂ) *
        bw[s] (x - y) = bw[s] x := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (zpow_pos (japaneseBracket_pos (x - y)) s).ne']
    change a t y * _ * (bw[s] (x - y) * u (t, x - y)) =
      bw[s] x * (a t y * u (t, x - y))
    rw [mul_assoc (a t y), ← mul_assoc (_ : ℂ) (bw[s] (x - y)), hb]
    ac_rfl
  have hdiag : MemLp (fun z => (b i z.1 : ℂ) * (bw[s] z.2 * u z)) 2 (ν.prod dx) := by
    apply full_memLp_bounded_mul hu
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hb).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst) hB
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb₀] with z hz
    simpa only [Function.comp_apply, Complex.norm_real] using hz
  refine ⟨hi.mono fun z hz => by simpa only [ha, u, p] using hz, ?_⟩
  refine MemLp.ae_eq (.of_forall fun z => ?_) (hdiag.add hconv)
  have hac' : (a z.1 : Space → ℂ) = fun x => c i (z.1, x) := funext (ha z.1)
  simp only [Pi.add_apply, temporalFourierProduct, F, u, p, hac', mul_add, s]
  ring

private theorem full_transport_product_add {b : I₁ → ℝ → ℝ} {c : I₁ → ST → ℂ}
    {V₁ V₂ : ST → ℂ} (i : I₁) (z : ST)
    (h₁ : Integrable (fun x => c i (z.1, x) * (joinT1Symbol i (z.2 - x) * V₁ (z.1, z.2 - x))))
    (h₂ : Integrable (fun x => c i (z.1, x) * (joinT1Symbol i (z.2 - x) * V₂ (z.1, z.2 - x)))) :
    P[b,c,i,V₁ + V₂] z = P[b,c,i,V₁] z + P[b,c,i,V₂] z := by
  simp only [temporalFourierProduct, complexConvolution, Pi.add_apply, mul_add,
    integral_add h₁ h₂]
  ring

/-- The full pre-cutoff profile splits into the two actual multiplier jets,
the transport of the first jet, and the two spatial bracket sums. The
transport identity applies at every output frequency where its two shift
sections are integrable. -/
theorem join_main_add_truncation_eq {h δ : ℝ} (hh : 0 < h) (ρ : S)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b : I₁ → ℝ → ℝ)
    (W V : ST → ℂ) (z : ST) (hz : 1 < L[h, δ] z.1)
    (hmain : ∀ i, Integrable (fun x => c₁ i (z.1, x) *
      (joinT1Symbol i (z.2 - x) * ((joinSymbolDt h δ (z.1, z.2 - x) : ℂ) * W (z.1, z.2 - x)))))
    (herr : ∀ i, Integrable (fun x => c₁ i (z.1, x) *
      (joinT1Symbol i (z.2 - x) *
        (deriv (fun t => joinError ρ h δ t (z.2 - x)) z.1 * W (z.1, z.2 - x))))) :
    (joinMainCommutator h δ c₁ c₂ (fun i t => (b i t : ℂ)) W V +
      joinTruncationCommutator ρ h δ c₁ c₂ b W V) z =
      2 * (joinLowSymbolDt ρ h δ z * V z) + joinLowSymbolDtt ρ h δ z * W z +
      (∑ i, P[b,c₁,i,(fun q => joinLowSymbolDt ρ h δ q * W q)] z) +
      (joinT1T2Bracket h δ c₁ c₂ V W z + joinTruncationSpatialTerms ρ h δ c₁ c₂ V W z) := by
  let p (q : ST) := (joinSymbolDt h δ q : ℂ) * W q
  let e (q : ST) := deriv (fun t => joinError ρ h δ t q.2) q.1 * W q
  let C (i : I₁) (x : Space) := c₁ i (z.1, x) * (joinT1Symbol i (z.2 - x) * p (z.1, z.2 - x))
  have hC (x : Space) :
      joinMainTransportSymbol c₁ (z.1, x) (z.2 - x) *
        (joinSymbolDt h δ (z.1, z.2 - x) • W (z.1, z.2 - x)) = ∑ i, C i x := by
    simp only [Fintype.sum_option, C, p, joinMainTransportSymbol, joinT1Symbol, Option.elim_none,
      one_mul, Complex.real_smul, add_mul, Finset.sum_mul, mul_assoc]
  have hi : Integrable (fun x => joinMainTransportSymbol c₁ (z.1, x) (z.2 - x) *
      (joinSymbolDt h δ (z.1, z.2 - x) • W (z.1, z.2 - x))) := by
    simp_rw [hC]
    exact integrable_finsetSum _ fun i _ => hmain i
  have hdiag :
      joinMainTransportSymbol (fun i q => (b i q.1 : ℂ)) z z.2 *
        (joinSymbolDt h δ z • W z) = ∑ i, (b i z.1 : ℂ) * (joinT1Symbol i z.2 * p z) := by
    simp only [Fintype.sum_option, joinMainTransportSymbol, Complex.real_smul, p, joinT1Symbol,
      Option.elim_none, one_mul, add_mul, Finset.sum_mul, mul_assoc]
  have ht :
      ((∫ x, joinMainTransportSymbol c₁ (z.1, x) (z.2 - x) *
        (joinSymbolDt h δ (z.1, z.2 - x) • W (z.1, z.2 - x))) +
        joinMainTransportSymbol (fun i q => (b i q.1 : ℂ)) z z.2 *
          (joinSymbolDt h δ z • W z)) = ∑ i, P[b,c₁,i,p] z := by
    simp_rw [hC]
    rw [integral_finsetSum _ (fun i _ => hmain i), hdiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _
  have he (i : I₁) :
      joinTruncationTransport (fun q => deriv (fun t => joinError ρ h δ t q.2) q.1)
        (b i) (c₁ i) (joinTransportSymbol i) W z = P[b,c₁,i,e] z := by
    simp only [joinTruncationTransport, temporalFourierProduct, e]
    have hr : joinTransportSymbol i = joinT1Symbol i := rfl
    simp only [hr, mul_left_comm]
  have hp : (fun q => joinLowSymbolDt ρ h δ q * W q) = p + e := by
    funext q
    exact add_mul _ _ _
  have hsplit :
      (∑ i, P[b,c₁,i,(fun q => joinLowSymbolDt ρ h δ q * W q)] z) =
        (∑ i, P[b,c₁,i,p] z) + ∑ i, P[b,c₁,i,e] z := by
    rw [hp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => full_transport_product_add i z (hmain i) (herr i)
  rw [hsplit, joinMainCommutator, Pi.add_apply, Pi.add_apply, joinMainTimeTerms_apply_of_integrable
    h δ c₁ (fun i t => (b i t : ℂ)) W V z hi, ht]
  simp only [joinTruncationCommutator, Pi.add_apply, Finset.sum_apply, he, joinLowSymbolDtt_eq ρ hh hz,
    joinLowSymbolDt, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change _ + (_ + (∑ i, P[b,c₁,i,e] z) + joinTruncationSpatialTerms ρ h δ c₁ c₂ V W z) = _
  ring

private theorem full_transport_product_normalize (i : I₁) (A : I₁ → ℝ → TemporalCoefficientSlice)
    (b : I₁ → ℝ → ℝ) {T : Set ℝ}
    (hb : ∀ t ∈ T, joinCyclesCoefficient (joinT1Monomial i).order (A i t).constant = (b i t : ℂ))
    (V : ST → ℂ) (z : ST) (hz : z.1 ∈ T) :
    temporalFourierProduct (fun t => (A i t).constant) (fun q => (A i q.1).profile q.2)
      (fun q => (joinT1Monomial i).cyclesSymbol q.2) V z =
      P[b,(fun j q => (A j q.1).joinDensity (joinT1Monomial j) q.2),i,V] z := by
  simp only [temporalFourierProduct, complexConvolution, JoinSpatialMonomial.cyclesSymbol,
    joinT1Monomial_symbol, TemporalCoefficientSlice.joinDensity]
  rw [← hb z.1 hz]
  simp only [joinCyclesCoefficient, Complex.real_smul]
  congr 1
  · ring
  · exact integral_congr_ae (ae_of_all _ fun x => by ring)

private theorem full_transport_test {T : Set ℝ} (hT : IsCompact T)
    (A : I₁ → ℝ → TemporalCoefficientSlice) (b : I₁ → ℝ → ℝ)
    {β : I₁ → ST → ℂ} (hs : ∀ i, ContDiff ℝ ∞ (β i))
    (hphys : ∀ i t, t ∈ T → ∀ x, β i (t, x) = (A i t).physical x)
    (hb : ∀ i t, t ∈ T → joinCyclesCoefficient (joinT1Monomial i).order (A i t).constant = (b i t : ℂ))
    {V : ST → ℂ} (hV : MemLp V 2 ((volume.restrict T).prod dx))
    (f : Tests) :
    let μ := (volume.restrict T).prod dx
    let c : I₁ → ST → ℂ := fun i z => (A i z.1).joinDensity (joinT1Monomial i) z.2
    let F (z : ST) := ∑ i, P[b,c,i,V] z
    (∀ i, MemLp (fun z => bw[-((joinT1Monomial i).order : ℤ)] z.2 * P[b,c,i,V] z) 2 μ) →
    Integrable (fun z => joinSpacetimeFourierTest f z * F z) μ ∧
    (∫ z, V z * joinMixedFourierTest
      ((joinSpatialTableOperator Finset.univ joinT1Monomial hs).transpose.onTests f) z ∂μ) =
      ∫ z, joinSpacetimeFourierTest f z * F z ∂μ := by
  intro μ c F hF
  let P (i : I₁) := ((joinT1Monomial i).coefficientOperator (hs i)).transpose.onTests f
  have ha (i : I₁) : temporalFourierProduct (fun t => (A i t).constant)
      (fun q => (A i q.1).profile q.2) (fun q => (joinT1Monomial i).cyclesSymbol q.2) V =ᵐ[μ]
      P[b,c,i,V] :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hT.isClosed.measurableSet)).mono
      fun z hz => full_transport_product_normalize i A b (hb i) V z hz
  have hterm (i : I₁) :
      Integrable (fun z => V z * joinMixedFourierTest (P i) z) μ ∧
      (∫ z, V z * joinMixedFourierTest (P i) z ∂μ) =
        ∫ z, joinSpacetimeFourierTest f z * P[b,c,i,V] z ∂μ := by
    have hi : MemLp (fun z =>
        (japaneseBracket z.2 ^ (-((joinT1Monomial i).order : ℤ)) : ℝ) •
          temporalFourierProduct (fun t => (A i t).constant) (fun q => (A i q.1).profile q.2)
            (fun q => (joinT1Monomial i).cyclesSymbol q.2) V z) 2 μ := by
      simp only [Complex.real_smul]
      exact MemLp.ae_eq ((ha i).mono fun z hz => congrArg (fun x => bw[-((joinT1Monomial i).order : ℤ)] z.2 * x)
        hz.symm) (hF i)
    have hp := joinMixedFourierTest_coefficientOperator (joinT1Monomial i)
      (fun t => (A i t).constant) (fun t => (A i t).profile) (hs i)
      ((ae_restrict_mem hT.isClosed.measurableSet).mono fun t ht => hphys i t ht) hV f hi
    refine ⟨?_, hp.2.trans (integral_congr_ae ((ha i).mono fun z hz => ?_))⟩
    · have hzero : MemLp (fun z => bw[0] z.2 * V z) 2 μ := by
        simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hV
      exact (full_pair_integrable 0 hzero (P i)).congr
        (ae_of_all _ fun z => mul_comm _ _)
    · change _ * joinSpacetimeFourierTest f z = _
      rw [hz, mul_comm]
  have hP : (joinSpatialTableOperator Finset.univ joinT1Monomial hs).transpose.onTests f = ∑ i, P i := by
    simp only [joinSpatialTableOperator, joinSpatialOperator_transpose_onTests, List.map_map,
      Function.comp_apply, ← JoinSpatialMonomial.coefficientOperator_transpose_onTests,
      Finset.sum_map_toList, P]
  have hsum (z : ST) :
      joinMixedFourierTest (∑ i, P i) z = ∑ i, joinMixedFourierTest (P i) z := by
    have he : joinSpatialTestSlice (∑ i, P i) z.1 = ∑ i, joinSpatialTestSlice (P i) z.1 := by
      ext x
      simp only [joinSpatialTestSlice_apply, Submodule.coe_sum, Finset.sum_apply, _root_.sum_apply]
    simp only [joinMixedFourierTest, he, FourierTransform.fourierInv_sum, _root_.sum_apply]
  have hright (i : I₁) :
      Integrable (fun z => joinSpacetimeFourierTest f z * P[b,c,i,V] z) μ :=
    full_pair_integrable _ (hF i) f
  dsimp only [F]
  simp_rw [hP, hsum, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hright i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hterm i).1),
    integral_finsetSum _ (fun i _ => hright i)]
  exact Finset.sum_congr rfl fun i _ => (hterm i).2

section TemporalTables

variable (b : ℝ) (B Bt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)

local notation "A₁" => (fun i t => temporalT1Coefficients b (fun j => B j t) i)
local notation "A₂" => (fun i t => temporalT2Coefficients b (fun j => B j t) (fun j => Bt j t)
  (fun j k => D j k t) (Q t) (joinT2TemporalIndex i))

/-- The weak scalar commutator of the actual kernel-localized join pairs with
the entire main plus truncation profile in the spatial Fourier variables.
The velocity coordinate (G) is the order-minus-one chart of the weak
time derivative. The exterior constants are in the cycles normalization
of the pre-cutoff input to the full comparison. -/
theorem joinScalarOperator_full_spectral {h δ : ℝ} (hh : 0 < h)
    (ρ : S) (hρ : HasCompactSupport (ρ : Space → ℂ))
    {T : Set ℝ} (hT : IsCompact T) (hlate : ∀ t ∈ T, 1 < L[h, δ] t)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ joinAdmissibleTimes h δ)
    (hone : T ⊆ interior {t | χ t = 1})
    {β₁ : I₁ → ST → ℂ} {β₂ : I₂ → ST → ℂ}
    (hs₁ : ∀ i, ContDiff ℝ ∞ (β₁ i)) (hs₂ : ∀ i, ContDiff ℝ ∞ (β₂ i))
    (hp₁ : ∀ i t, t ∈ T → ∀ x, β₁ i (t, x) = (A₁ i t).physical x)
    (hp₂ : ∀ i t, t ∈ T → ∀ x, β₂ i (t, x) = (A₂ i t).physical x)
    (b₁ : I₁ → ℝ → ℝ) (hb₁ : ∀ i, ContinuousOn (b₁ i) T)
    (hconst : ∀ i t, t ∈ T →
      joinCyclesCoefficient (joinT1Monomial i).order (A₁ i t).constant = (b₁ i t : ℂ))
    (hc₁ : ∀ i, AEStronglyMeasurable (fun z : ST => (A₁ i z.1).joinDensity (joinT1Monomial i) z.2)
      ((volume.restrict T).prod dx))
    (hc₂ : ∀ i, AEStronglyMeasurable (fun z : ST => (A₂ i z.1).joinDensity (joinT2Monomial i) z.2)
      ((volume.restrict T).prod dx))
    (hm₁ : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, backwardBesselMoment
      (-1 - ((joinT1Monomial i).order : ℤ)) ((A₁ i t).joinDensity (joinT1Monomial i)) ≤ M)
    (hm₂ : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ T, backwardBesselMoment
      (0 - ((joinT2Monomial i).order : ℤ)) ((A₂ i t).joinDensity (joinT2Monomial i)) ≤ M)
    {w W G : ST → ℂ} {v g : ℝ → L²}
    (hw : MemLp w 2 ((volume.restrict T).prod dx))
    (hW : MemLp W 2 ((volume.restrict T).prod dx))
    (hG : MemLp G 2 ((volume.restrict T).prod dx))
    (hv : ∀ᵐ t ∂volume.restrict T, v t =ᵐ[dx] fun x => w (t, x))
    (hFourier : ∀ᵐ t ∂volume.restrict T, (𝓕 (v t) : L²) =ᵐ[dx] fun x => W (t, x))
    (hg : ∀ᵐ t ∂volume.restrict T, g t =ᵐ[dx] fun x => G (t, x))
    (hweak : ∀ p : Tests, Prod.fst '' tsupport (p : ST → ℂ) ⊆ T →
      (∫ z, w z * (spacetimeTestDt p).val z ∂((volume.restrict T).prod dx)) =
        -(∫ t in T, physicalHnegOneSlice (g t) (joinSpatialTestSlice p t)))
    {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ T) :
    let μ := (volume.restrict T).prod dx
    let T₁ := joinSpatialTableOperator Finset.univ joinT1Monomial hs₁
    let T₂ := joinSpatialTableOperator Finset.univ joinT2Monomial hs₂
    let c₁ : I₁ → ST → ℂ := fun i z => (A₁ i z.1).joinDensity (joinT1Monomial i) z.2
    let c₂ : I₂ → ST → ℂ := fun i z => (A₂ i z.1).joinDensity (joinT2Monomial i) z.2
    let V : ST → ℂ := fun z => (japaneseBracket z.2 : ℂ) * G z
    let F := joinMainCommutator h δ c₁ c₂ (fun i t => (b₁ i t : ℂ)) W V +
      joinTruncationCommutator ρ h δ c₁ c₂ b₁ W V
    Integrable (fun z => joinSpacetimeFourierTest f z * F z) μ ∧
    (∫ z, w z * (joinScalarOperator T₁ T₂ hU).joinCommutatorTest
      (fun t x => joinPhysicalKernelFamily ρ h δ (t, x)) f z ∂μ) =
      ∫ z, joinSpacetimeFourierTest f z * F z ∂μ := by
  intro μ T₁ T₂ c₁ c₂ V F
  let k := localizedJoinKernel ρ hρ hh hχ hχs
  let u := spacetimeFieldPairing (hw.locallyIntegrable (by norm_num))
  have hTmeas := hT.isClosed.measurableSet
  have hTs : T ⊆ joinAdmissibleTimes h δ := fun t ht => hχs (subset_closure (by
    change χ t ≠ 0
    have hχt : χ t = 1 := interior_subset (hone ht)
    rw [hχt]
    exact one_ne_zero))
  have hv₀ : MemLp (fun z => bw[0] z.2 * W z) 2 μ := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hW
  have hv₁ : MemLp (fun z => bw[-1] z.2 * V z) 2 μ := by
    convert hG using 1
    funext z
    dsimp only [V]
    rw [← mul_assoc, ← Complex.ofReal_mul, zpow_neg_one,
      inv_mul_cancel₀ (japaneseBracket_pos _).ne', Complex.ofReal_one, one_mul]
  obtain ⟨r, hr⟩ := hρ.isBounded.subset_closedBall (0 : Space)
  have hk : ∀ t, tsupport (fun x => k.toFun (t, x)) ⊆ Metric.closedBall 0 r :=
    fun t => (tsupport_localizedJoinKernel_slice_subset ρ hρ hh hχ hχs t).trans hr
  have hvpair : -(u (spacetimeTestDt (T₁.bracketOnTests k f))) =
      joinRoughSpacetimePairing (-1) hv₁ (T₁.bracketOnTests k f) := by
    rw [spacetimeFieldPairing_apply, hweak _ (full_bracket_time_support T₁ k hT.isClosed f hf hk),
      neg_neg]
    exact full_velocity_pair hG hg _
  have hwpair : u (T₂.bracketOnTests k f) =
      joinRoughSpacetimePairing 0 hv₀ (T₂.bracketOnTests k f) :=
    full_field_pair hw hW hv hFourier _
  obtain ⟨hsp₁, hsp₂, hsp⟩ := join_temporal_spatial_bracket_tests_eq_spectral b B Bt D Q hh ρ hρ
    hT hTs hχ hχs (fun _ ht => interior_subset (hone ht)) hs₁ hs₂ hp₁ hp₂ hc₁ hc₂ hm₁ hm₂ hv₁ hv₀ f
  obtain ⟨hjet₁, hjet₂, _, _, _, _, hjet⟩ :=
    joinScalarOperator_mixed_spectral hh ρ hρ hχ hχs hlate hw hW hG hv hFourier hg hweak
      T₁ T₂ hU f hf (hf.trans hone)
  let p (z : ST) := (joinSymbolDt h δ z : ℂ) * W z
  let e (z : ST) := deriv (fun t => joinError ρ h δ t z.2) z.1 * W z
  let m (z : ST) := joinLowSymbolDt ρ h δ z * W z
  have hp : MemLp p 2 μ := full_memLp_symbolDt hh hTmeas hlate hW
  have hm : MemLp m 2 μ := full_memLp_lowSymbolDt hh ρ hρ hT hlate hχ hχs hone hW
  have he : MemLp e 2 μ := by
    convert hm.sub hp using 1
    funext z
    simp only [e, m, p, Pi.sub_apply, joinLowSymbolDt, add_mul, add_sub_cancel_left]
  have hslot (i : I₁) (v₀ : ST → ℂ) (hv₀ : MemLp v₀ 2 μ) :
      (∀ᵐ z ∂μ, Integrable (fun x => c₁ i (z.1, x) *
        (joinT1Symbol i (z.2 - x) * v₀ (z.1, z.2 - x)))) ∧
      MemLp (fun z => bw[-((joinT1Monomial i).order : ℤ)] z.2 * P[b₁,c₁,i,v₀] z) 2 μ := by
    let a (t : ℝ) : S := (2 * Real.pi) ^ (joinT1Monomial i).order • (A₁ i t).profile
    have ha (t : ℝ) (x : Space) : a t x = c₁ i (t, x) := rfl
    obtain ⟨M, hM, hMbound⟩ := hm₁ i
    obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (hb₁ i)
    have hM' : ∀ᵐ t ∂volume.restrict T,
        backwardBesselMoment (-((joinT1Monomial i).order : ℤ)) (a t) ≤ M := by
      filter_upwards [ae_restrict_mem hTmeas] with t ht
      refine (integral_mono (integrable_backwardBesselMoment_schwartz _ (a t))
        (integrable_backwardBesselMoment_schwartz _ (a t)) (fun x => ?_)).trans (hMbound t ht)
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket x) ?_) (norm_nonneg _)
      cases i <;> norm_num [joinT1Monomial, JoinSpatialMonomial.order]
    exact full_transport_slot i b₁ a ha (hc₁ i) (le_max_left 0 C) hM
      ((hb₁ i).aestronglyMeasurable hTmeas)
      ((ae_restrict_mem hTmeas).mono fun _ ht => (hC _ ht).trans (le_max_right 0 C)) hM' hv₀
  obtain ⟨htransportI, htransport⟩ := full_transport_test hT A₁ b₁ hs₁ hp₁ hconst hm f
    (fun i => (hslot i m hm).2)
  let F₁ (z : ST) := joinSpacetimeFourierTest f z * (joinLowSymbolDt ρ h δ z * V z)
  let F₂ (z : ST) := joinSpacetimeFourierTest f z * (joinLowSymbolDtt ρ h δ z * W z)
  let F₃ (z : ST) := joinSpacetimeFourierTest f z * ∑ i, P[b₁,c₁,i,m] z
  let F₄ (z : ST) := joinSpacetimeFourierTest f z * joinT1T2Bracket h δ c₁ c₂ V W z
  let F₅ (z : ST) := joinSpacetimeFourierTest f z * joinTruncationSpatialTerms ρ h δ c₁ c₂ V W z
  have hEq₁ (z : ST) : ((joinLowSymbolDt ρ h δ z * (japaneseBracket z.2 : ℂ)) * G z) *
      joinMixedFourierTest f z = F₁ z := by
    change _ = joinMixedFourierTest f z * (joinLowSymbolDt ρ h δ z * (_ * _))
    ring
  have hEq₂ (z : ST) : (joinLowSymbolDtt ρ h δ z * W z) * joinMixedFourierTest f z = F₂ z :=
    mul_comm _ _
  have hI₁ : Integrable F₁ μ := hjet₁.congr (ae_of_all _ hEq₁)
  have hI₂ : Integrable F₂ μ := hjet₂.congr (ae_of_all _ hEq₂)
  have hI₃ : Integrable F₃ μ := htransportI
  have hI₄ : Integrable F₄ μ := hsp₁
  have hI₅ : Integrable F₅ μ := hsp₂
  have hsplit : (fun z => joinSpacetimeFourierTest f z * F z) =ᵐ[μ]
      (fun z => 2 * F₁ z + F₂ z + F₃ z + (F₄ z + F₅ z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hTmeas),
      ae_all_iff.mpr (fun i => (hslot i p hp).1), ae_all_iff.mpr (fun i => (hslot i e he).1)]
      with z hz hzp hze
    rw [show F z = _ from join_main_add_truncation_eq hh ρ c₁ c₂ b₁ W V z (hlate z.1 hz) hzp hze]
    dsimp only [F₁, F₂, F₃, F₄, F₅, m]
    ring
  have hI₂F : Integrable (fun z => 2 * F₁ z) μ := hI₁.const_mul 2
  have hI₁₂ : Integrable (fun z => 2 * F₁ z + F₂ z) μ := hI₂F.add hI₂
  have hI₁₂₃ : Integrable (fun z => 2 * F₁ z + F₂ z + F₃ z) μ := hI₁₂.add hI₃
  have hI₄₅ : Integrable (fun z => F₄ z + F₅ z) μ := hI₄.add hI₅
  refine ⟨(hI₁₂₃.add hI₄₅).congr hsplit.symm, ?_⟩
  rw [integral_congr_ae hsplit, integral_add hI₁₂₃ hI₄₅, integral_add hI₁₂ hI₃,
    integral_add hI₂F hI₂, integral_const_mul, integral_add hI₄ hI₅, hjet]
  simp_rw [hEq₁, hEq₂]
  rw [htransport, sub_eq_add_neg, add_assoc _ (-_), hvpair, hwpair, hsp]

end TemporalTables

end NLW
