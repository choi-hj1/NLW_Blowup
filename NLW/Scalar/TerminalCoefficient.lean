module

public import NLW.Scalar.TerminalPhysical
public import NLW.Scalar.TerminalMoment

import Mathlib.Analysis.Fourier.Inversion

/-! # Terminal potential with a physical coefficient

A spatially compact coefficient with controlled derivatives through order eight
gives a quadratic terminal gain for the Fourier transform of the physical product.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped RealInnerProductSpace

/-- Taking the spatial Fourier transform of a jointly measurable family
preserves joint measurability in the parameter and frequency. -/
theorem measurable_fourier_spatial_slices {T : Type*} [MeasurableSpace T]
    {u : T → Space → ℂ} (hu : Measurable (Function.uncurry u)) :
    Measurable (fun p : T × Space ↦ 𝓕 (u p.1) p.2) := by
  simp_rw [Real.fourier_eq']
  have hkernel : Continuous (fun q : Space × Space ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪q.2, q.1⟫) : ℂ) * Complex.I)) := by fun_prop
  have hm := (hkernel.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).smul
    (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Taking the spatial inverse Fourier transform of a jointly measurable family
preserves joint measurability in the parameter and position. -/
theorem measurable_fourierInv_spatial_slices {T : Type*} [MeasurableSpace T]
    {u : T → Space → ℂ} (hu : Measurable (Function.uncurry u)) :
    Measurable (fun p : T × Space ↦ 𝓕⁻ (u p.1) p.2) := by
  simp_rw [Real.fourierInv_eq']
  have hkernel : Continuous (fun q : Space × Space ↦
      Complex.exp ((↑(2 * Real.pi * ⟪q.2, q.1⟫) : ℂ) * Complex.I)) := by fun_prop
  have hm := (hkernel.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).smul
    (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem integrable_mul_fourierInv_of_hasCompactSupport
    {k z : Space → ℂ} (hk : Continuous k) (hs : HasCompactSupport k) (hz : Integrable z) :
    Integrable (fun x ↦ k x * 𝓕⁻ z x) := by
  have hzi : Continuous (𝓕⁻ z) := by
    simp_rw [show 𝓕⁻ z = fun x ↦ 𝓕 z (-x) from funext (Real.fourierInv_eq_fourier_neg z)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hz).comp continuous_neg
  exact (hk.mul hzi).integrable_of_hasCompactSupport hs.mul_right

private theorem fourier_mul_fourierInv_eq_complexConvolution
    {k z : Space → ℂ} (hk : Integrable k) (hF : Integrable (𝓕 k)) (hz : Integrable z)
    (hinv : 𝓕⁻ (𝓕 k) = k) (hp : Integrable (fun x ↦ k x * 𝓕⁻ z x)) :
    𝓕 (fun x ↦ k x * 𝓕⁻ z x) = complexConvolution (𝓕 k) z := by
  have hcont : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hk
  have hbdd : BddAbove (range fun ξ ↦ ‖𝓕 k ξ‖) := by
    refine ⟨∫ x, ‖k x‖, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    exact Real.norm_fourier_le_integral_norm k ξ
  have hc : Continuous (complexConvolution (𝓕 k) z) := by
    rw [complexConvolution_eq]
    exact hbdd.continuous_convolution_left_of_integrable _ hcont hz
  have hprod : 𝓕⁻ (complexConvolution (𝓕 k) z) = fun x ↦ k x * 𝓕⁻ z x :=
    funext fun x ↦ by rw [fourierInv_complexConvolution hF hz, hinv]
  have hneg : (𝓕 (complexConvolution (𝓕 k) z) : Space → ℂ) =
      (fun x ↦ k x * 𝓕⁻ z x) ∘ (fun x : Space ↦ -x) := by
    rw [← hprod]
    funext x
    change 𝓕 (complexConvolution (𝓕 k) z) x = 𝓕⁻ (complexConvolution (𝓕 k) z) (-x)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg]
  have hFg : Integrable (𝓕 (complexConvolution (𝓕 k) z)) := by
    rw [hneg]
    exact (Measure.measurePreserving_neg (volume : Measure Space)).integrable_comp_of_integrable hp
  rw [← hprod]
  exact hc.fourier_fourierInv_eq (integrable_complexConvolution hF hz) hFg

private theorem lpNorm_congr_terminalCoefficient {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℂ} (h : u =ᵐ[μ] v) :
    lpNorm u 2 μ = lpNorm v 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

/-- The actual Fourier transform of the terminal potential times the reconstructed field has the
quadratic gain in (9.43). The constant depends only on the common compact support. The two backward
input estimates control the exact joined profile, both unprojected terminal profiles, and the source
norm for any measurable plus weight bounded by the full exponential. Spatial inversion and the
convolution formula hold pointwise on almost every time slice. -/
theorem exists_terminal_coefficient_potential_bound {S : Set Space} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h δ γ a₀ D B N : ℝ} {A t : ℕ → ℝ}
      (hh : 0 < h) (hδ : 0 < δ) (ha₀ : Real.log h / δ ≤ a₀)
      (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (hD : 0 ≤ D)
      {k z : ℝ → Space → ℂ}
      (hk : Measurable (Function.uncurry k)) (hz : Measurable (Function.uncurry z)),
    let H := sourceScheduleScale h δ
    let f := smoothLevelLimit γ (δ / 32) A t
    let U := backwardWaveWeight h δ γ A t
    let μ := volume.restrict (Ioi a₀)
    let ρ := μ.prod (volume : Measure Space)
    let c := fun (a : ℝ) ↦ 𝓕 (k a)
    let P := fun (a : ℝ) (x : Space) ↦ k a x * 𝓕⁻ (z a) x
    let v := fun p : ℝ × Space ↦ 𝓕 (P p.1) p.2
    let W := fun (j l : ℤ) (p : ℝ × Space) ↦
      U l p.1 • (japaneseBracket p.2 ^ j • z p.1 p.2)
    let Q₀ := sourceX0Profile H (fun p ↦ Real.exp (f p.1)) v
    let Q₃ := terminalErrorHighProfile H f v
    let K := (16 * (C * D) * B) * H a₀ ^ 2
    (∀ᵐ a ∂μ, ContDiff ℝ 8 (k a) ∧ tsupport (k a) ⊆ S ∧
      ∀ n ≤ 8, ∀ x, ‖iteratedFDeriv ℝ n (k a) x‖ ≤ D * H a ^ (-2 : ℤ)) →
    MemLp (W (-1) (-4)) 2 ρ →
    lpNorm (W (-1) (-4)) 2 ρ ≤ B * N →
    MemLp (W 3 16) 2 ρ →
    lpNorm (W 3 16) 2 ρ ≤ B * N →
    Measurable (Function.uncurry c) ∧ Measurable v ∧
    (∀ᵐ a ∂μ, Integrable (k a) ∧ Integrable (c a) ∧ Integrable (z a) ∧
      Integrable (P a) ∧ Integrable (fun ξ ↦ v (a, ξ)) ∧ 𝓕⁻ (c a) = k a ∧
      (∀ᵐ ξ : Space, Integrable (fun η ↦ c a η * z a (ξ - η))) ∧
      (fun ξ ↦ v (a, ξ)) = complexConvolution (c a) (z a) ∧
      𝓕⁻ (fun ξ ↦ v (a, ξ)) = P a) ∧
    MemLp (joinedErrorProfile H f v) 2 ρ ∧
    lpNorm (joinedErrorProfile H f v) 2 ρ ≤ K * N ∧
    MemLp Q₀ 2 ρ ∧ lpNorm Q₀ 2 ρ ≤ K * N ∧
    MemLp Q₃ 2 ρ ∧ lpNorm Q₃ 2 ρ ≤ K * N ∧
    (∀ V : ℝ × Space → ℝ, Measurable V →
      (∀ᵐ p ∂ρ, 0 ≤ V p ∧ V p ≤ Real.exp (f p.1)) →
      MemLp (sourceX0Profile H V v) 2 ρ ∧ MemLp (sourceHighProfile H f v) 2 ρ ∧
        sourceX ρ H f V v ≤ (2 * K) * N) := by
  obtain ⟨C, hC, hmoment⟩ := exists_cubic_fourier_moment_le_of_support_subset hS
  refine ⟨C, hC, ?_⟩
  intro h δ γ a₀ D B N A t hh hδ ha₀ ht hA hD k z hk hz
    H f U μ ρ c P v W Q₀ Q₃ K hder hm₁ hb₁ hm₃ hb₃
  have hc : Measurable (Function.uncurry c) := measurable_fourier_spatial_slices hk
  have hp : Measurable (Function.uncurry P) := hk.mul (measurable_fourierInv_spatial_slices hz)
  have hv : Measurable v := measurable_fourier_spatial_slices hp
  have hslices : ∀ᵐ a ∂μ, Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖c a η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖c a η‖) ≤ (C * D) * H a ^ (-2 : ℤ) ∧
      Integrable (k a) ∧ Integrable (c a) ∧ 𝓕⁻ (c a) = k a := by
    filter_upwards [hder] with a ha
    exact hmoment ha.1 ha.2.1 (mul_pos hh (Real.exp_pos _)) hD ha.2.2
  let g : ℝ × Space → ℂ := fun p ↦ complexConvolution (c p.1) (z p.1) p.2
  obtain ⟨hg, hgSlices, hmJ, hbJ, hm₀, hb₀, hmhigh, hbhigh, hsource⟩ :=
    terminal_physical_potential_memLp_and_lpNorm_le hh hδ ha₀ ht hA (mul_nonneg hC hD) hc hz
      (hslices.mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩) hm₁ hb₁ hm₃ hb₃
  have hphysical : ∀ᵐ a ∂μ, Integrable (k a) ∧ Integrable (c a) ∧ Integrable (z a) ∧
      Integrable (P a) ∧ Integrable (fun ξ ↦ v (a, ξ)) ∧ 𝓕⁻ (c a) = k a ∧
      (∀ᵐ ξ : Space, Integrable (fun η ↦ c a η * z a (ξ - η))) ∧
      (fun ξ ↦ v (a, ξ)) = complexConvolution (c a) (z a) ∧
      𝓕⁻ (fun ξ ↦ v (a, ξ)) = P a := by
    filter_upwards [hder, hslices, hgSlices] with a ha hs hg'
    obtain ⟨_, _, hki, hci, hinv⟩ := hs
    obtain ⟨_, hzi, hgi, hkernel, hprod⟩ := hg'
    have hPi : Integrable (P a) :=
      integrable_mul_fourierInv_of_hasCompactSupport ha.1.continuous
        (hS.of_isClosed_subset isClosed_closure ha.2.1) hzi
    have heq : (fun ξ ↦ v (a, ξ)) = complexConvolution (c a) (z a) :=
      fourier_mul_fourierInv_eq_complexConvolution hki hci hzi hinv hPi
    refine ⟨hki, hci, hzi, hPi, heq ▸ hgi, hinv, hkernel, heq, ?_⟩
    rw [heq]
    funext x
    rw [hprod x, hinv]
  have heq : v =ᵐ[ρ] g := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hv hg)).mpr
    filter_upwards [hphysical] with a ha
    obtain ⟨_, _, _, _, _, _, _, ha, _⟩ := ha
    exact .of_forall (congrFun ha)
  have hJ : joinedErrorProfile H f v =ᵐ[ρ] joinedErrorProfile H f g := by
    filter_upwards [heq] with p hp
    simp only [joinedErrorProfile, hp]
  have h₀ (V : ℝ × Space → ℝ) : sourceX0Profile H V v =ᵐ[ρ] sourceX0Profile H V g := by
    filter_upwards [heq] with p hp
    simp only [sourceX0Profile, hp]
  have h₃ : Q₃ =ᵐ[ρ] terminalErrorHighProfile H f g := by
    filter_upwards [heq] with p hp
    simp only [Q₃, terminalErrorHighProfile, hp]
  have hhigh : sourceHighProfile H f v =ᵐ[ρ] sourceHighProfile H f g := by
    filter_upwards [h₃] with p hp
    by_cases hm : p ∈ sourceHighSet H
    · rw [sourceHighProfile, sourceHighProfile, indicator_of_mem hm, indicator_of_mem hm]
      exact hp
    · simp only [sourceHighProfile, indicator_of_notMem hm]
  refine ⟨hc, hv, hphysical, (memLp_congr_ae hJ).mpr hmJ, ?_,
    (memLp_congr_ae (h₀ _)).mpr hm₀, ?_, (memLp_congr_ae h₃).mpr hmhigh, ?_, ?_⟩
  · exact (lpNorm_congr_terminalCoefficient hJ).le.trans hbJ
  · exact (lpNorm_congr_terminalCoefficient (h₀ _)).le.trans hb₀
  · exact (lpNorm_congr_terminalCoefficient h₃).le.trans hbhigh
  · intro V hV hVle
    obtain ⟨hmV, hmVH, hbV⟩ := hsource V hV hVle
    refine ⟨(memLp_congr_ae (h₀ V)).mpr hmV, (memLp_congr_ae hhigh).mpr hmVH, ?_⟩
    simpa only [sourceX, sourceX0, sourceXHigh, lpNorm_congr_terminalCoefficient (h₀ V),
      lpNorm_congr_terminalCoefficient hhigh] using
      (show sourceX ρ H f V g ≤ (2 * K) * N from hbV)

end NLW
