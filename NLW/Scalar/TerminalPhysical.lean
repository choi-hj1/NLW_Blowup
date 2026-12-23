module

public import NLW.Scalar.TerminalPotential
public import NLW.Scalar.JoinedError

import NLW.Scalar.TerminalYoung
import NLW.Scalar.FourierField
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The terminal potential as a physical product

The coefficient's cubic Fourier moment controls multiplication at orders `-1` and
`3`. The order-three input also gives spatial Fourier integrability on almost
every time slice, so the convolution reconstructs the physical product.
-/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform

/-- An order-three spatial Fourier profile in weighted `L²` is integrable
in frequency. The order-two Cauchy–Schwarz estimate already suffices. -/
theorem integrable_fourier_of_memLp_japaneseBracket_cube_weighted {z : Space → ℂ}
    (hz : MemLp (fun ξ ↦ japaneseBracket ξ ^ (3 : ℤ) • z ξ) 2 volume) :
    Integrable z := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ japaneseBracket ξ ^ 2 • z ξ) volume := by
    have hbr : Measurable (japaneseBracket : Space → ℝ) :=
      lipschitzWith_japaneseBracket.continuous.measurable
    refine ((hbr.inv.aestronglyMeasurable).smul hz.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ ?_)
    change (japaneseBracket ξ)⁻¹ • (japaneseBracket ξ ^ (3 : ℤ) • z ξ) = _
    rw [smul_smul, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show japaneseBracket ξ ^ (3 : ℕ) = japaneseBracket ξ * japaneseBracket ξ ^ 2 by ring,
      inv_mul_cancel_left₀ (japaneseBracket_pos ξ).ne']
  apply (integrable_fourier_of_memLp_japaneseBracket_sq_weighted (hz.mono hmeas ?_)).1
  refine .of_forall fun ξ ↦ ?_
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _),
    Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_japaneseBracket ξ) (by norm_num)) (norm_nonneg _)

/-- A cubic coefficient moment and an order-three input give an integrable
convolution, with an integrable defining kernel at almost every frequency.
Its inverse Fourier transform equals the physical product at every spatial point. -/
theorem terminal_fourierInv_product_of_cubic_moment {c z : Space → ℂ}
    (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖c η‖))
    (hz : MemLp (fun ξ ↦ japaneseBracket ξ ^ (3 : ℤ) • z ξ) 2 volume) :
    Integrable c ∧ Integrable z ∧ Integrable (complexConvolution c z) ∧
      (∀ᵐ ξ : Space, Integrable (fun η ↦ c η * z (ξ - η))) ∧
      ∀ x, 𝓕⁻ (complexConvolution c z) x = 𝓕⁻ c x * 𝓕⁻ z x := by
  have hci : Integrable c := hmoment.mono' hc.aestronglyMeasurable
    (.of_forall fun η ↦ le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (one_le_japaneseBracket η)))
  have hzi := integrable_fourier_of_memLp_japaneseBracket_cube_weighted hz
  exact ⟨hci, hzi, integrable_complexConvolution hci hzi,
    ae_integrable_complexConvolution_integrand hci hzi, fourierInv_complexConvolution hci hzi⟩

private theorem memLp_and_lpNorm_le_of_norm_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℂ}
    (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ)
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ lpNorm g 2 μ :=
  ⟨hg.mono hf hle, ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf hle)⟩

/-- The terminal potential estimate in (9.43) from the cubic Fourier moment of the coefficient and
the two backward weighted bounds for the input. The unprojected comparison and both profiles
required by `exists_sourceTerminalError` obey the stated joint `L²` bound. The source norm gains the
same quadratic factor for every measurable plus weight between zero and the full exponential. For
almost every time the Fourier convolution is integrable and reconstructs the pointwise physical
product. -/
theorem terminal_physical_potential_memLp_and_lpNorm_le
    {h δ γ a₀ C B N : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha₀ : Real.log h / δ ≤ a₀)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (hC : 0 ≤ C)
    {c z : ℝ → Space → ℂ}
    (hc : Measurable (Function.uncurry c)) (hz : Measurable (Function.uncurry z)) :
    let H := sourceScheduleScale h δ
    let f := smoothLevelLimit γ (δ / 32) A t
    let U := backwardWaveWeight h δ γ A t
    let μ := volume.restrict (Ioi a₀)
    let ρ := μ.prod (volume : Measure Space)
    let v : ℝ × Space → ℂ := fun p ↦ complexConvolution (c p.1) (z p.1) p.2
    let W := fun (j l : ℤ) (p : ℝ × Space) ↦
      U l p.1 • (japaneseBracket p.2 ^ j • z p.1 p.2)
    let Q₀ := sourceX0Profile H (fun p ↦ Real.exp (f p.1)) v
    let Q₃ := terminalErrorHighProfile H f v
    let K := (16 * C * B) * H a₀ ^ 2
    (∀ᵐ a ∂μ, Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖c a η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖c a η‖) ≤ C * H a ^ (-2 : ℤ)) →
    MemLp (W (-1) (-4)) 2 ρ →
    lpNorm (W (-1) (-4)) 2 ρ ≤ B * N →
    MemLp (W 3 16) 2 ρ →
    lpNorm (W 3 16) 2 ρ ≤ B * N →
    Measurable v ∧
    (∀ᵐ a ∂μ, Integrable (c a) ∧ Integrable (z a) ∧
      Integrable (fun ξ ↦ v (a, ξ)) ∧
      (∀ᵐ ξ : Space, Integrable (fun η ↦ c a η * z a (ξ - η))) ∧
      ∀ x, 𝓕⁻ (fun ξ ↦ v (a, ξ)) x = 𝓕⁻ (c a) x * 𝓕⁻ (z a) x) ∧
    MemLp (joinedErrorProfile H f v) 2 ρ ∧
    lpNorm (joinedErrorProfile H f v) 2 ρ ≤ K * N ∧
    MemLp Q₀ 2 ρ ∧ lpNorm Q₀ 2 ρ ≤ K * N ∧
    MemLp Q₃ 2 ρ ∧ lpNorm Q₃ 2 ρ ≤ K * N ∧
    (∀ V : ℝ × Space → ℝ, Measurable V →
      (∀ᵐ p ∂ρ, 0 ≤ V p ∧ V p ≤ Real.exp (f p.1)) →
      MemLp (sourceX0Profile H V v) 2 ρ ∧ MemLp (sourceHighProfile H f v) 2 ρ ∧
        sourceX ρ H f V v ≤ (2 * K) * N) := by
  intro H f U μ ρ v W Q₀ Q₃ K hmoment hm₁ hb₁ hm₃ hb₃
  have hcs (a : ℝ) : Measurable (c a) := hc.comp (measurable_const.prodMk measurable_id)
  have hspace : ∀ᵐ a ∂μ, ∀ j ∈ ({-1, 3} : Finset ℤ),
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • z a ξ) 2 volume →
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • v (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • v (a, ξ)) 2 volume ≤
        (8 * C) * H a ^ (-2 : ℤ) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • z a ξ) 2 volume := by
    filter_upwards [hmoment] with a ha
    intro j hj hzj
    obtain ⟨_, hm, hb⟩ := terminal_young_memLp_and_lpNorm_le (hcs a) ha.1 hj hzj
    refine ⟨hm, hb.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha.2 (by norm_num)
  obtain ⟨hs, hmP, hbP⟩ := terminal_potential_memLp_and_lpNorm_le hh hδ ha₀ ht hA
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC) hc hz hspace hm₁ hb₁ hm₃ hb₃
  have hv : Measurable v := measurable_complexConvolution hc hz
  have hp : (fun p : ℝ × Space ↦
      (U 0 p.1 * (japaneseBracket p.2)⁻¹ * d4 (H p.1) (japaneseBracket p.2)) • v p) =
      joinedErrorProfile H f v := by
    funext p
    simp only [U, H, f, backwardWaveWeight, zpow_zero, mul_one, joinedErrorProfile, smul_smul]
    rw [mul_assoc, mul_assoc]
  rw [hp] at hmP hbP
  have hb : lpNorm (joinedErrorProfile H f v) 2 ρ ≤ K * N := by
    calc
      _ ≤ 2 * (8 * C) * B * H a₀ ^ 2 * N := hbP
      _ = K * N := by dsimp only [K]; ring
  have hH : Measurable H := by
    apply Continuous.measurable
    change Continuous (fun a : ℝ ↦ h * Real.exp (-δ * a))
    fun_prop
  have hL : Measurable (fun p : ℝ × Space ↦ sourceTimeWeight H p.1) :=
    (Real.measurable_log.comp (hH.comp measurable_fst).inv).pow_const (1 / 4 : ℝ)
  have hf : Measurable f := (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous.measurable
  have hbr : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hE : Measurable (fun p : ℝ × Space ↦ Real.exp (f p.1)) :=
    Real.measurable_exp.comp (hf.comp measurable_fst)
  have hQ₀ : Measurable Q₀ :=
    hL.smul ((hE.mul hbr.inv).smul hv)
  have hQ₃ : Measurable Q₃ :=
    hL.smul
      ((hE.mul (((hH.comp measurable_fst).pow_const (20 : ℕ)).mul
        (hbr.pow_const (3 : ℕ)))).smul hv)
  obtain ⟨hmQ₀, hbQ₀⟩ := memLp_and_lpNorm_le_of_norm_le hmP hQ₀.aestronglyMeasurable
    (.of_forall (norm_fullExp_sourceX0Profile_le_joinedErrorProfile v))
  obtain ⟨hmQ₃, hbQ₃⟩ := memLp_and_lpNorm_le_of_norm_le hmP hQ₃.aestronglyMeasurable
    (.of_forall (norm_terminalErrorHighProfile_le_joinedErrorProfile v))
  refine ⟨hv, ?_, hmP, hb, hmQ₀, hbQ₀.trans hb, hmQ₃, hbQ₃.trans hb, ?_⟩
  · filter_upwards [hmoment, hs] with a ha hsa
    exact terminal_fourierInv_product_of_cubic_moment (hcs a) ha.1 hsa.2.1
  · intro V hV hVle
    have h0m : Measurable (sourceX0Profile H V v) :=
      hL.smul ((hV.mul hbr.inv).smul hv)
    have h0le : ∀ᵐ p ∂ρ, ‖sourceX0Profile H V v p‖ ≤ ‖Q₀ p‖ := by
      filter_upwards [hVle] with p hp
      have hInv := inv_nonneg.mpr (japaneseBracket_pos p.2).le
      simp only [sourceX0Profile, Q₀, norm_smul, Real.norm_of_nonneg (mul_nonneg hp.1 hInv),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hInv)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.2 hInv) (norm_nonneg _))
        (norm_nonneg _)
    have hhigh : sourceHighProfile H f v = (sourceHighSet H).indicator Q₃ := rfl
    have hhighm : Measurable (sourceHighProfile H f v) := by
      rw [hhigh]
      exact hQ₃.indicator (measurableSet_sourceHighSet hH)
    have hhighle : ∀ᵐ p ∂ρ, ‖sourceHighProfile H f v p‖ ≤ ‖Q₃ p‖ := by
      rw [hhigh]
      exact .of_forall fun p ↦ norm_indicator_le_norm_self Q₃ p
    obtain ⟨hm₀, hn₀⟩ := memLp_and_lpNorm_le_of_norm_le hmQ₀ h0m.aestronglyMeasurable h0le
    obtain ⟨hmhigh, hnhigh⟩ :=
      memLp_and_lpNorm_le_of_norm_le hmQ₃ hhighm.aestronglyMeasurable hhighle
    refine ⟨hm₀, hmhigh, ?_⟩
    calc
      _ ≤ K * N + K * N := add_le_add (hn₀.trans (hbQ₀.trans hb)) (hnhigh.trans (hbQ₃.trans hb))
      _ = (2 * K) * N := by ring

end NLW
