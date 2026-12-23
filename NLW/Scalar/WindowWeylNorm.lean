module

public import NLW.Scalar.WindowShiftBound
public import NLW.Scalar.WindowWeylError

import NLW.Scalar.WindowCompression
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fourier-side comparison with normalized window compression

The symbol is a shift density in the convention of `weylFourierOp`. A common
Fourier normalization factor can be included in that density. A spatially
constant symbol is separately represented by a unit atom at shift zero.
-/

public section

namespace NLW

open MeasureTheory

/-- The Weyl amplitude in unscaled frequency coordinates for a symbol given
in physical frequency. -/
@[expose] def scaledWeylAmplitude (q : Space → Space → ℂ) (H : ℝ) (l m : Space) : ℂ :=
  q l (H • m)

/-- The normalized compression acting on Fourier data, with integration in the
shift variable `l = ξ - η`. -/
@[expose] noncomputable def windowCompressionFourierOp (μ : Measure Space)
    (q : Space → Space → ℂ) (H : ℝ) (v : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ l, windowCompressionKernel q H ξ (ξ - l) * v (ξ - l) ∂μ

private theorem scaled_window_midpoint (H : ℝ) (ξ l : Space) :
    (H / 2) • (ξ + (ξ - l)) = H • (ξ - (1 / 2 : ℝ) • l) := by
  rw [← add_sub_assoc, ← two_smul ℝ ξ, smul_sub, smul_sub, smul_smul, smul_smul]
  congr 1 <;> (congr 1; ring)

/-- In shift coordinates the centered window overlap samples the symbol around
the same scaled midpoint as the Weyl amplitude. -/
theorem window_compression_kernel_eq_shift_midpoint (q : Space → Space → ℂ) {H : ℝ}
    (hH : 0 < H) (ξ l : Space) :
    windowCompressionKernel q H ξ (ξ - l) =
      ∫ t : Space, windowOverlap windowChoice ((Real.sqrt H / 2) • l) t •
        q l (H • (ξ - (1 / 2 : ℝ) • l) + Real.sqrt H • t) := by
  rw [window_compression_kernel_eq_midpoint q hH, sub_sub_cancel, scaled_window_midpoint]

/-- For Lebesgue shift measure, the compression can equivalently be
integrated in the input frequency. -/
theorem windowCompressionFourierOp_volume_eq (q : Space → Space → ℂ) (H : ℝ)
    (v : Space → ℂ) (ξ : Space) :
    windowCompressionFourierOp volume q H v ξ =
      ∫ η : Space, windowCompressionKernel q H ξ η * v η :=
  integral_sub_left_eq_self (fun η ↦ windowCompressionKernel q H ξ η * v η) volume ξ

/-- For Lebesgue shift measure, the Weyl kernel in input frequency evaluates
the symbol at the scaled midpoint of the input and output. -/
theorem weylFourierOp_scaled_volume_eq (q : Space → Space → ℂ) (H : ℝ)
    (v : Space → ℂ) (ξ : Space) :
    weylFourierOp volume (scaledWeylAmplitude q H) v ξ =
      ∫ η : Space, q (ξ - η) ((H / 2) • (ξ + η)) * v η := by
  rw [weylFourierOp]
  calc
    _ = ∫ l : Space, q (ξ - (ξ - l)) ((H / 2) • (ξ + (ξ - l))) * v (ξ - l) := by
      simp only [sub_sub_cancel, scaled_window_midpoint, scaledWeylAmplitude]
    _ = _ := integral_sub_left_eq_self (fun η ↦ q (ξ - η) ((H / 2) • (ξ + η)) * v η) volume ξ

/-- Absolute integrability in physical frequency follows from compact window
support and continuity of the selected symbol slice. -/
theorem integrable_window_compression_kernel {q : Space → Space → ℂ} {H : ℝ}
    (hH : 0 < H) (ξ η : Space) (hq : Continuous (q (ξ - η))) :
    Integrable (fun z : Space ↦
      (windowChoice ((Real.sqrt H)⁻¹ • (H • ξ - z)) *
        windowChoice ((Real.sqrt H)⁻¹ • (H • η - z))) • q (ξ - η) z) :=
  integrable_window_compression windowChoice_lipschitz.continuous
    windowChoice_tsupport_subset_closedBall hq ξ η H (Real.sqrt_pos.2 hH)

/-- Joint measurability of the symbol gives joint measurability of its
normalized compression kernel by measurability of the parameter integral. -/
theorem measurable_window_compression_kernel {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (H : ℝ) :
    Measurable (Function.uncurry (windowCompressionKernel q H)) := by
  let f (p : Space × Space) (z : Space) :=
    (windowChoice ((Real.sqrt H)⁻¹ • (H • p.1 - z)) *
      windowChoice ((Real.sqrt H)⁻¹ • (H • p.2 - z))) • q (p.1 - p.2) z
  have hwindow : Continuous windowChoice := windowChoice_lipschitz.continuous
  have hweight : Continuous (fun p : (Space × Space) × Space ↦
      windowChoice ((Real.sqrt H)⁻¹ • (H • p.1.1 - p.2)) *
        windowChoice ((Real.sqrt H)⁻¹ • (H • p.1.2 - p.2))) := by
    fun_prop
  have hargs : Measurable (fun p : (Space × Space) × Space ↦ (p.1.1 - p.1.2, p.2)) :=
    ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).prodMk
      measurable_snd
  have hf : Measurable (Function.uncurry f) := hweight.measurable.smul (hq.comp hargs)
  have hi : Measurable (fun p ↦ ∫ z, f p z) :=
    hf.stronglyMeasurable.integral_prod_right.measurable
  exact hi.const_smul (((Real.sqrt H) ^ (3 : ℕ))⁻¹)

/-- For (M = sqrt H), the Weyl action and the normalized compression have
absolutely convergent shift integrals at almost every output and belong to
L². Their difference is controlled by the second shift moment of the
symbol envelope and the mass of the second physical-frequency derivative
envelope. -/
theorem lpNorm_weylFourierOp_sub_windowCompressionFourierOp_le
    {μ : Measure Space} {q : Space → Space → ℂ} {A B : Space → ℝ} {v : Space → ℂ}
    {H : ℝ} (hH : 0 < H) (hq : Measurable (Function.uncurry q))
    (hreg : ∀ᵐ l ∂μ, Differentiable ℝ (q l) ∧ Differentiable ℝ (fderiv ℝ (q l)))
    (hA : ∀ᵐ l ∂μ, ∀ z, ‖q l z‖ ≤ A l)
    (hB : ∀ᵐ l ∂μ, ∀ z, ‖fderiv ℝ (fderiv ℝ (q l)) z‖ ≤ B l)
    (hAi : Integrable A μ) (hA₂ : Integrable (fun l ↦ ‖l‖ ^ 2 * A l) μ)
    (hBi : Integrable B μ) (hv : MemLp v 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun l ↦ q l (H • (ξ - (1 / 2 : ℝ) • l)) * v (ξ - l)) μ ∧
      Integrable (fun l ↦ windowCompressionKernel q H ξ (ξ - l) * v (ξ - l)) μ) ∧
    MemLp (weylFourierOp μ (scaledWeylAmplitude q H) v) 2 volume ∧
    MemLp (windowCompressionFourierOp μ q H v) 2 volume ∧
    lpNorm (weylFourierOp μ (scaledWeylAmplitude q H) v -
        windowCompressionFourierOp μ q H v) 2 volume ≤
      H * (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A l ∂μ) + ∫ l, B l ∂μ) *
        lpNorm v 2 volume := by
  let k (ξ l : Space) := windowCompressionKernel q H ξ (ξ - l)
  have hscale : Measurable (Function.uncurry (scaledWeylAmplitude q H)) :=
    hq.comp (measurable_fst.prodMk (measurable_snd.const_smul H))
  have hk : Measurable (Function.uncurry k) :=
    (measurable_window_compression_kernel hq H).comp
      (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
  have hAs : ∀ᵐ l ∂μ, ∀ m, ‖scaledWeylAmplitude q H l m‖ ≤ A l :=
    hA.mono fun l hl m ↦ hl (H • m)
  have herr : ∀ᵐ l ∂μ, ∀ ξ,
      ‖scaledWeylAmplitude q H l (ξ - (1 / 2 : ℝ) • l) - k ξ l‖ ≤
        H * (windowWeylErrorConstant * (‖l‖ ^ 2 * A l) + B l) := by
    filter_upwards [hreg, hA, hB] with l hrl hAl hBl ξ
    have heq : ξ - (ξ - l) = l := sub_sub_cancel ξ l
    have he := norm_window_compression_kernel_sub_le (q := q) (A := A) (B := B)
      hH ξ (ξ - l) (by rw [heq]; exact hrl.1) (by rw [heq]; exact hrl.2)
      (by rwa [heq]) (by rwa [heq])
    rw [norm_sub_rev]
    simpa only [heq, scaled_window_midpoint, k, scaledWeylAmplitude, mul_assoc] using he
  obtain ⟨hi, hdiff, hnorm⟩ := lpNorm_weylFourierOp_sub_kernel_le H windowWeylErrorConstant
    hscale hk hAs hAi hA₂ hBi herr hv
  have hW := (memLp_weylFourierOp_of_norm_le hscale hAs hAi hv).2.1
  have hK : MemLp (windowCompressionFourierOp μ q H v) 2 volume := by
    convert hW.sub hdiff using 1
    funext ξ
    exact (sub_sub_cancel _ _).symm
  exact ⟨hi, hW, hK, hnorm⟩

/-- The Weyl action of a spatially constant symbol is the multiplier obtained
by evaluating the shift integral against the atom at zero. -/
theorem weylFourierOp_scaled_dirac_zero (p : Space → ℂ) (H : ℝ) (v : Space → ℂ)
    (ξ : Space) :
    weylFourierOp (Measure.dirac 0) (scaledWeylAmplitude (fun _ ↦ p) H) v ξ =
      p (H • ξ) * v ξ := by
  simp only [weylFourierOp, integral_dirac, scaledWeylAmplitude, smul_zero, sub_zero]

/-- The compression of a spatially constant symbol is the multiplier given
by the centered square of the normalized window. -/
theorem windowCompressionFourierOp_dirac_zero (p : Space → ℂ) {H : ℝ} (hH : 0 < H)
    (v : Space → ℂ) (ξ : Space) :
    windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H v ξ =
      (∫ t : Space, windowChoice t ^ 2 • p (H • ξ + Real.sqrt H • t)) * v ξ := by
  rw [windowCompressionFourierOp, integral_dirac,
    window_compression_kernel_eq_shift_midpoint (fun _ ↦ p) hH ξ 0]
  simp only [smul_zero, sub_zero, windowOverlap, add_zero, ← pow_two]

/-- For a shift density together with an independent spatially constant
symbol, the L² comparison gains one factor of H. The zero-shift component
contributes only its second-derivative bound. -/
theorem lpNorm_weylFourierOp_sub_windowCompressionFourierOp_add_constant_le
    {μ : Measure Space} {q : Space → Space → ℂ} {p : Space → ℂ}
    {A B : Space → ℝ} {A₀ B₀ H : ℝ} {v : Space → ℂ}
    (hH : 0 < H) (hq : Measurable (Function.uncurry q))
    (hreg : ∀ᵐ l ∂μ, Differentiable ℝ (q l) ∧ Differentiable ℝ (fderiv ℝ (q l)))
    (hA : ∀ᵐ l ∂μ, ∀ z, ‖q l z‖ ≤ A l)
    (hB : ∀ᵐ l ∂μ, ∀ z, ‖fderiv ℝ (fderiv ℝ (q l)) z‖ ≤ B l)
    (hAi : Integrable A μ) (hA₂ : Integrable (fun l ↦ ‖l‖ ^ 2 * A l) μ)
    (hBi : Integrable B μ)
    (hp : Differentiable ℝ p) (hp₂ : Differentiable ℝ (fderiv ℝ p))
    (hpA : ∀ z, ‖p z‖ ≤ A₀) (hpB : ∀ z, ‖fderiv ℝ (fderiv ℝ p) z‖ ≤ B₀)
    (hv : MemLp v 2 volume) :
    MemLp (weylFourierOp μ (scaledWeylAmplitude q H) v +
      weylFourierOp (Measure.dirac 0) (scaledWeylAmplitude (fun _ ↦ p) H) v) 2 volume ∧
    MemLp (windowCompressionFourierOp μ q H v +
      windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H v) 2 volume ∧
    lpNorm ((weylFourierOp μ (scaledWeylAmplitude q H) v +
        weylFourierOp (Measure.dirac 0) (scaledWeylAmplitude (fun _ ↦ p) H) v) -
        (windowCompressionFourierOp μ q H v +
          windowCompressionFourierOp (Measure.dirac 0) (fun _ ↦ p) H v)) 2 volume ≤
      H * (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A l ∂μ) + (∫ l, B l ∂μ) + B₀) *
        lpNorm v 2 volume := by
  obtain ⟨_, hW, hK, hqnorm⟩ := lpNorm_weylFourierOp_sub_windowCompressionFourierOp_le
    hH hq hreg hA hB hAi hA₂ hBi hv
  have hpmeas : Measurable (Function.uncurry (fun _ : Space ↦ p)) :=
    hp.continuous.measurable.comp measurable_snd
  obtain ⟨_, hWp, hKp, hpnorm⟩ := lpNorm_weylFourierOp_sub_windowCompressionFourierOp_le
    (μ := Measure.dirac 0) (A := fun _ ↦ A₀) (B := fun _ ↦ B₀) hH hpmeas
    (.of_forall fun _ ↦ ⟨hp, hp₂⟩) (.of_forall fun _ ↦ hpA) (.of_forall fun _ ↦ hpB)
    (integrable_dirac (by simp)) (integrable_dirac (by simp)) (integrable_dirac (by simp)) hv
  simp only [integral_dirac, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    mul_zero, zero_add] at hpnorm
  refine ⟨hW.add hWp, hK.add hKp, ?_⟩
  rw [add_sub_add_comm]
  refine (lpNorm_add_le (hW.sub hK) (by norm_num)).trans ?_
  refine (add_le_add hqnorm hpnorm).trans_eq ?_
  ring

/-- For each output row of a finite matrix symbol, the L² error is at most
the sum of the scalar entry errors acting on their respective input components. -/
theorem lpNorm_weylFourierOp_sub_windowCompressionFourierOp_row_le
    {ι κ : Type*} [Fintype κ] {μ : Measure Space}
    {q : ι → κ → Space → Space → ℂ} {A B : ι → κ → Space → ℝ}
    {v : κ → Space → ℂ} {H : ℝ} (i : ι) (hH : 0 < H)
    (hq : ∀ j, Measurable (Function.uncurry (q i j)))
    (hreg : ∀ j, ∀ᵐ l ∂μ, Differentiable ℝ (q i j l) ∧ Differentiable ℝ (fderiv ℝ (q i j l)))
    (hA : ∀ j, ∀ᵐ l ∂μ, ∀ z, ‖q i j l z‖ ≤ A i j l)
    (hB : ∀ j, ∀ᵐ l ∂μ, ∀ z, ‖fderiv ℝ (fderiv ℝ (q i j l)) z‖ ≤ B i j l)
    (hAi : ∀ j, Integrable (A i j) μ)
    (hA₂ : ∀ j, Integrable (fun l ↦ ‖l‖ ^ 2 * A i j l) μ)
    (hBi : ∀ j, Integrable (B i j) μ) (hv : ∀ j, MemLp (v j) 2 volume) :
    MemLp (∑ j, weylFourierOp μ (scaledWeylAmplitude (q i j) H) (v j)) 2 volume ∧
    MemLp (∑ j, windowCompressionFourierOp μ (q i j) H (v j)) 2 volume ∧
    lpNorm ((∑ j, weylFourierOp μ (scaledWeylAmplitude (q i j) H) (v j)) -
        ∑ j, windowCompressionFourierOp μ (q i j) H (v j)) 2 volume ≤
      ∑ j, H * (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A i j l ∂μ) + ∫ l, B i j l ∂μ) *
        lpNorm (v j) 2 volume := by
  have h j := (lpNorm_weylFourierOp_sub_windowCompressionFourierOp_le hH (hq j)
    (hreg j) (hA j) (hB j) (hAi j) (hA₂ j) (hBi j) (hv j)).2
  refine ⟨memLp_finsetSum' _ (fun j _ ↦ (h j).1),
    memLp_finsetSum' _ (fun j _ ↦ (h j).2.1), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact (lpNorm_sum_le (fun j _ ↦ (h j).1.sub (h j).2.1) (by norm_num)).trans
    (Finset.sum_le_sum fun j _ ↦ (h j).2.2)

end NLW
