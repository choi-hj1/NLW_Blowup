module

public import NLW.Scalar.ConvolutionLinear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Hermitian Fourier profiles

Reflection and conjugation encode the real Fourier subspace used in Section 9.4. These lemmas work
with almost-everywhere symmetry and jointly measurable representatives.
-/

public section

namespace NLW

open MeasureTheory
open scoped ComplexConjugate FourierTransform RealInnerProductSpace

private theorem measurePreserving_frequency_neg :
    MeasurePreserving (fun ξ : Space => -ξ) volume volume :=
  (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving

private theorem integral_comp_frequency_neg (f : Space → ℂ) :
    (∫ ξ, f (-ξ)) = ∫ ξ, f ξ :=
  measurePreserving_frequency_neg.integral_comp measurableEmbedding_neg f

/-- A spatial Fourier profile is Hermitian when reflection agrees with conjugation
almost everywhere in frequency. -/
@[expose] def hermitian_ae (f : Space → ℂ) : Prop :=
  ∀ᵐ ξ : Space, f (-ξ) = conj (f ξ)

/-- Changing a spatial profile on a null set preserves Hermitian symmetry. -/
theorem hermitian_ae.congr {f g : Space → ℂ} (hf : hermitian_ae f)
    (hfg : f =ᵐ[volume] g) : hermitian_ae g := by
  have hneg : ∀ᵐ ξ : Space, f (-ξ) = g (-ξ) :=
    measurePreserving_frequency_neg.quasiMeasurePreserving.ae hfg
  filter_upwards [hf, hfg, hneg] with ξ hξ he hne
  rw [← hne, hξ, he]

/-- Convolution preserves Hermitian symmetry. The integral identity holds at each
output frequency because both changes of the integration variable preserve volume. -/
theorem hermitian_ae.complexConvolution {f g : Space → ℂ}
    (hf : hermitian_ae f) (hg : hermitian_ae g) : hermitian_ae (complexConvolution f g) := by
  apply Filter.Eventually.of_forall
  intro ξ
  have hsub_measure : MeasurePreserving (fun η : Space => ξ - η) volume volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left volume ξ).comp measurePreserving_frequency_neg
  have hgsub : ∀ᵐ η : Space, g (-(ξ - η)) = conj (g (ξ - η)) :=
    hsub_measure.quasiMeasurePreserving.ae hg
  unfold NLW.complexConvolution
  rw [← integral_comp_frequency_neg (fun η : Space => f η * g (-ξ - η)), ← integral_conj]
  apply integral_congr_ae
  filter_upwards [hf, hgsub] with η hη hsub
  rw [neg_sub_neg, ← neg_sub ξ η, hη, hsub, map_mul]

/-- A finite left fold of convolutions preserves the symmetry of its accumulator
and all its entries. -/
theorem hermitian_ae.foldl_complexConvolution {f : Space → ℂ} {gs : List (Space → ℂ)}
    (hf : hermitian_ae f) (hgs : ∀ g ∈ gs, hermitian_ae g) :
    hermitian_ae (gs.foldl NLW.complexConvolution f) := by
  induction gs generalizing f with
  | nil => exact hf
  | cons g gs ih =>
    exact ih (hf.complexConvolution (hgs g (List.mem_cons_self ..)))
      (fun k hk => hgs k (List.mem_cons_of_mem _ hk))

/-- Convolving a coefficient with a finite family of Hermitian fields preserves
Hermitian symmetry, using the `List.ofFn` left-fold convention. -/
theorem hermitian_ae.fieldConvolution {n : ℕ} {c : Space → ℂ} {q : Fin n → Space → ℂ}
    (hc : hermitian_ae c) (hq : ∀ i, hermitian_ae (q i)) :
    hermitian_ae (fieldConvolution c q) := by
  apply hc.foldl_complexConvolution
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact hq i

/-- A real frequency weight that is even almost everywhere preserves spatial
Hermitian symmetry. -/
theorem hermitian_ae.smul_even {f : Space → ℂ} {w : Space → ℝ}
    (hf : hermitian_ae f) (hw : ∀ᵐ ξ : Space, w (-ξ) = w ξ) :
    hermitian_ae (fun ξ => w ξ • f ξ) := by
  filter_upwards [hf, hw] with ξ hξ hwξ
  rw [hξ, hwξ]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- The inverse Fourier transform of a Hermitian profile is fixed by conjugation
at every spatial point. This also applies to the total Bochner integral. -/
theorem hermitian_ae.conj_fourierInv {f : Space → ℂ} (hf : hermitian_ae f) (x : Space) :
    conj (𝓕⁻ f x) = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq', ← integral_conj]
  conv_rhs =>
    rw [← integral_comp_frequency_neg (fun ξ : Space =>
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I) • f ξ)]
  apply integral_congr_ae
  filter_upwards [hf] with ξ hξ
  simp only [hξ, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]

/-- In particular, the imaginary part of the inverse Fourier transform vanishes
pointwise. -/
theorem hermitian_ae.fourierInv_im_eq_zero {f : Space → ℂ} (hf : hermitian_ae f) (x : Space) :
    (𝓕⁻ f x).im = 0 :=
  Complex.conj_eq_iff_im.mp (hf.conj_fourierInv x)

/-- The real part of the inverse transform recovers the complex inverse transform
under the canonical embedding of the reals. -/
theorem hermitian_ae.ofReal_re_fourierInv {f : Space → ℂ} (hf : hermitian_ae f) (x : Space) :
    ((𝓕⁻ f x).re : ℂ) = 𝓕⁻ f x :=
  Complex.conj_eq_iff_re.mp (hf.conj_fourierInv x)

/-- The Fourier transform of a real-valued coefficient is Hermitian. -/
theorem hermitian_ae_fourier_ofReal (f : Space → ℝ) :
    hermitian_ae (𝓕 (fun y => (f y : ℂ))) := by
  apply Filter.Eventually.of_forall
  intro ξ
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]

section Joint

variable {A : Type*} [MeasurableSpace A]

/-- Hermitian symmetry on a joint measure, with reflection in frequency only. -/
@[expose] def joint_hermitian_ae (μ : Measure (A × Space)) (f : A × Space → ℂ) : Prop :=
  ∀ᵐ z ∂μ, f (z.1, -z.2) = conj (f z)

/-- The zero joint profile is Hermitian. -/
theorem joint_hermitian_ae.zero (μ : Measure (A × Space)) : joint_hermitian_ae μ 0 :=
  Filter.Eventually.of_forall fun _ => by simp

/-- Pointwise addition preserves symmetry on the same joint measure. -/
theorem joint_hermitian_ae.add {μ : Measure (A × Space)} {f g : A × Space → ℂ}
    (hf : joint_hermitian_ae μ f) (hg : joint_hermitian_ae μ g) :
    joint_hermitian_ae μ (f + g) := by
  filter_upwards [hf, hg] with z hfz hgz
  simp only [Pi.add_apply, hfz, hgz, map_add]

/-- Subtraction preserves Hermitian symmetry on the same joint measure. -/
theorem joint_hermitian_ae.sub {μ : Measure (A × Space)} {f g : A × Space → ℂ}
    (hf : joint_hermitian_ae μ f) (hg : joint_hermitian_ae μ g) :
    joint_hermitian_ae μ (f - g) := by
  filter_upwards [hf, hg] with z hfz hgz
  simp only [Pi.sub_apply, hfz, hgz, map_sub]

/-- A joint real weight that is even in frequency almost everywhere preserves
Hermitian symmetry. -/
theorem joint_hermitian_ae.smul_even {μ : Measure (A × Space)}
    {f : A × Space → ℂ} {w : A × Space → ℝ}
    (hf : joint_hermitian_ae μ f) (hw : ∀ᵐ z ∂μ, w (z.1, -z.2) = w z) :
    joint_hermitian_ae μ (fun z => w z • f z) := by
  filter_upwards [hf, hw] with z hfz hwz
  rw [hfz, hwz]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Multiplication by a real scalar preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.smul {μ : Measure (A × Space)} {f : A × Space → ℂ}
    (hf : joint_hermitian_ae μ f) (r : ℝ) : joint_hermitian_ae μ (r • f) :=
  hf.smul_even (w := fun _ => r) (Filter.Eventually.of_forall fun _ => rfl)

/-- Finite real linear combinations preserve Hermitian symmetry on an arbitrary
joint measure. -/
theorem joint_hermitian_ae.sum_smul {ι : Type*} {μ : Measure (A × Space)}
    (s : Finset ι) (r : ι → ℝ) (f : ι → A × Space → ℂ)
    (hf : ∀ i ∈ s, joint_hermitian_ae μ (f i)) :
    joint_hermitian_ae μ (∑ i ∈ s, r i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using joint_hermitian_ae.zero μ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).smul (r i)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Joint symmetry on a product measure gives spatial symmetry at almost every
parameter value. -/
theorem joint_hermitian_ae.ae_slice {μ : Measure A} {f : A → Space → ℂ}
    (hf : joint_hermitian_ae (μ.prod volume) (Function.uncurry f)) :
    ∀ᵐ a ∂μ, hermitian_ae (f a) :=
  Measure.ae_ae_of_ae_prod hf

/-- For a jointly measurable profile, almost-everywhere spatial symmetry on
almost every slice implies symmetry on the joint product measure. -/
theorem joint_hermitian_ae.of_ae_slice {μ : Measure A} {f : A → Space → ℂ}
    (hm : Measurable (Function.uncurry f)) (hf : ∀ᵐ a ∂μ, hermitian_ae (f a)) :
    joint_hermitian_ae (μ.prod volume) (Function.uncurry f) := by
  exact (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (hm.comp (measurable_fst.prodMk measurable_snd.neg))
      (Complex.continuous_conj.measurable.comp hm))).2 hf

/-- Jointly measurable Hermitian coefficients and fields have a Hermitian
field convolution on the parameter–frequency product measure. -/
theorem joint_hermitian_ae.fieldConvolution {μ : Measure A} {n : ℕ}
    {c : A → Space → ℂ} {q : Fin n → A → Space → ℂ}
    (hc : Measurable (Function.uncurry c)) (hq : ∀ i, Measurable (Function.uncurry (q i)))
    (hcs : joint_hermitian_ae (μ.prod volume) (Function.uncurry c))
    (hqs : ∀ i, joint_hermitian_ae (μ.prod volume) (Function.uncurry (q i))) :
    joint_hermitian_ae (μ.prod volume)
      (fun z => fieldConvolution (c z.1) (fun i => q i z.1) z.2) := by
  apply joint_hermitian_ae.of_ae_slice
    (f := fun a => NLW.fieldConvolution (c a) (fun i => q i a))
    (measurable_fieldConvolution hc hq)
  filter_upwards [hcs.ae_slice, ae_all_iff.mpr (fun i => (hqs i).ae_slice)] with a ha hqa
  exact ha.fieldConvolution hqa

/-- Product-measure symmetry makes the inverse transform real at every spatial
point for almost every parameter value. -/
theorem joint_hermitian_ae.ae_fourierInv_im_eq_zero {μ : Measure A} {f : A → Space → ℂ}
    (hf : joint_hermitian_ae (μ.prod volume) (Function.uncurry f)) :
    ∀ᵐ a ∂μ, ∀ x : Space, (𝓕⁻ (f a) x).im = 0 :=
  hf.ae_slice.mono fun _ ha => ha.fourierInv_im_eq_zero

end Joint

end NLW
