module

public import NLW.Scalar.WeightedBinary
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Group.Integral

/-! # Absolute convolution bounds for Fourier profiles

Integrable complex profiles on `Space` convolve in frequency to give products
of their inverse Fourier transforms. Real convolutions propagate absolute
majorants through binary products and through finite products with an initial factor.
-/

public section

namespace NLW

open MeasureTheory FourierTransform
open scoped Convolution

/-- Complex convolution on `Space` with respect to Euclidean volume. -/
@[expose] noncomputable def complexConvolution (f g : Space → ℂ) : Space → ℂ :=
  fun x => ∫ y, f y * g (x - y)

/-- The integral defining complex convolution agrees with Mathlib's convolution. -/
theorem complexConvolution_eq (f g : Space → ℂ) :
    complexConvolution f g = f ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure Space)] g := by
  funext x
  exact convolution_mul.symm

/-- The integrand defining complex convolution is integrable at almost every output. -/
theorem ae_integrable_complexConvolution_integrand {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    ∀ᵐ x : Space, Integrable (fun y => f y * g (x - y)) :=
  hf.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hg

/-- Complex convolution maps integrable frequency profiles to an integrable profile. -/
theorem integrable_complexConvolution {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) : Integrable (complexConvolution f g) := by
  rw [complexConvolution_eq]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg

/-- The inverse Fourier transform of a complex convolution is the product of the two
inverse transforms at every spatial point, in Mathlib's Fourier normalization. -/
theorem fourierInv_complexConvolution {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (x : Space) :
    𝓕⁻ (complexConvolution f g) x = 𝓕⁻ f x * 𝓕⁻ g x := by
  simp only [complexConvolution_eq, Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq hf hg (-x)

/-- Real convolution of integrable majorants bounds the norm of the complex convolution
almost everywhere. The input norm bounds already imply nonnegativity almost everywhere. -/
theorem norm_complexConvolution_le_realConvolution {f g : Space → ℂ} {F G : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hF : Integrable F) (hG : Integrable G)
    (hfF : ∀ᵐ y : Space, ‖f y‖ ≤ F y) (hgG : ∀ᵐ y : Space, ‖g y‖ ≤ G y) :
    ∀ᵐ x : Space, ‖complexConvolution f g x‖ ≤ realConvolution F G x := by
  filter_upwards [ae_integrable_complexConvolution_integrand hf hg,
    ae_integrable_realConvolution_integrand hF hG] with x hcomplex hreal
  have hgG_sub : ∀ᵐ y : Space, ‖g (x - y)‖ ≤ G (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hgG
  unfold complexConvolution realConvolution
  calc
    ‖∫ y : Space, f y * g (x - y)‖ ≤ ∫ y : Space, ‖f y * g (x - y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : Space, F y * G (x - y) := by
      apply integral_mono_ae hcomplex.norm hreal
      filter_upwards [hfF, hgG_sub] with y hy hz
      rw [norm_mul]
      exact mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy)

/-- A finite left fold of complex convolutions of integrable profiles is integrable. -/
theorem integrable_foldl_complexConvolution {f : Space → ℂ} {gs : List (Space → ℂ)}
    (hf : Integrable f) (hgs : ∀ g ∈ gs, Integrable g) :
    Integrable (gs.foldl complexConvolution f) := by
  induction gs generalizing f with
  | nil => exact hf
  | cons g gs ih =>
    exact ih (integrable_complexConvolution hf (hgs g (List.mem_cons_self ..)))
      (fun k hk => hgs k (List.mem_cons_of_mem _ hk))

/-- The inverse transform of a finite left fold of convolutions is the pointwise
product of the inverse transforms, including the initial factor. -/
theorem fourierInv_foldl_complexConvolution {f : Space → ℂ} {gs : List (Space → ℂ)}
    (hf : Integrable f) (hgs : ∀ g ∈ gs, Integrable g) (x : Space) :
    𝓕⁻ (gs.foldl complexConvolution f) x =
      𝓕⁻ f x * (gs.map (fun g : Space → ℂ => 𝓕⁻ g x)).prod := by
  induction gs generalizing f with
  | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih (integrable_complexConvolution hf hg) (fun k hk => hgs k (List.mem_cons_of_mem _ hk)),
      fourierInv_complexConvolution hf hg x, mul_assoc]

/-- A finite left fold of real convolutions of integrable majorants is integrable. -/
theorem integrable_foldl_realConvolution {F : Space → ℝ} {Gs : List (Space → ℝ)}
    (hF : Integrable F) (hGs : ∀ G ∈ Gs, Integrable G) :
    Integrable (Gs.foldl realConvolution F) := by
  induction Gs generalizing F with
  | nil => exact hF
  | cons G Gs ih =>
    exact ih (integrable_realConvolution hF (hGs G (List.mem_cons_self ..)))
      (fun K hK => hGs K (List.mem_cons_of_mem _ hK))

/-- Iterating real convolution on a list of majorants bounds the norm of the corresponding
iterated complex convolution almost everywhere. The two initial factors are also paired. -/
theorem norm_foldl_complexConvolution_le_foldl_realConvolution
    {f : Space → ℂ} {F : Space → ℝ} {gs : List ((Space → ℂ) × (Space → ℝ))}
    (hf : Integrable f) (hF : Integrable F) (hfF : ∀ᵐ y : Space, ‖f y‖ ≤ F y)
    (hgs : ∀ p ∈ gs, Integrable p.1 ∧ Integrable p.2 ∧ ∀ᵐ y : Space, ‖p.1 y‖ ≤ p.2 y) :
    ∀ᵐ x : Space, ‖(gs.map Prod.fst).foldl complexConvolution f x‖ ≤
      (gs.map Prod.snd).foldl realConvolution F x := by
  induction gs generalizing f F with
  | nil => exact hfF
  | cons p gs ih =>
    obtain ⟨hg, hG, hgG⟩ := hgs p (List.mem_cons_self ..)
    simp only [List.map_cons, List.foldl_cons]
    exact ih (integrable_complexConvolution hf hg) (integrable_realConvolution hF hG)
      (norm_complexConvolution_le_realConvolution hf hg hF hG hfF hgG)
      (fun q hq => hgs q (List.mem_cons_of_mem _ hq))

end NLW
