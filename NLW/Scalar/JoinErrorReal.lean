module

public import NLW.Scalar.HermitianField
public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinKernel

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Reality of the localized join

The real even physical cutoff gives real even frequency multipliers for the
join and its error. The same symmetry holds for every time derivative.
-/

public section

namespace NLW

open Filter FourierTransform MeasureTheory
open scoped ComplexConjugate FourierTransform SchwartzMap

variable {χ : 𝓢(Space, ℂ)} {h δ a : ℝ}

private theorem complexConvolution_ofReal_right {K : Space → ℂ}
    (hK : ∀ y, (K y).im = 0) (p : Space → ℝ) (x : Space) :
    complexConvolution K (fun y => (p y : ℂ)) x =
      ((∫ y, (K y).re * p (x - y) : ℝ) : ℂ) := by
  rw [complexConvolution, ← integral_complex_ofReal (f := fun y => (K y).re * p (x - y))]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change K y * (p (x - y) : ℂ) = (((K y).re * p (x - y) : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
    exact congrArg (fun z : ℂ => z * (p (x - y) : ℂ))
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hK y))).symm

private theorem even_complexConvolution {K p : Space → ℂ}
    (hK : Function.Even K) (hp : Function.Even p) :
    Function.Even (complexConvolution K p) := by
  intro x
  have hn : MeasurePreserving (fun y : Space => -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  rw [complexConvolution, ← hn.integral_comp measurableEmbedding_neg
    (fun y => K y * p (-x - y))]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change K (-y) * p (-x - -y) = K y * p (x - y)
    rw [hK y, neg_sub_neg, ← neg_sub x y, hp (x - y)]

private theorem deriv_complex_ofReal (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun b => (f b : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  change deriv (Complex.ofRealCLM ∘ f) t = _
  by_cases hf : DifferentiableAt ℝ f t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hc : ¬ DifferentiableAt ℝ (Complex.ofRealCLM ∘ f) t := by
      intro hd
      exact hf (Complex.reCLM.differentiableAt.comp t hd)
    rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

private theorem iteratedDeriv_complex_ofReal (i : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv i (fun b => (f b : ℂ)) t = ((iteratedDeriv i f t : ℝ) : ℂ) := by
  induction i generalizing t with
  | zero => simp only [iteratedDeriv_zero]
  | succ i ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    -- Apply the induction hypothesis as an identity of time profiles.
    exact (congrArg (fun g : ℝ → ℂ => deriv g t)
      (funext ih)).trans
      (deriv_complex_ofReal (iteratedDeriv i f) t)

/-- The uncut join symbol is even in frequency at every time. -/
theorem even_joinSymbol (h δ a : ℝ) :
    Function.Even (fun x : Space => joinSymbol h δ (a, x)) := by
  intro x
  simp only [joinSymbol, japaneseBracket_neg]

/-- The cutoff error is even in frequency. -/
theorem even_joinError (he : Function.Even χ) (h δ a : ℝ) :
    Function.Even (joinError χ h δ a) := by
  have hp : Function.Even (fun x => (joinSymbol h δ (a, x) : ℂ)) :=
    fun x => congrArg Complex.ofReal (even_joinSymbol h δ a x)
  intro x
  have hp' : (joinSymbol h δ (a, -x) : ℂ) = (joinSymbol h δ (a, x) : ℂ) := hp x
  simp only [joinError, even_complexConvolution (even_fourier_of_even he) hp x, hp']

/-- The order-zero cutoff error is the embedded real frequency convolution
error for the Fourier transform of the actual physical cutoff. -/
theorem joinError_eq_ofReal_integral (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (x : Space) :
    joinError χ h δ a x =
      ((∫ y, ((𝓕 χ) y).re * joinSymbol h δ (a, x - y)) - joinSymbol h δ (a, x) : ℝ) := by
  rw [joinError, complexConvolution_ofReal_right (im_fourier_eq_zero_of_real_even he hr),
    Complex.ofReal_sub]

/-- The real part of the cutoff error recovers the complex error. -/
theorem ofReal_re_joinError (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0)
    (x : Space) : ((joinError χ h δ a x).re : ℂ) = joinError χ h δ a x := by
  rw [joinError_eq_ofReal_integral he hr, Complex.ofReal_re]

/-- Reflection commutes with each actual time derivative of the cutoff error. -/
theorem even_iteratedDeriv_joinError (he : Function.Even χ) (i : ℕ) (h δ a : ℝ) :
    Function.Even (fun x : Space => iteratedDeriv i (fun b => joinError χ h δ b x) a) := by
  intro x
  exact congrArg (fun g : ℝ → ℂ => iteratedDeriv i g a)
    (funext fun b => even_joinError he h δ b x)

/-- Every complex time derivative of the cutoff error is the embedded time
derivative of its real part. -/
theorem iteratedDeriv_joinError_eq_ofReal_iteratedDeriv_re (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) (x : Space) :
    iteratedDeriv i (fun b => joinError χ h δ b x) a =
      ((iteratedDeriv i (fun b => (joinError χ h δ b x).re) a : ℝ) : ℂ) :=
  (congrArg (fun g : ℝ → ℂ => iteratedDeriv i g a)
    (funext fun _ => (ofReal_re_joinError he hr x).symm)).trans
    (iteratedDeriv_complex_ofReal i _ a)

/-- Each time derivative of the cutoff error has zero imaginary part. -/
theorem im_iteratedDeriv_joinError_eq_zero (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0)
    (i : ℕ) (x : Space) :
    (iteratedDeriv i (fun b => joinError χ h δ b x) a).im = 0 := by
  rw [iteratedDeriv_joinError_eq_ofReal_iteratedDeriv_re he hr, Complex.ofReal_im]

/-- Taking the real part of the first complex time derivative agrees with
differentiating the real part in time. -/
theorem re_deriv_joinError (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0) (x : Space) :
    (deriv (fun b => joinError χ h δ b x) a).re =
      deriv (fun b => (joinError χ h δ b x).re) a := by
  rw [← iteratedDeriv_one, iteratedDeriv_joinError_eq_ofReal_iteratedDeriv_re he hr,
    Complex.ofReal_re, iteratedDeriv_one]

/-- On the smooth tail, the complex time jet is the embedded real convolution
error of the corresponding jet of the uncut symbol. -/
theorem iteratedDeriv_joinError_eq_ofReal_integral (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (hh : 0 < h)
    (i : ℕ) (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (x : Space) :
    iteratedDeriv i (fun b => joinError χ h δ b x) a =
      ((∫ y, ((𝓕 χ) y).re * iteratedDeriv i (fun b => joinSymbol h δ (b, x - y)) a) -
      iteratedDeriv i (fun b => joinSymbol h δ (b, x)) a : ℝ) := by
  rw [iteratedDeriv_joinError_eq χ hh i ha,
    complexConvolution_ofReal_right (im_fourier_eq_zero_of_real_even he hr), Complex.ofReal_sub]

/-- On the smooth tail, the first derivative uses the real convolution of the
Fourier-transformed cutoff against the actual derivative of the uncut symbol. -/
theorem deriv_joinError_eq_ofReal_integral (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0)
    (hh : 0 < h) (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (x : Space) :
    deriv (fun b => joinError χ h δ b x) a =
      ((∫ y, ((𝓕 χ) y).re * joinSymbolDt h δ (a, x - y)) - joinSymbolDt h δ (a, x) : ℝ) := by
  rw [← iteratedDeriv_one, iteratedDeriv_joinError_eq_ofReal_integral he hr hh 1 ha]
  simp only [iteratedDeriv_one, joinSymbolDt]

/-- The multiplier of the localized join (P_s), with the cutoff correction
added to the uncut symbol. -/
@[expose] noncomputable def localizedJoinSymbol (χ : 𝓢(Space, ℂ)) (h δ a : ℝ) (x : Space) : ℂ :=
  (joinSymbol h δ (a, x) : ℂ) + joinError χ h δ a x

/-- The localized symbol is exactly the Fourier convolution defining the join. -/
theorem localizedJoinSymbol_eq (χ : 𝓢(Space, ℂ)) (h δ a : ℝ) (x : Space) :
    localizedJoinSymbol χ h δ a x =
      complexConvolution (↑(𝓕 χ : 𝓢(Space, ℂ))) (fun y => (joinSymbol h δ (a, y) : ℂ)) x := by
  rw [localizedJoinSymbol, joinError, add_sub_cancel]

/-- Time jets of the localized multiplier are even in frequency. -/
theorem even_iteratedDeriv_localizedJoinSymbol (he : Function.Even χ)
    (i : ℕ) (h δ a : ℝ) :
    Function.Even (fun x : Space => iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a) := by
  intro x
  refine congrArg (fun g : ℝ → ℂ => iteratedDeriv i g a) (funext fun b => ?_)
  have hp : joinSymbol h δ (b, -x) = joinSymbol h δ (b, x) := even_joinSymbol h δ b x
  rw [localizedJoinSymbol, localizedJoinSymbol, hp, even_joinError he h δ b x]

/-- The complex time jet of the localized multiplier is the embedded time jet
of its real part. -/
theorem iteratedDeriv_localizedJoinSymbol_eq_ofReal_iteratedDeriv_re (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) (x : Space) :
    iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a =
      ((iteratedDeriv i (fun b => (localizedJoinSymbol χ h δ b x).re) a : ℝ) : ℂ) := by
  have hreal (b : ℝ) : localizedJoinSymbol χ h δ b x =
      ((localizedJoinSymbol χ h δ b x).re : ℂ) := by
    rw [localizedJoinSymbol_eq, complexConvolution_ofReal_right
      (im_fourier_eq_zero_of_real_even he hr), Complex.ofReal_re]
  exact (congrArg (fun g : ℝ → ℂ => iteratedDeriv i g a) (funext hreal)).trans
    (iteratedDeriv_complex_ofReal i _ a)

/-- Embedding the real part recovers each complex time jet of the cutoff error. -/
theorem ofReal_re_iteratedDeriv_joinError (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) (x : Space) :
    ((iteratedDeriv i (fun b => joinError χ h δ b x) a).re : ℂ) =
      iteratedDeriv i (fun b => joinError χ h δ b x) a := by
  rw [iteratedDeriv_joinError_eq_ofReal_iteratedDeriv_re he hr, Complex.ofReal_re]

/-- Embedding the real part recovers each complex time jet of the localized join. -/
theorem ofReal_re_iteratedDeriv_localizedJoinSymbol (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) (x : Space) :
    ((iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a).re : ℂ) =
      iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a := by
  rw [iteratedDeriv_localizedJoinSymbol_eq_ofReal_iteratedDeriv_re he hr, Complex.ofReal_re]

private theorem real_even_mul_hermitian_at {w f : Space → ℂ} {x : Space}
    (hw : w (-x) = w x) (hr : ((w x).re : ℂ) = w x) (hf : f (-x) = conj (f x)) :
    w (-x) * f (-x) = conj (w x * f x) := by
  rw [hw, hf, ← hr, map_mul, Complex.conj_ofReal]

/-- Multiplication by any time jet of the cutoff error preserves pointwise
Hermitian symmetry in frequency. -/
theorem joinError_jet_mul_hermitian (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) {f : Space → ℂ} {x : Space}
    (hf : f (-x) = conj (f x)) :
    iteratedDeriv i (fun b => joinError χ h δ b (-x)) a * f (-x) =
      conj (iteratedDeriv i (fun b => joinError χ h δ b x) a * f x) :=
  real_even_mul_hermitian_at (w := fun y => iteratedDeriv i (fun b => joinError χ h δ b y) a)
    (even_iteratedDeriv_joinError he i h δ a x)
    (ofReal_re_iteratedDeriv_joinError he hr i x) hf

/-- Multiplication by any time jet of the localized join preserves pointwise
Hermitian symmetry in frequency. -/
theorem localizedJoinSymbol_jet_mul_hermitian (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) {f : Space → ℂ} {x : Space}
    (hf : f (-x) = conj (f x)) :
    iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b (-x)) a * f (-x) =
      conj (iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a * f x) :=
  real_even_mul_hermitian_at
    (w := fun y => iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b y) a)
    (even_iteratedDeriv_localizedJoinSymbol he i h δ a x)
    (ofReal_re_iteratedDeriv_localizedJoinSymbol he hr i x) hf

/-- Multiplication by a time jet of the cutoff error preserves spatial
Hermitian symmetry almost everywhere. -/
theorem hermitian_ae.joinError_jet_mul {f : Space → ℂ} (hf : hermitian_ae f)
    (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0) (i : ℕ) :
    hermitian_ae (fun x => iteratedDeriv i (fun b => joinError χ h δ b x) a * f x) :=
  hf.mono fun _ hx => joinError_jet_mul_hermitian he hr i hx

/-- Multiplication by a time jet of the localized join preserves spatial
Hermitian symmetry almost everywhere. -/
theorem hermitian_ae.localizedJoinSymbol_jet_mul {f : Space → ℂ} (hf : hermitian_ae f)
    (he : Function.Even χ) (hr : ∀ y, (χ y).im = 0) (i : ℕ) :
    hermitian_ae (fun x => iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a * f x) :=
  hf.mono fun _ hx => localizedJoinSymbol_jet_mul_hermitian he hr i hx

/-- Multiplication by a time jet of the cutoff error preserves Hermitian
symmetry on almost every time slice. -/
theorem ae_hermitian_joinError_jet_mul {μ : Measure ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ᵐ a ∂μ, hermitian_ae (f a)) (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) :
    ∀ᵐ a ∂μ, hermitian_ae
      (fun x => iteratedDeriv i (fun b => joinError χ h δ b x) a * f a x) :=
  hf.mono fun _ hfa => hfa.joinError_jet_mul he hr i

/-- Multiplication by a time jet of the localized join preserves Hermitian
symmetry on almost every time slice. -/
theorem ae_hermitian_localizedJoinSymbol_jet_mul {μ : Measure ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ᵐ a ∂μ, hermitian_ae (f a)) (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) :
    ∀ᵐ a ∂μ, hermitian_ae
      (fun x => iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b x) a * f a x) :=
  hf.mono fun _ hfa => hfa.localizedJoinSymbol_jet_mul he hr i

/-- Multiplication by a time jet of the localized join preserves joint
Hermitian symmetry with respect to any time-frequency measure. -/
theorem joint_hermitian_ae.localizedJoinSymbol_jet_mul {μ : Measure (ℝ × Space)}
    {f : ℝ × Space → ℂ} (hf : joint_hermitian_ae μ f) (he : Function.Even χ)
    (hr : ∀ y, (χ y).im = 0) (i : ℕ) :
    joint_hermitian_ae μ
      (fun z => iteratedDeriv i (fun b => localizedJoinSymbol χ h δ b z.2) z.1 * f z) :=
  hf.mono fun z hz =>
    localizedJoinSymbol_jet_mul_hermitian (f := fun x => f (z.1, x)) he hr i hz

end NLW
