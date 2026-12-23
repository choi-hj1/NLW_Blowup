module

public import NLW.Angular.ConvolutionRing
public import NLW.Angular.MeanReconstruction
public import NLW.Angular.RealSeries

import NLW.Angular.CharacterDerivative
import NLW.Angular.ResonantMean

/-! # Cancellation in the joint and torus means of the inward profiles -/

public section

namespace NLW

/-- The wave coefficients of the fast radial derivative `∂ₓ`. -/
@[expose] noncomputable def latticeAxialDerivative (d : ℕ) (f : WaveLattice → ℂ)
    (m : WaveLattice) : ℂ :=
  latticeCharDerivativeMultiplier d 0 1 m * f m

/-- The radial derivative multiplier vanishes at every mode with zero radial label. -/
theorem lattice_axial_derivative_eq_zero_of_snd_eq_zero (d : ℕ) (f : WaveLattice → ℂ)
    {m : WaveLattice} (hm : m.2 = 0) : latticeAxialDerivative d f m = 0 := by
  simp only [latticeAxialDerivative, latticeCharDerivativeMultiplier, hm, quadValue,
    Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, add_zero, zero_div, zero_mul,
    sub_zero, Complex.ofReal_zero]

/-- The fast radial derivative has zero joint constant coefficient. -/
@[simp] theorem lattice_axial_derivative_zero (d : ℕ) (f : WaveLattice → ℂ) :
    latticeAxialDerivative d f 0 = 0 :=
  lattice_axial_derivative_eq_zero_of_snd_eq_zero d f rfl

/-- Taking the fast radial derivative preserves rapid decay. -/
theorem RapidLattice.axial_derivative {f : WaveLattice → ℂ} (hf : RapidLattice f) (d : ℕ) :
    RapidLattice (latticeAxialDerivative d f) :=
  hf.mul_char_derivative_multiplier d 0 1

/-- Taking the fast radial derivative preserves the conjugate symmetry of real profiles. -/
theorem LatticeConjSymmetric.axial_derivative {f : WaveLattice → ℂ}
    (hf : LatticeConjSymmetric f) (d : ℕ) : LatticeConjSymmetric (latticeAxialDerivative d f) :=
  hf.mul_char_derivative_multiplier d 0 1

/-- The analytic fast radial derivative reconstructs the multiplied coefficients. -/
theorem lattice_axial_deriv_reconstruct {f : WaveLattice → ℂ} (hf : RapidLattice f) (d : ℕ) :
    latticeDirectionalDeriv 0 1 (latticeReconstruct d f) =
      latticeReconstruct d (latticeAxialDerivative d f) :=
  lattice_directional_deriv_reconstruct hf 0 1

/-- Convolution with an angularly constant family preserves vanishing at zero angular labels. -/
theorem lattice_conv_eq_zero_of_zero_angular_support_right {f g : WaveLattice → ℂ}
    (hf : ∀ m, m.1 = 0 → f m = 0) (hg : ∀ m, m.1 ≠ 0 → g m = 0)
    {n : WaveLattice} (hn : n.1 = 0) : latticeConv f g n = 0 := by
  rw [latticeConv]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  by_cases hm : m.1 = 0
  · rw [hf m hm, zero_mul]
  · have hdiff : (n - m).1 ≠ 0 := by
      simpa only [Prod.fst_sub, hn, zero_sub, neg_ne_zero] using hm
    rw [hg (n - m) hdiff, mul_zero]

/-- The axial derivative kills the entire angular projection of a convolution of
two families supported on resonances with nonzero angular label. -/
theorem lattice_axial_derivative_conv_eq_zero_of_resonant_support {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {f g : WaveLattice → ℂ}
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 = 0 → g m = 0)
    (hfRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → f m = 0)
    (hgRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → g m = 0)
    {n : WaveLattice} (hn : n.1 = 0) :
    latticeAxialDerivative d (latticeConv f g) n = 0 := by
  by_cases hr : n.2 = 0
  · exact lattice_axial_derivative_eq_zero_of_snd_eq_zero d _ hr
  · rw [latticeAxialDerivative,
      lattice_conv_eq_zero_of_resonant_support_of_fst_eq_zero hP hd
        hfAngular hgAngular hfRes hgRes hn hr, mul_zero]

/-- At every zero angular label, the fast radial derivative of the profile product
depends only on the remainder `v`. The angularly constant part `h` and the
nonconstant resonant part `u` both drop out. -/
theorem lattice_axial_derivative_conv_add_eq_of_fst_eq_zero {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {q h u v : WaveLattice → ℂ}
    (hq : RapidLattice q) (hh : RapidLattice h) (hu : RapidLattice u)
    (hv : RapidLattice v)
    (hqAngular : ∀ m, m.1 = 0 → q m = 0) (hhAngular : ∀ m, m.1 ≠ 0 → h m = 0)
    (huAngular : ∀ m, m.1 = 0 → u m = 0)
    (hqRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → q m = 0)
    (huRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → u m = 0)
    {n : WaveLattice} (hn : n.1 = 0) :
    latticeAxialDerivative d (latticeConv q (h + u + v)) n =
      latticeAxialDerivative d (latticeConv q v) n := by
  have huZero := lattice_axial_derivative_conv_eq_zero_of_resonant_support hP hd
    hqAngular huAngular hqRes huRes hn
  unfold latticeAxialDerivative at huZero ⊢
  rw [lattice_conv_add_right hq (hh.add hu) hv, lattice_conv_add_right hq hh hu,
    lattice_conv_eq_zero_of_zero_angular_support_right hqAngular hhAngular hn,
    zero_add, mul_add, huZero, zero_add]

/-- Two rapid reconstructions have identical torus means if their coefficients
agree at every zero angular label. -/
theorem angular_mean_complex_lattice_reconstruct_congr {f g : WaveLattice → ℂ}
    (hf : RapidLattice f) (hg : RapidLattice g) (d : ℕ) (x : ℝ)
    (h : ∀ m, m.1 = 0 → f m = g m) :
    angularMeanComplex (fun θ ↦ latticeReconstruct d f θ x) =
      angularMeanComplex (fun θ ↦ latticeReconstruct d g θ x) := by
  rw [angular_mean_complex_lattice_reconstruct hf d 0 x,
    angular_mean_complex_lattice_reconstruct hg d 0 x]
  congr 1
  funext m
  by_cases hm : m.1 = 0
  · rw [ite_eq_left hm, ite_eq_left hm, h m hm]
  · rw [ite_eq_right hm, ite_eq_right hm]

private theorem lattice_reconstruct_mul {f g : WaveLattice → ℂ} (hf : RapidLattice f)
    (hg : RapidLattice g) (d : ℕ) :
    (fun θ x ↦ latticeReconstruct d f θ x * latticeReconstruct d g θ x) =
      latticeReconstruct d (latticeConv f g) := by
  funext θ x
  exact (lattice_series_lattice_conv d θ x hf hg).symm

/-- A rapid profile vanishing at zero angular labels times an angularly constant profile
has zero torus mean at every fast radial coordinate. -/
theorem angular_mean_complex_lattice_reconstruct_mul_eq_zero {f g : WaveLattice → ℂ}
    (hf : RapidLattice f) (hg : RapidLattice g)
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 ≠ 0 → g m = 0)
    (d : ℕ) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeReconstruct d f θ x * latticeReconstruct d g θ x) = 0 := by
  have hprod := congrArg (fun F ↦ angularMeanComplex (fun θ ↦ F θ x))
    (lattice_reconstruct_mul hf hg d)
  rw [hprod, angular_mean_complex_lattice_reconstruct (hf.conv hg) d 0 x]
  have hmask : (fun m ↦ if m.1 = 0 then latticeConv f g m else 0) = 0 := by
    funext m
    by_cases hm : m.1 = 0
    · simp only [ite_eq_left hm, Pi.zero_apply,
        lattice_conv_eq_zero_of_zero_angular_support_right hfAngular hgAngular hm]
    · simp only [ite_eq_right hm, Pi.zero_apply]
  rw [hmask, latticeReconstruct, lattice_series_zero]

/-- In the normalized torus mean of the fast radial derivative of the profile
product, both unknown components cancel at every fast radial coordinate. -/
theorem angular_mean_complex_axial_deriv_profile_product_eq {P d Λ : ℕ}
    (hP : 0 < P) (hd : 0 < d) {q h u v : WaveLattice → ℂ}
    (hq : RapidLattice q) (hh : RapidLattice h) (hu : RapidLattice u)
    (hv : RapidLattice v)
    (hqAngular : ∀ m, m.1 = 0 → q m = 0) (hhAngular : ∀ m, m.1 ≠ 0 → h m = 0)
    (huAngular : ∀ m, m.1 = 0 → u m = 0)
    (hqRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → q m = 0)
    (huRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → u m = 0) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeDirectionalDeriv 0 1
      (fun α t ↦ latticeReconstruct d q α t * latticeReconstruct d (h + u + v) α t) θ x) =
    angularMeanComplex (fun θ ↦ latticeDirectionalDeriv 0 1
      (fun α t ↦ latticeReconstruct d q α t * latticeReconstruct d v α t) θ x) := by
  have hfull := hq.conv ((hh.add hu).add hv)
  have hknown := hq.conv hv
  simp only [lattice_reconstruct_mul hq ((hh.add hu).add hv) d, lattice_reconstruct_mul hq hv d,
    lattice_axial_deriv_reconstruct hfull d, lattice_axial_deriv_reconstruct hknown d]
  exact angular_mean_complex_lattice_reconstruct_congr
    (hfull.axial_derivative d) (hknown.axial_derivative d) d x
    (fun _ hm ↦ lattice_axial_derivative_conv_add_eq_of_fst_eq_zero
      hP hd hq hh hu hv hqAngular hhAngular huAngular hqRes huRes hm)

end NLW
