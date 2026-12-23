module

public import NLW.Scalar.TemporalPhysicalProducts
public import NLW.Scalar.TemporalEquationProducts

import Mathlib.Tactic.Ring

/-! # Physical and Fourier sums for the temporal spatial operators

All spatial terms act on the same order-zero input and are reconstructed
in the common order-minus-two chart. Fourier symbols use cycles per unit length.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))
local notation "D[" i "]" => temporalSlicePartial i

/-- The physical derivatives listed in one coefficient term. -/
@[expose] def temporalSliceDerivatives (is : List (Fin 3)) (w : S') : S' :=
  is.foldr (fun i u ↦ ∂_{e[i]} u) w

/-- The test obtained by transposing the listed spatial derivatives in the
bilinear distribution pairing. In particular, two derivatives reverse order. -/
@[expose] def temporalDerivativeTest : List (Fin 3) → S → S
  | [], φ => φ
  | i :: is, φ => temporalDerivativeTest is (- ∂_{e[i]} φ)

private theorem derivative_pair (is : List (Fin 3)) (w : S') (φ : S) :
    temporalSliceDerivatives is w φ = w (temporalDerivativeTest is φ) := by
  induction is generalizing φ with
  | nil => rfl
  | cons i is ih =>
    exact (lineDerivOp_apply_apply _ _ _).trans (ih _)

/-- The spatial Fourier contribution of one physical coefficient, retaining
its diagonal constant and ordinary convolution with the full derivative symbol. -/
@[expose] def temporalUnscaledFourierTerm (is : List (Fin 3)) (c : ℂ) (a : S)
    (v : Space → ℂ) (ξ : Space) : ℂ :=
  c * (temporalSpatialDerivativeSymbol is ξ * v ξ) +
    ∫ η, a η * (temporalSpatialDerivativeSymbol is (ξ - η) * v (ξ - η))

/-- The symbol of one physical coordinate derivative in cycles per unit length. -/
theorem temporalSpatialDerivativeSymbol_single (i : Fin 3) (ξ : Space) :
    temporalSpatialDerivativeSymbol [i] ξ = 2 * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ) := by
  simp only [temporalSpatialDerivativeSymbol, mul_one]

/-- The symbol of two physical coordinate derivatives includes the negative
square of (2\pi). -/
theorem temporalSpatialDerivativeSymbol_pair (i j : Fin 3) (ξ : Space) :
    temporalSpatialDerivativeSymbol [i, j] ξ =
      -(2 * (Real.pi : ℂ)) ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) := by
  simp only [temporalSpatialDerivativeSymbol, mul_one]
  calc
    _ = ((2 * (Real.pi : ℂ)) ^ 2 * (ξ i : ℂ) * (ξ j : ℂ)) * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- A physical coefficient term paired with a Schwartz test is an actual
Lebesgue integral of the inverse Fourier input against the differentiated
coefficient-times-test. -/
theorem temporal_slice_term_physical_pair (is : List (Fin 3)) (c : ℂ) (a : S)
    (u : L²) (φ : S) :
    let C := backwardBesselPhysicalCoefficient c a
    let ψ := temporalDerivativeTest is (SchwartzMap.smulLeftCLM ℂ C φ)
    Integrable (fun x ↦ ψ x * (𝓕⁻ u : L²) x) ∧
      smulLeftCLM ℂ C (temporalSliceDerivatives is (backwardBesselReconstruct 0 u)) φ =
        ∫ x, ψ x * (𝓕⁻ u : L²) x := by
  intro C ψ
  have h0 : backwardBesselReconstruct 0 u = ((𝓕⁻ u : L²) : S') := by
    simpa only [besselPotential_zero, ContinuousLinearMap.id_apply] using
      besselPotential_backwardBesselReconstruct 0 u
  refine ⟨(ψ.memLp 2 (by norm_num) dx).integrable_mul (Lp.memLp _), ?_⟩
  rw [smulLeftCLM_apply_apply, derivative_pair, h0, Lp.toTemperedDistribution_apply]
  rfl

private def reconstructCLM (s : ℝ) : L² →L[ℂ] S' :=
  (besselPotential Space ℂ (-s)).comp
    ((fourierInvCLM ℂ S').comp (Lp.toTemperedDistributionCLM ℂ dx 2))

private theorem reconstructCLM_apply (s : ℝ) (u : L²) :
    reconstructCLM s u = backwardBesselReconstruct s u := by
  change besselPotential Space ℂ (-s) (𝓕⁻ (u : S')) = _
  apply (besselPotential_neg_apply_eq_iff s _ _).2
  rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]

private theorem temporal_term_chart {v : Space → ℂ} {u : L²} (hu : ⇑u =ᵐ[dx] v)
    (is : List (Fin 3)) (hlen : is.length ≤ 2) (c : ℂ) (a : S) :
    (∀ᵐ ξ ∂dx, Integrable
      (fun η ↦ a η * (temporalSpatialDerivativeSymbol is (ξ - η) * v (ξ - η)))) ∧
    ∃ z : L², backwardBesselReconstruct (-2) z =
      smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a)
        (temporalSliceDerivatives is (backwardBesselReconstruct 0 u)) ∧
      ⇑z =ᵐ[dx] fun ξ ↦ bw[-2] ξ * temporalUnscaledFourierTerm is c a v ξ := by
  have hu' : ⇑u =ᵐ[dx] fun ξ ↦ bw[0] ξ * v ξ := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hu
  obtain ⟨hi, z, hz, hzae⟩ := temporal_physical_product_slice 0 is.length c a
    (hasTemperateGrowth_temporalSpatialDerivativeSymbol is)
    (norm_temporalSpatialDerivativeSymbol_le is) hu'
  have hprofile : ⇑z =ᵐ[dx] fun ξ ↦ bw[0 - (is.length : ℤ)] ξ *
      temporalUnscaledFourierTerm is c a v ξ := hzae
  obtain ⟨hl, hlae⟩ := temporal_fourier_reconstruct_lower (0 - (is.length : ℤ))
    (2 - is.length) hprofile
  have horder : (0 : ℤ) - (is.length : ℤ) - ((2 - is.length : ℕ) : ℤ) = -2 := by
    omega
  rw [horder] at hl hlae
  refine ⟨hi, backwardBesselLower (2 - is.length) z, ?_, hlae⟩
  rw [← show ((-2 : ℤ) : ℝ) = -2 by norm_num, hl, hz,
    fourierMultiplier_temporalSpatialDerivativeSymbol]
  norm_num only [Int.cast_zero, temporalSliceDerivatives]

/-- A finite sum of physical coefficient terms has a single order-minus-two
representative. Its unweighted Fourier profile is the sum of the exact diagonal
and convolution terms, and its physical test pairing is the sum of their
integration-by-parts pairings. -/
theorem temporal_physical_finset_sum {ι : Type*} (J : Finset ι)
    (is : ι → List (Fin 3)) (c : ι → ℂ) (a : ι → S)
    (hlen : ∀ j ∈ J, (is j).length ≤ 2) {v : Space → ℂ} {u : L²} (hu : ⇑u =ᵐ[dx] v) :
    let F := fun ξ ↦ ∑ j ∈ J, temporalUnscaledFourierTerm (is j) (c j) (a j) v ξ
    let w := backwardBesselReconstruct 0 u
    let P := ∑ j ∈ J, smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c j) (a j))
      (temporalSliceDerivatives (is j) w)
    (∀ j ∈ J, ∀ᵐ ξ ∂dx, Integrable (fun η ↦
      a j η * (temporalSpatialDerivativeSymbol (is j) (ξ - η) * v (ξ - η)))) ∧
    ∃ z : L², backwardBesselReconstruct (-2) z = P ∧
      (⇑z =ᵐ[dx] fun ξ ↦ bw[-2] ξ * F ξ) ∧
      (∀ φ : S, P φ =
        ∑ j ∈ J, ∫ x, temporalDerivativeTest (is j) (SchwartzMap.smulLeftCLM ℂ
          (backwardBesselPhysicalCoefficient (c j) (a j)) φ) x * (𝓕⁻ u : L²) x) ∧
      ∀ φ : S, Integrable (fun ξ ↦ (𝓕⁻ φ : S) ξ * F ξ) ∧
        P φ = ∫ ξ, (𝓕⁻ φ : S) ξ * F ξ := by
  classical
  intro F w P
  have h j (hj : j ∈ J) := temporal_term_chart hu (is j) (hlen j hj) (c j) (a j)
  choose z hz hzae using fun j : J ↦ (h j j.property).2
  let Z : L² := ∑ j : J, z j
  have hZ : backwardBesselReconstruct (-2) Z = P := by
    rw [← reconstructCLM_apply, show Z = ∑ j : J, z j from rfl, map_sum]
    simp only [reconstructCLM_apply, hz, P, w, ← Finset.sum_attach J, Finset.attach_eq_univ]
  have hZae : ⇑Z =ᵐ[dx] fun ξ ↦ bw[-2] ξ * F ξ := by
    have hc : ⇑Z =ᵐ[dx] fun ξ ↦ ∑ j : J, z j ξ := by
      have hs : ∀ I : Finset J, (⇑(∑ j ∈ I, z j) : Space → ℂ) =ᵐ[dx]
          fun ξ ↦ ∑ j ∈ I, z j ξ := by
        intro I
        induction I using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero ℂ 2 dx)
        | insert j I hj ih =>
          simp only [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (z j) (∑ k ∈ I, z k), ih] with ξ hξ hI
          simpa only [Pi.add_apply, hI] using hξ
      exact hs Finset.univ
    filter_upwards [hc, ae_all_iff.2 hzae] with ξ hξ hj
    simp only [hξ, hj, F, Finset.mul_sum, ← Finset.sum_attach J, Finset.attach_eq_univ]
  refine ⟨fun j hj ↦ (h j hj).1, Z, hZ, hZae, ?_, ?_⟩
  · intro φ
    dsimp only [P]
    change PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ (∑ j ∈ J, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (temporal_slice_term_physical_pair (is j) (c j) (a j) u φ).2
  · intro φ
    have hp := temporal_fourier_reconstruct_pair (-2) hZae (𝓕⁻ φ : S)
    rw [Int.cast_neg, Int.cast_ofNat, hZ] at hp
    exact ⟨hp.1, by
      rw [← hp.2, ← fourierInv_apply, fourierInv_fourier_eq]⟩

/-- An exact physical derivative term expressed through the unit-symbol
convention of `TemporalFourierTerm`. The positive factor moved from the
symbol to both coefficient pieces is `(2 * π)^is.length`. -/
@[expose] def temporalExactFourierTerm (is : List (Fin 3)) (c : ℝ → ℂ) (a : ℝ → S)
    (hc : Measurable c) (ha : Measurable (fun z : ℝ × Space ↦ a z.1 z.2)) :
    TemporalFourierTerm where
  constant t := (((2 * Real.pi) ^ is.length : ℝ) : ℂ) * c t
  kernel z := (((2 * Real.pi) ^ is.length : ℝ) : ℂ) * a z.1 z.2
  measurable_constant := measurable_const.mul hc
  measurable_kernel := measurable_const.mul ha
  order := is.length
  symbol z := temporalSpatialDerivativeSymbol is z.2 / (((2 * Real.pi) ^ is.length : ℝ) : ℂ)
  measurable_symbol := (((hasTemperateGrowth_temporalSpatialDerivativeSymbol is).1.continuous.measurable).comp
    measurable_snd).div_const _
  norm_symbol_le z := norm_temporalSpatialDerivativeSymbol_div_le is z.2

/-- The exact normalization gives the full, unscaled operator from
`TemporalEquationProducts` pointwise, including the convolution term. -/
theorem temporalFourierOperator_exact (J : Finset ι) (is : ι → List (Fin 3))
    (c : ι → ℝ → ℂ) (a : ι → ℝ → S)
    (hc : ∀ j, Measurable (c j)) (ha : ∀ j, Measurable (fun z : ℝ × Space ↦ a j z.1 z.2))
    (v : ℝ × Space → ℂ) (t : ℝ) (ξ : Space) :
    temporalFourierOperator J (fun j ↦ temporalExactFourierTerm (is j) (c j) (a j) (hc j) (ha j))
      v (t, ξ) = ∑ j ∈ J, temporalUnscaledFourierTerm (is j) (c j t) (a j t) (fun x ↦ v (t, x)) ξ := by
  apply Finset.sum_congr rfl
  intro j _
  let d : ℂ := (((2 * Real.pi) ^ (is j).length : ℝ) : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (mul_pos zero_lt_two Real.pi_pos) _).ne'
  change (d * c j t) * ((temporalSpatialDerivativeSymbol (is j) ξ / d) * v (t, ξ)) +
      (∫ η, (d * a j t η) *
        ((temporalSpatialDerivativeSymbol (is j) (ξ - η) / d) * v (t, ξ - η))) =
      c j t * (temporalSpatialDerivativeSymbol (is j) ξ * v (t, ξ)) +
        ∫ η, a j t η * (temporalSpatialDerivativeSymbol (is j) (ξ - η) * v (t, ξ - η))
  have hcancel (A B C : ℂ) : (d * A) * ((B / d) * C) = A * (B * C) := by
    rw [div_eq_mul_inv]
    calc
      _ = (d * d⁻¹) * (A * (B * C)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]
  simp_rw [hcancel]

/-- Constant and Schwartz Fourier parts of a physical spatial coefficient at
one time. -/
structure TemporalCoefficientSlice where
  constant : ℂ
  profile : S

namespace TemporalCoefficientSlice

/-- The represented physical coefficient. -/
@[expose] def physical (p : TemporalCoefficientSlice) : Space → ℂ :=
  backwardBesselPhysicalCoefficient p.constant p.profile

/-- A purely spatially constant coefficient. -/
@[expose] def const (c : ℂ) : TemporalCoefficientSlice := ⟨c, 0⟩

/-- The sum of two coefficient profiles. -/
@[expose] def add (p q : TemporalCoefficientSlice) : TemporalCoefficientSlice :=
  ⟨p.constant + q.constant, p.profile + q.profile⟩

/-- Scalar multiplication of the constant and Fourier parts. -/
@[expose] def scale (c : ℂ) (p : TemporalCoefficientSlice) : TemporalCoefficientSlice :=
  ⟨c * p.constant, c • p.profile⟩

/-- The sum of three spatial coefficient profiles. -/
@[expose] def sum (p : Fin 3 → TemporalCoefficientSlice) : TemporalCoefficientSlice :=
  ⟨∑ i, (p i).constant, ∑ i, (p i).profile⟩

/-- A coordinate derivative, which removes the constant part. -/
@[expose] def spatialPartial (i : Fin 3) (p : TemporalCoefficientSlice) : TemporalCoefficientSlice :=
  ⟨0, 𝓕 (∂_{e[i]} (𝓕⁻ p.profile : S))⟩

/-- The profile obtained by multiplying two physical coefficients. -/
@[expose] def mul (p q : TemporalCoefficientSlice) : TemporalCoefficientSlice :=
  let p₀ : S := 𝓕⁻ p.profile
  let q₀ : S := 𝓕⁻ q.profile
  ⟨p.constant * q.constant, 𝓕
    (p.constant • q₀ + q.constant • p₀ + SchwartzMap.smulLeftCLM ℂ (p₀ : Space → ℂ) q₀)⟩

private theorem physical_growth (p : TemporalCoefficientSlice) : p.physical.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const p.constant).add (𝓕⁻ p.profile : S).hasTemperateGrowth

private theorem physical_const (c : ℂ) : (const c).physical = fun _ ↦ c := by
  funext x
  simp only [const, physical, backwardBesselPhysicalCoefficient,
    ← fourierInvCLM_apply (R := ℂ), map_zero, zero_apply, add_zero]

private theorem physical_add (p q : TemporalCoefficientSlice) :
    (add p q).physical = p.physical + q.physical := by
  funext x
  simp only [add, physical, backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
    map_add, add_apply, Pi.add_apply]
  abel

private theorem physical_scale (c : ℂ) (p : TemporalCoefficientSlice) :
    (scale c p).physical = c • p.physical := by
  funext x
  simp only [scale, physical, backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
    map_smul, smul_apply, Pi.smul_apply, smul_eq_mul, mul_add]

private theorem physical_sum (p : Fin 3 → TemporalCoefficientSlice) :
    (sum p).physical = ∑ i, (p i).physical := by
  funext x
  simp only [sum, physical, backwardBesselPhysicalCoefficient, ← fourierInvCLM_apply (R := ℂ),
    map_sum, Finset.sum_apply, _root_.sum_apply, Finset.sum_add_distrib]

private theorem physical_partial (i : Fin 3) {p : TemporalCoefficientSlice} {f : Space → ℝ}
    (hf : p.physical = fun x ↦ (f x : ℂ)) :
    (spatialPartial i p).physical = fun x ↦ Complex.ofReal (D[i] f x) :=
  temporalSlicePartial_profile i p.constant p.profile hf

private theorem physical_mul {p q : TemporalCoefficientSlice} {f g : Space → ℝ}
    (hf : p.physical = fun x ↦ (f x : ℂ))
    (hg : q.physical = fun x ↦ (g x : ℂ)) :
    (mul p q).physical = fun x ↦ ((f * g) x : ℂ) :=
  temporalSliceMul_profile p.constant q.constant p.profile q.profile hf hg

end TemporalCoefficientSlice

/-- The first-order and zeroth-order slots of the first temporal coefficient
and its time derivative. -/
abbrev TemporalT1Index := Option (Fin 3)

/-- The slots of the second temporal coefficient, listed by derivative order
two, one, and zero. -/
abbrev TemporalT2Index := (Fin 3 × Fin 3) ⊕ TemporalT1Index

/-- The coordinate derivatives attached to the slots of the first temporal coefficient. -/
@[expose] def temporalT1Derivatives : TemporalT1Index → List (Fin 3)
  | none => []
  | some i => [i]

/-- The coordinate derivatives attached to the slots of the second temporal coefficient. -/
@[expose] def temporalT2Derivatives : TemporalT2Index → List (Fin 3)
  | .inl (i, j) => [i, j]
  | .inr k => temporalT1Derivatives k

/-- The Fourier coefficient data for all terms of the first temporal coefficient. -/
@[expose] def temporalT1Coefficients (b : ℝ) (B : Fin 3 → TemporalCoefficientSlice) :
    TemporalT1Index → TemporalCoefficientSlice
  | none => .add (.sum fun i ↦ .spatialPartial i (B i)) (.const (2 * (b : ℂ)))
  | some i => .scale 2 (B i)

/-- The Fourier coefficient data for all terms of the time derivative of the
first temporal coefficient. The input is the time derivative of the drift. -/
@[expose] def temporalDtT1Coefficients (Bt : Fin 3 → TemporalCoefficientSlice) :
    TemporalT1Index → TemporalCoefficientSlice
  | none => .sum fun i ↦ .spatialPartial i (Bt i)
  | some i => .scale 2 (Bt i)

/-- The zeroth-order drift coefficient, including the half-divergence and shift. -/
@[expose] def temporalTransportShift (b : ℝ) (B : Fin 3 → TemporalCoefficientSlice) :
    TemporalCoefficientSlice :=
  .add (.scale ((1 / 2 : ℝ) : ℂ) (.sum fun i ↦ .spatialPartial i (B i))) (.const (b : ℂ))

/-- The expanded second temporal coefficient. Terms with the same ordered
derivative share a slot. The metric is passed in physical divergence order,
and the zeroth-order slot includes the spatial potential W₀. -/
@[expose] def temporalT2Coefficients (b : ℝ) (B Bt : Fin 3 → TemporalCoefficientSlice)
    (g : Fin 3 → Fin 3 → TemporalCoefficientSlice) (W₀ : TemporalCoefficientSlice) :
    TemporalT2Index → TemporalCoefficientSlice
  | .inl (i, j) => .add (.mul (B i) (B j)) (.scale (-1) (g i j))
  | .inr (some j) =>
    let c := temporalTransportShift b B
    .add (.add (Bt j) (.sum fun i ↦
      .add (.mul (B i) (.spatialPartial i (B j))) (.scale (-1) (.spatialPartial i (g i j)))))
      (.add (.mul (B j) c) (.mul c (B j)))
  | .inr none =>
    let c := temporalTransportShift b B
    .add (.add (.scale ((1 / 2 : ℝ) : ℂ) (.sum fun i ↦ .spatialPartial i (Bt i)))
      (.sum fun i ↦ .mul (B i) (.spatialPartial i c))) (.add (.mul c c) W₀)

/-- A finite coefficient table acting as a physical distribution. -/
@[expose] def temporalPhysicalOperator (J : Finset ι) (is : ι → List (Fin 3))
    (a : ι → TemporalCoefficientSlice) (w : S') : S' :=
  ∑ j ∈ J, smulLeftCLM ℂ (a j).physical (temporalSliceDerivatives (is j) w)

local notation "M[" p "]" => smulLeftCLM ℂ (TemporalCoefficientSlice.physical p)
local notation "R" => temporalSliceMul

private theorem mul_profile_add (p q : TemporalCoefficientSlice) (w : S') :
    M[p.add q] w = M[p] w + M[q] w := by
  rw [TemporalCoefficientSlice.physical_add,
    smulLeftCLM_add p.physical_growth q.physical_growth, add_apply]

private theorem mul_profile_scale (c : ℂ) (p : TemporalCoefficientSlice) (w : S') :
    M[p.scale c] w = c • M[p] w := by
  rw [TemporalCoefficientSlice.physical_scale, smulLeftCLM_smul p.physical_growth, smul_apply]

private theorem mul_profile_neg (p : TemporalCoefficientSlice) (w : S') :
    M[p.scale (-1)] w = -M[p] w := by
  rw [mul_profile_scale]
  exact neg_one_smul ℂ (M[p] w)

private theorem mul_profile_sum (p : Fin 3 → TemporalCoefficientSlice) (w : S') :
    M[TemporalCoefficientSlice.sum p] w = ∑ i, M[p i] w := by
  rw [TemporalCoefficientSlice.physical_sum]
  rw [show (∑ i, (p i).physical) = fun x ↦ ∑ i, (p i).physical x from
    funext fun x ↦ Finset.sum_apply x _ _,
    smulLeftCLM_sum (fun i _ ↦ (p i).physical_growth)]
  exact _root_.sum_apply _ _ w

private theorem smulLeft_eq_sliceMul (f : Space → ℝ) :
    smulLeftCLM ℂ (fun x ↦ (f x : ℂ)) = R f := rfl

private theorem shift_physical (b : ℝ) (p : Fin 3 → TemporalCoefficientSlice)
    {β : Fin 3 → Space → ℝ} (hβ : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ)) :
    (temporalTransportShift b p).physical =
      fun x ↦ Complex.ofReal ((1 / 2 : ℝ) * (∑ i : Fin 3, D[i] (β i) x) + b) := by
  funext x
  simp only [temporalTransportShift, TemporalCoefficientSlice.physical_add,
    TemporalCoefficientSlice.physical_scale, TemporalCoefficientSlice.physical_sum,
    TemporalCoefficientSlice.physical_const, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    TemporalCoefficientSlice.physical_partial _ (hβ _), smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]

private theorem temporalT1_physical (b : ℝ) (p : Fin 3 → TemporalCoefficientSlice)
    {β : Fin 3 → Space → ℝ} (hβ : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ)) (w : S') :
    temporalPhysicalOperator Finset.univ temporalT1Derivatives (temporalT1Coefficients b p) w =
      (∑ i : Fin 3, R ((2 : ℝ) • β i) (∂_{e[i]} w)) +
        R (fun x ↦ (∑ i : Fin 3, D[i] (β i) x) + 2 * b) w := by
  simp only [temporalPhysicalOperator, Fintype.sum_option, temporalT1Derivatives,
    temporalT1Coefficients, temporalSliceDerivatives, List.foldr_nil, List.foldr_cons]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [TemporalCoefficientSlice.physical_scale, hβ]
    congr 2
    funext x
    simp [Complex.ofReal_mul, smul_eq_mul]
  · congr 2
    funext x
    simp only [TemporalCoefficientSlice.physical_add, TemporalCoefficientSlice.physical_sum,
      TemporalCoefficientSlice.physical_const, TemporalCoefficientSlice.physical_partial _ (hβ _),
      Pi.add_apply, Finset.sum_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sum]

private theorem temporalDtT1_physical (p : Fin 3 → TemporalCoefficientSlice)
    {β : Fin 3 → Space → ℝ} (hβ : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ)) (w : S') :
    temporalPhysicalOperator Finset.univ temporalT1Derivatives (temporalDtT1Coefficients p) w =
      (∑ i : Fin 3, R ((2 : ℝ) • β i) (∂_{e[i]} w)) +
        R (∑ i : Fin 3, D[i] (β i)) w := by
  simp only [temporalPhysicalOperator, Fintype.sum_option, temporalT1Derivatives,
    temporalDtT1Coefficients, temporalSliceDerivatives, List.foldr_nil, List.foldr_cons]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [TemporalCoefficientSlice.physical_scale, hβ]
    congr 2
    funext x
    simp [Complex.ofReal_mul, smul_eq_mul]
  · congr 2
    funext x
    simp only [TemporalCoefficientSlice.physical_sum, Finset.sum_apply,
      TemporalCoefficientSlice.physical_partial _ (hβ _), Complex.ofReal_sum]

private theorem temporalT2_physical (b : ℝ) (p pt : Fin 3 → TemporalCoefficientSlice)
    (m : Fin 3 → Fin 3 → TemporalCoefficientSlice) (q : TemporalCoefficientSlice)
    {β βt : Fin 3 → Space → ℝ} {g : Fin 3 → Fin 3 → Space → ℝ} {W₀ : Space → ℝ}
    (hβ : ∀ i, (p i).physical = fun x ↦ (β i x : ℂ))
    (hβt : ∀ i, (pt i).physical = fun x ↦ (βt i x : ℂ))
    (hg : ∀ i j, (m i j).physical = fun x ↦ (g i j x : ℂ))
    (hW : q.physical = fun x ↦ (W₀ x : ℂ)) (w : S') :
    let c := (1 / 2 : ℝ) • (∑ i : Fin 3, D[i] (β i)) + fun _ ↦ b
    temporalPhysicalOperator Finset.univ temporalT2Derivatives
      (temporalT2Coefficients b p pt m q) w =
      ((∑ i : Fin 3, R (βt i) (∂_{e[i]} w)) +
        R ((1 / 2 : ℝ) • ∑ i : Fin 3, D[i] (βt i)) w) +
      ((∑ i : Fin 3, ((∑ j : Fin 3, (R (β i * D[i] (β j)) (∂_{e[j]} w) +
          R (β i * β j) (∂_{e[i]} (∂_{e[j]} w)))) +
        (R (β i * D[i] c) w + R (β i * c) (∂_{e[i]} w)))) +
      ((∑ j : Fin 3, R (c * β j) (∂_{e[j]} w)) + R (c * c) w)) -
      (∑ i : Fin 3, ∑ j : Fin 3, (R (D[i] (g i j)) (∂_{e[j]} w) +
        R (g i j) (∂_{e[i]} (∂_{e[j]} w)))) + R W₀ w := by
  intro c
  have hc : (temporalTransportShift b p).physical = fun x ↦ (c x : ℂ) := by
    simpa only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
      shift_physical b p hβ
  have hdt : M[(TemporalCoefficientSlice.sum fun i ↦ (pt i).spatialPartial i).scale
      ((1 / 2 : ℝ) : ℂ)] w = R ((1 / 2 : ℝ) • ∑ i : Fin 3, D[i] (βt i)) w := by
    congr 2
    funext x
    simp only [TemporalCoefficientSlice.physical_scale, TemporalCoefficientSlice.physical_sum,
      Pi.smul_apply, Finset.sum_apply, TemporalCoefficientSlice.physical_partial _ (hβt _),
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [temporalPhysicalOperator, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option,
    temporalT2Derivatives, temporalT1Derivatives, temporalT2Coefficients, temporalSliceDerivatives,
    List.foldr_nil, List.foldr_cons, mul_profile_add, hdt]
  have hshiftpartial (i : Fin 3) :=
    TemporalCoefficientSlice.physical_partial i hc
  have hpart (i j : Fin 3) := TemporalCoefficientSlice.physical_partial i (hβ j)
  have hmetric (i j : Fin 3) := TemporalCoefficientSlice.physical_partial i (hg i j)
  simp only [mul_profile_add, mul_profile_neg, mul_profile_sum,
    TemporalCoefficientSlice.physical_mul (hβ _) (hβ _),
    TemporalCoefficientSlice.physical_mul (hβ _) (hpart _ _),
    TemporalCoefficientSlice.physical_mul (hβ _) (hshiftpartial _),
    TemporalCoefficientSlice.physical_mul (hβ _) hc,
    TemporalCoefficientSlice.physical_mul hc (hβ _), TemporalCoefficientSlice.physical_mul hc hc,
    hmetric, hg, hβt, hW, smulLeft_eq_sliceMul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [show (∑ j : Fin 3, ∑ i : Fin 3, R (β i * D[i] (β j)) (∂_{e[j]} w)) =
      ∑ i : Fin 3, ∑ j : Fin 3, R (β i * D[i] (β j)) (∂_{e[j]} w) from Finset.sum_comm,
    show (∑ j : Fin 3, ∑ i : Fin 3, R (D[i] (g i j)) (∂_{e[j]} w)) =
      ∑ i : Fin 3, ∑ j : Fin 3, R (D[i] (g i j)) (∂_{e[j]} w) from Finset.sum_comm]
  abel

/-- Recover the constant and Schwartz parts of a coefficient family at a time. -/
@[expose] def TemporalCoefficientSlice.ofFamily (p : BackwardBesselCoefficientFamily) (t : ℝ) :
    TemporalCoefficientSlice := ⟨p.constant t, p.profile t⟩

/-- Recover the constant and Schwartz parts of the time derivative at a time. -/
@[expose] def TemporalCoefficientSlice.ofFamilyDeriv
    (p : BackwardBesselCoefficientFamily) (t : ℝ) :
    TemporalCoefficientSlice := ⟨p.constantDeriv t, p.profileDeriv t⟩

/-- The spatial derivative terms in the first coefficient have order at most one. -/
theorem temporalT1Derivatives_length_le (j : TemporalT1Index) :
    (temporalT1Derivatives j).length ≤ 1 := by
  cases j <;> simp [temporalT1Derivatives]

/-- The spatial derivative terms in the second coefficient have order at most two. -/
theorem temporalT2Derivatives_length_le (j : TemporalT2Index) :
    (temporalT2Derivatives j).length ≤ 2 := by
  rcases j with ⟨i, j⟩ | j
  · change 2 ≤ 2
    exact le_rfl
  · exact (temporalT1Derivatives_length_le j).trans (by decide)

/-- The full first temporal operator is the negative of the order-minus-two
weak adjoint coefficient, with the sign required by the divergence-in-time
forcing. -/
theorem temporal_t1_physical_sum (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ)) (u : L²) :
    -backwardBesselReconstruct (-2) (backwardBesselWeakAdjointB 0 b v t u) =
      temporalPhysicalOperator Finset.univ temporalT1Derivatives
        (temporalT1Coefficients b fun i ↦ .ofFamily (v i) t) (backwardBesselReconstruct 0 u) :=
  (temporal_t1_coefficient_cases b t v B hB u).trans
    (temporalT1_physical b (fun i ↦ .ofFamily (v i) t) (fun i ↦ funext (hB i)) _).symm

/-- The full time derivative of the first operator is the lowered derivative
of the actual drift operator in the weak chart. -/
theorem temporal_dt1_physical_sum (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space)
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ)) (u : L²) :
    backwardBesselReconstruct (-2) (backwardBesselLower 1
      (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u)) =
      temporalPhysicalOperator Finset.univ temporalT1Derivatives
        (temporalDtT1Coefficients fun i ↦ .ofFamilyDeriv (v i) t) (backwardBesselReconstruct 0 u) :=
  (temporal_dt1_coefficient_cases b t v B hBt u).trans
    (temporalDtT1_physical (fun i ↦ .ofFamilyDeriv (v i) t) (fun i ↦ funext (hBt i)) _).symm

/-- The full second temporal coefficient agrees with the finite spatial
operator in the common chart. The matrix from the weak adjoint is in the
order used by `temporal_t2_coefficient_cases`. -/
theorem temporal_t2_physical_sum (b t : ℝ) (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W₀ : Space → ℝ) (V : TemporalCoefficientSlice)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ))
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ x, V.physical x = (W₀ x : ℂ)) (u : L²) :
    backwardBesselReconstruct (-2)
      (backwardBesselLower 1
          (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u) -
        backwardBesselAdjointC 0 b v m t u +
        backwardBesselCoefficient (-2) V.constant V.profile (backwardBesselLower 2 u)) =
      temporalPhysicalOperator Finset.univ temporalT2Derivatives
        (temporalT2Coefficients b (fun i ↦ .ofFamily (v i) t) (fun i ↦ .ofFamilyDeriv (v i) t)
          (fun i j ↦ .ofFamily (m i j) t) V) (backwardBesselReconstruct 0 u) :=
  (temporal_t2_coefficient_cases b t v m B d W₀ V.constant V.profile hB hBt hm hW u).trans
    (temporalT2_physical b (fun i ↦ .ofFamily (v i) t) (fun i ↦ .ofFamilyDeriv (v i) t)
      (fun i j ↦ .ofFamily (m i j) t) V (fun i ↦ funext (hB i)) (fun i ↦ funext (hBt i))
      (fun i j ↦ funext (hm j i)) (funext hW) _).symm

/-- The spatial Fourier profile of a physical coefficient table, using the
full symbols and the actual spatial convolution in every slot. -/
@[expose] def temporalPhysicalFourierSum (J : Finset ι) (is : ι → List (Fin 3))
    (a : ι → TemporalCoefficientSlice) (v : Space → ℂ) (ξ : Space) : ℂ :=
  ∑ j ∈ J, temporalUnscaledFourierTerm (is j) (a j).constant (a j).profile v ξ

/-- Any chart coordinates of a physical coefficient sum carry its exact
Fourier profile. Both the physical test pairing and the equivalent Fourier
test pairing are Lebesgue integrals. -/
theorem temporal_physical_operator_chart (J : Finset ι) (is : ι → List (Fin 3))
    (a : ι → TemporalCoefficientSlice) (hlen : ∀ j ∈ J, (is j).length ≤ 2)
    {v : Space → ℂ} {u z : L²} (hu : ⇑u =ᵐ[dx] v)
    (hz : backwardBesselReconstruct (-2) z =
      temporalPhysicalOperator J is a (backwardBesselReconstruct 0 u)) :
    let F := temporalPhysicalFourierSum J is a v
    (⇑z =ᵐ[dx] fun ξ ↦ bw[-2] ξ * F ξ) ∧
      ∀ φ : S,
        (backwardBesselReconstruct (-2) z φ =
          ∑ j ∈ J, ∫ x, temporalDerivativeTest (is j)
            (SchwartzMap.smulLeftCLM ℂ (a j).physical φ) x * (𝓕⁻ u : L²) x) ∧
        Integrable (fun ξ ↦ (𝓕⁻ φ : S) ξ * F ξ) ∧
        backwardBesselReconstruct (-2) z φ = ∫ ξ, (𝓕⁻ φ : S) ξ * F ξ := by
  intro F
  obtain ⟨_, z', hz', hzae, hphys, hfour⟩ := temporal_physical_finset_sum J is
    (fun j ↦ (a j).constant) (fun j ↦ (a j).profile) hlen hu
  have heq : z = z' := backwardBesselReconstruct_injective (-2) (hz.trans hz'.symm)
  refine ⟨heq ▸ hzae, fun φ ↦ ⟨?_, (hfour φ).1, ?_⟩⟩
  · rw [heq, hz']
    exact hphys φ
  · rw [heq, hz']
    exact (hfour φ).2

/-- The exact physical slices of a spacetime Fourier operator exist almost
everywhere. The same representative pairs with physical Schwartz tests and
with their inverse Fourier transforms, using the unscaled Fourier sum. -/
theorem temporal_physical_fourierOperator_ae {ν : Measure ℝ} [SFinite ν]
    (J : Finset ι) (is : ι → List (Fin 3)) (a : ι → ℝ → TemporalCoefficientSlice)
    (hc : ∀ j, Measurable (fun t ↦ (a j t).constant))
    (ha : ∀ j, Measurable (fun z : ℝ × Space ↦ (a j z.1).profile z.2))
    (hlen : ∀ j ∈ J, (is j).length ≤ 2) {v : ℝ × Space → ℂ}
    (hv : MemLp v 2 (ν.prod dx)) :
    let terms := fun j ↦ temporalExactFourierTerm (is j) (fun t ↦ (a j t).constant)
      (fun t ↦ (a j t).profile) (hc j) (ha j)
    let F := temporalFourierOperator J terms v
    ∀ᵐ t ∂ν, ∃ u z : L²,
      (⇑u =ᵐ[dx] fun ξ ↦ v (t, ξ)) ∧
      backwardBesselReconstruct (-2) z =
        temporalPhysicalOperator J is (fun j ↦ a j t) (backwardBesselReconstruct 0 u) ∧
      (⇑z =ᵐ[dx] fun ξ ↦ bw[-2] ξ * F (t, ξ)) ∧
      ∀ φ : S,
        (backwardBesselReconstruct (-2) z φ =
          ∑ j ∈ J, ∫ x, temporalDerivativeTest (is j)
            (SchwartzMap.smulLeftCLM ℂ (a j t).physical φ) x * (𝓕⁻ u : L²) x) ∧
        Integrable (fun ξ ↦ (𝓕⁻ φ : S) ξ * F (t, ξ)) ∧
        backwardBesselReconstruct (-2) z φ = ∫ ξ, (𝓕⁻ φ : S) ξ * F (t, ξ) := by
  intro terms F
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  filter_upwards [hi.prod_right_ae, hv.aestronglyMeasurable.prodMk_left] with t ht hm
  have ht' := (memLp_two_iff_integrable_sq_norm hm).2 ht
  obtain ⟨_, z, hz, _, _, _⟩ := temporal_physical_finset_sum J is
    (fun j ↦ (a j t).constant) (fun j ↦ (a j t).profile) hlen ht'.coeFn_toLp
  have hF (ξ : Space) :
      F (t, ξ) = temporalPhysicalFourierSum J is (fun j ↦ a j t) (fun x ↦ v (t, x)) ξ :=
    temporalFourierOperator_exact J is _ _ hc ha v t ξ
  refine ⟨ht'.toLp _, z, ht'.coeFn_toLp, hz, ?_⟩
  simp only [hF]
  exact temporal_physical_operator_chart J is (fun j ↦ a j t) hlen ht'.coeFn_toLp hz

/-- The two weak temporal forcing slices tested against a physical Schwartz
function. The cutoff is transferred to the test. The first slice is
`-T₁ w`, and the second is the source plus `(∂ₐ T₁) w - T₂ w`
minus the spatially constant temporal potential. The source and that
potential are supplied in the common order-minus-two chart. -/
theorem temporal_weak_forcing_physical_pair (b t : ℝ)
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W₀ : Space → ℝ) (V : TemporalCoefficientSlice)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ))
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ x, V.physical x = (W₀ x : ℂ)) (u F P : L²) (χ φ : S) :
    let w := backwardBesselReconstruct 0 u
    let β := fun i ↦ TemporalCoefficientSlice.ofFamily (v i) t
    let βt := fun i ↦ TemporalCoefficientSlice.ofFamilyDeriv (v i) t
    let g := fun i j ↦ TemporalCoefficientSlice.ofFamily (m i j) t
    let ψ := SchwartzMap.smulLeftCLM ℂ (χ : Space → ℂ) φ
    let T₁ := temporalPhysicalOperator Finset.univ temporalT1Derivatives (temporalT1Coefficients b β) w
    let dtT₁ := temporalPhysicalOperator Finset.univ temporalT1Derivatives (temporalDtT1Coefficients βt) w
    let T₂ := temporalPhysicalOperator Finset.univ temporalT2Derivatives
      (temporalT2Coefficients b β βt g V) w
    let h₁ := temporalPDECutoff (-2) χ (backwardBesselWeakAdjointB 0 b v t u)
    let h₂ := temporalPDECutoff (-2) χ
      (F - backwardBesselCoefficient (-2) V.constant V.profile (backwardBesselLower 2 u) +
        backwardBesselAdjointC 0 b v m t u - P)
    backwardBesselReconstruct (-2) h₁ φ = -T₁ ψ ∧
      backwardBesselReconstruct (-2) h₂ φ =
        backwardBesselReconstruct (-2) F ψ + dtT₁ ψ - T₂ ψ -
          backwardBesselReconstruct (-2) P ψ := by
  intro w β βt g ψ T₁ dtT₁ T₂ h₁ h₂
  have hcut (z : L²) :
      backwardBesselReconstruct (-2) (temporalPDECutoff (-2) χ z) φ =
        backwardBesselReconstruct (-2) z ψ := by
    have h := backwardBesselReconstruct_temporalPDECutoff (-2) χ z
    simp only [Int.cast_neg, Int.cast_ofNat] at h
    rw [h, smulLeftCLM_apply_apply]
  have hFirst := temporal_t1_physical_sum b t v B hB u
  have hDeriv := temporal_dt1_physical_sum b t v B hBt u
  have hSecond := temporal_t2_physical_sum b t v m B d W₀ V hB hBt hm hW u
  constructor
  · rw [hcut, ← show _ = T₁ from hFirst, neg_apply, neg_neg]
  · rw [hcut, ← show _ = dtT₁ from hDeriv, ← show _ = T₂ from hSecond]
    simp only [← reconstructCLM_apply, map_add, map_sub, add_apply, sub_apply]
    abel


/-- In the common order-minus-two chart, the actual three weak coefficients
have the complete unscaled Fourier sums. The profile of the first coefficient
uses the negative of the weak adjoint coordinates. -/
theorem temporal_weak_coefficients_fourier_profiles (b t : ℝ)
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (B : ℝ × Space → Space) (d : Fin 3 → Fin 3 → ℝ × Space → ℝ)
    (W₀ : Space → ℝ) (V : TemporalCoefficientSlice)
    (hB : ∀ i x, backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x =
      (B (t, x) i : ℂ))
    (hBt : ∀ i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hm : ∀ i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ x, V.physical x = (W₀ x : ℂ))
    {u : L²} {f : Space → ℂ} (hu : ⇑u =ᵐ[dx] f) :
    let β := fun i ↦ TemporalCoefficientSlice.ofFamily (v i) t
    let βt := fun i ↦ TemporalCoefficientSlice.ofFamilyDeriv (v i) t
    let g := fun i j ↦ TemporalCoefficientSlice.ofFamily (m i j) t
    let z₁ := -backwardBesselWeakAdjointB 0 b v t u
    let zd := backwardBesselLower 1 (deriv (fun a ↦ (2 : ℂ) • backwardBesselDriftShift 0 b v a) t u)
    let z₂ := zd - backwardBesselAdjointC 0 b v m t u +
      backwardBesselCoefficient (-2) V.constant V.profile (backwardBesselLower 2 u)
    (⇑z₁ =ᵐ[dx] fun ξ ↦ bw[-2] ξ *
      temporalPhysicalFourierSum Finset.univ temporalT1Derivatives (temporalT1Coefficients b β) f ξ) ∧
    (⇑zd =ᵐ[dx] fun ξ ↦ bw[-2] ξ *
      temporalPhysicalFourierSum Finset.univ temporalT1Derivatives (temporalDtT1Coefficients βt) f ξ) ∧
    (⇑z₂ =ᵐ[dx] fun ξ ↦ bw[-2] ξ *
      temporalPhysicalFourierSum Finset.univ temporalT2Derivatives (temporalT2Coefficients b β βt g V) f ξ) := by
  intro β βt g z₁ zd z₂
  have h₁ : backwardBesselReconstruct (-2) z₁ =
      temporalPhysicalOperator Finset.univ temporalT1Derivatives
        (temporalT1Coefficients b β) (backwardBesselReconstruct 0 u) := by
    dsimp only [z₁]
    rw [← reconstructCLM_apply, map_neg, reconstructCLM_apply]
    exact temporal_t1_physical_sum b t v B hB u
  exact ⟨(temporal_physical_operator_chart _ _ _ (fun j _ ↦
      (temporalT1Derivatives_length_le j).trans (by decide)) hu h₁).1,
    (temporal_physical_operator_chart _ _ _ (fun j _ ↦
      (temporalT1Derivatives_length_le j).trans (by decide)) hu
        (temporal_dt1_physical_sum b t v B hBt u)).1,
    (temporal_physical_operator_chart _ _ _ (fun j _ ↦ temporalT2Derivatives_length_le j) hu
      (temporal_t2_physical_sum b t v m B d W₀ V hB hBt hm hW u)).1⟩

end NLW
