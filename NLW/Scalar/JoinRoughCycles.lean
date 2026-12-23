module

public import NLW.Scalar.JoinPhysicalCycles
public import NLW.Scalar.BackwardBesselDrift

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spatial joining brackets on Bessel data

The spatial Fourier transform uses Mathlib's cycles convention. Its pairing
with a Schwartz test is bilinear, and coordinate derivatives contribute
one factor of `2π` each to the coefficient density.
-/

public section

noncomputable section

namespace NLW

open FourierTransform MeasureTheory TemperedDistribution
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

local notation "S" => 𝓢(Space, ℂ)
local notation "D" => 𝓢'(Space, ℂ)
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))
local notation "τ" => (2 * Real.pi)

private theorem weight_eq (s : ℤ) (x : Space) :
    (1 + ‖x‖ ^ 2) ^ ((s : ℝ) / 2) = japaneseBracket x ^ s := by
  rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem weight_growth (s : ℤ) : bw[s].HasTemperateGrowth := by
  simp only [← weight_eq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space ((s : ℝ) / 2))

private theorem reconstruct_pair (s : ℤ) {v : Space → ℂ} {u : L²}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    Integrable (fun x ↦ φ x * v x) ∧
      𝓕 (backwardBesselReconstruct (s : ℝ) u) φ = ∫ x, φ x * v x := by
  let ψ := SchwartzMap.smulLeftCLM ℂ bw[-s] φ
  have hpair : (fun x ↦ ψ x * u x) =ᵐ[dx] fun x ↦ φ x * v x := by
    filter_upwards [hu] with x hx
    have hcancel : bw[-s] x * bw[s] x = 1 := by
      dsimp only
      rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos x).ne', neg_add_cancel,
        zpow_zero, Complex.ofReal_one]
    change SchwartzMap.smulLeftCLM ℂ bw[-s] φ x * u x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (weight_growth (-s)), smul_eq_mul,
      hx, mul_mul_mul_comm, hcancel, one_mul]
  refine ⟨((ψ.memLp 2 (by norm_num) dx).integrable_mul (Lp.memLp u)).congr hpair, ?_⟩
  have hrec : backwardBesselReconstruct (s : ℝ) u =
      besselPotential Space ℂ (-(s : ℝ)) (𝓕⁻ (u : D)) := by
    symm
    apply (besselPotential_neg_apply_eq_iff (s : ℝ) _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  rw [hrec, fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourier_fourierInv_eq]
  simp_rw [← Int.cast_neg, weight_eq, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul]
  exact integral_congr_ae hpair

private theorem multiplier_pair {m v : Space → ℂ} (hm : m.HasTemperateGrowth)
    (s : ℤ) {u : L²} (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    Integrable (fun x ↦ φ x * (m x * v x)) ∧
      𝓕 (fourierMultiplierCLM ℂ m (backwardBesselReconstruct (s : ℝ) u)) φ =
        ∫ x, φ x * (m x * v x) := by
  have h := reconstruct_pair s hu (SchwartzMap.smulLeftCLM ℂ m φ)
  have heq (x : Space) : SchwartzMap.smulLeftCLM ℂ m φ x * v x = φ x * (m x * v x) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, mul_left_comm, ← mul_assoc]
  simp_rw [heq] at h
  simpa only [fourierMultiplierCLM_apply, fourier_fourierInv_eq, smulLeftCLM_apply_apply] using h

private theorem multiplier_chart {m v : Space → ℂ} {C : ℝ} (s : ℤ) (n : ℕ)
    (hm : m.HasTemperateGrowth) (hbound : ∀ x, ‖m x‖ ≤ C * japaneseBracket x ^ n)
    {u : L²} (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) :
    ∃ z : L², (⇑z =ᵐ[dx] fun x ↦ bw[s - (n : ℤ)] x * (m x * v x)) ∧
      backwardBesselReconstruct ((s - (n : ℤ) : ℤ) : ℝ) z =
        fourierMultiplierCLM ℂ m (backwardBesselReconstruct (s : ℝ) u) := by
  have hw := MemLp.ae_eq hu (Lp.memLp u)
  have heq (x : Space) : bw[s - (n : ℤ)] x * (m x * v x) =
      (bw[-(n : ℤ)] x * m x) * (bw[s] x * v x) := by
    dsimp only
    rw [zpow_sub₀ (japaneseBracket_pos x).ne', zpow_neg, div_eq_mul_inv, Complex.ofReal_mul]
    ring
  have hz : MemLp (fun x ↦ bw[s - (n : ℤ)] x * (m x * v x)) 2 dx := by
    simp_rw [heq]
    apply ((hw.const_mul (C : ℂ)).norm).mono'
      (((weight_growth (-(n : ℤ))).1.continuous.aestronglyMeasurable.mul
        hm.1.continuous.aestronglyMeasurable).mul hw.aestronglyMeasurable)
    filter_upwards with x
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos x) _).le, zpow_neg, zpow_natCast]
    have hpos : 0 < japaneseBracket x ^ n := pow_pos (japaneseBracket_pos x) _
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      _ ≤ (japaneseBracket x ^ n)⁻¹ * (C * japaneseBracket x ^ n) :=
        mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
      _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
      _ ≤ ‖C‖ := Real.le_norm_self C
  refine ⟨hz.toLp _, hz.coeFn_toLp, (fourierEquiv ℂ D).injective ?_⟩
  rw [fourierEquiv_apply, fourierEquiv_apply]
  ext1 φ
  rw [(reconstruct_pair (s - (n : ℤ)) hz.coeFn_toLp φ).2, (multiplier_pair hm s hu φ).2]

private theorem coefficient_chart (s : ℤ) (c₀ : ℂ) (a : S) {v : Space → ℂ} {u : L²}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) :
    (∀ᵐ x ∂dx, Integrable (fun y ↦ a y * v (x - y))) ∧
    ⇑(backwardBesselCoefficient s c₀ a u) =ᵐ[dx] fun x ↦
      bw[s] x * (c₀ * v x + complexConvolution a v x) := by
  have hv := MemLp.ae_eq hu (Lp.memLp u)
  have ha := a.continuous.aestronglyMeasurable (μ := dx)
  have hm := integrable_backwardBesselMoment_schwartz s a
  constructor
  · filter_upwards [(memLp_backwardBesselProductFourier s ha hm hv).1] with x hx
    have heq (y : Space) : backwardBesselProductIntegrand s a
        (fun z ↦ bw[s] z * v z) x y = bw[s] x * (a y * v (x - y)) := by
      rw [backwardBesselProductIntegrand]
      dsimp only
      calc
        _ = (((japaneseBracket x ^ s / japaneseBracket (x - y) ^ s) *
            japaneseBracket (x - y) ^ s : ℝ) : ℂ) * (a y * v (x - y)) := by
          rw [Complex.ofReal_mul]
          ring
        _ = _ := by rw [div_mul_cancel₀ _ (zpow_pos (japaneseBracket_pos _) _).ne']
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (zpow_pos (japaneseBracket_pos x) s).ne')) _).1
      (hx.congr (.of_forall heq))
  · have hLp : u = hv.toLp _ := Lp.ext (hu.trans hv.coeFn_toLp.symm)
    subst u
    let u := hv.toLp _
    let P := backwardBesselProduct s a ha hm u
    change ⇑(c₀ • u + P) =ᵐ[dx] _
    filter_upwards [Lp.coeFn_add (c₀ • u) P, Lp.coeFn_smul c₀ u, hv.coeFn_toLp,
      coeFn_backwardBesselProduct_weighted s a v ha hm hv] with x hadd hsmul hu' hP
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hu', hP]
    change c₀ * (bw[s] x * v x) + bw[s] x * complexConvolution a v x = _
    ring

/-- The join monomial acting by physical weak coordinate derivatives. -/
@[expose] def JoinSpatialMonomial.applyDistribution (d : JoinSpatialMonomial) (w : D) : D :=
  match d with
  | .zero => w
  | .first i => ∂_{EuclideanSpace.single i (1 : ℝ)} w
  | .second i j => ∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} w)

/-- The full Fourier symbol of the weak monomial in cycles per unit length. -/
@[expose] def JoinSpatialMonomial.cyclesSymbol (d : JoinSpatialMonomial) (x : Space) : ℂ :=
  τ ^ d.order • d.symbol x

private theorem coordinate_growth (i : Fin 3) :
    (fun x : Space ↦ (x i : ℂ)).HasTemperateGrowth := by
  have he (x : Space) : (x i : ℂ) =
      (inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ i) : ℂ) := by
    rw [EuclideanSpace.inner_basisFun_real]
  simp_rw [he]
  fun_prop

private theorem coordinate_multiplier (i : Fin 3) (w : D) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} w =
      fourierMultiplierCLM ℂ (fun x : Space ↦ 2 * (Real.pi : ℂ) * Complex.I * (x i : ℂ)) w := by
  rw [← EuclideanSpace.basisFun_apply, lineDeriv_eq_fourierMultiplierCLM]
  simp_rw [EuclideanSpace.inner_basisFun_real]
  change ((2 * (Real.pi : ℂ) * Complex.I) •
    fourierMultiplierCLM ℂ (fun x : Space ↦ (x i : ℂ))) w = _
  rw [← fourierMultiplierCLM_smul (coordinate_growth i)]
  rfl

private theorem cyclesSymbol_growth (d : JoinSpatialMonomial) :
    d.cyclesSymbol.HasTemperateGrowth := by
  have hi (i : Fin 3) : (fun x : Space ↦ Complex.I * (x i : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (coordinate_growth i)
  have hd : d.symbol.HasTemperateGrowth := by
    cases d with
    | zero => exact Function.HasTemperateGrowth.const _
    | first i => exact hi i
    | second i j => exact (hi i).mul (hi j)
  have he : d.cyclesSymbol = (fun _ : Space ↦ ((τ ^ d.order : ℝ) : ℂ)) * d.symbol :=
    funext fun _ ↦ Complex.real_smul
  rw [he]
  exact (Function.HasTemperateGrowth.const _).mul hd

private theorem norm_cyclesSymbol_le (d : JoinSpatialMonomial) (x : Space) :
    ‖d.cyclesSymbol x‖ ≤ τ ^ d.order * japaneseBracket x ^ d.order := by
  rw [JoinSpatialMonomial.cyclesSymbol, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases d with
  | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
  | first i => simpa only [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order, pow_one] using
      (norm_join_spatial_derivative_symbols_le x i i).1
  | second i j => exact (norm_join_spatial_derivative_symbols_le x i j).2

/-- The distributional monomial is the Fourier multiplier by the full cycles symbol. -/
theorem JoinSpatialMonomial.applyDistribution_eq_multiplier (d : JoinSpatialMonomial) (w : D) :
    d.applyDistribution w = fourierMultiplierCLM ℂ d.cyclesSymbol w := by
  cases d with
  | zero =>
    have hzero : JoinSpatialMonomial.zero.cyclesSymbol = fun _ ↦ (1 : ℂ) := by
      funext x
      simp only [JoinSpatialMonomial.cyclesSymbol, JoinSpatialMonomial.order,
        JoinSpatialMonomial.symbol, pow_zero, one_smul]
    rw [JoinSpatialMonomial.applyDistribution, hzero, fourierMultiplierCLM_const, one_smul]
    rfl
  | first i =>
    rw [JoinSpatialMonomial.applyDistribution, coordinate_multiplier]
    congr 2
    funext x
    simp only [JoinSpatialMonomial.cyclesSymbol, JoinSpatialMonomial.order,
      JoinSpatialMonomial.symbol, pow_one, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  | second i j =>
    have hg (l : Fin 3) :
        (fun x : Space ↦ 2 * (Real.pi : ℂ) * Complex.I * (x l : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul (coordinate_growth l)
    rw [JoinSpatialMonomial.applyDistribution, coordinate_multiplier, coordinate_multiplier,
      fourierMultiplierCLM_fourierMultiplierCLM_apply (hg j) (hg i)]
    congr 2
    funext x
    simp only [JoinSpatialMonomial.cyclesSymbol, JoinSpatialMonomial.order,
      JoinSpatialMonomial.symbol, Pi.mul_apply, Complex.real_smul, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- The spatial commutator `[ (c₀+c) ∂^d, k* ]` on tempered distributions.
Convolution by the Schwartz kernel acts by its cycles Fourier multiplier. -/
@[expose] def joinRoughBracket (d : JoinSpatialMonomial) (k c : S) (c₀ : ℂ) (w : D) : D :=
  let J := fourierMultiplierCLM ℂ (𝓕 k : S)
  let A := smulLeftCLM ℂ (fun x ↦ c₀ + c x)
  A (d.applyDistribution (J w)) - J (A (d.applyDistribution w))

/-- The cycles density of the rough spatial bracket for a multiplier symbol `m`.
The constant part of the physical coefficient cancels from the commutator. -/
@[expose] def joinRoughBracketDensity (d : JoinSpatialMonomial) (c : S)
    (m v : Space → ℂ) (x : Space) : ℂ :=
  complexConvolution (d.cyclesCoefficient c) (fun y ↦ d.symbol y * (m y * v y)) x -
    m x * complexConvolution (d.cyclesCoefficient c) (fun y ↦ d.symbol y * v y) x

private theorem convolution_cyclesSymbol (d : JoinSpatialMonomial) (c : S)
    (v : Space → ℂ) (x : Space) :
    complexConvolution (𝓕 c : S) (fun y ↦ d.cyclesSymbol y * v y) x =
    complexConvolution (d.cyclesCoefficient c) (fun y ↦ d.symbol y * v y) x := by
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    dsimp only [JoinSpatialMonomial.cyclesSymbol, JoinSpatialMonomial.cyclesCoefficient]
    simp only [Complex.real_smul]
    ring

/-- The Fourier transform of the distributional spatial bracket is represented
by its cycles density. The input chart may have any integer order, including
`-1` and `0`. Both convolution integrands are integrable almost everywhere,
and the density paired against any Schwartz test is integrable. -/
theorem fourier_joinRoughBracket_cycles (s : ℤ) (d : JoinSpatialMonomial)
    (k c : S) (c₀ : ℂ) {u : L²} {v : Space → ℂ}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    (∀ᵐ x ∂dx, Integrable (fun y ↦ d.cyclesCoefficient c y *
        (d.symbol (x - y) * (𝓕 k (x - y) * v (x - y)))) ∧
      Integrable (fun y ↦ d.cyclesCoefficient c y * (d.symbol (x - y) * v (x - y)))) ∧
    Integrable (fun x ↦ φ x * joinRoughBracketDensity d c (𝓕 k : S) v x) ∧
    𝓕 (joinRoughBracket d k c c₀ (backwardBesselReconstruct (s : ℝ) u)) φ =
      ∫ x, φ x * joinRoughBracketDensity d c (𝓕 k : S) v x := by
  let m := (𝓕 k : S)
  let r : ℤ := s - (d.order : ℤ)
  have hm := m.hasTemperateGrowth
  have hmb (x : Space) : ‖m x‖ ≤ SchwartzMap.seminorm ℂ 0 0 m * japaneseBracket x ^ (0 : ℕ) := by
    simpa only [pow_zero, mul_one] using SchwartzMap.norm_le_seminorm ℂ m x
  obtain ⟨um, hum, humrec⟩ := multiplier_chart s 0 hm hmb hu
  have hum' : ⇑um =ᵐ[dx] fun x ↦ bw[s] x * (m x * v x) := by
    simpa only [Nat.cast_zero, sub_zero] using hum
  have humrec' : backwardBesselReconstruct (s : ℝ) um =
      fourierMultiplierCLM ℂ m (backwardBesselReconstruct (s : ℝ) u) := by
    simpa only [Nat.cast_zero, sub_zero] using humrec
  obtain ⟨z₁, hz₁, hr₁⟩ := multiplier_chart s d.order (cyclesSymbol_growth d)
    (norm_cyclesSymbol_le d) hum'
  obtain ⟨z₂, hz₂, hr₂⟩ := multiplier_chart s d.order (cyclesSymbol_growth d)
    (norm_cyclesSymbol_le d) hu
  let A := backwardBesselCoefficient r c₀ (𝓕 c)
  let F₁ := fun x ↦ c₀ * (d.cyclesSymbol x * (m x * v x)) +
    complexConvolution (𝓕 c : S) (fun y ↦ d.cyclesSymbol y * (m y * v y)) x
  let F₂ := fun x ↦ c₀ * (d.cyclesSymbol x * v x) +
    complexConvolution (𝓕 c : S) (fun y ↦ d.cyclesSymbol y * v y) x
  obtain ⟨hi₁, hA₁⟩ := coefficient_chart r c₀ (𝓕 c) hz₁
  obtain ⟨hi₂, hA₂⟩ := coefficient_chart r c₀ (𝓕 c) hz₂
  have hleft := reconstruct_pair r hA₁ φ
  have hright := multiplier_pair hm r hA₂ φ
  have hphys : backwardBesselPhysicalCoefficient c₀ (𝓕 c) = fun x ↦ c₀ + c x := by
    funext x
    change c₀ + (𝓕⁻ (𝓕 c) : S) x = c₀ + c x
    rw [fourierInv_fourier_eq]
  have hbracket : joinRoughBracket d k c c₀ (backwardBesselReconstruct (s : ℝ) u) =
      backwardBesselReconstruct (r : ℝ) (A z₁) -
        fourierMultiplierCLM ℂ m (backwardBesselReconstruct (r : ℝ) (A z₂)) := by
    unfold joinRoughBracket
    dsimp only [A]
    rw [← hphys, d.applyDistribution_eq_multiplier, d.applyDistribution_eq_multiplier,
      ← humrec', ← hr₁, ← hr₂, backwardBesselReconstruct_coefficient,
      backwardBesselReconstruct_coefficient]
  have hdens (x : Space) :
      φ x * F₁ x - φ x * (m x * F₂ x) = φ x * joinRoughBracketDensity d c m v x := by
    dsimp only [F₁, F₂, joinRoughBracketDensity]
    rw [convolution_cyclesSymbol, convolution_cyclesSymbol]
    ring
  have htest := (hleft.1.sub hright.1).congr (Filter.Eventually.of_forall hdens)
  refine ⟨?_, htest, ?_⟩
  · filter_upwards [hi₁, hi₂] with x hx₁ hx₂
    have hmove (f : Space → ℂ) (y : Space) :
        (𝓕 c : S) y * (d.cyclesSymbol (x - y) * f (x - y)) =
          d.cyclesCoefficient c y * (d.symbol (x - y) * f (x - y)) := by
      simp only [JoinSpatialMonomial.cyclesSymbol, JoinSpatialMonomial.cyclesCoefficient,
        Complex.real_smul]
      ring
    exact ⟨hx₁.congr (.of_forall (hmove (fun y ↦ m y * v y))),
      hx₂.congr (.of_forall (hmove v))⟩
  · rw [hbracket, FourierTransform.fourier_sub]
    change 𝓕 (backwardBesselReconstruct (r : ℝ) (A z₁)) φ -
      𝓕 (fourierMultiplierCLM ℂ m (backwardBesselReconstruct (r : ℝ) (A z₂))) φ = _
    rw [hleft.2, hright.2, ← integral_sub hleft.1 hright.1]
    exact integral_congr_ae (.of_forall hdens)

/-- On Schwartz functions, the distributional derivatives agree with the
original physical monomial. -/
theorem JoinSpatialMonomial.applyDistribution_coe (d : JoinSpatialMonomial) (w : S) :
    d.applyDistribution (w : D) = (d.apply w : D) := by
  cases d <;> simp only [JoinSpatialMonomial.applyDistribution, JoinSpatialMonomial.apply,
    lineDerivOp_toTemperedDistributionCLM_eq]

private theorem multiplier_coe_convolution (k w : S) :
    fourierMultiplierCLM ℂ (𝓕 k : S) (w : D) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k w : S) := by
  rw [fourierMultiplierCLM_toTemperedDistributionCLM_eq (𝓕 k : S).hasTemperateGrowth]
  congr 1
  apply (fourierEquiv ℂ S).injective
  rw [fourierEquiv_apply, fourierEquiv_apply, SchwartzMap.fourierMultiplierCLM_apply,
    fourier_fourierInv_eq, SchwartzMap.fourier_convolution]
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply (𝓕 k : S).hasTemperateGrowth,
    SchwartzMap.pairing_apply_apply, smul_eq_mul]
  rfl

private theorem schwartz_mul_coe (c w : S) :
    smulLeftCLM ℂ c (w : D) = (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) c w : S) := by
  ext1 φ
  rw [smulLeftCLM_apply_apply]
  simp only [SchwartzMap.toTemperedDistributionCLM_apply_apply]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth,
      SchwartzMap.pairing_apply_apply, smul_eq_mul]
    change (c x * φ x) * w x = φ x * (c x * w x)
    ring

/-- The rough bracket at zero constant coefficient is the original Schwartz
physical commutator on Schwartz inputs. -/
theorem joinRoughBracket_coe (d : JoinSpatialMonomial) (k c w : S) :
    joinRoughBracket d k c 0 (w : D) = (joinKernelSpatialBracket d k c w : D) := by
  unfold joinRoughBracket joinKernelSpatialBracket
  simp only [zero_add, multiplier_coe_convolution, JoinSpatialMonomial.applyDistribution_coe,
    schwartz_mul_coe, map_sub]

/-- Every integer-order Sobolev distribution has a weighted Fourier profile
that gives both its own Fourier pairing and the rough bracket pairing. -/
theorem exists_fourierProfile_joinRoughBracket_cycles (s : ℤ) (d : JoinSpatialMonomial)
    (k c : S) (c₀ : ℂ) {w : D} (hw : MemSobolev (s : ℝ) 2 w) :
    ∃ v : Space → ℂ, MemLp (fun x ↦ bw[s] x * v x) 2 dx ∧ ∀ φ : S,
      Integrable (fun x ↦ φ x * v x) ∧ (𝓕 w) φ = (∫ x, φ x * v x) ∧
      Integrable (fun x ↦ φ x * joinRoughBracketDensity d c (𝓕 k : S) v x) ∧
      𝓕 (joinRoughBracket d k c c₀ w) φ = ∫ x, φ x * joinRoughBracketDensity d c (𝓕 k : S) v x := by
  obtain ⟨u, rfl⟩ := (memSobolev_iff_mem_range_backwardBesselReconstruct (s : ℝ) w).mp hw
  let v := fun x ↦ (bw[s] x)⁻¹ * u x
  have hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x := by
    refine .of_forall fun x ↦ ?_
    dsimp only [v]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (zpow_pos (japaneseBracket_pos x) s).ne'), one_mul]
  refine ⟨v, MemLp.ae_eq hu (Lp.memLp u), fun φ ↦ ?_⟩
  obtain ⟨hi, he⟩ := reconstruct_pair s hu φ
  exact ⟨hi, he, (fourier_joinRoughBracket_cycles s d k c c₀ hu φ).2⟩

private theorem density_add (d : JoinSpatialMonomial) (c : S) (m₁ m₂ v : Space → ℂ)
    (x : Space) (h₁ : Integrable (fun y ↦ d.cyclesCoefficient c y *
      (d.symbol (x - y) * (m₁ (x - y) * v (x - y)))))
    (h₂ : Integrable (fun y ↦ d.cyclesCoefficient c y *
      (d.symbol (x - y) * (m₂ (x - y) * v (x - y))))) :
    joinRoughBracketDensity d c (fun y ↦ m₁ y + m₂ y) v x =
      joinRoughBracketDensity d c m₁ v x + joinRoughBracketDensity d c m₂ v x := by
  simp only [joinRoughBracketDensity, complexConvolution, add_mul, mul_add]
  rw [integral_add h₁ h₂]
  ring

/-- The uncut physical kernel gives the original unscaled cycles commutator
when paired against spatial Fourier tests. -/
theorem fourier_joinRoughBracket_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (s : ℤ) (d : JoinSpatialMonomial) (c : S) (c₀ : ℂ) {u : L²} {v : Space → ℂ}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    let F := joinSpatialCommutator h δ a (fun z ↦ d.cyclesCoefficient c z.2)
      (fun z ↦ v z.2) d.symbol
    Integrable (fun x ↦ φ x * F x) ∧
    𝓕 (joinRoughBracket d (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) c c₀
      (backwardBesselReconstruct (s : ℝ) u)) φ = ∫ x, φ x * F x := by
  intro F
  have he : ((𝓕 (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) : S) : Space → ℂ) =
      (fun x ↦ (joinSymbol h δ (a, x) : ℂ)) := by
    rw [fourier_fourierInv_eq]
    exact funext (joinSymbolSchwartz_apply h δ a hh ha)
  simpa only [F, he, joinRoughBracketDensity, joinSpatialCommutator] using
    (fourier_joinRoughBracket_cycles s d (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) c c₀ hu φ).2

/-- For the spatially truncated kernel, the Fourier pairing is the sum of
the unscaled join commutator and the exact truncation-error commutator.
Both terms give integrable pairings separately. -/
theorem fourier_joinRoughBracket_truncated_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (s : ℤ) (d : JoinSpatialMonomial) (χ c : S) (c₀ : ℂ) {u : L²} {v : Space → ℂ}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    let F := joinSpatialCommutator h δ a (fun z ↦ d.cyclesCoefficient c z.2)
      (fun z ↦ v z.2) d.symbol
    let G := fun x ↦ joinTruncationBracket (fun z ↦ joinError χ h δ z.1 z.2)
      (fun z ↦ d.cyclesCoefficient c z.2) (fun z ↦ d.symbol z.2) (fun z ↦ v z.2) (a, x)
    Integrable (fun x ↦ φ x * F x) ∧ Integrable (fun x ↦ φ x * G x) ∧
    𝓕 (joinRoughBracket d (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) c c₀
      (backwardBesselReconstruct (s : ℝ) u)) φ = (∫ x, φ x * F x) + ∫ x, φ x * G x := by
  intro F G
  let p := joinSymbolSchwartz h δ a hh ha
  let k := joinPhysicalKernel χ p
  let k₀ := (𝓕⁻ p : S)
  let k₁ := k - k₀
  have hm₀ : ((𝓕 k₀ : S) : Space → ℂ) = fun x ↦ (joinSymbol h δ (a, x) : ℂ) := by
    change ((𝓕 (𝓕⁻ p) : S) : Space → ℂ) = _
    rw [fourier_fourierInv_eq]
    exact funext (joinSymbolSchwartz_apply h δ a hh ha)
  have hm₁ : ((𝓕 k₁ : S) : Space → ℂ) = joinError χ h δ a :=
    funext (fourier_joinPhysicalKernel_sub_fourierInv_joinSymbol_cycles hh ha χ)
  have hm : ((𝓕 k : S) : Space → ℂ) = fun y ↦ 𝓕 k₀ y + 𝓕 k₁ y := by
    funext x
    change 𝓕 k x = 𝓕 k₀ x + 𝓕 (k - k₀) x
    rw [FourierTransform.fourier_sub, sub_apply]
    ring
  obtain ⟨hi₀, hF, _⟩ := fourier_joinRoughBracket_cycles s d k₀ c c₀ hu φ
  obtain ⟨hi₁, hG, _⟩ := fourier_joinRoughBracket_cycles s d k₁ c c₀ hu φ
  have hF' : joinRoughBracketDensity d c (𝓕 k₀ : S) v = F := by
    rw [hm₀]
    rfl
  have hG' : joinRoughBracketDensity d c (𝓕 k₁ : S) v = G := by
    rw [hm₁]
    funext x
    simp only [G, joinTruncationBracket, joinRoughBracketDensity, mul_left_comm]
  have hdens : joinRoughBracketDensity d c (𝓕 k : S) v =ᵐ[dx] fun x ↦ F x + G x := by
    filter_upwards [hi₀, hi₁] with x hx₀ hx₁
    rw [hm, density_add d c _ _ v x hx₀.1 hx₁.1, hF', hG']
  rw [hF'] at hF
  rw [hG'] at hG
  refine ⟨hF, hG, (fourier_joinRoughBracket_cycles s d k c c₀ hu φ).2.2.trans ?_⟩
  rw [← integral_add hF hG]
  apply integral_congr_ae
  filter_upwards [hdens] with x hx
  rw [hx, mul_add]

/-- The truncated bracket pairs with the near and far shifts for the uncut
symbol plus the exact error term. The inverse Bessel power `n` can be set to
`1` for an `H⁻¹` input and to `0` for an `L²` input. -/
theorem fourier_joinRoughBracket_truncated_cycles_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (n : ℕ) (d : JoinSpatialMonomial) (χ c : S) (c₀ : ℂ) {u : L²} {v : Space → ℂ}
    (hu : ⇑u =ᵐ[dx] fun x ↦ (japaneseBracket x ^ n)⁻¹ • v x) (φ : S) :
    let F := fun x ↦ backwardFourierShift volume (d.cyclesCoefficient c)
      (joinNearShift h δ a d.symbol) v x + joinFarCommutator h δ
        (fun z ↦ d.cyclesCoefficient c z.2) (fun z ↦ v z.2) (fun _ _ ↦ d.symbol) (a, x)
    let G := fun x ↦ joinTruncationBracket (fun z ↦ joinError χ h δ z.1 z.2)
      (fun z ↦ d.cyclesCoefficient c z.2) (fun z ↦ d.symbol z.2) (fun z ↦ v z.2) (a, x)
    Integrable (fun x ↦ φ x * F x) ∧ Integrable (fun x ↦ φ x * G x) ∧
    𝓕 (joinRoughBracket d (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) c c₀
      (backwardBesselReconstruct (-(n : ℝ)) u)) φ = (∫ x, φ x * F x) + ∫ x, φ x * G x := by
  intro F G
  have hu' : ⇑u =ᵐ[dx] fun x ↦ bw[-(n : ℤ)] x * v x := by
    simpa only [zpow_neg, zpow_natCast, Complex.real_smul] using hu
  have huLp := MemLp.ae_eq hu (Lp.memLp u)
  have hp : Measurable d.symbol := by
    cases d with
    | zero => exact measurable_const
    | first i => exact (measurable_join_spatial_derivative_symbols i i).1
    | second i j => exact (measurable_join_spatial_derivative_symbols i j).2
  have hb (x : Space) : ‖d.symbol x‖ ≤ (1 : ℝ) * japaneseBracket x ^ d.order := by
    rw [one_mul]
    cases d with
    | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
    | first i => simpa only [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order, pow_one] using
        (norm_join_spatial_derivative_symbols_le x i i).1
    | second i j => exact (norm_join_spatial_derivative_symbols_le x i j).2
  have hc : AEStronglyMeasurable (d.cyclesCoefficient c) dx :=
    ((𝓕 c).continuous.const_smul (τ ^ d.order)).aestronglyMeasurable
  have hsplit : joinSpatialCommutator h δ a (fun z ↦ d.cyclesCoefficient c z.2)
      (fun z ↦ v z.2) d.symbol =ᵐ[dx] F :=
    ae_join_spatial_commutator_split (h := h) (δ := δ) (a := a)
      (c := fun z ↦ d.cyclesCoefficient c z.2) (u := fun z ↦ v z.2) zero_le_one hp hc hb
      (integrable_join_cycles_schwartz_coeff_moment c d.order (d.order + n)) huLp
  have hpair := hsplit.mono (fun x hx ↦ congrArg (φ x * ·) hx)
  obtain ⟨hF, hG, he⟩ := fourier_joinRoughBracket_truncated_cycles hh ha (-(n : ℤ))
    d χ c c₀ hu' φ
  refine ⟨hF.congr hpair, hG, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast, integral_congr_ae hpair] using he

end NLW
