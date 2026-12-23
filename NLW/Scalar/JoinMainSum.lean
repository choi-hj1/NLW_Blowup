module

public import NLW.Scalar.JoinBracketEstimate
public import NLW.Scalar.JoinCycles
public import NLW.Scalar.JoinTimeBound

import NLW.Scalar.JoinOrderGain
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Full comparison estimate for the main joining multiplier

The first-order coefficient kernels are shared by the spatial bracket and
the transport term. The frequency variables are unscaled Mathlib cycles.
Spatially constant first-order coefficients contribute through an atom at
zero shift in the transport term.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ

/-- Insert the Fourier derivative factor into a coefficient in the cycles convention.
This also applies to the spatially constant coefficients, with derivative order zero,
one, or two as appropriate. -/
@[expose] noncomputable def joinCyclesCoefficient (n : ℕ) (c : ℂ) : ℂ :=
  (2 * Real.pi) ^ n • c

/-- Multiplication and first derivatives in the Mathlib cycles transform
use the join symbols with the derivative factor in the coefficient. -/
theorem fourier_joinT1_cycles_shift (i : I₁) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun x ↦ c x * i.elim (u x)
      (fun k ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} u) x)) ξ =
      complexConvolution (fun z ↦ joinCyclesCoefficient (i.elim 0 (fun _ ↦ 1))
        (𝓕 (c : Space → ℂ) z))
        (fun η ↦ joinT1Symbol i η * 𝓕 (u : Space → ℂ) η) ξ := by
  cases i with
  | none =>
    simpa only [Option.elim_none, joinCyclesCoefficient, pow_zero, one_smul, joinT1Symbol, one_mul]
      using fourier_schwartz_mul_eq_complexConvolution c u ξ
  | some k =>
    simp only [Option.elim_some, joinCyclesCoefficient, pow_one, joinT1Symbol]
    rw [fourier_schwartz_mul_coord_deriv_eq_backwardFourierShift c u k ξ]
    unfold backwardFourierShift complexConvolution
    exact integral_congr_ae (.of_forall fun _ ↦ by
      rw [SchwartzMap.fourier_coe]
      exact mul_left_comm _ _ _)

/-- The second spatial operator uses the same cycles rule for its
multiplication, first derivative, and second derivative coefficients. -/
theorem fourier_joinT2_cycles_shift (i : I₂) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (fun x ↦ c x * i.elim (u x) (fun j ↦ j.elim
      (fun k ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} u) x)
      (fun k ↦ (∂_{EuclideanSpace.single k.1 (1 : ℝ)}
        (∂_{EuclideanSpace.single k.2 (1 : ℝ)} u)) x))) ξ =
      complexConvolution
        (fun z ↦ joinCyclesCoefficient (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
          (𝓕 (c : Space → ℂ) z))
        (fun η ↦ joinT2Symbol i η * 𝓕 (u : Space → ℂ) η) ξ := by
  rcases i with _ | (i | ⟨i, j⟩)
  · exact fourier_joinT1_cycles_shift none c u ξ
  · exact fourier_joinT1_cycles_shift (some i) c u ξ
  · simp only [Option.elim_some, Sum.elim_inr, joinCyclesCoefficient, joinT2Symbol, joinT1Symbol]
    rw [fourier_schwartz_mul_coord_deriv_coord_deriv_eq_backwardFourierShift c u i j ξ]
    unfold backwardFourierShift complexConvolution
    exact integral_congr_ae (.of_forall fun _ ↦ by
      rw [SchwartzMap.fourier_coe]
      exact mul_left_comm _ _ _)

/-- Shift measure for the varying and constant first-order coefficients. -/
@[expose] noncomputable def joinMainShiftMeasure : Measure Space :=
  volume + Measure.dirac 0

/-- The density relative to the join shift measure, with constants at the zero atom.
The coefficient at index `none` is the multiplication coefficient. -/
@[expose] noncomputable def joinMainShiftCoefficient
    (c : I₁ → ST → ℂ) (b : I₁ → ℝ → ℂ) (i : I₁) (x : ST) : ℂ :=
  if x.2 = 0 then b i x.1 else c i x

/-- The linear part of the transport kernel formed from the same derivative
coefficients as the first spatial bracket. -/
@[expose] noncomputable def joinMainTransportLinear (c : I₁ → ST → ℂ)
    (x : ST) : Space →L[ℝ] ℂ :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).smulRight (c (some i) x * Complex.I)

/-- The transport integrand uses the same first-order symbols as the spatial bracket. -/
theorem joinMainTransportLinear_apply (c : I₁ → ST → ℂ) (x : ST) (ξ : Space) :
    joinMainTransportLinear c x ξ = ∑ i : Fin 3, c (some i) x * joinT1Symbol (some i) ξ := by
  simp only [joinMainTransportLinear, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (ξ i : ℝ) • (c (some i) x * Complex.I) = _
  rw [Complex.real_smul, joinT1Symbol, Option.elim_some]
  ring

/-- Componentwise bounds for the derivative coefficients give an operator norm
bound for the transport envelope. -/
theorem norm_joinMainTransportLinear_le (c : I₁ → ST → ℂ) (x : ST) :
    ‖joinMainTransportLinear c x‖ ≤ ∑ i : Fin 3, ‖c (some i) x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro ξ
  rw [joinMainTransportLinear_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, joinT1Symbol, Option.elim_some, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (norm_nonneg _)

private theorem measurable_joinMainTransportLinear {c : I₁ → ST → ℂ}
    (hc : ∀ i, Measurable (c i)) :
    @Measurable ST (Space →L[ℝ] ℂ) _ (borel _) (joinMainTransportLinear c) := by
  let : MeasurableSpace (Space →L[ℝ] ℂ) := borel _
  let : BorelSpace (Space →L[ℝ] ℂ) := ⟨rfl⟩
  unfold joinMainTransportLinear
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((StrongDual.smulRightL ℝ Space ℂ (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i)).continuous.measurable.comp
    ((hc (some i)).mul_const Complex.I))

private theorem measurable_joinMainShiftCoefficient {c : I₁ → ST → ℂ} {b : I₁ → ℝ → ℂ}
    (hc : ∀ i, Measurable (c i)) (hb : ∀ i, Measurable (b i)) (i : I₁) :
    Measurable (joinMainShiftCoefficient c b i) :=
  (hb i |>.comp measurable_fst).piecewise (measurableSet_singleton 0 |>.preimage measurable_snd) (hc i)

/-- The full first-order coefficient symbol at the input frequency. -/
@[expose] noncomputable def joinMainTransportSymbol (c : I₁ → ST → ℂ)
    (x : ST) (ξ : Space) : ℂ :=
  c none x + ∑ i : Fin 3, c (some i) x * joinT1Symbol (some i) ξ

/-- The three time terms, with the order-one transport written as one shift integral. -/
@[expose] noncomputable def joinMainTimeTerms (h δ : ℝ)
    (c : I₁ → ST → ℂ) (b : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) : ST → ℂ :=
  (fun x ↦ (2 * joinSymbolDt h δ x) • wDt x) +
    (fun x ↦ joinSymbolDtt h δ x • w x) +
    timeWeylShiftIntegral joinMainShiftMeasure
      (joinTransportAmplitude (joinMainShiftCoefficient c b none)
        (joinMainTransportLinear (joinMainShiftCoefficient c b)))
      (fun x ↦ joinSymbolDt h δ x • w x)

/-- All five terms of the commutator with the main logarithmic multiplier,
in the sign convention `[T,p] = Tp - pT`. The constant coefficients of the
spatial brackets commute with the spatial multiplier. -/
@[expose] noncomputable def joinMainCommutator (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℂ)
    (w wDt : ST → ℂ) : ST → ℂ :=
  joinMainTimeTerms h δ c₁ b₁ w wDt + joinT1T2Bracket h δ c₁ c₂ wDt w

/-- The shared transport kernel is exactly the first-order shift kernel at
the input frequency, including the multiplication coefficient. -/
theorem joinMainTimeTerms_apply (h δ : ℝ)
    (c : I₁ → ST → ℂ) (b : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) (x : ST) :
    joinMainTimeTerms h δ c b w wDt x =
      (2 * joinSymbolDt h δ x) • wDt x + joinSymbolDtt h δ x • w x +
      ∫ z, joinMainTransportSymbol (joinMainShiftCoefficient c b) (x.1, z) (x.2 - z) *
        (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)) ∂joinMainShiftMeasure := by
  simp only [joinMainTimeTerms, Pi.add_apply, timeWeylShiftIntegral_joinTransportAmplitude,
    joinMainTransportLinear_apply, joinMainTransportSymbol]

/-- The transport integral splits into the varying coefficient integral on
cycles frequency space and the constant-coefficient multiplier at zero shift. -/
theorem joinMainTimeTerms_apply_of_integrable (h δ : ℝ)
    (c : I₁ → ST → ℂ) (b : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) (x : ST)
    (hi : Integrable (fun z ↦ joinMainTransportSymbol c (x.1, z) (x.2 - z) *
      (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)))) :
    joinMainTimeTerms h δ c b w wDt x =
      (2 * joinSymbolDt h δ x) • wDt x + joinSymbolDtt h δ x • w x +
        ((∫ z, joinMainTransportSymbol c (x.1, z) (x.2 - z) *
          (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) +
          joinMainTransportSymbol (fun i y ↦ b i y.1) x x.2 *
            (joinSymbolDt h δ x • w x)) := by
  rw [joinMainTimeTerms_apply]
  let q (z : Space) := joinMainTransportSymbol (joinMainShiftCoefficient c b)
    (x.1, z) (x.2 - z) * (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))
  have hz : ∀ᵐ z : Space, z ≠ 0 := by simp [ae_iff]
  have hq : q =ᵐ[volume] fun z ↦ joinMainTransportSymbol c (x.1, z) (x.2 - z) *
      (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)) :=
    hz.mono fun z hz ↦ by simp only [q, joinMainTransportSymbol, joinMainShiftCoefficient, ite_eq_right hz]
  change _ + (∫ z, q z ∂(volume + Measure.dirac 0)) = _
  rw [integral_add_measure (hi.congr hq.symm) (integrable_dirac (by simp)), integral_congr_ae hq,
    integral_dirac]
  simp [q, joinMainTransportSymbol, joinMainShiftCoefficient]

/-- The two convolution sections required for pointwise addition of a spatial bracket. -/
def JoinSpatialIntegrableAt (h δ : ℝ) (c u : ST → ℂ) (p : Space → ℂ) (x : ST) : Prop :=
  Integrable (fun z ↦ c (x.1, z) *
    (p (x.2 - z) * ((joinSymbol h δ (x.1, x.2 - z) : ℂ) * u (x.1, x.2 - z)))) ∧
  Integrable (fun z ↦ c (x.1, z) * (p (x.2 - z) * u (x.1, x.2 - z)))

/-- The shift sections of the five terms are absolutely integrable at the
given output frequency. This is the pointwise domain for addition of the
Bochner integrals. -/
def JoinMainIntegrableAt (h δ : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) (x : ST) : Prop :=
  (∀ i, JoinSpatialIntegrableAt h δ (c₁ i) wDt (joinT1Symbol i) x) ∧
  (∀ i, JoinSpatialIntegrableAt h δ (c₂ i) w (joinT2Symbol i) x) ∧
  Integrable (fun z ↦ joinMainTransportSymbol (joinMainShiftCoefficient c₁ b₁) (x.1, z) (x.2 - z) *
    (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) joinMainShiftMeasure

private theorem joinSpatialCommutator_add {h δ : ℝ} {c u v : ST → ℂ} {p : Space → ℂ} {x : ST}
    (hu : JoinSpatialIntegrableAt h δ c u p x)
    (hv : JoinSpatialIntegrableAt h δ c v p x) :
    joinSpatialCommutator h δ x.1 c (u + v) p x.2 =
      joinSpatialCommutator h δ x.1 c u p x.2 + joinSpatialCommutator h δ x.1 c v p x.2 := by
  simp only [joinSpatialCommutator, complexConvolution, Pi.add_apply, mul_add,
    integral_add hu.1 hv.1, integral_add hu.2 hv.2]
  abel

private theorem joinSpatialCommutator_smul (h δ r : ℝ) (c u : ST → ℂ) (p : Space → ℂ) (x : ST) :
    joinSpatialCommutator h δ x.1 c (r • u) p x.2 =
      r • joinSpatialCommutator h δ x.1 c u p x.2 := by
  simp only [joinSpatialCommutator, complexConvolution, Pi.smul_apply,
    mul_smul_comm, integral_smul, smul_sub]

/-- The actual five-term commutator is additive in the two inputs
where the shift sections of both inputs are integrable. -/
theorem joinMainCommutator_add {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ}
    {b₁ : I₁ → ℝ → ℂ} {u uDt v vDt : ST → ℂ} {x : ST}
    (hu : JoinMainIntegrableAt h δ c₁ c₂ b₁ u uDt x)
    (hv : JoinMainIntegrableAt h δ c₁ c₂ b₁ v vDt x) :
    joinMainCommutator h δ c₁ c₂ b₁ (u + v) (uDt + vDt) x =
      joinMainCommutator h δ c₁ c₂ b₁ u uDt x + joinMainCommutator h δ c₁ c₂ b₁ v vDt x := by
  simp only [joinMainCommutator, Pi.add_apply, joinMainTimeTerms_apply, smul_add, mul_add,
    integral_add hu.2.2 hv.2.2, joinT1T2Bracket,
    fun i ↦ joinSpatialCommutator_add (hu.1 i) (hv.1 i),
    fun i ↦ joinSpatialCommutator_add (hu.2.1 i) (hv.2.1 i), Finset.sum_add_distrib]
  abel

/-- Addition holds almost everywhere when the two inputs have integrable
shift sections almost everywhere. -/
theorem joinMainCommutator_ae_add {μ : Measure ST} {h δ : ℝ}
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {b₁ : I₁ → ℝ → ℂ} {u uDt v vDt : ST → ℂ}
    (hu : ∀ᵐ x ∂μ, JoinMainIntegrableAt h δ c₁ c₂ b₁ u uDt x)
    (hv : ∀ᵐ x ∂μ, JoinMainIntegrableAt h δ c₁ c₂ b₁ v vDt x) :
    joinMainCommutator h δ c₁ c₂ b₁ (u + v) (uDt + vDt) =ᵐ[μ]
      joinMainCommutator h δ c₁ c₂ b₁ u uDt + joinMainCommutator h δ c₁ c₂ b₁ v vDt :=
  (hu.and hv).mono fun _ hx ↦ joinMainCommutator_add hx.1 hx.2

/-- The commutator is homogeneous under simultaneous real scaling of the
field and its time input. -/
theorem joinMainCommutator_smul (h δ r : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) :
    joinMainCommutator h δ c₁ c₂ b₁ (r • w) (r • wDt) =
      r • joinMainCommutator h δ c₁ c₂ b₁ w wDt := by
  funext x
  simp only [joinMainCommutator, Pi.add_apply, Pi.smul_apply, joinMainTimeTerms_apply,
    joinT1T2Bracket, joinSpatialCommutator_smul, ← Finset.smul_sum, mul_smul_comm,
    smul_comm (2 * joinSymbolDt h δ x) r, smul_comm (joinSymbolDtt h δ x) r,
    smul_comm (joinSymbolDt h δ (x.1, _)) r, integral_smul, smul_add]

private theorem measurable_joinMainShiftProfile {h δ : ℝ} {c u : ST → ℂ}
    {p : Space → ℂ} (hc : Measurable c) (hu : Measurable u) (hp : Measurable p) :
    Measurable (fun x : ST ↦ joinSpatialCommutator h δ x.1 c u p x.2) := by
  have hH : Measurable H[h, δ] := by unfold sourceScheduleScale; fun_prop
  have hl := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hJ : Measurable (fun x : ST ↦ (joinSymbol h δ x : ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp
    unfold joinSymbol
    exact contDiff_joinCutoff.continuous.measurable.comp
      ((hl.log.div (hH.comp measurable_fst).inv.log).sub_const 4)
  let shift : ST × Space → ST := fun x ↦ (x.1.1, x.1.2 - x.2)
  have hshift : Measurable shift :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hc' := hc.comp (measurable_fst.fst.prodMk (measurable_snd :
    Measurable (Prod.snd : ST × Space → Space)))
  have hp' := hp.comp hshift.snd
  have hu' := hu.comp hshift
  exact ((hc'.mul (hp'.mul ((hJ.comp hshift).mul hu'))).stronglyMeasurable.integral_prod_right'.measurable).sub
    (hJ.mul (hc'.mul (hp'.mul hu')).stronglyMeasurable.integral_prod_right'.measurable)

private theorem measurable_joinMainT1Symbol (i : I₁) : Measurable (joinT1Symbol i) := by
  cases i with
  | none => exact measurable_const
  | some i => exact (measurable_join_spatial_derivative_symbols i i).1

private theorem measurable_joinMainT2Symbol (i : I₂) : Measurable (joinT2Symbol i) := by
  rcases i with _ | (i | i)
  · exact measurable_const
  · exact measurable_joinMainT1Symbol (some i)
  · exact (measurable_join_spatial_derivative_symbols i.1 i.2).2

/-- Joint measurability of the spatial brackets with Borel coefficient and input fields. -/
theorem measurable_joinT1T2Bracket {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ}
    {w wDt : ST → ℂ} (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hw : Measurable w) (hwDt : Measurable wDt) :
    Measurable (joinT1T2Bracket h δ c₁ c₂ wDt w) := by
  unfold joinT1T2Bracket
  exact (Finset.measurable_sum _ fun i _ ↦
    measurable_joinMainShiftProfile (hc₁ i) hwDt (measurable_joinMainT1Symbol i)).add
    (Finset.measurable_sum _ fun i _ ↦
      measurable_joinMainShiftProfile (hc₂ i) hw (measurable_joinMainT2Symbol i))

/-- The full commutator is strongly measurable almost everywhere whenever
the times with zero logarithm have measure zero. -/
theorem aestronglyMeasurable_joinMainCommutator {h δ : ℝ} (hh : 0 < h)
    (ν : Measure ℝ) [SFinite ν] (hL : ∀ᵐ a ∂ν, Real.log (H[h, δ] a)⁻¹ ≠ 0)
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {b₁ : I₁ → ℝ → ℂ}
    {w wDt : ST → ℂ} (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hb₁ : ∀ i, Measurable (b₁ i)) (hw : Measurable w) (hwDt : Measurable wDt) :
    AEStronglyMeasurable (joinMainCommutator h δ c₁ c₂ b₁ w wDt) (ν.prod volume) := by
  let L (a : ℝ) := Real.log (H[h, δ] a)⁻¹
  have hH : Measurable H[h, δ] := by unfold sourceScheduleScale; fun_prop
  have hl : Measurable (fun x : ST ↦ L x.1) := (hH.comp measurable_fst).inv.log
  have hu : Measurable (fun x : ST ↦ Real.log (lam x.2)) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).log
  have hq := (hu.div hl).sub_const 4
  have hv := (hu.mul_const δ).neg.div (hl.pow_const (2 : ℕ))
  have hz := ((hu.const_mul 2).mul_const (δ ^ 2)).div (hl.pow_const (3 : ℕ))
  have hd := ((measurable_deriv joinCutoff).comp hq).mul hv
  have hdd := (((measurable_deriv (deriv joinCutoff)).comp hq).mul (hv.pow_const (2 : ℕ))).add
    (((measurable_deriv joinCutoff).comp hq).mul hz)
  have hc := measurable_joinMainShiftCoefficient hc₁ hb₁
  have hAmp := measurable_joinTransportAmplitude (hc none) (measurable_joinMainTransportLinear hc)
  have : SFinite joinMainShiftMeasure := by unfold joinMainShiftMeasure; infer_instance
  let d (x : ST) := deriv joinCutoff (Real.log (lam x.2) / L x.1 - 4) *
    (-(Real.log (lam x.2) * δ) / L x.1 ^ 2)
  let dd (x : ST) := deriv (deriv joinCutoff) (Real.log (lam x.2) / L x.1 - 4) *
      (-(Real.log (lam x.2) * δ) / L x.1 ^ 2) ^ 2 +
    deriv joinCutoff (Real.log (lam x.2) / L x.1 - 4) *
      (2 * Real.log (lam x.2) * δ ^ 2 / L x.1 ^ 3)
  let V := timeWeylShiftIntegral joinMainShiftMeasure
    (joinTransportAmplitude (joinMainShiftCoefficient c₁ b₁ none)
      (joinMainTransportLinear (joinMainShiftCoefficient c₁ b₁)))
    (fun x ↦ d x • w x)
  have hV : Measurable V := measurable_timeWeylShiftIntegral hAmp (hd.smul hw)
  have hm₁ : Measurable (fun x ↦ (2 * d x) • wDt x) := (hd.const_mul 2).smul hwDt
  have hm₂ : Measurable (fun x ↦ dd x • w x) := hdd.smul hw
  have hm := ((hm₁.add hm₂).add hV).add
    (measurable_joinT1T2Bracket (h := h) (δ := δ) hc₁ hc₂ hw hwDt)
  refine hm.aestronglyMeasurable.congr ?_
  have hfst := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))
  filter_upwards [hfst.ae hL] with x hx
  rcases x with ⟨a, ξ⟩
  have hdt (η : Space) := joinSymbolDt_eq (h := h) (δ := δ) hh (x := (a, η)) hx
  have hdtt := joinSymbolDtt_eq (h := h) (δ := δ) hh (x := (a, ξ)) hx
  simp only [V, d, dd, L, joinMainCommutator, joinMainTimeTerms, Pi.add_apply, timeWeylShiftIntegral,
    weylShiftIntegral, hdtt, hdt]

/-- One stage threshold and one constant control the sum of all five terms
in the full comparison norm on every eligible late start. The zeroth-order
and differential coefficients are in cycles normalization. The uniform
transport envelope includes the bounded spatially constant part at zero
shift. The two input norms use the same scheduled weight. -/
theorem exists_join_main_comparison_bound {h δ s M N a₀ : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℂ)
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hb₁ : ∀ i, Measurable (b₁ i))
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hm₁ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M)
    (hm₂ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M)
    (hfull₁ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (hfull₂ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (B : Space → ℝ)
    (hcoeff : ∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ b₁ none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ b₁) (a, z)‖ ≤ B z)
    (hmoment : ∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure)
    (hbound : ∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ aStar in atTop,
      ∀ (A t K : ℕ → ℝ) (γ : ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      (∀ᵐ a ∂volume.restrict (Ioi aStar),
        H[h, δ] a ≤ ε ((sourceActiveLevels _ hB a).card)) →
      ∀ {w wDt : ST → ℂ}, Measurable w → Measurable wDt →
      let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
      let H := H[h, δ]
      let f := smoothLevelLimit γ (δ / 32) A t
      let W := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
        (fun a ↦ γ * a) H s⁻¹
      let g := fun x ↦ W x • w x
      let gDt := fun x ↦ (W x * (lam x.2 + (H x.1)⁻¹)⁻¹) • wDt x
      let v := joinedErrorProfile H f (joinMainCommutator h δ c₁ c₂ b₁ w wDt)
      MemLp g 2 μ → MemLp gDt 2 μ → MemLp v 2 μ ∧ lpNorm v 2 μ ≤
        (D * Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)) * (lpNorm g 2 μ + lpNorm gDt 2 μ) := by
  obtain ⟨ε, hε, Ds, hDs, hspatial⟩ := exists_joinT1T2_bracket_estimate
    hh hh₁ hδ hs hM c₁ c₂ hc₁ hc₂ C hC hm₁ hm₂ hfull₁ hfull₂
  obtain ⟨Dt, hDt, htime⟩ := exists_join_time_comparison_bound hδ hN
  refine ⟨ε, hε, Dt + Ds, add_nonneg hDt hDs, ?_⟩
  filter_upwards [hspatial, eventually_join_order_gain_tail hh hδ hs, eventually_ge_atTop a₀]
    with aStar hspa hStar hlate
  intro A t K γ ht hA hB hdelay hsmall w wDt hw hwDt μ H f W g gDt v hg hgDt
  let ν : Measure ℝ := volume.restrict (Ioi aStar)
  have hν : ν ≤ volume.restrict (Ioi a₀) := Measure.restrict_mono (Ioi_subset_Ioi hlate) le_rfl
  have ha : ∀ᵐ a ∂ν, aStar ≤ a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ hx.le
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hB
  have : SFinite joinMainShiftMeasure := by unfold joinMainShiftMeasure; infer_instance
  have hcm := measurable_joinMainShiftCoefficient hc₁ hb₁
  obtain ⟨hmt, hnt⟩ := htime ht hA hlim hB hh hh₁ hs hdelay ν joinMainShiftMeasure
    hStar.1 ha hStar.2.1 hStar.2.2 (hcm none) (measurable_joinMainTransportLinear hcm)
    (ae_mono hν hcoeff) hmoment hbound hw hwDt.aestronglyMeasurable hg hgDt
  obtain ⟨hms, hns⟩ := hspa A t K γ ht hA hB hdelay hsmall hwDt hw hgDt hg
  have heq : v = joinedErrorProfile H f (joinMainTimeTerms h δ c₁ b₁ w wDt) +
      joinedErrorProfile H f (joinT1T2Bracket h δ c₁ c₂ wDt w) := by
    funext x
    simp only [v, joinMainCommutator, joinedErrorProfile, Pi.add_apply, smul_add]
  change MemLp (joinedErrorProfile H f (joinMainTimeTerms h δ c₁ b₁ w wDt)) 2 μ at hmt
  rw [heq]
  refine ⟨hmt.add hms, (lpNorm_add_le hmt (by norm_num)).trans ?_⟩
  exact (add_le_add hnt hns).trans_eq (by ring)

end NLW
