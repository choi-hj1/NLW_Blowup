module

public import NLW.Scalar.TemporalCoefficientCases
public import NLW.Scalar.TemporalProducts

import NLW.Scalar.TerminalCoefficient
import Mathlib.Tactic.Ring

/-! # Physical coefficient products in spatial Fourier coordinates

The Fourier transform uses cycles per unit length. Negative Sobolev orders
are interpreted by pairing the unweighted Fourier profile with Schwartz tests.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "S'" => 𝓢'(Space, ℂ)
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx
local notation "bw[" s "]" => (fun x : Space ↦ ((japaneseBracket x ^ (s : ℤ) : ℝ) : ℂ))

private theorem bessel_weight_eq (s : ℤ) (x : Space) :
    (1 + ‖x‖ ^ 2) ^ ((s : ℝ) / 2) = japaneseBracket x ^ s := by
  rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private theorem temperate_bessel_weight (s : ℤ) : bw[s].HasTemperateGrowth := by
  simp only [← bessel_weight_eq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space ((s : ℝ) / 2))

private theorem bessel_weight_cancel (s : ℤ) (x : Space) :
    bw[-s] x * bw[s] x = 1 := by
  dsimp only
  rw [← Complex.ofReal_mul, ← zpow_add₀ (japaneseBracket_pos x).ne', neg_add_cancel,
    zpow_zero, Complex.ofReal_one]

/-- A weighted Fourier representative acts on Schwartz tests by the ordinary
Lebesgue pairing with its unweighted profile, including at negative orders. -/
theorem temporal_fourier_reconstruct_pair (s : ℤ) {v : Space → ℂ} {u : L²}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) (φ : S) :
    Integrable (fun x ↦ φ x * v x) ∧
      𝓕 (backwardBesselReconstruct (s : ℝ) u) φ = ∫ x, φ x * v x := by
  let ψ := SchwartzMap.smulLeftCLM ℂ bw[-s] φ
  have hψ (x : Space) : ψ x = bw[-s] x * φ x :=
    SchwartzMap.smulLeftCLM_apply_apply (temperate_bessel_weight (-s)) φ x
  have hpair : (fun x ↦ ψ x * u x) =ᵐ[dx] fun x ↦ φ x * v x := by
    filter_upwards [hu] with x hx
    rw [hψ, hx, mul_mul_mul_comm, bessel_weight_cancel, one_mul]
  refine ⟨((ψ.memLp 2 (by norm_num) dx).integrable_mul (Lp.memLp u)).congr hpair, ?_⟩
  have hrec : backwardBesselReconstruct (s : ℝ) u =
      besselPotential Space ℂ (-(s : ℝ)) (𝓕⁻ (u : S')) := by
    symm
    apply (besselPotential_neg_apply_eq_iff (s : ℝ) _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  rw [hrec, fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourier_fourierInv_eq]
  simp_rw [← Int.cast_neg, bessel_weight_eq, smulLeftCLM_apply_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul]
  exact integral_congr_ae hpair

/-- Lowering the chart order preserves the physical distribution and the
unweighted Fourier profile. In particular, derivatives of order at most two
can all be placed in the order-minus-two chart of the temporal equation. -/
theorem temporal_fourier_reconstruct_lower (s : ℤ) (n : ℕ) {v : Space → ℂ} {u : L²}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) :
    backwardBesselReconstruct ((s - (n : ℤ) : ℤ) : ℝ) (backwardBesselLower n u) =
      backwardBesselReconstruct (s : ℝ) u ∧
    ⇑(backwardBesselLower n u) =ᵐ[dx] fun x ↦ bw[s - (n : ℤ)] x * v x := by
  refine ⟨?_, ?_⟩
  · simpa only [Int.cast_sub, Int.cast_natCast] using backwardBesselReconstruct_lower (s : ℝ) n u
  · filter_upwards [backwardBesselLower_ae n u, hu] with x hl hx
    rw [hl, hx, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      ← zpow_add₀ (japaneseBracket_pos x).ne', add_comm, sub_eq_add_neg]

private theorem temporal_weighted_symbol_memLp {s : ℤ} {m : ℕ} {C : ℝ}
    {p v : Space → ℂ} (hp : AEStronglyMeasurable p dx)
    (hbound : ∀ x, ‖p x‖ ≤ C * japaneseBracket x ^ m)
    (hv : MemLp (fun x ↦ bw[s] x * v x) 2 dx) :
    MemLp (fun x ↦ bw[s - (m : ℤ)] x * (p x * v x)) 2 dx := by
  have hrew (x : Space) : bw[s - (m : ℤ)] x * (p x * v x) =
      (bw[-(m : ℤ)] x * p x) * (bw[s] x * v x) := by
    dsimp only
    rw [zpow_sub₀ (japaneseBracket_pos x).ne', zpow_neg, div_eq_mul_inv, Complex.ofReal_mul]
    ring
  simp_rw [hrew]
  apply ((hv.const_mul (C : ℂ)).norm).mono'
    (((temperate_bessel_weight (-(m : ℤ))).1.continuous.aestronglyMeasurable.mul hp).mul
      hv.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos x) _).le, zpow_neg, zpow_natCast]
  have hpos : 0 < japaneseBracket x ^ m := pow_pos (japaneseBracket_pos x) _
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ (japaneseBracket x ^ m)⁻¹ * (C * japaneseBracket x ^ m) :=
      mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
    _ = C := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
    _ ≤ ‖C‖ := Real.le_norm_self C

private theorem reconstruct_temporal_multiplier (s r : ℤ) {p v : Space → ℂ}
    (hp : p.HasTemperateGrowth) {u w : L²}
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x)
    (hw : ⇑w =ᵐ[dx] fun x ↦ bw[r] x * (p x * v x)) :
    backwardBesselReconstruct (r : ℝ) w =
      fourierMultiplierCLM ℂ p (backwardBesselReconstruct (s : ℝ) u) := by
  apply (fourierEquiv ℂ S').injective
  rw [fourierEquiv_apply, fourierEquiv_apply, fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  ext1 φ
  rw [smulLeftCLM_apply_apply, (temporal_fourier_reconstruct_pair r hw φ).2,
    (temporal_fourier_reconstruct_pair s hu (SchwartzMap.smulLeftCLM ℂ p φ)).2]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul, mul_left_comm, mul_assoc]

private theorem coefficient_profile_ae (s : ℤ) (c₀ : ℂ) (a : S) {v : Space → ℂ}
    (hv : MemLp (fun x ↦ bw[s] x * v x) 2 dx) :
    ⇑(backwardBesselCoefficient s c₀ a (hv.toLp _)) =ᵐ[dx] fun x ↦
      bw[s] x * (c₀ * v x + complexConvolution a v x) := by
  let u := hv.toLp _
  let P := backwardBesselProduct s a a.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_schwartz s a) u
  change ⇑(c₀ • u + P) =ᵐ[dx] _
  filter_upwards [Lp.coeFn_add (c₀ • u) P, Lp.coeFn_smul c₀ u, hv.coeFn_toLp,
    coeFn_backwardBesselProduct_weighted s a v a.continuous.aestronglyMeasurable
      (integrable_backwardBesselMoment_schwartz s a) hv] with x hadd hsmul hu hP
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hu, hP]
  change c₀ * (bw[s] x * v x) + bw[s] x * complexConvolution a v x = _
  ring

private theorem integrable_coefficient_profile_ae (s : ℤ) (a : S) {v : Space → ℂ}
    (hv : MemLp (fun x ↦ bw[s] x * v x) 2 dx) :
    ∀ᵐ x ∂dx, Integrable (fun y ↦ a y * v (x - y)) := by
  filter_upwards [(memLp_backwardBesselProductFourier s a.continuous.aestronglyMeasurable
    (integrable_backwardBesselMoment_schwartz s a) hv).1] with x hx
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
  have hxi := (integrable_congr (.of_forall heq)).1 hx
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (zpow_pos (japaneseBracket_pos x) s).ne')) _).1 hxi


/-- A single spatial coefficient times an order-`m` Fourier multiplier has
the indicated Lebesgue convolution profile in the order-`s - m` Sobolev
chart. The input needs only its order-`s` weighted Fourier coordinates. -/
theorem temporal_physical_product_slice (s : ℤ) (m : ℕ) (c₀ : ℂ) (a : S)
    {p v : Space → ℂ} {C : ℝ} {u : L²}
    (hp : p.HasTemperateGrowth) (hbound : ∀ x, ‖p x‖ ≤ C * japaneseBracket x ^ m)
    (hu : ⇑u =ᵐ[dx] fun x ↦ bw[s] x * v x) :
    let F := fun x ↦ c₀ * (p x * v x) + complexConvolution a (fun y ↦ p y * v y) x
    (∀ᵐ x ∂dx, Integrable (fun y ↦ a y * (p (x - y) * v (x - y)))) ∧
      ∃ z : L²,
        backwardBesselReconstruct ((s - (m : ℤ) : ℤ) : ℝ) z =
          smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c₀ a)
            (fourierMultiplierCLM ℂ p (backwardBesselReconstruct (s : ℝ) u)) ∧
        ⇑z =ᵐ[dx] fun x ↦ bw[s - (m : ℤ)] x * F x := by
  intro F
  let r : ℤ := s - (m : ℤ)
  have hv := MemLp.ae_eq hu (Lp.memLp u)
  have hpv := temporal_weighted_symbol_memLp hp.1.continuous.aestronglyMeasurable hbound hv
  refine ⟨integrable_coefficient_profile_ae r a hpv,
    backwardBesselCoefficient r c₀ a (hpv.toLp _), ?_, coefficient_profile_ae r c₀ a hpv⟩
  rw [backwardBesselReconstruct_coefficient,
    reconstruct_temporal_multiplier s r hp hu hpv.coeFn_toLp]

/-- A spacetime weight that dominates the spatial Bessel weight yields the
Bessel-weighted input required by the physical product theorem. -/
theorem temporal_bessel_memLp_of_weight {ν : Measure ℝ} {s : ℤ}
    {W : ℝ × Space → ℝ} {v : ℝ × Space → ℂ} (hW : Measurable W)
    (hdom : ∀ z, japaneseBracket z.2 ^ s ≤ W z)
    (hv : MemLp (fun z ↦ W z • v z) 2 (ν.prod dx)) :
    MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx) := by
  have hpos (z : ℝ × Space) : 0 < W z :=
    (zpow_pos (japaneseBracket_pos _) _).trans_le (hdom z)
  have hmeas : AEStronglyMeasurable v (ν.prod dx) := by
    refine (hW.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable).congr
      (.of_forall fun z ↦ ?_)
    change (W z)⁻¹ • (W z • v z) = _
    rw [smul_smul, inv_mul_cancel₀ (hpos z).ne', one_smul]
  have hb : Continuous (fun z : ℝ × Space ↦ bw[s] z.2) :=
    (temperate_bessel_weight s).1.continuous.comp continuous_snd
  refine hv.norm.mono' (hb.aestronglyMeasurable.mul hmeas) (.of_forall fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_pos (japaneseBracket_pos _) _).le,
    norm_smul, Real.norm_of_nonneg (hpos z).le]
  exact mul_le_mul_of_nonneg_right (hdom z) (norm_nonneg _)

private theorem temporal_bessel_memLp_slices {ν : Measure ℝ} [SFinite ν]
    {f : ℝ × Space → ℂ} (hf : MemLp f 2 (ν.prod dx)) :
    ∀ᵐ t ∂ν, MemLp (fun x ↦ f (t, x)) 2 dx := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  filter_upwards [hi.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with t ht hm
  exact (memLp_two_iff_integrable_sq_norm hm).2 ht

/-- A jointly measurable representative of the physical Fourier product is
given almost everywhere by the diagonal term plus the actual spatial
Lebesgue convolution. Almost every slice is represented in the order
`s - m` Sobolev chart, with no temporal regularity required of the input. -/
theorem temporal_physical_product_spacetime {ν : Measure ℝ} [SFinite ν]
    (s : ℤ) (m : ℕ) (c₀ : ℝ → ℂ) (a : ℝ → S)
    {p v : ℝ × Space → ℂ} {C : ℝ}
    (hc₀ : AEStronglyMeasurable c₀ ν)
    (ha : AEStronglyMeasurable (fun z : ℝ × Space ↦ a z.1 z.2) (ν.prod dx))
    (hp : AEStronglyMeasurable p (ν.prod dx))
    (horder : ∀ᵐ t ∂ν, (fun x ↦ p (t, x)).HasTemperateGrowth ∧
      ∀ x, ‖p (t, x)‖ ≤ C * japaneseBracket x ^ m)
    (hv : MemLp (fun z ↦ bw[s] z.2 * v z) 2 (ν.prod dx)) :
    (∀ᵐ q ∂(ν.prod dx), Integrable (fun y ↦ a q.1 y *
      (p (q.1, q.2 - y) * v (q.1, q.2 - y)))) ∧
    ∃ F : ℝ × Space → ℂ, Measurable F ∧
      F =ᵐ[ν.prod dx] temporalFourierProduct c₀ (fun z ↦ a z.1 z.2) p v ∧
      ∀ᵐ t ∂ν, ∃ u z : L²,
        (⇑u =ᵐ[dx] fun x ↦ bw[s] x * v (t, x)) ∧
        backwardBesselReconstruct ((s - (m : ℤ) : ℤ) : ℝ) z =
          smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c₀ t) (a t))
            (fourierMultiplierCLM ℂ (fun x ↦ p (t, x))
              (backwardBesselReconstruct (s : ℝ) u)) ∧
        (⇑z =ᵐ[dx] fun x ↦ bw[s - (m : ℤ)] x * F (t, x)) := by
  have hvm : AEStronglyMeasurable v (ν.prod dx) := by
    have hb : Continuous (fun z : ℝ × Space ↦ bw[-s] z.2) :=
      (temperate_bessel_weight (-s)).1.continuous.comp continuous_snd
    refine (hb.aestronglyMeasurable.mul hv.aestronglyMeasurable).congr (.of_forall fun z ↦ ?_)
    change bw[-s] z.2 * (bw[s] z.2 * v z) = v z
    rw [← mul_assoc, bessel_weight_cancel, one_mul]
  have hF := aestronglyMeasurable_temporalFourierProduct hc₀ ha hp hvm
  let F := hF.mk _
  have hslice := temporal_bessel_memLp_slices hv
  have hprod : ∀ᵐ t ∂ν, ∃ u : L²,
      (⇑u =ᵐ[dx] fun x ↦ bw[s] x * v (t, x)) ∧
      (∀ᵐ x ∂dx, Integrable (fun y ↦ a t y * (p (t, x - y) * v (t, x - y)))) ∧
      ∃ z : L²,
        backwardBesselReconstruct ((s - (m : ℤ) : ℤ) : ℝ) z =
          smulLeftCLM ℂ (backwardBesselPhysicalCoefficient (c₀ t) (a t))
            (fourierMultiplierCLM ℂ (fun x ↦ p (t, x)) (backwardBesselReconstruct (s : ℝ) u)) ∧
        (⇑z =ᵐ[dx] fun x ↦ bw[s - (m : ℤ)] x *
          temporalFourierProduct c₀ (fun q ↦ a q.1 q.2) p v (t, x)) := by
    filter_upwards [hslice, horder] with t ht hpt
    exact ⟨ht.toLp _, ht.coeFn_toLp, temporal_physical_product_slice s m (c₀ t) (a t)
      hpt.1 hpt.2 ht.coeFn_toLp⟩
  refine ⟨ae_integrable_temporal_convolution ha (hp.mul hvm)
    (hprod.mono fun _ ht ↦ ht.choose_spec.2.1), F, hF.stronglyMeasurable_mk.measurable,
    hF.ae_eq_mk.symm, ?_⟩
  filter_upwards [hprod, Measure.ae_ae_of_ae_prod hF.ae_eq_mk] with t ht hFt
  obtain ⟨u, hu, _, z, hz, hzae⟩ := ht
  exact ⟨u, z, hu, hz, hzae.trans (hFt.mono fun x hx ↦ congrArg (bw[s - (m : ℤ)] x * ·) hx)⟩


local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The symbol of the ordered spatial coordinate derivatives in the cycles
convention. The empty list gives the identity symbol. -/
@[expose] def temporalSpatialDerivativeSymbol : List (Fin 3) → Space → ℂ
  | [] => fun _ ↦ 1
  | i :: is => fun x ↦ (2 * (Real.pi : ℂ) * Complex.I * (x i : ℂ)) *
      temporalSpatialDerivativeSymbol is x

private theorem temperate_temporal_coordinate (i : Fin 3) :
    (fun x : Space ↦ (x i : ℂ)).HasTemperateGrowth := by
  rw [show (fun x : Space ↦ (x i : ℂ)) =
    (fun x ↦ (inner ℝ x e[i] : ℂ)) from
      funext fun x ↦ by rw [EuclideanSpace.inner_basisFun_real]]
  fun_prop

/-- The coordinate derivative symbols are smooth with temperate growth. -/
theorem hasTemperateGrowth_temporalSpatialDerivativeSymbol (is : List (Fin 3)) :
    (temporalSpatialDerivativeSymbol is).HasTemperateGrowth := by
  induction is with
  | nil => exact Function.HasTemperateGrowth.const 1
  | cons i is ih =>
      exact ((Function.HasTemperateGrowth.const _).mul (temperate_temporal_coordinate i)).mul ih

/-- The norm of a product of coordinate derivative symbols has one factor
`2 * π` and one Bessel weight per derivative. -/
theorem norm_temporalSpatialDerivativeSymbol_le (is : List (Fin 3)) (x : Space) :
    ‖temporalSpatialDerivativeSymbol is x‖ ≤
      (2 * Real.pi) ^ is.length * japaneseBracket x ^ is.length := by
  induction is with
  | nil => simp [temporalSpatialDerivativeSymbol]
  | cons i is ih =>
      have hi : ‖x i‖ ≤ japaneseBracket x :=
        (PiLp.norm_apply_le x i).trans (norm_le_japaneseBracket x)
      have hc : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [temporalSpatialDerivativeSymbol, List.length_cons, norm_mul, norm_mul
        (2 * (Real.pi : ℂ) * Complex.I), hc, Complex.norm_real, pow_succ, pow_succ]
      calc
        _ ≤ ((2 * Real.pi) * japaneseBracket x) *
            ((2 * Real.pi) ^ is.length * japaneseBracket x ^ is.length) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hi (mul_nonneg zero_le_two Real.pi_pos.le)) ih
            (norm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
              (japaneseBracket_pos x).le)
        _ = _ := by ring

/-- The derivative symbol divided by its power of `2 * π` satisfies the
unit-constant symbol bound in the temporal Young estimates. -/
theorem norm_temporalSpatialDerivativeSymbol_div_le (is : List (Fin 3)) (x : Space) :
    ‖temporalSpatialDerivativeSymbol is x / (((2 * Real.pi) ^ is.length : ℝ) : ℂ)‖ ≤
      japaneseBracket x ^ is.length := by
  have hpos : 0 < (2 * Real.pi) ^ is.length := pow_pos (mul_pos zero_lt_two Real.pi_pos) _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀ hpos,
    mul_comm]
  exact norm_temporalSpatialDerivativeSymbol_le is x

private theorem coordinate_fourierMultiplier (i : Fin 3) (w : S') :
    ∂_{e[i]} w = fourierMultiplierCLM ℂ
      (fun x : Space ↦ 2 * (Real.pi : ℂ) * Complex.I * (x i : ℂ)) w := by
  rw [lineDeriv_eq_fourierMultiplierCLM]
  simp_rw [EuclideanSpace.inner_basisFun_real]
  exact congrArg (fun A : S' →L[ℂ] S' ↦ A w)
    (fourierMultiplierCLM_smul (temperate_temporal_coordinate i)
      (2 * (Real.pi : ℂ) * Complex.I)).symm

/-- The product symbol acts on a tempered distribution by successive weak
coordinate derivatives in the given order. -/
theorem fourierMultiplier_temporalSpatialDerivativeSymbol (is : List (Fin 3)) (w : S') :
    fourierMultiplierCLM ℂ (temporalSpatialDerivativeSymbol is) w =
      is.foldr (fun i u ↦ ∂_{e[i]} u) w := by
  induction is with
  | nil => simp [temporalSpatialDerivativeSymbol]
  | cons i is ih =>
      have hg : (fun x : Space ↦ 2 * (Real.pi : ℂ) * Complex.I * (x i : ℂ)).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const _).mul (temperate_temporal_coordinate i)
      rw [List.foldr_cons, ← ih, coordinate_fourierMultiplier,
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (hasTemperateGrowth_temporalSpatialDerivativeSymbol is) hg]
      apply congrArg (fun g : Space → ℂ ↦ fourierMultiplierCLM ℂ g w)
      funext x
      exact mul_comm _ _

/-- The real physical term `β ∂^α w` from the temporal coefficient expansion
has an almost-everywhere convolution profile. Choosing a list of length zero,
one, or two treats the respective terms of the second-order equation. -/
theorem temporal_slice_mul_derivative_spacetime {ν : Measure ℝ} [SFinite ν]
    (is : List (Fin 3)) (c₀ : ℝ → ℂ) (a : ℝ → S)
    (β : ℝ × Space → ℝ) {v : ℝ × Space → ℂ}
    (hc₀ : AEStronglyMeasurable c₀ ν)
    (ha : AEStronglyMeasurable (fun z : ℝ × Space ↦ a z.1 z.2) (ν.prod dx))
    (hβ : ∀ᵐ t ∂ν, backwardBesselPhysicalCoefficient (c₀ t) (a t) =
      (fun x ↦ (β (t, x) : ℂ)))
    (hv : MemLp v 2 (ν.prod dx)) :
    let p := fun z : ℝ × Space ↦ temporalSpatialDerivativeSymbol is z.2
    (∀ᵐ q ∂(ν.prod dx), Integrable (fun y ↦ a q.1 y *
      (p (q.1, q.2 - y) * v (q.1, q.2 - y)))) ∧
    ∃ F : ℝ × Space → ℂ, Measurable F ∧
      F =ᵐ[ν.prod dx] temporalFourierProduct c₀ (fun z ↦ a z.1 z.2) p v ∧
      ∀ᵐ t ∂ν, ∃ u z : L²,
        (⇑u =ᵐ[dx] fun x ↦ v (t, x)) ∧
        backwardBesselReconstruct (-(is.length : ℝ)) z =
          temporalSliceMul (fun x ↦ β (t, x))
            (is.foldr (fun i w ↦ ∂_{e[i]} w) (backwardBesselReconstruct 0 u)) ∧
        (⇑z =ᵐ[dx] fun x ↦ bw[-(is.length : ℤ)] x * F (t, x)) := by
  intro p
  have hT := hasTemperateGrowth_temporalSpatialDerivativeSymbol is
  have hcont : Continuous p := hT.1.continuous.comp continuous_snd
  have hv' : MemLp (fun z : ℝ × Space ↦ bw[0] z.2 * v z) 2 (ν.prod dx) := by
    simpa only [zpow_zero, Complex.ofReal_one, one_mul] using hv
  obtain ⟨hi, F, hF, hFae, hout⟩ :=
    temporal_physical_product_spacetime 0 is.length c₀ a hc₀ ha hcont.aestronglyMeasurable
      (.of_forall fun _ ↦ ⟨hT, norm_temporalSpatialDerivativeSymbol_le is⟩) hv'
  refine ⟨hi, F, hF, hFae, ?_⟩
  filter_upwards [hout, hβ] with t ht hβt
  simpa only [zero_sub, Int.cast_neg, Int.cast_natCast, Int.cast_zero, zpow_zero,
    Complex.ofReal_one, one_mul, p, fourierMultiplier_temporalSpatialDerivativeSymbol,
    hβt, temporalSliceMul] using ht


/-- A real coefficient with a spatially constant part and smooth compact
spatial remainder has a Schwartz profile given by the ordinary Fourier integral.
Joint measurability suffices for joint measurability of that profile. -/
theorem temporal_exists_physical_coefficient_profile (b : ℝ → ℝ) (β : ℝ × Space → ℝ)
    (hβ : Measurable β) (hb : Measurable b)
    (hs : ∀ t, ContDiff ℝ ∞ (fun x ↦ β (t, x) - b t))
    (hc : ∀ t, HasCompactSupport (fun x ↦ β (t, x) - b t)) :
    ∃ a : ℝ → S, Measurable (fun z : ℝ × Space ↦ a z.1 z.2) ∧
      (∀ t, (a t : Space → ℂ) = 𝓕 (fun x ↦ ((β (t, x) - b t : ℝ) : ℂ))) ∧
      ∀ t, backwardBesselPhysicalCoefficient (b t) (a t) = (fun x ↦ (β (t, x) : ℂ)) := by
  let f (t : ℝ) (x : Space) : ℂ := (β (t, x) - b t : ℝ)
  have hf (t : ℝ) : HasCompactSupport (f t) :=
    (hc t).comp_left Complex.ofReal_zero
  have hfs (t : ℝ) : ContDiff ℝ ∞ (f t) := Complex.ofRealCLM.contDiff.comp (hs t)
  let g (t : ℝ) : S := (hf t).toSchwartzMap (hfs t)
  have hg (t : ℝ) : (g t : Space → ℂ) = f t := rfl
  have ha (t : ℝ) : ((𝓕 (g t) : S) : Space → ℂ) = 𝓕 (f t) := by
    rw [SchwartzMap.fourier_coe, hg]
  have hm : Measurable (fun z : ℝ × Space ↦ f z.1 z.2) :=
    Complex.continuous_ofReal.measurable.comp (hβ.sub (hb.comp measurable_fst))
  refine ⟨fun t ↦ 𝓕 (g t), ?_, ha, ?_⟩
  · have hmeas := measurable_fourier_spatial_slices (u := f) hm
    convert hmeas using 1
    funext z
    exact congrFun (ha z.1) z.2
  · intro t
    funext x
    simp only [backwardBesselPhysicalCoefficient, fourierInv_fourier_eq]
    rw [show (g t) x = f t x from congrFun (hg t) x]
    simp only [f, Complex.ofReal_sub]
    ring

/-- A constant factor on the input symbol factors out of the full Lebesgue
profile. This permits dividing the derivative symbol by its power of `2 * π`
when applying the symbol bound in the spacetime Young theorem. -/
theorem temporalFourierProduct_const_mul_symbol (c₀ : ℝ → ℂ)
    (a p v : ℝ × Space → ℂ) (d : ℂ) (z : ℝ × Space) :
    temporalFourierProduct c₀ a (fun q ↦ d * p q) v z =
      d * temporalFourierProduct c₀ a p v z := by
  change c₀ z.1 * ((d * p z) * v z) +
    (∫ y, a (z.1, y) * ((d * p (z.1, z.2 - y)) * v (z.1, z.2 - y))) =
    d * (c₀ z.1 * (p z * v z) +
      ∫ y, a (z.1, y) * (p (z.1, z.2 - y) * v (z.1, z.2 - y)))
  rw [mul_add, ← integral_const_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · ring
  · apply integral_congr_ae
    exact .of_forall fun y ↦ by dsimp only; ring

end NLW
