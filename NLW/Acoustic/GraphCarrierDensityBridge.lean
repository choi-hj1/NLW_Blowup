module

public import NLW.Acoustic.GraphCarrierInverseBridge
import all NLW.Acoustic.AcousticTubeLimit
public import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Calculus.ContDiff.Convolution



/-! # Density and Fourier bounds for the graph carrier inverse

Compact interior tests give a convolution identity, and a spatial dilation
provides a collar in which this identity can be used. Separately, once an
ambient weak acoustic jet is available, Plancherel bounds its carrier Fourier
norm and the completed Fourier derivatives recover its ordered equation.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Set LineDeriv
open scoped ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv

section Fourier

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "L²" => Lp ℂ 2 (volume : Measure X)
local notation "D'" => TemperedDistribution X ℂ

private theorem ae_eq_of_tempered_mul {g : X → ℂ} (hg : g.HasTemperateGrowth)
    (u v : L²) (h : TemperedDistribution.smulLeftCLM ℂ g (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution v) : (fun x ↦ g x * u x) =ᵐ[volume] v := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable one_le_two |>.continuous_mul hg.1.continuous)
    ((Lp.memLp v).locallyIntegrable one_le_two)
  intro φ hφ hc
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let p := (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap hs
  have he := congrArg (fun T : D' ↦ T p) h
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at he
  simp only [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul] at he
  change (∫ x, g x * (φ x : ℂ) * u x) = ∫ x, (φ x : ℂ) * v x at he
  simpa only [Complex.real_smul, mul_assoc, mul_left_comm] using he

private def carrierDerivativeSymbol (b : X) (x : X) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x b : ℂ)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem carrierDerivativeSymbol_temperate (b : X) :
    (carrierDerivativeSymbol b).HasTemperateGrowth := by
  unfold carrierDerivativeSymbol
  fun_prop

private theorem fourier_iterate_direction (b : X) (k : ℕ) (u : D') :
    𝓕 (((fun v : D' ↦ ∂_{b} v)^[k]) u) =
      TemperedDistribution.smulLeftCLM ℂ (carrierDerivativeSymbol b ^ k) (𝓕 u) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero,
      show (1 : X → ℂ) = fun _ ↦ 1 from rfl, TemperedDistribution.smulLeftCLM_const]
    simp
  | succ k ih =>
    have hi : (fun x : X ↦ (inner ℝ x b : ℂ)).HasTemperateGrowth := by fun_prop
    rw [Function.iterate_succ_apply', TemperedDistribution.fourier_lineDerivOp_eq, ih]
    change _ • TemperedDistribution.smulLeftCLM ℂ (fun x ↦ (inner ℝ x b : ℂ)) _ = _
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        ((carrierDerivativeSymbol_temperate b).pow k) hi]
    change (((2 * (Real.pi : ℂ) * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
      (carrierDerivativeSymbol b ^ k * fun x ↦ (inner ℝ x b : ℂ))) : D' →L[ℂ] D') (𝓕 u) = _
    rw [← TemperedDistribution.smulLeftCLM_smul (((carrierDerivativeSymbol_temperate b).pow k).mul hi)]
    congr 2
    ext x
    simp only [Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_succ,
      carrierDerivativeSymbol]
    ring

private theorem ae_pure_derivative_fourier (b : X) (k : ℕ) (u v : L²)
    (h : ((fun w : D' ↦ ∂_{b} w)^[k]) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution v) :
    ∀ᵐ x ∂(volume : Measure X), (carrierDerivativeSymbol b x) ^ k * (𝓕 u : L²) x =
      (𝓕 v : L²) x := by
  apply ae_eq_of_tempered_mul ((carrierDerivativeSymbol_temperate b).pow k)
  rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq,
    ← fourier_iterate_direction, h]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem bracket_pow_le_pure_coordinates {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ X) (k : ℕ) (x : X) :
    japaneseBracket x ^ k ≤
      (2 : ℝ) ^ (k - 1) * (1 + (Fintype.card ι : ℝ) ^ k *
        ∑ i, |inner ℝ x (b i)| ^ k) := by
  classical
  have hn : ‖x‖ ≤ ∑ i, |inner ℝ x (b i)| := by
    conv_lhs => rw [← b.sum_repr' x]
    exact (norm_sum_le _ _).trans_eq (by simp [norm_smul, b.norm_eq_one, real_inner_comm])
  have hb : japaneseBracket x ≤ 1 + ‖x‖ := by
    unfold japaneseBracket
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i ↦ |inner ℝ x (b i)|) Finset.univ_nonempty
  have hmax' : ‖x‖ ≤ (Fintype.card ι : ℝ) * |inner ℝ x (b i)| := hn.trans <|
    (Finset.sum_le_sum fun j hj ↦ hmax j hj).trans_eq (by simp [nsmul_eq_mul])
  calc
    _ ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (japaneseBracket_pos x).le hb _
    _ ≤ (2 : ℝ) ^ (k - 1) * (1 + ‖x‖ ^ k) := by
      simpa only [one_pow] using add_pow_le zero_le_one (norm_nonneg x) k
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (add_le_add_right _ _) (by positivity)
      refine (pow_le_pow_left₀ (norm_nonneg x) hmax' _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (inner ℝ x (b j))) _) hi)
        (by positivity)

/-- Theorem 3(ii): Plancherel converts the ambient pure weak derivatives in an orthonormal frame
into the inhomogeneous carrier Fourier bound. Mixed derivative assumptions are not needed here. -/
theorem memLp_carrierWeightedFourier_of_pure_weak_derivatives {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ X) (k : ℕ) (u : L²) (v : ι → L²)
    (h : ∀ i, ((fun w : D' ↦ ∂_{b i} w)^[k]) (Lp.toTemperedDistribution u) =
      Lp.toTemperedDistribution (v i)) :
    MemLp (carrierWeightedFourier k u) 2 volume ∧
      lpNorm (carrierWeightedFourier k u) 2 volume ≤
        (2 : ℝ) ^ (k - 1) * (‖u‖ +
          (Fintype.card ι : ℝ) ^ k * ((2 * Real.pi)⁻¹ ^ k * ∑ i, ‖v i‖)) := by
  classical
  let a : ℝ := (Fintype.card ι : ℝ) ^ k
  let c : ℝ := (2 : ℝ) ^ (k - 1)
  let f (x : X) := ‖(𝓕 u : L²) x‖
  let g (i : ι) (x : X) := ‖(𝓕 (v i) : L²) x‖
  let d : ℝ := (2 * Real.pi)⁻¹ ^ k
  let G := d • ∑ i, g i
  have hf : MemLp f 2 volume := (Lp.memLp _).norm
  have hg (i : ι) : MemLp (g i) 2 volume := (Lp.memLp _).norm
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hG : MemLp G 2 volume := (memLp_finsetSum' _ (fun i _ ↦ hg i)).const_smul d
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdom : ∀ᵐ x ∂(volume : Measure X),
      ‖carrierWeightedFourier k u x‖ ≤ (c • (f + a • G)) x := by
    have hrows := ae_all_iff.mpr (fun i ↦ ae_pure_derivative_fourier (b i) k u (v i) (h i))
    filter_upwards [hrows] with x hx
    have hcoord (i : ι) : |inner ℝ x (b i)| ^ k * f x = d * g i x := by
      have he := congrArg norm (hx i)
      rw [norm_mul, norm_pow, carrierDerivativeSymbol, norm_mul, norm_mul, norm_mul,
        Complex.norm_two, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs, mul_pow] at he
      change _ * ‖(𝓕 u : L²) x‖ = d * ‖(𝓕 (v i) : L²) x‖
      rw [← he, ← mul_assoc, ← mul_assoc, show d * (2 * Real.pi) ^ k = 1 by
        dsimp only [d]
        rw [← mul_pow, inv_mul_cancel₀ Real.two_pi_pos.ne', one_pow], one_mul]
    rw [carrierWeightedFourier, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]
    refine (mul_le_mul_of_nonneg_right (bracket_pow_le_pure_coordinates b k x) (norm_nonneg _)).trans ?_
    change c * (1 + a * ∑ i, |inner ℝ x (b i)| ^ k) * f x ≤ c * (f x + a * G x)
    rw [mul_assoc, add_mul, one_mul, mul_assoc, Finset.sum_mul]
    simp only [G, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum, hcoord, le_refl]
  have hm : AEStronglyMeasurable (carrierWeightedFourier k u) (volume : Measure X) :=
    ((continuous_const.add (continuous_norm.pow 2)).sqrt.pow k).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (𝓕 u : L²))
  have hd := (hf.add (hG.const_smul a)).const_smul c
  have hn := hd.mono' hm hdom
  refine ⟨hn, ?_⟩
  have hnorm : lpNorm (carrierWeightedFourier k u) 2 volume ≤ lpNorm (c • (f + a • G)) 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hd.eLpNorm_ne_top (eLpNorm_mono_ae hm
      (hdom.mono fun x hx ↦ hx.trans (le_abs_self _)))
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc] at hnorm
  change _ ≤ c * (‖u‖ + a * (d * ∑ i, ‖v i‖))
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_left _ hc
  refine (lpNorm_add_le hf (g := a • G) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ha]
  dsimp only [G]
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hd₀]
  have hLp (w : L²) : lpNorm (fun x ↦ ‖(𝓕 w : L²) x‖) 2 volume = ‖w‖ := by
    rw [lpNorm_norm (Lp.aestronglyMeasurable _), ← toReal_eLpNorm, ← Lp.norm_def, Lp.norm_fourier_eq]
  rw [show lpNorm f 2 volume = ‖u‖ from hLp u]
  apply add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ hd₀) ha)
  exact (lpNorm_sum_le (fun i _ ↦ hg i) (by norm_num)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ hLp (v i))

private theorem toTemperedDistribution_hasLineDeriv_of_real_tests (b : X) (u v : L²)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, (fderiv ℝ φ x b : ℂ) * u x) = - ∫ x, (φ x : ℂ) * v x) :
    ∂_{b} (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v := by
  let T : D' := ∂_{b} (Lp.toTemperedDistribution u)
  let V : D' := Lp.toTemperedDistribution v
  have hc : IsClosed {φ : SchwartzMap X ℂ | T φ = V φ} :=
    isClosed_eq T.continuous V.continuous
  have hsub : {φ : SchwartzMap X ℂ | HasCompactSupport (φ : X → ℂ)} ⊆
      {φ : SchwartzMap X ℂ | T φ = V φ} := by
    intro φ hφ
    change T φ = V φ
    have hp (P : ℂ →L[ℝ] ℝ) :
        (∫ x, (P ((∂_{b} φ : SchwartzMap X ℂ) x) : ℂ) * u x) =
          - ∫ x, (P (φ x) : ℂ) * v x := by
      have hP := h (P ∘ φ) (P.contDiff.comp (φ.smooth ⊤)) (hφ.comp_left P.map_zero)
      have he (x : X) : fderiv ℝ (P ∘ φ) x b = P ((∂_{b} φ : SchwartzMap X ℂ) x) := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_comp x P.differentiableAt
          (φ.differentiable x), P.fderiv, ContinuousLinearMap.comp_apply]
      simpa only [he, comp_apply] using hP
    have hI (P : ℂ →L[ℝ] ℝ) (ψ : SchwartzMap X ℂ) (w : L²) :
        Integrable (fun x ↦ (P (ψ x) : ℂ) * w x) volume :=
      ((P.comp_memLp' (ψ.memLp 2 two_ne_zero volume)).ofReal).integrable_mul (Lp.memLp w)
    have hsplit (ψ : SchwartzMap X ℂ) (w : L²) :
        (∫ x, ψ x * w x) = (∫ x, ((ψ x).re : ℂ) * w x) +
          Complex.I * ∫ x, ((ψ x).im : ℂ) * w x := by
      have hre : Integrable (fun x ↦ ((ψ x).re : ℂ) * w x) volume := hI Complex.reCLM ψ w
      have him : Integrable (fun x ↦ ((ψ x).im : ℂ) * w x) volume := hI Complex.imCLM ψ w
      rw [← integral_const_mul, ← integral_add hre (him.const_mul Complex.I)]
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
    simp only [T, V, TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      Lp.toTemperedDistribution_apply, smul_eq_mul]
    rw [hsplit (∂_{b} φ) u, hsplit φ v]
    rw [show (∫ x, (((∂_{b} φ : SchwartzMap X ℂ) x).re : ℂ) * u x) = _ from hp Complex.reCLM,
      show (∫ x, (((∂_{b} φ : SchwartzMap X ℂ) x).im : ℂ) * u x) = _ from hp Complex.imCLM]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  ext φ
  exact hc.closure_subset_iff.mpr hsub (SchwartzMap.dense_hasCompactSupport φ)

end Fourier

section Acoustic

local notation "ST" => ℝ × Space
local notation "E₀" => WithLp 2 ST
local notation "L²" => Lp ℂ 2 (volume : Measure E₀)
local notation "D'" => TemperedDistribution E₀ ℂ
local notation "e" => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space)
local notation "liftST" => (ContinuousLinearEquiv.symm e)

private theorem carrier_complexify_memLp
    (u : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Space)))) :
    MemLp (fun x : E₀ ↦ (u (e x) : ℂ)) 2 volume := by
  have hu : MemLp (u : ST → ℝ) 2 volume := by
    simpa only [univ_prod_univ, Measure.restrict_univ] using Lp.memLp u
  exact hu.ofReal.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ Space)

private theorem carrier_complexify_norm
    (u : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Space)))) :
    ‖(carrier_complexify_memLp u).toLp _‖ = ‖u‖ := by
  have hu : MemLp (u : ST → ℝ) 2 volume := by
    simpa only [univ_prod_univ, Measure.restrict_univ] using Lp.memLp u
  rw [Lp.norm_toLp]
  have hp := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    (g := fun z : ST ↦ (u z : ℂ)) hu.ofReal.aestronglyMeasurable
    (WithLp.volume_preserving_ofLp ℝ Space)
  have hv : (volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Space))) = volume := by simp
  calc
    _ = (eLpNorm (fun z : ST ↦ (u z : ℂ)) 2 volume).toReal := congrArg ENNReal.toReal hp
    _ = (eLpNorm (u : ST → ℝ) 2 volume).toReal := congrArg ENNReal.toReal
      (eLpNorm_congr_norm_ae hu.ofReal.aestronglyMeasurable hu.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ Complex.norm_real (u z)))
    _ = ‖u‖ := (congrArg (fun μ : Measure ST ↦ (eLpNorm (u : ST → ℝ) 2 μ).toReal) hv).symm

private theorem carrier_complexify_row
    {u v : Lp ℝ 2 (volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Space)))}
    {i : Fin 4} (h : AcousticSegmentIBP (univ : Set ST) i u v) :
    ∂_{liftST (spacetimeBasisDirection i)}
      (Lp.toTemperedDistribution ((carrier_complexify_memLp u).toLp _)) =
        Lp.toTemperedDistribution ((carrier_complexify_memLp v).toLp _) := by
  apply toTemperedDistribution_hasLineDeriv_of_real_tests
  intro φ hφ hc
  let ψ := φ ∘ liftST
  have hψ := hφ.comp (ContinuousLinearEquiv.contDiff liftST)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (ContinuousLinearEquiv.toHomeomorph liftST)
  have htest : (∫ z : ST, u z * spacetimeBasisPartial i ψ z) = - ∫ z : ST, v z * ψ z := by
    have hv : (volume.restrict ((univ : Set ℝ) ×ˢ (univ : Set Space))) = volume := by simp
    exact (congrArg (fun μ : Measure ST ↦ ∫ z, u z * spacetimeBasisPartial i ψ z ∂μ) hv).symm.trans
      ((h ψ hψ hcψ (subset_univ _)).trans
        (congrArg (fun μ : Measure ST ↦ - ∫ z, v z * ψ z ∂μ) hv))
  have heq (z : ST) : spacetimeBasisPartial i ψ z =
      fderiv ℝ φ (liftST z) (liftST (spacetimeBasisDirection i)) := by
    rw [spacetimeBasisPartial, fderiv_comp z (hφ.differentiable (by simp)).differentiableAt
      (ContinuousLinearEquiv.differentiableAt liftST), ContinuousLinearEquiv.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hp (f : ST → ℂ) : (∫ x : E₀, f (e x)) = ∫ z : ST, f z :=
    (WithLp.volume_preserving_ofLp ℝ Space).integral_comp'
      (f := (ContinuousLinearEquiv.toHomeomorph e).toMeasurableEquiv) f
  calc
    (∫ x, (fderiv ℝ φ x (liftST (spacetimeBasisDirection i)) : ℂ) *
      (carrier_complexify_memLp u).toLp _ x) =
        ∫ x : E₀, ((u (e x) * spacetimeBasisPartial i ψ (e x) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [(carrier_complexify_memLp u).coeFn_toLp] with x hx
      rw [hx, heq, ContinuousLinearEquiv.symm_apply_apply, Complex.ofReal_mul, mul_comm]
    _ = (∫ z : ST, u z * spacetimeBasisPartial i ψ z : ℝ) := by
      rw [hp (fun z : ST ↦ ((u z * spacetimeBasisPartial i ψ z : ℝ) : ℂ)), integral_complex_ofReal]
    _ = - (∫ z : ST, v z * ψ z : ℝ) := by exact_mod_cast htest
    _ = - ∫ x, (φ x : ℂ) * (carrier_complexify_memLp v).toLp _ x := by
      congr 1
      rw [← integral_complex_ofReal, ← hp (fun z : ST ↦ ((v z * ψ z : ℝ) : ℂ))]
      apply integral_congr_ae
      filter_upwards [(carrier_complexify_memLp v).coeFn_toLp] with x hx
      rw [hx, Complex.ofReal_mul, mul_comm]
      simp [ψ]

local instance graphCarrierDensityBridge_unitFintype : Fintype Unit := Unique.fintype

private def carrierAcousticBasis : OrthonormalBasis (Unit ⊕ Fin 3) ℝ E₀ :=
  (OrthonormalBasis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ)

private def carrierAcousticCoordinate : Unit ⊕ Fin 3 → Fin 4 :=
  Sum.elim (fun _ ↦ 0) Fin.succ

private theorem carrierAcousticBasis_eq (j : Unit ⊕ Fin 3) :
    carrierAcousticBasis j = liftST (spacetimeBasisDirection (carrierAcousticCoordinate j)) := by
  cases j with
  | inl j => rw [carrierAcousticBasis, OrthonormalBasis.prod_apply]; simp [carrierAcousticCoordinate]
  | inr j => rw [carrierAcousticBasis, OrthonormalBasis.prod_apply]; simp [carrierAcousticCoordinate, EuclideanSpace.basisFun_apply]

/-- Section 6.5: complexification of the ambient acoustic jet preserves all weak rows and has a
quantitative carrier Fourier bound for its zeroth entry. -/
theorem exists_complex_carrier_jet_of_ambient_acousticJet (k : ℕ)
    (U : AcousticSegmentJet k univ (univ : Set Space))
    (hU : ∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
      AcousticSegmentIBP (univ : Set ST) i (U a) (U b)) :
    ∃ V : AcousticMultiIndex k → L²,
      (∀ a, (V a : E₀ → ℂ) =ᵐ[volume] fun x ↦ (U a (e x) : ℂ)) ∧
      (∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
        ∂_{liftST (spacetimeBasisDirection i)} (Lp.toTemperedDistribution (V a)) =
          Lp.toTemperedDistribution (V b)) ∧
      MemLp (carrierWeightedFourier k (V (AcousticMultiIndex.zero k))) 2 volume ∧
      lpNorm (carrierWeightedFourier k (V (AcousticMultiIndex.zero k))) 2 volume ≤
        ((2 : ℝ) ^ (k - 1) * (1 + 4 ^ k * ((2 * Real.pi)⁻¹ ^ k * 4))) * ‖U‖ := by
  classical
  let V (a : AcousticMultiIndex k) : L² := (carrier_complexify_memLp (U a)).toLp _
  have hV (a b : AcousticMultiIndex k) (i : Fin 4) (h : a.IsSuccessor b i) :
      ∂_{liftST (spacetimeBasisDirection i)} (Lp.toTemperedDistribution (V a)) =
        Lp.toTemperedDistribution (V b) := carrier_complexify_row (hU a b i h)
  refine ⟨V, fun a ↦ (carrier_complexify_memLp (U a)).coeFn_toLp, hV, ?_⟩
  let o := AcousticMultiIndex.zero k
  have hex (i : Fin 4) (j : ℕ) (hj : j ≤ k) : ∃ a : AcousticMultiIndex k, a.order = j ∧
      ((fun w : D' ↦ ∂_{liftST (spacetimeBasisDirection i)} w)^[j])
        (Lp.toTemperedDistribution (V o)) = Lp.toTemperedDistribution (V a) := by
    induction j with
    | zero => exact ⟨o, by simp [o, AcousticMultiIndex.zero, AcousticMultiIndex.order], rfl⟩
    | succ j ih =>
      obtain ⟨a, ha, hae⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨b, hb⟩ := AcousticMultiIndex.exists_isSuccessor_of_order_lt (α := a)
        (ha.symm ▸ Nat.lt_of_succ_le hj) i
      refine ⟨b, ?_, ?_⟩
      · calc
          b.order = a.order + 1 := by
            simp [AcousticMultiIndex.order, show ∀ l, (b.val l : ℕ) =
              (a.val l : ℕ) + if l = i then 1 else 0 from hb, Finset.sum_add_distrib]
          _ = j + 1 := by rw [ha]
      · rw [Function.iterate_succ_apply', hae]
        exact hV a b i hb
  choose a _ha hdiff using fun j ↦ hex (carrierAcousticCoordinate j) k le_rfl
  have hpoint (j : AcousticMultiIndex k) : ‖V j‖ ≤ ‖U‖ := by
    rw [show ‖V j‖ = ‖U j‖ from carrier_complexify_norm (U j)]
    exact PiLp.norm_apply_le U j
  obtain ⟨hm, hb⟩ := memLp_carrierWeightedFourier_of_pure_weak_derivatives carrierAcousticBasis k
    (V o) (fun j ↦ V (a j)) (fun j ↦ by rw [carrierAcousticBasis_eq]; exact hdiff j)
  refine ⟨hm, hb.trans ?_⟩
  have hsum : ∑ j, ‖V (a j)‖ ≤ (4 : ℝ) * ‖U‖ := by
    calc
      _ ≤ ∑ _j : Unit ⊕ Fin 3, ‖U‖ := Finset.sum_le_sum fun j _ ↦ hpoint (a j)
      _ = _ := by simp [Fintype.card_sum, nsmul_eq_mul]
  have hcard : (Fintype.card (Unit ⊕ Fin 3) : ℝ) = 4 := by norm_num [Fintype.card_sum]
  rw [hcard, mul_assoc, add_mul, one_mul, mul_assoc (4 ^ k), mul_assoc ((2 * Real.pi)⁻¹ ^ k)]
  gcongr
  exact hpoint o

private theorem acoustic_order_successor {k : ℕ} {a b : AcousticMultiIndex k} {i : Fin 4}
    (h : a.IsSuccessor b i) : b.order = a.order + 1 := by
  simp [AcousticMultiIndex.order, show ∀ l, (b.val l : ℕ) =
    (a.val l : ℕ) + if l = i then 1 else 0 from h, Finset.sum_add_distrib]

private theorem acoustic_predecessor {k : ℕ} (b : AcousticMultiIndex k) :
    b = AcousticMultiIndex.zero k ∨ ∃ (a : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i := by
  classical
  by_cases hb : ∃ i, 0 < (b.val i : ℕ)
  · obtain ⟨i, hi⟩ := hb
    let d (j : Fin 4) : ℕ := (b.val j : ℕ) - if j = i then 1 else 0
    have hd (j : Fin 4) : d j ≤ (b.val j : ℕ) := Nat.sub_le ..
    let a : AcousticMultiIndex k := ⟨fun j ↦ ⟨d j, (hd j).trans_lt (b.val j).isLt⟩,
      (Finset.sum_le_sum fun j _ ↦ hd j).trans b.property⟩
    refine Or.inr ⟨a, i, fun j ↦ ?_⟩
    change (b.val j : ℕ) = d j + _
    by_cases hji : j = i
    · subst j
      simpa [d] using (Nat.sub_add_cancel hi).symm
    · simp [d, hji]
  · refine Or.inl (Subtype.ext (funext fun i ↦ Fin.ext ?_))
    exact Nat.eq_zero_of_not_pos (fun hi ↦ hb ⟨i, hi⟩)

/-- Section 6.5: equality of the zeroth entry of two weak jets on a cylinder identifies every entry
there. In particular, reflecting a ball approximation need only identify its zeroth entry against
interior tests. -/
theorem ae_eq_acousticJet_of_ae_eq_zero_entry {k : ℕ} {I : Set ℝ} {B : Set Space}
    (hΩ : IsOpen (I ×ˢ B)) (u : AcousticSegmentJet k I B)
    (U : AcousticSegmentJet k univ (univ : Set Space))
    (hu : ∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
      AcousticSegmentIBP (I ×ˢ B) i (u a) (u b))
    (hU : ∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
      AcousticSegmentIBP (univ : Set ST) i (U a) (U b))
    (hzero : (U (AcousticMultiIndex.zero k) : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
      u (AcousticMultiIndex.zero k)) :
    ∀ a, (U a : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)] u a := by
  let Ω := I ×ˢ B
  let S := (univ : Set ℝ) ×ˢ (univ : Set Space)
  have hS : S = (univ : Set ST) := univ_prod_univ
  have hμ : volume.restrict Ω ≤ volume.restrict S :=
    Measure.restrict_mono_set _ (hS ▸ subset_univ _)
  have hstep (a b : AcousticMultiIndex k) (i : Fin 4) (hab : a.IsSuccessor b i)
      (ha : (U a : ST → ℝ) =ᵐ[volume.restrict Ω] u a) :
      (U b : ST → ℝ) =ᵐ[volume.restrict Ω] u b := by
    have hUb := ((Lp.memLp (U b)).mono_measure hμ).locallyIntegrable one_le_two
    have hub := (Lp.memLp (u b)).locallyIntegrable one_le_two
    have he : ∀ᵐ z ∂volume, z ∈ Ω → U b z - u b z = 0 := by
      apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hUb.sub hub))
      intro φ hφ hc hsub
      have hrestrict (w ψ : ST → ℝ) (hψ : support ψ ⊆ Ω) :
          (∫ z, w z * ψ z ∂volume.restrict S) = ∫ z, w z * ψ z ∂volume.restrict Ω := by
        have hw : (∫ z, w z * ψ z ∂volume.restrict S) = ∫ z, w z * ψ z :=
          congrArg (fun μ : Measure ST ↦ ∫ z, w z * ψ z ∂μ)
            (show volume.restrict S = volume by rw [hS, Measure.restrict_univ])
        exact hw.trans (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun z hz ↦ mul_eq_zero_of_right _ (notMem_support.mp (fun hz' ↦ hz (hψ hz'))))).symm
      have hφs := (subset_tsupport φ).trans hsub
      have hds : support (spacetimeBasisPartial i φ) ⊆ Ω :=
        ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ (spacetimeBasisDirection i))).trans hsub
      have h1 := hU a b i hab φ hφ hc (subset_univ _)
      change (∫ z, U a z * spacetimeBasisPartial i φ z ∂volume.restrict S) =
        -∫ z, U b z * φ z ∂volume.restrict S at h1
      rw [hrestrict _ _ hds, hrestrict _ _ hφs, integral_congr_ae
        (ha.mono fun z hz ↦ congrArg (· * spacetimeBasisPartial i φ z) hz)] at h1
      have h2 := hu a b i hab φ hφ hc hsub
      have hval : (∫ z, U b z * φ z ∂volume.restrict Ω) = ∫ z, u b z * φ z ∂volume.restrict Ω :=
        neg_injective (h1.symm.trans h2)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
        (fun z hz ↦ smul_eq_zero_of_left (notMem_support.mp (fun hz' ↦ hz (hφs hz'))) _)]
      simp only [smul_eq_mul, mul_comm (φ _), Pi.sub_apply, sub_mul]
      have hφM : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
      have hL : Integrable (fun z ↦ U b z * φ z) (volume.restrict Ω) :=
        ((Lp.memLp (U b)).mono_measure hμ).integrable_mul hφM
      have hR : Integrable (fun z ↦ u b z * φ z) (volume.restrict Ω) :=
        (Lp.memLp (u b)).integrable_mul hφM
      rw [integral_sub hL hR, hval, sub_self]
    exact ((ae_restrict_iff' hΩ.measurableSet).mpr he).mono (fun z hz ↦ sub_eq_zero.mp hz)
  intro a
  generalize ha : a.order = j
  induction j using Nat.strong_induction_on generalizing a with
  | ind j ih =>
    rcases acoustic_predecessor a with h | ⟨b, i, h⟩
    · subst a; exact hzero
    · exact hstep b a i h (ih b.order (by rw [← ha, acoustic_order_successor h]; omega) b rfl)

private theorem acousticTubeJetMultiIndex_none {k : ℕ} (hk : 2 ≤ k) :
    acousticTubeJetMultiIndex hk none = AcousticMultiIndex.zero k := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  simp [acousticTubeJetMultiIndex, acousticTubeWord, AcousticMultiIndex.zero]

/-- Section 6.5: evaluation of the completed Fourier jet in each ordered coordinate monomial agrees
with the complexified weak acoustic entry. -/
theorem carrierSobolevJet_eval_eq_acousticTubeEntry {k : ℕ} (hk : 2 ≤ k)
    (V : AcousticMultiIndex k → L²)
    (hV : ∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
      ∂_{liftST (spacetimeBasisDirection i)} (Lp.toTemperedDistribution (V a)) =
        Lp.toTemperedDistribution (V b))
    (hu : MemLp (carrierWeightedFourier k (V (AcousticMultiIndex.zero k))) 2 volume)
    (q : TubeJetIndex (Fin 4)) :
    let w := acousticTubeWord q
    let hw : w.length ≤ k := by
      rcases q with (_ | i | ⟨i, j⟩) <;> simp [w, acousticTubeWord] <;> omega
    (ContinuousMultilinearMap.apply ℝ _ ℂ (fun n : Fin w.length ↦
      liftST (spacetimeBasisDirection (w.get n)))).compLp
      (carrierSobolevJet hw (V (AcousticMultiIndex.zero k)) hu) =
      V (acousticTubeJetMultiIndex hk q) := by
  intro w hw
  let D := Lp.toTemperedDistributionCLM ℂ (volume : Measure E₀) 2
  have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  simp only [D, Lp.toTemperedDistributionCLM_apply, toTemperedDistribution_carrierSobolevJet]
  have hfirst (i : Fin 4) : (AcousticMultiIndex.zero k).IsSuccessor
      (acousticTubeJetMultiIndex hk (some (.inl i))) i := by
    intro j
    by_cases hij : i = j
    · subst j; simp [acousticTubeJetMultiIndex, acousticTubeWord, AcousticMultiIndex.zero]
    · simp [acousticTubeJetMultiIndex, acousticTubeWord, AcousticMultiIndex.zero, hij, Ne.symm hij]
  have hsecond (i j : Fin 4) : (acousticTubeJetMultiIndex hk (some (.inl j))).IsSuccessor
      (acousticTubeJetMultiIndex hk (some (.inr (i, j)))) i := by
    intro l
    by_cases hil : i = l
    · subst l; simp [acousticTubeJetMultiIndex, acousticTubeWord, List.count_cons, Nat.add_comm]
    · simp [acousticTubeJetMultiIndex, acousticTubeWord, List.count_cons, hil, Ne.symm hil]
  rcases q with (_ | i | ⟨i, j⟩)
  · simp only [w, acousticTubeWord, List.length_nil, iteratedLineDerivOp_fin_zero,
      acousticTubeJetMultiIndex_none]
  · rw [show w = [i] from rfl]
    simp only [List.length_cons, List.length_nil, iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_fin_zero, List.get_cons_zero]
    exact hV _ _ _ (hfirst i)
  · rw [show w = [i, j] from rfl]
    simp only [List.length_cons, List.length_nil, iteratedLineDerivOp_succ_left,
      iteratedLineDerivOp_fin_zero, List.get_cons_zero, Fin.tail]
    rw [show [i, j].get (Fin.succ (0 : Fin 1)) = j from rfl, hV _ _ _ (hfirst j)]
    exact hV _ _ _ (hsecond i j)

/-- The ordered coordinate evaluation of a carrier Sobolev jet, as an `L²`
class on the carrier Fourier space. -/
def carrierOrderedSobolevEntry {k : ℕ} (hk : 2 ≤ k) (u : L²)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) (q : TubeJetIndex (Fin 4)) : L² :=
  let w := acousticTubeWord q
  let hw : w.length ≤ k := by
    rcases q with (_ | i | ⟨i, j⟩) <;> simp [w, acousticTubeWord] <;> omega
  (ContinuousMultilinearMap.apply ℝ _ ℂ (fun n : Fin w.length ↦
    liftST (spacetimeBasisDirection (w.get n)))).compLp (carrierSobolevJet hw u hu)

/-- Section 6.5: once the real time-line solution has an ambient weak extension, its ordered
equation holds for the carrier Fourier Sobolev entries throughout the open cylinder. This is the
real-source equation before density renormalization and compact-support localization. -/
theorem exists_carrier_ordered_solution_of_ambient_acousticJet (k : ℕ) (hk : 2 ≤ k) :
    ∃ C ≥ (0 : ℝ), ∀ {I : Set ℝ} {B : Set Space}, IsOpen (I ×ˢ B) →
      ∀ (W : AcousticSegmentJet k I B) (U : AcousticSegmentJet k univ (univ : Set Space)),
      (∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
        AcousticSegmentIBP (I ×ˢ B) i (W a) (W b)) →
      (∀ a b i, AcousticMultiIndex.IsSuccessor a b i →
        AcousticSegmentIBP (univ : Set ST) i (U a) (U b)) →
      (U (AcousticMultiIndex.zero k) : ST → ℝ) =ᵐ[volume.restrict (I ×ˢ B)]
        W (AcousticMultiIndex.zero k) →
      ∀ (α δ γ : ℝ) (ψ g : ST → ℝ),
      (∀ᵐ z ∂volume.restrict (I ×ˢ B), ∑ q, graphTrialTimeLineCoefficient α δ γ ψ q z *
        W (acousticTubeJetMultiIndex hk q) z = g z) →
      ∃ (u : L²) (hu : MemLp (carrierWeightedFourier k u) 2 volume),
        lpNorm (carrierWeightedFourier k u) 2 volume ≤ C * ‖U‖ ∧
        ∀ᵐ z ∂volume.restrict (I ×ˢ B),
          (∑ q, (graphTrialTimeLineCoefficient α δ γ ψ q z : ℂ) *
            carrierOrderedSobolevEntry hk u hu q (liftST z)) = (g z : ℂ) := by
  refine ⟨(2 : ℝ) ^ (k - 1) * (1 + 4 ^ k * ((2 * Real.pi)⁻¹ ^ k * 4)), by positivity, ?_⟩
  intro I B hΩ W U hW hU hzero α δ γ ψ g heq
  have hmatch := ae_eq_acousticJet_of_ae_eq_zero_entry hΩ W U hW hU hzero
  obtain ⟨V, hV, hrow, hu, hb⟩ := exists_complex_carrier_jet_of_ambient_acousticJet k U hU
  refine ⟨V (AcousticMultiIndex.zero k), hu, hb, ?_⟩
  have hm (q : TubeJetIndex (Fin 4)) : ∀ᵐ z ∂volume.restrict (I ×ˢ B),
      carrierOrderedSobolevEntry hk (V (AcousticMultiIndex.zero k)) hu q (liftST z) =
        (W (acousticTubeJetMultiIndex hk q) z : ℂ) := by
    let a := acousticTubeJetMultiIndex hk q
    have hentry : carrierOrderedSobolevEntry hk (V (AcousticMultiIndex.zero k)) hu q = V a :=
      carrierSobolevJet_eval_eq_acousticTubeEntry hk V hrow hu q
    rw [hentry]
    have ht := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae (hV a)
    have ht' : ∀ᵐ z ∂(volume : Measure ST), V a (liftST z) = (U a z : ℂ) := by
      filter_upwards [ht] with z hz
      change V a (liftST z) = (U a (e (liftST z)) : ℂ) at hz
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    filter_upwards [ht'.filter_mono (ae_mono Measure.restrict_le_self), hmatch a] with z hz hz'
    rw [hz, hz']
  filter_upwards [ae_all_iff.mpr hm, heq] with z hz hz'
  simp_rw [hz, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hz']

open scoped Convolution

/-- Lemma B.3: smoothing an integration-by-parts row commutes with the coordinate derivative
whenever the translated kernel is supported inside the open cylinder. Zero extension is used only
before convolution, not as an extension of the weak derivative across the sphere. -/
theorem spacetimeBasisPartial_convolution_eq_of_acousticSegmentIBP
    {I : Set ℝ} {B : Set Space} (hΩ : MeasurableSet (I ×ˢ B)) {i : Fin 4}
    {u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h : AcousticSegmentIBP (I ×ˢ B) i u v)
    {ρ : ST → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {z : ST} (hz : ∀ y : ST, z - y ∈ tsupport ρ → y ∈ I ×ˢ B) :
    let L := ContinuousLinearMap.mul ℝ ℝ
    spacetimeBasisPartial i (((I ×ˢ B).indicator u) ⋆[L, volume] ρ) z =
      (((I ×ˢ B).indicator v) ⋆[L, volume] ρ) z := by
  intro L
  let Ω := I ×ˢ B
  have hu : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)
  have hul := hu.locallyIntegrable one_le_two
  let φ (y : ST) := ρ (z - y)
  have hφ : ContDiff ℝ ∞ φ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hφs : tsupport φ ⊆ Ω := by
    have hct : Continuous (fun y : ST ↦ z - y) := by fun_prop
    have hpre : tsupport φ ⊆ (fun y : ST ↦ z - y) ⁻¹' tsupport ρ :=
      closure_minimal (fun y hy ↦ subset_tsupport ρ (show z - y ∈ support ρ from hy))
        ((isClosed_tsupport ρ).preimage hct)
    exact fun y hy ↦ hz y (hpre hy)
  have hd (y : ST) : spacetimeBasisPartial i φ y =
      -(fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) := by
    have hp : HasFDerivAt (fun a : ST ↦ z - a) (-ContinuousLinearMap.id ℝ ST) y :=
      (hasFDerivAt_id y).const_sub z
    have he : fderiv ℝ φ y = (fderiv ℝ ρ (z - y)).comp (-ContinuousLinearMap.id ℝ ST) :=
      ((hρ.differentiable (by simp) (z - y)).hasFDerivAt.comp y hp).fderiv
    rw [spacetimeBasisPartial, he]
    simp
  let graphCarrierDensityBridge_prodInvariant : (volume : Measure ST).IsAddLeftInvariant :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddLeftInvariant)
  have hdconv := hc.hasFDerivAt_convolution_right (μ := (volume : Measure ST)) L hul
    (hρ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) z
  change (fderiv ℝ ((Ω.indicator u) ⋆[L, volume] ρ) z) (spacetimeBasisDirection i) = _
  rw [hdconv.fderiv, convolution_precompR_apply L hul (hc.fderiv ℝ)
    (hρ.continuous_fderiv (by simp)), convolution_def, convolution_def]
  have htest := h φ hφ hcφ hφs
  change (∫ y, u y * spacetimeBasisPartial i φ y ∂volume.restrict Ω) =
    - ∫ y, v y * φ y ∂volume.restrict Ω at htest
  simp_rw [hd, mul_neg, integral_neg] at htest
  change (∫ y, Ω.indicator u y * fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) =
    ∫ y, Ω.indicator v y * φ y
  rw [show (fun y ↦ Ω.indicator u y * fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) =
      Ω.indicator (fun y ↦ u y * fderiv ℝ ρ (z - y) (spacetimeBasisDirection i)) from
      funext fun y ↦ (indicator_mul_left Ω (u : ST → ℝ)
        (fun t ↦ fderiv ℝ ρ (z - t) (spacetimeBasisDirection i)) (i := y)).symm,
    show (fun y ↦ Ω.indicator v y * φ y) = Ω.indicator (fun y ↦ v y * φ y) from
      funext fun y ↦ (indicator_mul_left Ω (v : ST → ℝ) φ (i := y)).symm,
    integral_indicator hΩ, integral_indicator hΩ]
  exact neg_injective htest

/-- Lemma B.3: a ball enlarged by the spatial dilation has a uniform collar for convolution at every
point of the original closed cylinder. -/
theorem spatial_dilation_sub_mem_ball {R s η : ℝ} (hs : 0 < s)
    (hη : η ≤ s * R) {z y : ST} (hz : z.2 ∈ Metric.closedBall (0 : Space) R)
    (hy : ‖z - y‖ < η) : (1 + s)⁻¹ • y.2 ∈ Metric.ball (0 : Space) R := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsub : ‖y.2 - z.2‖ < η := by
    rw [norm_sub_rev]
    exact (norm_snd_le (z - y)).trans_lt hy
  have hb : ‖y.2‖ < (1 + s) * R := calc
    ‖y.2‖ ≤ ‖z.2‖ + ‖y.2 - z.2‖ := by
      calc
        ‖y.2‖ = ‖z.2 + (y.2 - z.2)‖ := by rw [add_comm z.2, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    _ < R + η := add_lt_add_of_le_of_lt hz hsub
    _ ≤ (1 + s) * R := by linarith only [hη]
  rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
  simpa only [mul_comm R] using hb

end Acoustic

end NLW
