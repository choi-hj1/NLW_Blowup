module

public import NLW.Scalar.LowWeylDiagonal
public import NLW.Scalar.LowCurrent
public import NLW.Scalar.LowHarmonics
public import NLW.Scalar.PositiveMetricDrift

import NLW.Scalar.HighSignedGenerator

import NLW.Scalar.LowDenominator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! # Radian Weyl tests for low-frequency sign separation and transport -/

public section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace Topology Matrix

namespace NLW

/-- The spatial Weyl test for a nonzero angle mode, before multiplication by
the harmonic and the time scale. -/
@[expose] noncomputable def lowWeylHarmonicTest (n : ℤ) (j t : ℝ)
    (β : Space → Space → ℝ) (Q : Space → Space → ℂ) (y ξ : Space) : ℂ :=
  Q y ξ / (((n : ℝ) + (j - t) * β y ξ : ℝ) : ℂ)

/-- The inverse-order Weyl test for the zero mode of the cross pairing. -/
@[expose] noncomputable def lowWeylCrossTest (j t : ℝ)
    (lam b : Space → Space → ℝ) (Q : Space → Space → ℂ) (y ξ : Space) : ℂ :=
  Q y ξ / ((lam y ξ * ((j - t) * b y ξ) : ℝ) : ℂ)

/-- The time derivative of the harmonic and the generator difference together
recover the original complex symbol on the plateau. -/
theorem low_weyl_harmonic_test_principal {n : ℤ} {H j t d : ℝ}
    {lam b β : Space → Space → ℝ} {Q : Space → Space → ℂ} {y ξ : Space}
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hsmall : |2 * β y ξ| < 1 / 2) (hβ : β y ξ = (H * lam y ξ) * b y ξ) :
    (((n : ℝ) + H * (lowWeylGenerator d (lam y ξ) (b y ξ) t -
      lowWeylGenerator d (lam y ξ) (b y ξ) j) : ℝ) : ℂ) *
      lowWeylHarmonicTest n j t β Q y ξ = Q y ξ := by
  have hden : (n : ℝ) + (j - t) * β y ξ ≠ 0 := by
    have hpos : 0 < |(n : ℝ)| / 2 := div_pos (abs_pos.mpr (by exact_mod_cast hn)) (by norm_num)
    exact abs_pos.mp (hpos.trans_le (half_abs_int_le_abs_low_denominator hn hj ht hsmall))
  rw [lowWeylGenerator, lowWeylGenerator, low_harmonic_symbol n rfl, ← hβ,
    lowWeylHarmonicTest, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr hden

/-- For the constant cross mode the spatial frequency cancels against the
inverse-order test. Positivity is required of the extended quotient, including
where the scaled frequency tends to zero. -/
theorem low_weyl_cross_test_principal {j t d : ℝ} {lam b : Space → Space → ℝ}
    {Q : Space → Space → ℂ} {y ξ : Space}
    (hlam : lam y ξ ≠ 0) (hjt : j ≠ t) (hb : 0 < b y ξ) :
    ((lowWeylGenerator d (lam y ξ) (b y ξ) t -
      lowWeylGenerator d (lam y ξ) (b y ξ) j : ℝ) : ℂ) *
      lowWeylCrossTest j t lam b Q y ξ = Q y ξ := by
  have he : lowWeylGenerator d (lam y ξ) (b y ξ) t -
      lowWeylGenerator d (lam y ξ) (b y ξ) j = lam y ξ * ((j - t) * b y ξ) := by
    unfold lowWeylGenerator
    ring
  rw [he, lowWeylCrossTest, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hlam (mul_ne_zero (sub_ne_zero.mpr hjt) hb.ne'))

/-- Radian synthesis of the zeroth Weyl product is the product of the
individual synthesized symbols. -/
theorem weyl_pair_shift_symbol_mul {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} (y ξ : Space) :
    weylPairShiftSymbol μ ν (fun p η ↦ q p.1 η * f p.2 η) y ξ =
      weylShiftSymbol μ q y ξ * weylShiftSymbol ν f y ξ := by
  unfold weylPairShiftSymbol weylShiftSymbol
  rw [← integral_prod_mul]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp only; rw [radianPhase_add]; ring

/-- The joint time-space quadratic Weyl remainder tends to zero on a field
escaping bounded spatial frequencies. All moment and jet bounds are uniform
in the time and sequence parameters. -/
theorem tendsto_lpNorm_low_weyl_pair_remainder {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ × Space → ℂ} {j k C : ℝ}
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k = 1)
    (hμ : Integrable (weylPairMoment (-1) (-1)) μ)
    (hν : Integrable (weylPairMoment (-1) (-1)) ν)
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hum : ∀ n, Measurable (u n))
    (hm : ∀ n, Measurable
      (Function.uncurry (fun a ↦ Function.uncurry (weylPairRemainderAmplitude (q n a) (f n a)))))
    (hC : 0 ≤ C)
    (hb : ∀ n, ∀ᵐ a ∂τ, ∃ (hq : WeylAmplitudeBounds (q n a) j)
      (hf : WeylAmplitudeBounds (f n a) k),
      ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-1) (-1) z ∂μ) *
          ∫ z, weylPairMoment (-1) (-1) z ∂ν) ≤ C) :
    (∀ n, MemLp (lowWeylPairRemainder μ ν (q n) (f n) (u n)) 2 (τ.prod volume)) ∧
    Tendsto (fun n ↦ lpNorm (lowWeylPairRemainder μ ν (q n) (f n) (u n))
      2 (τ.prod volume)) atTop (𝓝 0) := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hweight := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hneg hu.1 hu.2.1).mp hu
  have hbound (n : ℕ) := memLp_low_weyl_pair_remainder hj hk hjk hμ hν (hum n)
    (memLp_spatialFourierWeight_of_nonpos hneg.le (hu.1 n)).1 (hm n) hC (hb n)
  refine ⟨fun n ↦ (hbound n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (fun n ↦ (hbound n).2) ?_⟩
  simpa only [mul_zero] using hweight.const_mul C


/-- The Fourier character on the circle of length `2π` is the radian angle
factor used by the time derivative. -/
theorem fourier_coe_two_pi_eq_lowHarmonic (n : ℤ) (θ : ℝ) :
    AddCircle.fourier n (θ : AddCircle (2 * Real.pi)) = lowHarmonic n θ := by
  rw [AddCircle.fourier_coe_apply, lowHarmonic]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]



/-- The radian circle has positive period. -/
instance radianCirclePeriodPositive : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Harmonic vanishing on a dense family of slow tests extends to every
continuous periodic coefficient. The zero cross mode is included. -/
theorem low_weyl_circle_functionals {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set C(X, ℂ)} (hD : Dense D)
    (F G : C(X × AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ)
    (hF : ∀ q ∈ D, ∀ n : ℤ, n ≠ 0 → F (circleModeTest q n) = 0)
    (hG : ∀ q ∈ D, ∀ n : ℤ, G (circleModeTest q n) = 0) :
    F = (F.comp (ContinuousMap.compCLM ℂ ℂ ContinuousMap.fst)).comp circleAverage ∧ G = 0 := by
  have extend (A : C(X × AddCircle (2 * Real.pi), ℂ) →L[ℂ] ℂ) (n : ℤ)
      (hA : ∀ q ∈ D, A (circleModeTest q n) = 0) (q : C(X, ℂ)) :
      A (circleModeTest q n) = 0 := by
    have hc : Continuous (fun r : C(X, ℂ) ↦ A (circleModeTest r n)) := by
      apply A.continuous.comp
      have he (r : C(X, ℂ)) : circleModeTest (T := 2 * Real.pi) r n =
          r.comp ContinuousMap.fst * (AddCircle.fourier n).comp ContinuousMap.snd := by
        ext p
        simp only [circleModeTest_apply, mul_apply, ContinuousMap.comp_apply,
          ContinuousMap.fst_apply, ContinuousMap.snd_apply]
      simp_rw [he]
      exact ((ContinuousMap.compCLM ℂ ℂ
        (ContinuousMap.fst : C(X × AddCircle (2 * Real.pi), X))).continuous).mul continuous_const
    exact closure_minimal (fun r hr ↦ hA r hr) (isClosed_eq hc continuous_const) (hD q)
  exact ⟨circle_functional_eq_comp_average F (fun q n hn ↦
    extend F n (fun r hr ↦ hF r hr n hn) q),
    circle_functional_eq_zero G (fun q n ↦ extend G n (fun r hr ↦ hG r hr n) q)⟩

/-- The diagonal profile has Hamilton field given by the derivative of the
extended Bloch phase. The same expression applies on the zero slice. -/
theorem low_weyl_generator_hamilton {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : (X →L[ℝ] ℝ) →ₗ[ℝ] X) {d lam : X → ℝ} {b : ℝ → ℝ}
    {x : X} {H j : ℝ} (hd : DifferentiableAt ℝ d x) (hl : DifferentiableAt ℝ lam x)
    (hb : DifferentiableAt ℝ b (H * lam x)) :
    J (fderiv ℝ (fun y ↦ lowWeylGenerator (d y) (lam y) (b (H * lam y)) j) x) =
      J (fderiv ℝ d x) -
        (j * deriv (fun k ↦ k * b k) (H * lam x)) • J (fderiv ℝ lam x) := by
  have h := hasFDerivAt_scaled_mul_profile hl.hasFDerivAt hb
  change J (fderiv ℝ (fun y ↦ d y - j * (lam y * b (H * lam y))) x) = _
  change J (fderiv ℝ (d - fun y ↦ j * (lam y * b (H * lam y))) x) = _
  rw [(hd.hasFDerivAt.sub (h.const_mul j)).fderiv, map_sub, map_smul, map_smul, smul_smul]

/-- On the frame plateau, the real diagonal forcing rate equals the coefficient `-(𝔢 + 2 c)` in step
3 of the proof of Lemma 8.11 after taking the limit `r₁ = -e`. The result allows a one-sided
frequency derivative at zero. -/
theorem low_weyl_diagonal_weak_symbol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : X → ℝ} {T Hk : X}
    {R A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} {k E c δ e j slope : ℝ} {x : X}
    (hk : k ∈ s) (hs : UniqueDiffWithinAt ℝ s k)
    (hA : HasDerivWithinAt A A' s k) (hAR : A k * R k = 1)
    (hRA : ∀ᶠ z in 𝓝[s] k, R z * A z = 1)
    (hcurrent : ∀ᶠ z in 𝓝[s] k, (R z)ᴴ * ((E : ℂ) • hillCurrentMatrix) * R z =
      lowSignedCurrent)
    (i : Fin 2) :
    fderiv ℝ Q x (T - (j * slope) • Hk) +
        2 * (lowFrameDriftMatrix (-e) c δ k (A k) (R k) A' i i).re * Q x =
      fderiv ℝ Q x T - (j * slope) * fderiv ℝ Q x Hk + (-e - 2 * c) * Q x := by
  rw [two_mul_re_lowFrameDriftMatrix_diag (-e) c δ hk hs hA hAR hRA hcurrent,
    map_sub, map_smul, smul_eq_mul]


/-- A composition tested against a Fourier field can be replaced by any Weyl
density synthesizing its Taylor symbol, with exactly the quadratic remainder.
The shifts of both the original operators and the replacement are in radians. -/
theorem integral_low_weyl_comp_eq_taylor_symbol_add_remainder
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b : Space → Space → ℂ} {j k : ℝ} (r : ℝ)
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment r (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment r (j + k - 2)) ν)
    (v g : SchwartzMap Space ℂ) (hvs : HasCompactSupport (v : Space → ℂ))
    (hv : MemLp (fun x ↦ japaneseBracket x ^ r • v x) 2 volume)
    (horder : j + k - 2 = r)
    (ha : ∀ η, Integrable (fun p ↦ weylPairTaylorAmplitude q f p η) (μ.prod ν))
    (hb : ∀ η, Integrable (fun z ↦ b z η) ρ)
    (hrec : ∀ y η, weylPairShiftSymbol μ ν (weylPairTaylorAmplitude q f) y η =
      weylShiftSymbol ρ b y η)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      weylPairTaylorAmplitude q f p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume)) :
    (∫ x, weylFourierOp μ q (weylFourierOp ν f v) x * star (g x)) =
      (∫ x, weylFourierOp ρ b v x * star (g x)) +
        ∫ x, weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v x * star (g x) := by
  let P := weylPairIntegral μ ν (weylPairTaylorAmplitude q f) v
  let R := weylPairIntegral μ ν (weylPairRemainderAmplitude q f) v
  have hcomp := fun x ↦ weyl_fourier_op_comp_eq_pair_taylor_add_remainder r
    hq hf hj hk hμ hν v.continuous.measurable hvs (v.norm_le_seminorm ℝ) x
  obtain ⟨_, hR, _⟩ := memLp_weyl_pair_remainder r hq hf hj hk hμ hν v.continuous.measurable hv
  rw [horder, sub_self] at hR
  simp only [Real.rpow_zero, one_smul] at hR
  have hPg : Integrable (fun x ↦ P x * star (g x)) := by
    apply hA.integral_prod_right.congr
    exact .of_forall fun x ↦ by simp only [P, weylPairIntegral, ← integral_mul_const, mul_assoc]
  have hg : MemLp (fun x ↦ star (g x)) 2 volume :=
    (g.memLp 2 (by norm_num) volume).mono (continuous_star.comp g.continuous).aestronglyMeasurable
      (.of_forall fun _ ↦ (norm_star _).le)
  have hRg : Integrable (fun x ↦ R x * star (g x)) := hR.integrable_mul (q := 2) hg
  have hp := integral_weyl_pairing_eq_of_radian_symbols_eq
    (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id ha hb (fun η y ↦ hrec y η)
    v g hA hB
  change (∫ x, P x * star (g x)) = ∫ x, weylFourierOp ρ b v x * star (g x) at hp
  simp_rw [hcomp, add_mul]
  rw [integral_add hPg hRg, hp]

/-- The integrated quadratic error for two distinct fields tends to zero
under the same uniform symbol bounds as the diagonal error. -/
theorem tendsto_integral_low_weyl_remainder_of_lpNorm {τ : Measure ℝ} [SFinite τ]
    {R v : ℕ → ℝ × Space → ℂ} {W : ℕ → ℝ → ℂ} {M : ℝ}
    (hR : ∀ n, MemLp (R n) 2 (τ.prod volume))
    (hv : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ M)
    (hunit : ∀ n a, ‖W n a‖ = 1)
    (hlim : Tendsto (fun n ↦ lpNorm (R n) 2 (τ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p, W n p.1 * (R n p * star (v n p)) ∂(τ.prod volume)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun n ↦ lpNorm (R n) 2 (τ.prod volume) * M)
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · have h := norm_integral_le_integral_norm (μ := τ.prod (volume : Measure Space))
      (fun p ↦ W n p.1 * (R n p * star (v n p)))
    simp only [norm_mul, norm_star, hunit, one_mul] at h
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM n) lpNorm_nonneg))
    have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hR₂ : MemLp (R n) (ENNReal.ofReal 2) (τ.prod volume) := by rw [ht]; exact hR n
    have hv₂ : MemLp (v n) (ENNReal.ofReal 2) (τ.prod volume) := by rw [ht]; exact hv n
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hR₂ hv₂
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hR n).aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
      ENNReal.ofNat_ne_top (hv n).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, one_div] using hh
  · simpa only [zero_mul] using hlim.mul_const M


/-- At the oscillatory testing step, the derivative of the scale is part of
the tested error. This form uses the unscaled test operator, the two diagonal
generators and their actual forcing. -/
theorem integral_low_harmonic_boundary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (n : ℤ)
    {H H' θ : ℝ → ℝ} {Q Q' : ℝ → E →L[ℂ] E}
    {Y Z Fj Ft : ℝ → E} {Pj Pt : ℝ → E →ₗ[ℂ] E}
    (hθ : ∀ x, HasDerivAt θ (H x)⁻¹ x) (hH₀ : ∀ x, H x ≠ 0)
    (hH : ∀ x ∈ uIcc a b, HasDerivAt H (H' x) x)
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (Q' x) x)
    (hY : ∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • Pj x (Y x) + Fj x) x)
    (hZ : ∀ x ∈ uIcc a b, HasDerivAt Z (-Complex.I • Pt x (Z x) + Ft x) x)
    (hPt : ∀ x ∈ uIcc a b, (Pt x).IsSymmetric)
    (ha : Q a = 0) (hb : Q b = 0) :
    let μ := volume.restrict (Ioc a b)
    let S := fun x ↦ (H x : ℂ) • Q x
    let L := fun x ↦ (n : ℂ) • Q x (Y x) +
      (H x : ℂ) • (Pt x (Q x (Y x)) - Q x (Pj x (Y x)))
    let D := fun x ↦ (H' x : ℂ) • Q x (Y x) + (H x : ℂ) • Q' x (Y x)
    MemLp Z 2 μ → MemLp L 2 μ → MemLp Fj 2 μ → MemLp Ft 2 μ →
    MemLp (fun x ↦ S x (Y x)) 2 μ → MemLp (fun x ↦ (S x).adjoint (Z x)) 2 μ →
    MemLp D 2 μ →
    ‖∫ x in a..b, lowHarmonic n (θ x) * inner ℂ (Z x) (L x)‖ ≤
      lpNorm Z 2 μ * lpNorm D 2 μ +
        lpNorm (fun x ↦ (S x).adjoint (Z x)) 2 μ * lpNorm Fj 2 μ +
        lpNorm Ft 2 μ * lpNorm (fun x ↦ S x (Y x)) 2 μ := by
  intro μ S L D hZ₂ hL₂ hFj₂ hFt₂ hSY₂ hSZ₂ hD₂
  let S' := fun x ↦ (H x : ℂ) • Q' x + (H' x : ℂ) • Q x
  have hs x (hx : x ∈ uIcc a b) : HasDerivAt S (S' x) x :=
    (hH x hx).ofReal_comp.smul (hQ x hx)
  have hr : (fun x ↦ lowPairingDefect ((n : ℝ) * (H x)⁻¹) (S x) (S' x)
      (Pj x) (Pt x) (Y x) (L x)) = D := by
    funext x
    rw [lowPairingDefect]
    dsimp only [S, S']
    rw [low_pairing_principal_scaled n (mul_inv_cancel₀ (hH₀ x)), show _ = L x from rfl,
      sub_self, smul_zero, add_zero]
    exact add_comm _ _
  have h := (integral_low_pairing_boundary hab (fun x ↦ hasDerivAt_lowHarmonic n (hθ x))
    (fun x ↦ norm_lowHarmonic n (θ x)) hs hY hZ hPt hZ₂ hL₂ hFj₂ hFt₂ hSY₂ hSZ₂
    (hr.symm ▸ hD₂)).2
  have hSa : S a (Y a) = 0 := by simp [S, ha]
  have hSb : S b (Y b) = 0 := by simp [S, hb]
  simpa only [hSa, hSb, inner_zero_right, mul_zero, sub_zero, norm_zero, zero_add, hr] using h

/-- The constant cross mode uses a single negative-order Weyl test. The
three terms controlling the boundary identity are its derivative and its
applications to the two fields, the first through the adjoint. -/
theorem integral_low_cross_boundary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    {S S' : ℝ → E →L[ℂ] E} {Y Z Fj Ft : ℝ → E} {Pj Pt : ℝ → E →ₗ[ℂ] E}
    (hS : ∀ x ∈ uIcc a b, HasDerivAt S (S' x) x)
    (hY : ∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • Pj x (Y x) + Fj x) x)
    (hZ : ∀ x ∈ uIcc a b, HasDerivAt Z (-Complex.I • Pt x (Z x) + Ft x) x)
    (hPt : ∀ x ∈ uIcc a b, (Pt x).IsSymmetric)
    (ha : S a = 0) (hb : S b = 0) :
    let μ := volume.restrict (Ioc a b)
    let L := fun x ↦ Pt x (S x (Y x)) - S x (Pj x (Y x))
    MemLp Z 2 μ → MemLp L 2 μ → MemLp Fj 2 μ → MemLp Ft 2 μ →
    MemLp (fun x ↦ S x (Y x)) 2 μ → MemLp (fun x ↦ (S x).adjoint (Z x)) 2 μ →
    MemLp (fun x ↦ S' x (Y x)) 2 μ →
    ‖∫ x in a..b, inner ℂ (Z x) (L x)‖ ≤
      lpNorm Z 2 μ * lpNorm (fun x ↦ S' x (Y x)) 2 μ +
        lpNorm (fun x ↦ (S x).adjoint (Z x)) 2 μ * lpNorm Fj 2 μ +
        lpNorm Ft 2 μ * lpNorm (fun x ↦ S x (Y x)) 2 μ := by
  intro μ L hZ₂ hL₂ hFj₂ hFt₂ hSY₂ hSZ₂ hD₂
  have hw (x : ℝ) : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) (1 * ((0 : ℝ) : ℂ) * Complex.I) x := by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul] using hasDerivAt_const x (1 : ℂ)
  have hr : (fun x ↦ lowPairingDefect 0 (S x) (S' x) (Pj x) (Pt x) (Y x) (L x)) =
      (fun x ↦ S' x (Y x)) := by
    funext x
    simp only [lowPairingDefect, lowPairingPrincipal, L, Complex.ofReal_zero, zero_smul,
      zero_add, sub_self, smul_zero, add_zero]
  have h := (integral_low_pairing_boundary hab hw (fun _ ↦ norm_one) hS hY hZ hPt
    hZ₂ hL₂ hFj₂ hFt₂ hSY₂ hSZ₂ (hr.symm ▸ hD₂)).2
  have hSa : S a (Y a) = 0 := by simp [ha]
  have hSb : S b (Y b) = 0 := by simp [hb]
  simpa only [hSa, hSb, inner_zero_right, mul_zero, sub_zero, norm_zero, zero_add, one_mul, hr] using h


/-- Reconstruction of the zeroth products in the nonzero-mode Weyl test.
The small-phase bound is used only on the support of the original test. -/
theorem weyl_pair_shift_symbol_low_harmonic
    {μ νj νt : Measure Space} [SFinite μ] [SFinite νj] [SFinite νt]
    {q pj pt : Space → Space → ℂ} {Q : Space → Space → ℂ}
    {lam b β d : Space → Space → ℝ} {H j t : ℝ} {n : ℤ}
    (hn : n ≠ 0) (hj : j = 1 ∨ j = -1) (ht : t = 1 ∨ t = -1)
    (hβ : ∀ y ξ, β y ξ = (H * lam y ξ) * b y ξ)
    (hsmall : ∀ y ξ, Q y ξ ≠ 0 → |2 * β y ξ| < 1 / 2)
    (hq : ∀ y ξ, weylShiftSymbol μ q y ξ = lowWeylHarmonicTest n j t β Q y ξ)
    (hpj : ∀ y ξ, weylShiftSymbol νj pj y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) j : ℂ))
    (hpt : ∀ y ξ, weylShiftSymbol νt pt y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) t : ℂ))
    (y ξ : Space) :
    (n : ℂ) * weylShiftSymbol μ q y ξ +
      (H : ℂ) * (weylPairShiftSymbol νt μ (fun p η ↦ pt p.1 η * q p.2 η) y ξ -
        weylPairShiftSymbol μ νj (fun p η ↦ q p.1 η * pj p.2 η) y ξ) = Q y ξ := by
  rw [weyl_pair_shift_symbol_mul, weyl_pair_shift_symbol_mul, hpj, hpt, hq]
  by_cases hQ : Q y ξ = 0
  · simp only [lowWeylHarmonicTest, hQ, zero_div, mul_zero, zero_mul, sub_zero, add_zero]
  · convert low_weyl_harmonic_test_principal (d := d y ξ) hn hj ht (hsmall y ξ hQ) (hβ y ξ) using 1
    push_cast
    ring

/-- Reconstruction of the zeroth products in the inverse-order cross test.
There is no time prefactor and the divided Bloch phase is used throughout. -/
theorem weyl_pair_shift_symbol_low_cross
    {μ νj νt : Measure Space} [SFinite μ] [SFinite νj] [SFinite νt]
    {q pj pt : Space → Space → ℂ} {Q : Space → Space → ℂ}
    {lam b d : Space → Space → ℝ} {j t : ℝ}
    (hjt : j ≠ t) (hl : ∀ y ξ, Q y ξ ≠ 0 → lam y ξ ≠ 0)
    (hb : ∀ y ξ, Q y ξ ≠ 0 → 0 < b y ξ)
    (hq : ∀ y ξ, weylShiftSymbol μ q y ξ = lowWeylCrossTest j t lam b Q y ξ)
    (hpj : ∀ y ξ, weylShiftSymbol νj pj y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) j : ℂ))
    (hpt : ∀ y ξ, weylShiftSymbol νt pt y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) t : ℂ))
    (y ξ : Space) :
    weylPairShiftSymbol νt μ (fun p η ↦ pt p.1 η * q p.2 η) y ξ -
      weylPairShiftSymbol μ νj (fun p η ↦ q p.1 η * pj p.2 η) y ξ = Q y ξ := by
  rw [weyl_pair_shift_symbol_mul, weyl_pair_shift_symbol_mul, hpj, hpt, hq]
  by_cases hQ : Q y ξ = 0
  · simp only [lowWeylCrossTest, hQ, zero_div, mul_zero, zero_mul, sub_zero]
  · convert low_weyl_cross_test_principal (d := d y ξ) (hl y ξ hQ) hjt (hb y ξ hQ) using 1
    push_cast
    ring

open scoped Matrix.Norms.Operator in
/-- On the frame cutoff plateau the path equation has exactly the signed
generator and the transported lower matrix. -/
theorem low_weyl_diagonal_path_on_plateau
    {P g χ θ k : ℝ → ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {R : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a H freq α E r₁ c δ : ℝ}
    (hH : H ≠ 0) (hscale : k a = H * freq)
    (hθ : HasDerivAt θ H⁻¹ a) (hk : HasDerivAt k ((r₁ - δ) * k a) a)
    (hR : DifferentiableAt ℝ R (θ a, k a)) (hdet : (R (θ a, k a)).det ≠ 0)
    (hχ : χ =ᶠ[𝓝 (k a)] fun _ ↦ 1)
    (hangle : HasDerivAt (fun s ↦ R (s, k a))
      (k a • (smallHillReducedGenerator P g α E (k a) (θ a)).map Complex.ofReal *
        R (θ a, k a) - R (θ a, k a) * lowFrameDiagonal (smallBlochPhase M (k a))) (θ a)) :
    let T := fun p ↦ (R p)⁻¹
    let A := (smallHillReducedGenerator P g α E (k a) (θ a)).map Complex.ofReal
    deriv (fun s ↦ T (θ s, k s)) a + T (θ a, k a) * (freq • A) +
        T (θ a, k a) * lowDriftMatrix r₁ c δ =
      lowFrameDiagonal (freq * smallBlochPhaseDivided M (k a)) * T (θ a, k a) +
        (T (θ a, k a) * lowDriftMatrix r₁ c δ * R (θ a, k a) +
          ((r₁ - δ) * k a) • deriv (fun z ↦ T (θ a, z)) (k a) * R (θ a, k a)) * T (θ a, k a) := by
  intro T A
  have hc := (hasDerivAt_const (k a) (1 : ℝ)).congr_of_eventuallyEq hχ
  have hp := low_weyl_diagonal_path_equation (C := lowDriftMatrix r₁ c δ)
    hH hscale hθ hk hR hdet hc.differentiableAt hangle
  dsimp only at hp
  have he : (fun s ↦ χ (k s) • (R (θ s, k s))⁻¹) =ᶠ[𝓝 a]
      (fun s ↦ (R (θ s, k s))⁻¹) := by
    filter_upwards [hχ.comp_tendsto hk.continuousAt] with s hs
    change χ (k s) = 1 at hs
    rw [hs, one_smul]
  erw [he.deriv_eq] at hp
  simp only [hc.deriv, hχ.eq_of_nhds, one_smul, zero_mul, zero_smul, add_zero] at hp
  exact hp


/-- Testing one diagonal equation by a self-adjoint path gives the exact
weak identity with its time derivative, signed commutator, and twice the
real part of the forcing pairing. -/
theorem integral_low_diagonal_boundary
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    {Q Q' : ℝ → E →L[ℂ] E} {Y F : ℝ → E} {P : ℝ → E →ₗ[ℂ] E}
    (hQ : ∀ x ∈ uIcc a b, HasDerivAt Q (Q' x) x)
    (hY : ∀ x ∈ uIcc a b, HasDerivAt Y (-Complex.I • P x (Y x) + F x) x)
    (hP : ∀ x ∈ uIcc a b, (P x).IsSymmetric)
    (hself : ∀ x, (Q x).adjoint = Q x)
    (ha : Q a = 0) (hb : Q b = 0) :
    let μ := volume.restrict (Ioc a b)
    let D := fun x ↦ Q' x (Y x) + Complex.I • (P x (Q x (Y x)) - Q x (P x (Y x)))
    MemLp Y 2 μ → MemLp F 2 μ → MemLp (fun x ↦ Q x (Y x)) 2 μ → MemLp D 2 μ →
    (∫ x in a..b, (inner ℂ (Y x) (D x)).re) +
      2 * (∫ x in a..b, (inner ℂ (Q x (Y x)) (F x)).re) = 0 := by
  intro μ D hY₂ hF₂ hQY₂ hD₂
  have hw (x : ℝ) : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) (1 * ((0 : ℝ) : ℂ) * Complex.I) x := by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul] using hasDerivAt_const x (1 : ℂ)
  have hr : (fun x ↦ lowPairingDefect 0 (Q x) (Q' x) (P x) (P x) (Y x) 0) = D := by
    funext x
    simp only [lowPairingDefect, lowPairingPrincipal, D, Complex.ofReal_zero, zero_smul,
      zero_add, sub_zero]
  have hSY₂ : MemLp (fun x ↦ (Q x).adjoint (Y x)) 2 μ := by simpa only [hself] using hQY₂
  have h := (integral_low_pairing_boundary hab hw (fun _ ↦ norm_one) hQ hY hY hP
    hY₂ (MemLp.zero) hF₂ hF₂ hQY₂ hSY₂ (hr.symm ▸ hD₂)).1
  have hQa : Q a (Y a) = 0 := by simp [ha]
  have hQb : Q b (Y b) = 0 := by simp [hb]
  have hr' (x : ℝ) : lowPairingDefect 0 (Q x) (Q' x) (P x) (P x) (Y x) 0 = D x :=
    congrFun hr x
  simp only [Pi.zero_apply, hQa, hQb, inner_zero_right, mul_zero, sub_zero, one_mul, hr',
    hself] at h
  rw [intervalIntegral.integral_const, smul_zero, mul_zero, zero_add] at h
  have integrate {U V : ℝ → E} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
      IntervalIntegrable (fun x ↦ inner ℂ (U x) (V x)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    exact (L2.integrable_inner (𝕜 := ℂ) (hU.toLp U) (hV.toLp V)).congr (by
      filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with x hxU hxV
      rw [hxU, hxV])
  have hreal := congrArg Complex.re h
  change ((∫ x in a..b, inner ℂ (Y x) (D x)) + (∫ x in a..b, inner ℂ (Q x (Y x)) (F x)) +
    ∫ x in a..b, inner ℂ (F x) (Q x (Y x))).re = (0 : ℂ).re at hreal
  simp only [Complex.add_re, Complex.zero_re] at hreal
  have re_integral {f : ℝ → ℂ} (hf : IntervalIntegrable f volume a b) :
      (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  rw [re_integral (integrate hY₂ hD₂), re_integral (integrate hQY₂ hF₂),
    re_integral (integrate hF₂ hQY₂)] at hreal
  change (∫ x in a..b, (inner ℂ (Y x) (D x)).re) +
    (∫ x in a..b, (inner ℂ (Q x (Y x)) (F x)).re) +
    (∫ x in a..b, (inner ℂ (F x) (Q x (Y x))).re) = 0 at hreal
  have he : (fun x ↦ (inner ℂ (F x) (Q x (Y x))).re) =
      (fun x ↦ (inner ℂ (Q x (Y x)) (F x)).re) := by
    funext x
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [he, add_assoc, ← two_mul] at hreal
  exact hreal


/-- The first midpoint correction has order one below the sum of the two
orders. In the harmonic test it has order zero before multiplication by
the time scale, and in the constant cross test it has order minus one. -/
theorem norm_low_weyl_first_correction_le {q f : Space → Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k) (z w ξ : Space) :
    ‖weylShiftCorrection (q z) (f w) ξ z w‖ ≤
      (1 / 2) * (hq.C₁ * hf.C₀ * ‖w‖ + hq.C₀ * hf.C₁ * ‖z‖) *
        japaneseBracket ξ ^ (j + k - 1) := by
  have hx := japaneseBracket_pos ξ
  have hq₀ : 0 ≤ hq.C₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hq.norm_le z ξ)) (Real.rpow_pos_of_pos hx _)
  have hq' : ‖fderiv ℝ (q z) ξ w‖ ≤ (hq.C₁ * japaneseBracket ξ ^ (j - 1)) * ‖w‖ :=
    ((fderiv ℝ (q z) ξ).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hq.norm_fderiv_le z ξ) (norm_nonneg w))
  have hf' : ‖fderiv ℝ (f w) ξ z‖ ≤ (hf.C₁ * japaneseBracket ξ ^ (k - 1)) * ‖z‖ :=
    ((fderiv ℝ (f w) ξ).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hf.norm_fderiv_le w ξ) (norm_nonneg z))
  have hj : j - 1 + k = j + k - 1 := by ring
  have hk : j + (k - 1) = j + k - 1 := by ring
  calc
    _ ≤ (1 / 2) * (‖fderiv ℝ (q z) ξ w * f w ξ‖ +
        ‖q z ξ * fderiv ℝ (f w) ξ z‖) := by
      rw [weylShiftCorrection, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2) * (((hq.C₁ * japaneseBracket ξ ^ (j - 1)) * ‖w‖) *
        (hf.C₀ * japaneseBracket ξ ^ k) + (hq.C₀ * japaneseBracket ξ ^ j) *
        ((hf.C₁ * japaneseBracket ξ ^ (k - 1)) * ‖z‖)) := by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hq' (hf.norm_le w ξ) (norm_nonneg _) ((norm_nonneg _).trans hq'))
        (mul_le_mul (hq.norm_le z ξ) hf' (norm_nonneg _)
          (mul_nonneg hq₀ (Real.rpow_nonneg hx.le _)))) (by norm_num)
    _ = (1 / 2) * (hq.C₁ * hf.C₀ * ‖w‖ *
        (japaneseBracket ξ ^ (j - 1) * japaneseBracket ξ ^ k) +
        hq.C₀ * hf.C₁ * ‖z‖ * (japaneseBracket ξ ^ j * japaneseBracket ξ ^ (k - 1))) := by ring
    _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx, hj, hk]; ring


/-- A two-shift amplitude with an integrable uniform envelope maps the indicated
spatially weighted joint `L²` space to joint `L²`. The estimate is uniform
on any time plateau with the same amplitude envelope. -/
theorem memLp_low_weyl_pair_integral {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ] {A : ℝ → (Space × Space) → Space → ℂ}
    {u : ℝ × Space → ℂ} {B : Space × Space → ℝ} {r C : ℝ}
    (hA : Measurable (Function.uncurry (fun x ↦ Function.uncurry (A x))))
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight r u) 2 (τ.prod volume))
    (hB : Measurable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket (z.1 + z.2)) ^ |r|) (μ.prod ν))
    (hC : 0 ≤ C) (hCn : (∫ z, B z * (2 * japaneseBracket (z.1 + z.2)) ^ |r| ∂(μ.prod ν)) ≤ C)
    (hbound : ∀ᵐ t ∂τ, ∀ z ξ, ‖A t z ξ‖ ≤ B z * japaneseBracket ξ ^ r) :
    let V := fun p : ℝ × Space ↦ weylPairIntegral μ ν (A p.1) (fun x ↦ u (p.1, x)) p.2
    MemLp V 2 (τ.prod volume) ∧ lpNorm V 2 (τ.prod volume) ≤
      C * lpNorm (spatialFourierWeight r u) 2 (τ.prod volume) := by
  intro V
  let s (z : Space × Space) := z.1 + z.2
  let m (x : Space) (z : Space × Space) := x - (1 / 2 : ℝ) • s z
  let B' (z : Space × Space) := B z * (2 * japaneseBracket (s z)) ^ |r|
  let K (t : ℝ) (x : Space) (z : Space × Space) := A t z (m x z) * u (t, x - s z)
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hB' : Measurable B' :=
    hB.mul ((Real.continuous_rpow_const (abs_nonneg r)).measurable.comp
      ((lipschitzWith_japaneseBracket.continuous.const_mul 2).measurable.comp hs))
  have hB'₀ (z : Space × Space) : 0 ≤ B' z :=
    mul_nonneg (hB₀ z) (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos _).le) _)
  have hKm : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦ K p.1.1 p.1.2 p.2) := by
    have hm : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.2, m p.1.2 p.2)) := by dsimp [m, s]; fun_prop
    have hf : Measurable (fun p : (ℝ × Space) × (Space × Space) ↦
        (p.1.1, p.1.2 - s p.2)) := by dsimp [s]; fun_prop
    exact (hA.comp hm).mul (hu.comp hf)
  have hVm : Measurable V := hKm.stronglyMeasurable.integral_prod_right'.measurable
  apply spacetime_memLp_two_of_slice_bound hC hu₂ hVm.aestronglyMeasurable
  filter_upwards [hbound] with t ht hs₂
  have hslice : Measurable (Function.uncurry (K t)) :=
    hKm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  let g (x : Space) := japaneseBracket x ^ r • u (t, x)
  have hg : Measurable g :=
    (continuous_japaneseBracket_rpow r).measurable.smul (hu.comp measurable_prodMk_left)
  obtain ⟨_, hmem, hn⟩ := memLp_integral_of_norm_le_parametric_shift hs hslice hB' hBi
    hB'₀ hg hs₂ (fun x z ↦ show ‖K t x z‖ ≤ B' z * ‖g (x - s z)‖ from by
      have hm_eq : m x z = (x - s z) + (1 / 2 : ℝ) • s z := by
        dsimp [m]
        module
      have hm_bound := japaneseBracket_add_smul_rpow_le (x - s z) (s z)
        (s := (1 / 2 : ℝ)) (by norm_num) r
      rw [← hm_eq] at hm_bound
      dsimp only [K, g]
      rw [norm_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _)]
      calc
        _ ≤ (B z * japaneseBracket (m x z) ^ r) * ‖u (t, x - s z)‖ :=
          mul_le_mul_of_nonneg_right (ht z (m x z)) (norm_nonneg _)
        _ ≤ (B z * ((2 * japaneseBracket (s z)) ^ |r| * japaneseBracket (x - s z) ^ r)) *
            ‖u (t, x - s z)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_bound (hB₀ z)) (norm_nonneg _)
        _ = _ := by unfold B'; ring)
  exact ⟨hmem, hn.trans (mul_le_mul_of_nonneg_right hCn lpNorm_nonneg)⟩


/-- Order-minus-one two-shift corrections tend to zero under bounded-frequency
escape, with one weighted shift moment uniform across the frame plateau. -/
theorem tendsto_lpNorm_low_weyl_pair_integral_order_neg_one
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {A : ℕ → ℝ → (Space × Space) → Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {B : Space × Space → ℝ} {C : ℝ}
    (hA : ∀ n, Measurable (Function.uncurry (fun x ↦ Function.uncurry (A n x))))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hum : ∀ n, Measurable (u n))
    (hB : Measurable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hC : 0 ≤ C) (hCn : (∫ z, B z * (2 * japaneseBracket (z.1 + z.2)) ∂(μ.prod ν)) ≤ C)
    (hbound : ∀ n, ∀ᵐ t ∂τ, ∀ z ξ, ‖A n t z ξ‖ ≤ B z * japaneseBracket ξ ^ (-1 : ℝ)) :
    let V := fun (n : ℕ) (p : ℝ × Space) ↦
      weylPairIntegral μ ν (A n p.1) (fun x ↦ u n (p.1, x)) p.2
    (∀ n, MemLp (V n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (V n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro V
  have hr : (-1 : ℝ) < 0 := by norm_num
  have hBi' : Integrable (fun z ↦ B z * (2 * japaneseBracket (z.1 + z.2)) ^ |(-1 : ℝ)|)
      (μ.prod ν) := by simpa only [abs_neg, abs_one, Real.rpow_one] using hBi
  have hCn' : (∫ z, B z * (2 * japaneseBracket (z.1 + z.2)) ^ |(-1 : ℝ)| ∂(μ.prod ν)) ≤ C := by
    simpa only [abs_neg, abs_one, Real.rpow_one] using hCn
  have hV (n : ℕ) := memLp_low_weyl_pair_integral (hA n) (hum n)
    (memLp_spatialFourierWeight_of_nonpos hr.le (hu.1 n)).1 hB hB₀ hBi' hC hCn' (hbound n)
  refine ⟨fun n ↦ (hV n).1, squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hV n).2) ?_⟩
  have he := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hr hu.1 hu.2.1).mp hu
  simpa only [mul_zero] using he.const_mul C


/-- The pair synthesis is unchanged by exchanging the two shift coordinates
and their measures. -/
theorem weyl_pair_shift_symbol_swap {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (A : Space × Space → Space → ℂ) (y ξ : Space) :
    weylPairShiftSymbol ν μ (fun p η ↦ A p.swap η) y ξ =
      weylPairShiftSymbol μ ν A y ξ := by
  unfold weylPairShiftSymbol
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by dsimp only [Prod.swap]; rw [add_comm p.2 p.1]



/-- The reconstructed constant-mode principal difference equals the original
Weyl pairing on the actual Fourier fields. Both leading compositions use
the common radian shift measure. -/
theorem integral_low_weyl_cross_principal_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q pt pj Q₀ : Space → Space → ℂ} {Q : Space → Space → ℂ}
    {lam b d : Space → Space → ℝ} {j t : ℝ}
    (hjt : j ≠ t) (hl : ∀ y ξ, Q y ξ ≠ 0 → lam y ξ ≠ 0)
    (hb : ∀ y ξ, Q y ξ ≠ 0 → 0 < b y ξ)
    (hq : ∀ y ξ, weylShiftSymbol μ q y ξ = lowWeylCrossTest j t lam b Q y ξ)
    (hpj : ∀ y ξ, weylShiftSymbol μ pj y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) j : ℂ))
    (hpt : ∀ y ξ, weylShiftSymbol μ pt y ξ = (lowWeylGenerator (d y ξ) (lam y ξ) (b y ξ) t : ℂ))
    (hQ₀ : ∀ y ξ, weylShiftSymbol ν Q₀ y ξ = Q y ξ)
    (v g : SchwartzMap Space ℂ)
    (hP₁ : ∀ y ξ, Integrable (fun z : Space × Space ↦
      radianPhase y (z.1 + z.2) * (pt z.1 ξ * q z.2 ξ)) (μ.prod μ))
    (hP₂ : ∀ y ξ, Integrable (fun z : Space × Space ↦
      radianPhase y (z.1 + z.2) * (q z.2 ξ * pj z.1 ξ)) (μ.prod μ))
    (hQi : ∀ ξ, Integrable (fun z ↦ Q₀ z ξ) ν) :
    let K := fun (z : Space × Space) ξ ↦ pt z.1 ξ * q z.2 ξ - q z.2 ξ * pj z.1 ξ
    Integrable (fun p : (Space × Space) × Space ↦ K p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
      (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod μ).prod volume) →
    Integrable (fun p : Space × Space ↦ Q₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ν.prod volume) →
    (∫ x, weylPairIntegral μ μ K v x * star (g x)) =
      ∫ x, weylFourierOp ν Q₀ v x * star (g x) := by
  intro K hKi hQ
  have hdiff (y ξ : Space) :
      weylPairShiftSymbol μ μ K y ξ = weylShiftSymbol ν Q₀ y ξ := by
    rw [hQ₀]
    have h := weyl_pair_shift_symbol_low_cross hjt hl hb hq hpj hpt y ξ
    have hswap := weyl_pair_shift_symbol_swap (μ := μ) (ν := μ)
      (fun p η ↦ q p.1 η * pj p.2 η) y ξ
    rw [← hswap] at h
    unfold weylPairShiftSymbol at h ⊢
    have hmul (p : Space × Space) : radianPhase y (p.1 + p.2) * K p ξ =
        radianPhase y (p.1 + p.2) * (pt p.1 ξ * q p.2 ξ) -
          radianPhase y (p.1 + p.2) * (q p.2 ξ * pj p.1 ξ) := by dsimp only [K]; ring
    simp_rw [hmul]
    rw [integral_sub (hP₁ y ξ) (hP₂ y ξ)]
    exact h
  have hiK (ξ : Space) : Integrable (fun z ↦ K z ξ) (μ.prod μ) := by
    have h := (hP₁ 0 ξ).sub (hP₂ 0 ξ)
    exact h.congr (.of_forall fun z ↦ by
      simp only [radianPhase, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, K, Pi.sub_apply])
  exact integral_weyl_pairing_eq_of_radian_symbols_eq
    (μ := μ.prod μ) (ν := ν) (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id hiK hQi (fun ξ y ↦ hdiff y ξ)
    v g hKi hQ


/-- The real scalar in the plateau path equation induces the complex scalar
of the lower-order current matrix. -/
theorem low_frame_drift_matrix_eq_real_smul
    (r₁ c δ k : ℝ) (T R T' : Matrix (Fin 2) (Fin 2) ℂ) :
    lowFrameDriftMatrix r₁ c δ k T R T' =
      T * lowDriftMatrix r₁ c δ * R + ((r₁ - δ) * k) • T' * R := by
  rw [lowFrameDriftMatrix, Matrix.smul_mul]
  congr 1

/-- On the zero slice the weak symbol uses the actual derivative of the
extended Bloch phase, equal to its divided value there. -/
theorem low_weyl_generator_hamilton_at_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : (X →L[ℝ] ℝ) →ₗ[ℝ] X) {d lam : X → ℝ} {b : ℝ → ℝ}
    {x : X} {H j : ℝ} (hd : DifferentiableAt ℝ d x) (hl : DifferentiableAt ℝ lam x)
    (hb : ContinuousAt b 0) (hk : H * lam x = 0) :
    J (fderiv ℝ (fun y ↦ lowWeylGenerator (d y) (lam y) (b (H * lam y)) j) x) =
      J (fderiv ℝ d x) - (j * b 0) • J (fderiv ℝ lam x) := by
  have h := hasFDerivAt_scaled_mul_profile_of_eq_zero hl.hasFDerivAt hb hk
  change J (fderiv ℝ (d - fun y ↦ j * (lam y * b (H * lam y))) x) = _
  rw [(hd.hasFDerivAt.sub (h.const_mul j)).fderiv, map_sub, map_smul, map_smul, smul_smul, hk,
    (hasDerivAt_mul_profile_zero hb).deriv]


/-- If a zeroth Weyl product difference and a phase derivative reconstruct
the original test, the same identity holds for the tested midpoint kernels.
All three one-shift densities use the same radian measure. -/
theorem integral_low_weyl_harmonic_principal_eq
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {K : Space × Space → Space → ℂ} {q Q₀ : Space → Space → ℂ}
    {H : ℝ} (hH : H ≠ 0) (n : ℤ)
    (v g : SchwartzMap Space ℂ)
    (hK : ∀ ξ, Integrable (fun z ↦ K z ξ) (μ.prod μ))
    (hq : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * q z ξ) ν)
    (hQ : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * Q₀ z ξ) ν)
    (hrec : ∀ y ξ, (n : ℂ) * weylShiftSymbol ν q y ξ +
      (H : ℂ) * weylPairShiftSymbol μ μ K y ξ = weylShiftSymbol ν Q₀ y ξ)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      K p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod μ).prod volume))
    (hq' : Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ν.prod volume))
    (hQ' : Integrable (fun p : Space × Space ↦ Q₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ν.prod volume)) :
    (n : ℂ) * (∫ x, weylFourierOp ν q v x * star (g x)) +
      (H : ℂ) * (∫ x, weylPairIntegral μ μ K v x * star (g x)) =
      ∫ x, weylFourierOp ν Q₀ v x * star (g x) := by
  let b (z ξ : Space) : ℂ := (Q₀ z ξ - (n : ℂ) * q z ξ) / (H : ℂ)
  let F (p : Space × Space) : ℂ :=
    Q₀ p.1 (p.2 - (1 / 2 : ℝ) • p.1) * (v (p.2 - p.1) * star (g p.2))
  let G (p : Space × Space) : ℂ :=
    q p.1 (p.2 - (1 / 2 : ℝ) • p.1) * (v (p.2 - p.1) * star (g p.2))
  have hbarg (z x : Space) :
      b z (x - (1 / 2 : ℝ) • z) * (v (x - z) * star (g x)) =
        (F (z, x) - (n : ℂ) * G (z, x)) / (H : ℂ) := by
    simp only [b, F, G, sub_mul, div_mul_eq_mul_div, mul_assoc]
  have hb' : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ν.prod volume) :=
    ((hQ'.sub (hq'.const_mul (n : ℂ))).div_const (H : ℂ)).congr
      (.of_forall fun p ↦ (hbarg p.1 p.2).symm)
  have hmul (y z ξ : Space) : radianPhase y z * b z ξ =
      (radianPhase y z * Q₀ z ξ - (n : ℂ) * (radianPhase y z * q z ξ)) / (H : ℂ) := by
    simp only [b]; ring
  have hb (ξ : Space) : Integrable (fun z ↦ b z ξ) ν := by
    have ht := ((hQ 0 ξ).sub ((hq 0 ξ).const_mul (n : ℂ))).div_const (H : ℂ)
    simp only [radianPhase, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul] at ht
    exact ht
  have hrec' (ξ y : Space) :
      weylPairShiftSymbol μ μ K y ξ = weylShiftSymbol ν b y ξ := by
    conv_rhs =>
      unfold weylShiftSymbol
      simp only [hmul]
      rw [integral_div, integral_sub (hQ y ξ) ((hq y ξ).const_mul (n : ℂ)), integral_const_mul]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hH)).2
      ((mul_comm _ _).trans (eq_sub_of_add_eq' (hrec y ξ)))
  have h := integral_weyl_pairing_eq_of_radian_symbols_eq
    (μ := μ.prod μ) (ν := ν) (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id hK hb hrec' v g hA hb'
  change (∫ x, weylPairIntegral μ μ K v x * star (g x)) =
    ∫ x, weylFourierOp ν b v x * star (g x) at h
  have tested (a : Space → Space → ℂ)
      (hi : Integrable (fun p : Space × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
        (v (p.2 - p.1) * star (g p.2))) (ν.prod volume)) :
      (∫ x, weylFourierOp ν a v x * star (g x)) =
        ∫ p : Space × Space, a p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
          (v (p.2 - p.1) * star (g p.2)) ∂(ν.prod volume) := by
    let f (p : Space × Space) := a p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))
    change _ = ∫ p, f p ∂(ν.prod volume)
    calc
      _ = ∫ x, ∫ z, (f ∘ Prod.swap) (x, z) ∂ν := by
        apply integral_congr_ae
        exact .of_forall fun x ↦ by
          simp only [f, weylFourierOp, ← integral_mul_const, mul_assoc, Prod.swap, Function.comp_apply]
      _ = ∫ p, (f ∘ Prod.swap) p ∂(volume.prod ν) := (integral_prod _ hi.swap).symm
      _ = _ := integral_prod_swap f
  rw [h, tested b hb', tested q hq', tested Q₀ hQ']
  simp_rw [hbarg]
  rw [integral_div, integral_sub (show Integrable F (ν.prod volume) from hQ')
    ((show Integrable G (ν.prod volume) from hq').const_mul (n : ℂ)), integral_const_mul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hH)]
  exact add_sub_cancel _ _


/-- The quadratic remainders of inverse-order cross products have order
minus two. The uniform joint `L²` estimate uses both second-order shift
moments and the input's order-minus-two norm. -/
theorem memLp_low_weyl_cross_remainder {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {τ : Measure ℝ} [SFinite τ] {q f : ℝ → Space → Space → ℂ}
    {u : ℝ × Space → ℂ} {j k C : ℝ}
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k = 0)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hu : Measurable u) (hu₂ : MemLp (spatialFourierWeight (-2) u) 2 (τ.prod volume))
    (hm : Measurable
      (Function.uncurry (fun a ↦ Function.uncurry (weylPairRemainderAmplitude (q a) (f a)))))
    (hC : 0 ≤ C)
    (hb : ∀ᵐ a ∂τ, ∃ (hq : WeylAmplitudeBounds (q a) j) (hf : WeylAmplitudeBounds (f a) k),
      ((hq.C₂ * hf.C₀ + hq.C₀ * hf.C₂) / 8 + hq.C₁ * hf.C₁ / 4) *
        ((∫ z, weylPairMoment (-2) (-2) z ∂μ) *
          ∫ z, weylPairMoment (-2) (-2) z ∂ν) ≤ C) :
    MemLp (lowWeylPairRemainder μ ν q f u) 2 (τ.prod volume) ∧
      lpNorm (lowWeylPairRemainder μ ν q f u) 2 (τ.prod volume) ≤
        C * lpNorm (spatialFourierWeight (-2) u) 2 (τ.prod volume) := by
  have horder : j + k - 2 = -2 := by rw [hjk, zero_sub]
  have hmeas : Measurable (lowWeylPairRemainder μ ν q f u) := by
    unfold lowWeylPairRemainder weylPairIntegral
    have harg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.2, z.1.2 - (1 / 2 : ℝ) • (z.2.1 + z.2.2))) := by fun_prop
    have huarg : Measurable (fun z : (ℝ × Space) × (Space × Space) ↦
        (z.1.1, z.1.2 - (z.2.1 + z.2.2))) := by fun_prop
    exact ((hm.comp harg).mul (hu.comp huarg)).stronglyMeasurable.integral_prod_right'.measurable
  apply spacetime_memLp_two_of_slice_bound hC hu₂ hmeas.aestronglyMeasurable
  filter_upwards [hb] with a ha hslice
  obtain ⟨hq, hf, hbound⟩ := ha
  obtain ⟨_, hmem, hn⟩ := memLp_weyl_pair_remainder (-2) hq hf hj hk
    (by simpa only [horder] using hμ) (by simpa only [horder] using hν) (hu.comp (measurable_const.prodMk measurable_id)) hslice
  rw [horder] at hmem hn
  simp only [sub_self, Real.rpow_zero, one_smul] at hmem hn
  exact ⟨hmem, hn.trans (mul_le_mul_of_nonneg_right hbound lpNorm_nonneg)⟩


/-- A uniformly bounded order-zero left localization preserves the bound of
the diagonal forcing. If the input forcing tends to zero in joint `L²`,
its localization tends to zero with the same uniform factor. -/
theorem lpNorm_low_weyl_localized_forcing
    {τ : Measure ℝ} [SFinite τ] {ν : Measure Space} [SFinite ν]
    {f : ℕ → ℝ × Space → ℂ} {q : ℕ → ℝ × Space × Space → ℂ}
    {B : Space → ℝ} {C : ℝ}
    (hf : ∀ n, Measurable (f n)) (hf₂ : ∀ n, MemLp (f n) 2 (τ.prod volume))
    (hq : ∀ n, Measurable (q n))
    (hB : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ ξ, ‖q n (t, z, ξ)‖ ≤ B z)
    (hBi : Integrable B ν) (hC : 0 ≤ C) (hbound : (∫ z, B z ∂ν) ≤ C) :
    ∀ n, MemLp (timeWeylShiftIntegral ν (q n) (f n)) 2 (τ.prod volume) ∧
      lpNorm (timeWeylShiftIntegral ν (q n) (f n)) 2 (τ.prod volume) ≤
        C * lpNorm (f n) 2 (τ.prod volume) := by
  intro n
  have h := memLp_timeWeylShiftIntegral 0 0 (hq n) (hf n)
    (by simpa only [Real.rpow_zero, mul_one] using hB n)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hBi)
    hC (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hbound)
    (by simpa only [spatialFourierWeight_zero] using hf₂ n)
  simpa only [sub_self, spatialFourierWeight_zero] using h


/-- A plateau lower-order product tested against a Fourier field equals the
radian Weyl quantization of its pointwise symbol product up to one explicit
order-minus-one error. -/
theorem integral_low_weyl_lower_product_eq
    {μ ν ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SFinite ρ]
    {q f b : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 0) (hf : WeylAmplitudeBounds f 0)
    (v g : SchwartzMap Space ℂ)
    (ha : ∀ ξ, Integrable (fun p : Space × Space ↦ q p.1 ξ * f p.2 ξ) (μ.prod ν))
    (hb : ∀ ξ, Integrable (fun z ↦ b z ξ) ρ)
    (hrec : ∀ y ξ, weylShiftSymbol μ q y ξ * weylShiftSymbol ν f y ξ =
      weylShiftSymbol ρ b y ξ)
    (hA : Integrable (fun p : (Space × Space) × Space ↦
      (q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        f p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
          (v (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hB : Integrable (fun p : Space × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (v (p.2 - p.1) * star (g p.2))) (ρ.prod volume))
    (hE : Integrable (fun x ↦
      weylPairIntegral μ ν (metricFactorErrorAmplitude q f) v x * star (g x))) :
    (∫ x, weylFourierOp μ q (weylFourierOp ν f v) x * star (g x)) =
      (∫ x, weylFourierOp ρ b v x * star (g x)) +
        ∫ x, weylPairIntegral μ ν (metricFactorErrorAmplitude q f) v x * star (g x) := by
  let A (z : Space × Space) (ξ : Space) := q z.1 ξ * f z.2 ξ
  have hsym y ξ : weylPairShiftSymbol μ ν A y ξ = weylShiftSymbol ρ b y ξ :=
    (weyl_pair_shift_symbol_mul y ξ).trans (hrec y ξ)
  have hprod := integral_weyl_pairing_eq_of_radian_symbols_eq
    (μ := μ.prod ν) (ν := ρ) (s := fun p : Space × Space ↦ p.1 + p.2) (r := id)
    (measurable_fst.add measurable_snd) measurable_id ha hb (fun ξ y ↦ hsym y ξ)
    v g hA hB
  change (∫ x, weylPairIntegral μ ν A v x * star (g x)) =
    ∫ x, weylFourierOp ρ b v x * star (g x) at hprod
  have hAP : Integrable (fun x ↦ weylPairIntegral μ ν A v x * star (g x)) := by
    apply hA.integral_prod_right.congr
    exact .of_forall fun x ↦ by simp only [A, weylPairIntegral, ← integral_mul_const, mul_assoc]
  have hcomp (x : Space) := low_weyl_order_zero_comp_eq (μ := μ) (ν := ν) hq hf
    v.continuous.measurable (v.norm_le_seminorm ℝ) x
  simp_rw [hcomp, add_mul]
  rw [integral_add hAP hE, hprod]


/-- The periodic coefficient of a diagonal pairing is integrated against the
slow marginal using probability Haar measure. A slow test factors out of
the fast coefficient's average. -/
theorem integral_low_weyl_periodic_diagonal {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure (X × AddCircle (2 * Real.pi))) [IsFiniteMeasure μ]
    (hm : ∀ (q : C(X, ℂ)) (n : ℤ), n ≠ 0 → (∫ p, circleModeTest q n p ∂μ) = 0)
    (q : C(X, ℂ)) (C : C(X × AddCircle (2 * Real.pi), ℂ)) :
    (∫ p, q p.1 * C p ∂μ) = ∫ x, q x * circleAverage C x ∂μ.map Prod.fst := by
  let F : C(X × AddCircle (2 * Real.pi), ℂ) := q.comp ContinuousMap.fst * C
  change (∫ p, F p ∂μ) = _
  rw [integral_eq_integral_circleAverage μ hm F]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change circleAverage F x = q x * circleAverage C x
    rw [circleAverage_apply, circleAverage_apply, ← integral_const_mul]
    rfl


/-- In the constant cross mode the first midpoint correction is an
order-minus-one joint `L²` error, so its applied norm tends to zero. -/
theorem tendsto_lpNorm_low_weyl_first_cross_correction
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {B : Space × Space → ℝ} {C j k : ℝ} (hjk : j + k = 0)
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hum : ∀ n, Measurable (u n))
    (hm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry
      (fun (z : Space × Space) ξ ↦ weylShiftCorrection (q n t z.1) (f n t z.2) ξ z.1 z.2))))
    (hB : Measurable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hBi : Integrable (fun z ↦ B z * (2 * japaneseBracket (z.1 + z.2))) (μ.prod ν))
    (hC : 0 ≤ C) (hCn : (∫ z, B z * (2 * japaneseBracket (z.1 + z.2)) ∂(μ.prod ν)) ≤ C)
    (hjet : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) j)
      (hf : WeylAmplitudeBounds (f n t) k), ∀ z : Space × Space,
        (1 / 2) * (hq.C₁ * hf.C₀ * ‖z.2‖ + hq.C₀ * hf.C₁ * ‖z.1‖) ≤ B z) :
    let V := fun (n : ℕ) (p : ℝ × Space) ↦ weylPairIntegral μ ν
      (fun z ξ ↦ weylShiftCorrection (q n p.1 z.1) (f n p.1 z.2) ξ z.1 z.2)
      (fun x ↦ u n (p.1, x)) p.2
    (∀ n, MemLp (V n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (V n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  apply tendsto_lpNorm_low_weyl_pair_integral_order_neg_one hm hu hum hB hB₀ hBi hC hCn
  intro n
  filter_upwards [hjet n] with t ht
  obtain ⟨hq, hf, hbound⟩ := ht
  intro z ξ
  have hs := norm_low_weyl_first_correction_le hq hf z.1 z.2 ξ
  rw [hjk, zero_sub] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (hbound z) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))


/-- In a nonzero harmonic test the first midpoint correction has order zero,
and the time prefactor drives its applied norm to zero uniformly in time. -/
theorem tendsto_lpNorm_low_weyl_first_harmonic_correction
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ × Space → ℂ}
    {B : Space × Space → ℝ} {H : ℕ → ℝ → ℝ} {ε : ℕ → ℝ} {M C j k : ℝ}
    (hjk : j + k = 1) (hu : ∀ n, Measurable (u n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (huM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hm : ∀ n, Measurable (Function.uncurry (fun t ↦ Function.uncurry
      (fun (z : Space × Space) ξ ↦ weylShiftCorrection (q n t z.1) (f n t z.2) ξ z.1 z.2))))
    (hH : ∀ n, Measurable (H n)) (hε : ∀ n, 0 ≤ ε n)
    (hHε : ∀ n, ∀ᵐ t ∂τ, |H n t| ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hB : Measurable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hBi : Integrable B (μ.prod ν)) (hC : 0 ≤ C) (hCn : (∫ z, B z ∂(μ.prod ν)) ≤ C)
    (hjet : ∀ n, ∀ᵐ t ∂τ, ∃ (hq : WeylAmplitudeBounds (q n t) j)
      (hf : WeylAmplitudeBounds (f n t) k), ∀ z : Space × Space,
        (1 / 2) * (hq.C₁ * hf.C₀ * ‖z.2‖ + hq.C₀ * hf.C₁ * ‖z.1‖) ≤ B z) :
    let V := fun (n : ℕ) (p : ℝ × Space) ↦ weylPairIntegral μ ν
      (fun z ξ ↦ (H n p.1 : ℂ) *
        weylShiftCorrection (q n p.1 z.1) (f n p.1 z.2) ξ z.1 z.2)
      (fun x ↦ u n (p.1, x)) p.2
    (∀ n, MemLp (V n) 2 (τ.prod volume)) ∧
      Tendsto (fun n ↦ lpNorm (V n) 2 (τ.prod volume)) atTop (𝓝 0) := by
  intro V
  have hV (n : ℕ) : MemLp (V n) 2 (τ.prod volume) ∧
      lpNorm (V n) 2 (τ.prod volume) ≤ (ε n * C) * lpNorm (u n) 2 (τ.prod volume) := by
    have hm' : Measurable (Function.uncurry (fun t ↦ Function.uncurry
        (fun (z : Space × Space) ξ ↦ (H n t : ℂ) *
          weylShiftCorrection (q n t z.1) (f n t z.2) ξ z.1 z.2))) :=
      (Complex.continuous_ofReal.measurable.comp ((hH n).comp measurable_fst)).mul (hm n)
    have hjet' : ∀ᵐ t ∂τ, ∀ (z : Space × Space) ξ,
        ‖(H n t : ℂ) * weylShiftCorrection (q n t z.1) (f n t z.2) ξ z.1 z.2‖ ≤
          (ε n * B z) * japaneseBracket ξ ^ (0 : ℝ) := by
      filter_upwards [hjet n, hHε n] with t ht hεt
      obtain ⟨hq, hf, hbound⟩ := ht
      intro z ξ
      have hs := norm_low_weyl_first_correction_le hq hf z.1 z.2 ξ
      rw [hjk, sub_self, Real.rpow_zero, mul_one] at hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_zero, mul_one]
      exact mul_le_mul hεt (hs.trans (hbound z)) (norm_nonneg _) (hε n)
    have h := memLp_low_weyl_pair_integral (B := fun z ↦ ε n * B z) hm' (hu n)
      (by simpa only [spatialFourierWeight_zero] using hu₂ n)
      (measurable_const.mul hB) (fun z ↦ mul_nonneg (hε n) (hB₀ z))
      (by simpa only [abs_zero, Real.rpow_zero, mul_one] using hBi.const_mul (ε n))
      (mul_nonneg (hε n) hC) (by
        simp only [abs_zero, Real.rpow_zero, mul_one, integral_const_mul]
        exact mul_le_mul_of_nonneg_left hCn (hε n)) hjet'
    simpa only [spatialFourierWeight_zero] using h
  refine ⟨fun n ↦ (hV n).1, squeeze_zero (g := fun n ↦ (ε n * C) * M)
    (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hV n).2.trans
      (mul_le_mul_of_nonneg_left (huM n) (mul_nonneg (hε n) hC))) ?_⟩
  simpa only [zero_mul] using (hlim.mul_const C).mul_const M

end NLW
