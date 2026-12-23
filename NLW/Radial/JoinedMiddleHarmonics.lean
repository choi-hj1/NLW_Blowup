module

public import NLW.Radial.JoinedWavePremise

import all NLW.Angular.OrderShift
import all NLW.Radial.JoinedWavePairing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Middle harmonics of the joined wave test

The chart multiplier (5.31) is assembled from the nonzero incident harmonics. A first spatial
derivative of their tapered coefficients gives the two multiplication estimates needed between the
cone symbols.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace LineDeriv
  SchwartzMap Topology

namespace NLW

local notation "S" => SchwartzMap Space ℂ
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm
local notation "e" => shellWaveEmbedding
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

private noncomputable def joinedMiddleCoordinateDeriv (i : Fin 3) (f : S) : S :=
  (↑((2 * Real.pi)⁻¹ : ℝ) : ℂ) •
    LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) f

private theorem norm_fourier_joinedMiddleCoordinateDeriv (i : Fin 3) (f : S) (ξ : Space) :
    ‖𝓕 (joinedMiddleCoordinateDeriv i f) ξ‖ = |ξ i| * ‖𝓕 f ξ‖ := by
  let v := EuclideanSpace.single i (1 : ℝ)
  have ht : (inner ℝ · v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hv : inner ℝ ξ v = ξ i := by
    simp [v, EuclideanSpace.inner_single_right]
  change ‖𝓕 ((↑((2 * Real.pi)⁻¹ : ℝ) : ℂ) • LineDeriv.lineDerivOp v f) ξ‖ = _
  rw [FourierTransform.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul,
    norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
    hv, mul_one, abs_inv, abs_of_pos Real.pi_pos, abs_of_pos Real.two_pi_pos]
  rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

private theorem integrable_joinedMiddle_sq (f : S) :
    Integrable (fun y : Space => ‖f y‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1
    (f.memLp 2 (by norm_num))

private theorem joinedMiddle_orderOne_sq (f : S) :
    p 1 f ^ 2 = ∫ y : Space, ‖f y‖ ^ 2 +
      ∑ i : Fin 3, ‖joinedMiddleCoordinateDeriv i f y‖ ^ 2 := by
  rw [schwartzWaveSeminorm_apply, schwartzSobolevNorm, norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (schwartzSobolevInner 1 f f).re = _
  rw [schwartzSobolevInner_eq_integral]
  have he :
      (fun ξ : Space => (1 + ‖ξ‖ ^ 2) ^ (1 : ℤ) • ⟪𝓕 f ξ, 𝓕 f ξ⟫_ℂ) =
      fun ξ => (((1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    simp only [zpow_one, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      Complex.real_smul, Complex.ofReal_mul]
    rfl
  rw [he, integral_complex_ofReal, Complex.ofReal_re]
  calc
    _ = ∫ ξ : Space, ‖𝓕 f ξ‖ ^ 2 +
        ∑ i : Fin 3, ‖𝓕 (joinedMiddleCoordinateDeriv i f) ξ‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        simp only [norm_fourier_joinedMiddleCoordinateDeriv, mul_pow, sq_abs,
          ← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq, add_mul, one_mul]
    _ = _ := by
      rw [integral_add (integrable_joinedMiddle_sq (𝓕 f))
          (integrable_finsetSum _ fun i _ => integrable_joinedMiddle_sq _),
        integral_add (integrable_joinedMiddle_sq f)
          (integrable_finsetSum _ fun i _ => integrable_joinedMiddle_sq _),
        integral_finsetSum _ (fun i _ => integrable_joinedMiddle_sq _),
        integral_finsetSum _ (fun i _ => integrable_joinedMiddle_sq _)]
      simp only [SchwartzMap.integral_norm_sq_fourier]

private theorem norm_joinedMiddle_mul_orderOne {a : Space → ℂ}
    (ha : a.HasTemperateGrowth) {b : ℝ} (hb : 0 ≤ b)
    (h₀ : ∀ y, ‖a y‖ ≤ b) (h₁ : ∀ y, ‖fderiv ℝ a y‖ ≤ b) (f : S) :
    p 1 (CM a f) ≤ (3 * b) * p 1 f := by
  let g := CM a f
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr Real.two_pi_pos.le
  have hc₁ : c ≤ 1 := by
    dsimp only [c]
    exact inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi])
  have hg : (g : Space → ℂ) = a * (f : Space → ℂ) := by
    funext y
    exact SchwartzMap.smulLeftCLM_apply_apply ha f y
  have hval (y : Space) : ‖g y‖ ^ 2 ≤ b ^ 2 * ‖f y‖ ^ 2 := by
    rw [show g y = a y * f y from congrFun hg y, norm_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (h₀ y) (norm_nonneg _)) 2
  have hder (i : Fin 3) (y : Space) :
      ‖joinedMiddleCoordinateDeriv i g y‖ ^ 2 ≤
        2 * b ^ 2 * (‖joinedMiddleCoordinateDeriv i f y‖ ^ 2 + ‖f y‖ ^ 2) := by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
    have hd : ‖fderiv ℝ a y v‖ ≤ b :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hv, mul_one]; exact h₁ y)
    have he : joinedMiddleCoordinateDeriv i g y =
        a y * joinedMiddleCoordinateDeriv i f y + (c : ℂ) * fderiv ℝ a y v * f y := by
      simp only [joinedMiddleCoordinateDeriv, smul_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, hg]
      rw [fderiv_mul (ha.1.differentiable (by simp) y) f.differentiableAt]
      change (c : ℂ) * (a y * fderiv ℝ f y v + f y * fderiv ℝ a y v) =
        a y * ((c : ℂ) * fderiv ℝ f y v) + (c : ℂ) * fderiv ℝ a y v * f y
      ring
    have hn : ‖joinedMiddleCoordinateDeriv i g y‖ ≤
        b * ‖joinedMiddleCoordinateDeriv i f y‖ + b * ‖f y‖ := by
      rw [he]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h₀ y) (norm_nonneg _)
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hc₁ hd (norm_nonneg _) zero_le_one).trans_eq (one_mul b))
          (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
      nlinarith only [sq_nonneg (b * ‖joinedMiddleCoordinateDeriv i f y‖ - b * ‖f y‖)])
  have hpoint (y : Space) :
      ‖g y‖ ^ 2 + ∑ i : Fin 3, ‖joinedMiddleCoordinateDeriv i g y‖ ^ 2 ≤
        (3 * b) ^ 2 * (‖f y‖ ^ 2 + ∑ i : Fin 3, ‖joinedMiddleCoordinateDeriv i f y‖ ^ 2) := by
    calc
      _ ≤ b ^ 2 * ‖f y‖ ^ 2 + ∑ i : Fin 3,
          2 * b ^ 2 * (‖joinedMiddleCoordinateDeriv i f y‖ ^ 2 + ‖f y‖ ^ 2) :=
        add_le_add (hval y) (Finset.sum_le_sum fun i _ => hder i y)
      _ ≤ _ := by
        simp only [Fin.sum_univ_three]
        nlinarith only [sq_nonneg (b * ‖f y‖), sq_nonneg (b * ‖joinedMiddleCoordinateDeriv 0 f y‖),
          sq_nonneg (b * ‖joinedMiddleCoordinateDeriv 1 f y‖),
          sq_nonneg (b * ‖joinedMiddleCoordinateDeriv 2 f y‖)]
  have hp (u : S) : 0 ≤ p 1 u := by
    rw [schwartzWaveSeminorm_apply, schwartzSobolevNorm]
    exact norm_nonneg _
  change p 1 g ≤ (3 * b) * p 1 f
  apply (sq_le_sq₀ (hp g) (mul_nonneg (by positivity) (hp f))).mp
  rw [mul_pow, joinedMiddle_orderOne_sq g, joinedMiddle_orderOne_sq f, ← integral_const_mul]
  have hint (u : S) : Integrable (fun y : Space => ‖u y‖ ^ 2 +
      ∑ i : Fin 3, ‖joinedMiddleCoordinateDeriv i u y‖ ^ 2) :=
    (integrable_joinedMiddle_sq u).add
      (integrable_finsetSum _ fun i _ => integrable_joinedMiddle_sq _)
  exact integral_mono (hint g) ((hint f).const_mul _) hpoint

private theorem inner_joinedMiddle_mul {a a' : Space → ℂ}
    (ha : a.HasTemperateGrowth) (ha' : a'.HasTemperateGrowth)
    (h : ∀ y, a' y = conj (a y)) (u v : S) :
    ⟪e (CM a u), e v⟫_ℂ = ⟪e u, e (CM a' v)⟫_ℂ := by
  change ⟪(CM a u).toLp 2 volume, v.toLp 2 volume⟫_ℂ =
    ⟪u.toLp 2 volume, (CM a' v).toLp 2 volume⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have h₂ : (2 : ENNReal) ≠ 0 := by norm_num
  filter_upwards [(CM a u).coeFn_toLp h₂ volume, (CM a' v).coeFn_toLp h₂ volume,
    u.coeFn_toLp h₂ volume, v.coeFn_toLp h₂ volume] with y hu hv hu' hv'
  rw [hu, hv, hu', hv', SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply ha', inner_smul_left, inner_smul_right, h]

private theorem norm_joinedMiddle_mul_orderNegOne {a a' : Space → ℂ}
    (ha : a.HasTemperateGrowth) (ha' : a'.HasTemperateGrowth)
    (h : ∀ y, a' y = conj (a y)) {b : ℝ} (hb : 0 ≤ b)
    (h₀ : ∀ y, ‖a' y‖ ≤ b) (h₁ : ∀ y, ‖fderiv ℝ a' y‖ ≤ b) (f : S) :
    p (-1) (CM a f) ≤ (3 * b) * p (-1) f := by
  let g := (schwartzSobolevNorm (-1) (CM a f))⁻¹ • schwartzOrderShift (-1) (CM a f)
  obtain ⟨hg, he⟩ := schwartzSobolevNorm_duality_attained (-1) (CM a f)
  change schwartzSobolevNorm 1 g ≤ 1 at hg
  change ‖schwartzSobolevInner 0 (CM a f) g‖ = schwartzSobolevNorm (-1) (CM a f) at he
  have hpair : schwartzSobolevInner 0 (CM a f) g = schwartzSobolevInner 0 f (CM a' g) := by
    rw [schwartzSobolevInner_zero, schwartzSobolevInner_zero]
    exact inner_joinedMiddle_mul ha ha' h f g
  have hbound := norm_schwartzSobolevInner_zero_le (-1) f (CM a' g)
  change ‖schwartzSobolevInner 0 f (CM a' g)‖ ≤
    schwartzSobolevNorm (-1) f * schwartzSobolevNorm 1 (CM a' g) at hbound
  have hpos : 0 ≤ schwartzSobolevNorm (-1) f := norm_nonneg _
  have h' := norm_joinedMiddle_mul_orderOne ha' hb h₀ h₁ g
  simp only [schwartzWaveSeminorm_apply] at h' ⊢
  calc
    _ = ‖schwartzSobolevInner 0 f (CM a' g)‖ := by rw [← hpair, he]
    _ ≤ schwartzSobolevNorm (-1) f * schwartzSobolevNorm 1 (CM a' g) := hbound
    _ ≤ schwartzSobolevNorm (-1) f * ((3 * b) * schwartzSobolevNorm 1 g) :=
      mul_le_mul_of_nonneg_left h' hpos
    _ = ((3 * b) * schwartzSobolevNorm (-1) f) * schwartzSobolevNorm 1 g := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hg

/-- The spatial coefficient of one incident harmonic with the radial square,
the chart taper and the spatial phase included. -/
noncomputable def joinedMiddleHarmonicCoefficient (N : ℕ) (Λ : ℝ)
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Space → ProfilePoint) (χ : Space → ℝ)
    (l : ℤ) (y : Space) : ℂ :=
  if l = 0 then 0 else
    ((χ y * (z y).1 ^ 2 : ℝ) : ℂ) * joinedActualWaveIncidentHarmonic N Λ lam i l (z y) *
      l2ModulationPhase (waveShiftFrequency l (angularRadial N Λ i)
        (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2) y

private theorem joinedMiddleHarmonicCoefficient_neg (N : ℕ) (Λ : ℝ)
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Space → ProfilePoint) (χ : Space → ℝ)
    (l : ℤ) (y : Space) :
    joinedMiddleHarmonicCoefficient N Λ lam i z χ (-l) y =
      conj (joinedMiddleHarmonicCoefficient N Λ lam i z χ l y) := by
  by_cases hl : l = 0
  · simp [hl, joinedMiddleHarmonicCoefficient]
  · simp only [joinedMiddleHarmonicCoefficient, hl, neg_ne_zero.mpr hl, ite_false,
      joinedActualWaveIncidentHarmonic_neg, l2ModulationPhase_waveShiftFrequency, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Int.cast_neg, neg_smul,
      inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem norm_fderiv_joinedMiddle_mul {a b : Space → ℂ} {y : Space}
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    ‖fderiv ℝ (a * b) y‖ ≤ ‖a y‖ * ‖fderiv ℝ b y‖ + ‖b y‖ * ‖fderiv ℝ a y‖ := by
  rw [fderiv_mul ha hb]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])

private theorem exists_joinedMiddleHarmonicCoefficient_bounds {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N)
        (z : Space → ProfilePoint) (χ : Space → ℝ),
        ContDiff ℝ ∞ z → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ y ∈ tsupport χ, z y ∈ interior (profileDomain (1 - δ))) →
        ∃ B ≥ (0 : ℝ), ∀ l : ℤ,
          let a := joinedMiddleHarmonicCoefficient N Λ lam i z χ l
          a.HasTemperateGrowth ∧
          (∀ y, ‖a y‖ ≤ B / ω[l] ^ 3) ∧ (∀ y, ‖fderiv ℝ a y‖ ≤ B / ω[l] ^ 3) := by
  obtain ⟨δ, hδ, hjets⟩ := exists_joinedActualWave_incident_harmonic_jets hN hΛ
  refine ⟨δ, hδ, fun lam hlam hcompact hrange i z χ hz hχ hc hloc => ?_⟩
  obtain ⟨hf, hjet⟩ := hjets lam hlam hcompact hrange i
  obtain ⟨C₀, hC₀⟩ := hjet 0 4 0 0
  obtain ⟨C₁, hC₁⟩ := hjet 1 4 0 0
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left _ _
  let ψ : Space → ℂ := fun y => ((χ y * (z y).1 ^ 2 : ℝ) : ℂ)
  have hψ : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (hχ.mul ((contDiff_fst.comp hz).pow 2))
  have hsψ : tsupport ψ ⊆ tsupport χ := by
    apply closure_mono
    intro y hy
    change χ y ≠ 0
    intro hy₀
    exact hy (by simp [ψ, hy₀])
  have hcχ : IsCompact (tsupport χ) := hc
  have hcψ : HasCompactSupport ψ := hcχ.of_isClosed_subset (isClosed_tsupport ψ) hsψ
  obtain ⟨A, hA, hAj⟩ := HasCompactSupport.exists_bound_iteratedFDeriv hcψ hψ 1
  have hψ₀ (y : Space) : ‖ψ y‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using hAj 0 (by decide) y
  have hψ₁ (y : Space) : ‖fderiv ℝ ψ y‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_one] using hAj 1 le_rfl y
  obtain ⟨Z, hZ⟩ := hcχ.exists_bound_of_continuousOn
    (hz.continuous_fderiv (by simp)).continuousOn
  have hZ₀ : 0 ≤ max 0 Z := le_max_left _ _
  let V := waveShiftVector (angularRadial N Λ i)
    (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2
  let F := ‖innerSL ℝ V‖
  have hF : 0 ≤ F := norm_nonneg _
  let B := A * C * (1 + max 0 Z + F)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B, hB, fun l => ?_⟩
  let w := ω[l]
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw₁ : 1 ≤ w := le_add_of_nonneg_right (abs_nonneg _)
  have hlw : |(l : ℝ)| ≤ w := le_add_of_nonneg_left zero_le_one
  have hrate : (w ^ 4)⁻¹ * w = (w ^ 3)⁻¹ := by
    field_simp [hw.ne'] <;> ring
  have hrate' : (w ^ 4)⁻¹ ≤ (w ^ 3)⁻¹ := by
    rw [← hrate]
    exact le_mul_of_one_le_right (by positivity) hw₁
  let H := joinedActualWaveIncidentHarmonic N Λ lam i l
  let φ : Space →L[ℝ] ℝ := (l : ℝ) • innerSL ℝ V
  let P := (shiftPlaneWave φ).val
  have hP : ContDiff ℝ ∞ P := shift_smooth_functions_contDiff (shiftPlaneWave φ)
  have hP₀ (y : Space) : ‖P y‖ = 1 := norm_shift_plane_wave φ y
  have hP₁ (y : Space) : ‖fderiv ℝ P y‖ ≤ |(l : ℝ)| * F := by
    have hφ : ‖φ‖ = |(l : ℝ)| * F := by
      change ‖(l : ℝ) • innerSL ℝ V‖ = |(l : ℝ)| * ‖innerSL ℝ V‖
      rw [norm_smul, Real.norm_eq_abs]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) hF)
    intro v
    change ‖fderiv ℝ (shiftPlaneWave φ).val y v‖ ≤ _
    rw [← shift_directional_derivation_apply, shift_directional_derivation_plane_wave]
    change ‖((φ v : ℂ) * Complex.I) * P y‖ ≤ _
    simp only [norm_mul, hP₀, Complex.norm_I, mul_one, Complex.norm_real]
    rw [← hφ]
    exact ContinuousLinearMap.le_opNorm _ _
  by_cases hl : l = 0
  · have he : joinedMiddleHarmonicCoefficient N Λ lam i z χ l = fun _ => 0 := by
      funext y
      simp [joinedMiddleHarmonicCoefficient, hl]
    dsimp only
    rw [he]
    refine ⟨Function.HasTemperateGrowth.const 0, ?_, ?_⟩
    · intro y
      rw [norm_zero]
      exact div_nonneg hB (pow_pos hw _).le
    · intro y
      rw [fderiv_const_apply, norm_zero]
      exact div_nonneg hB (pow_pos hw _).le
  have ha : joinedMiddleHarmonicCoefficient N Λ lam i z χ l =
      (ψ * (H ∘ z)) * P := by
    funext y
    simp only [joinedMiddleHarmonicCoefficient, hl, ite_false, l2ModulationPhase_waveShiftFrequency]
    change ψ y * H (z y) * Complex.exp
      (Complex.I * (inner ℝ ((l : ℝ) • V) y : ℂ)) =
      ψ y * H (z y) * Complex.exp ((φ y : ℂ) * Complex.I)
    rw [real_inner_smul_left, mul_comm Complex.I] <;> rfl
  dsimp only
  rw [ha]
  let a := (ψ * (H ∘ z)) * P
  have hs : tsupport a ⊆ tsupport χ :=
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hsψ)
  have hnb (y : Space) (hy : y ∈ tsupport χ) :
      profileDomain (1 - δ) ∈ 𝓝 (z y) := mem_interior_iff_mem_nhds.mp (hloc y hy)
  have hout (y : Space) (hy : y ∉ tsupport χ) : a =ᶠ[𝓝 y] fun _ => 0 := by
    have hcompl : (tsupport χ)ᶜ ∈ 𝓝 y := (isClosed_tsupport χ).isOpen_compl.mem_nhds hy
    filter_upwards [hcompl] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx'))
  have ha' : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact (hψ.contDiffAt.mul (((hf l).contDiffAt (hnb y hy)).comp y hz.contDiffAt)).mul
        hP.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (hout y hy)
  have hca : HasCompactSupport a := hcχ.of_isClosed_subset (isClosed_tsupport a) hs
  have hjet₀ (y : Space) (hy : y ∈ tsupport χ) : ‖H (z y)‖ ≤ C / w ^ 4 := by
    apply (le_div_iff₀ (pow_pos hw _)).2
    rw [mul_comm]
    simpa only [H, w, profileSlowWeight, pow_zero, mul_one, norm_iteratedFDerivWithin_zero] using
      (hC₀ (z y) (mem_of_mem_nhds (hnb y hy)) l).trans
        ((le_max_left C₀ C₁).trans (le_max_right 0 _))
  have hjet₁ (y : Space) (hy : y ∈ tsupport χ) :
      ‖fderiv ℝ H (z y)‖ ≤ C / w ^ 4 := by
    apply (le_div_iff₀ (pow_pos hw _)).2
    rw [mul_comm, ← fderivWithin_of_mem_nhds (hnb y hy),
      ← norm_iteratedFDerivWithin_one H
        ((uniqueDiffOn_profile_domain _) _ (mem_of_mem_nhds (hnb y hy)))]
    simpa only [H, w, profileSlowWeight, pow_zero, mul_one] using
      (hC₁ (z y) (mem_of_mem_nhds (hnb y hy)) l).trans
        ((le_max_right C₀ C₁).trans (le_max_right 0 _))
  have hval (y : Space) (hy : y ∈ tsupport χ) :
      ‖(ψ * (H ∘ z)) y‖ ≤ (A * C) * (w ^ 4)⁻¹ := by
    change ‖ψ y * H (z y)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hψ₀ y) (hjet₀ y hy) (norm_nonneg _) hA).trans_eq
      (by rw [div_eq_mul_inv, mul_assoc])
  refine ⟨HasCompactSupport.hasTemperateGrowth hca ha', ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport χ
    · change ‖(ψ * (H ∘ z)) y * P y‖ ≤ B / w ^ 3
      rw [norm_mul, hP₀, mul_one, div_eq_mul_inv]
      have hAB : A * C ≤ B :=
        le_mul_of_one_le_right (mul_nonneg hA hC)
          ((le_add_of_nonneg_right hZ₀).trans (le_add_of_nonneg_right hF))
      exact (hval y hy).trans (mul_le_mul hAB hrate' (by positivity) hB)
    · change ‖a y‖ ≤ B / w ^ 3
      rw [(hout y hy).eq_of_nhds, norm_zero]
      exact div_nonneg hB (pow_pos hw _).le
  · intro y
    change ‖fderiv ℝ a y‖ ≤ B / w ^ 3
    by_cases hy : y ∈ tsupport χ
    · have hHd : DifferentiableAt ℝ H (z y) :=
        ((hf l).contDiffAt (hnb y hy)).differentiableAt (by simp)
      have hzd := hz.differentiable (by simp) y
      have hHd' : DifferentiableAt ℝ (H ∘ z) y := hHd.comp y hzd
      have hcomp : ‖fderiv ℝ (H ∘ z) y‖ ≤ (C / w ^ 4) * max 0 Z := by
        rw [fderiv_comp y hHd hzd]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hjet₁ y hy) ((hZ y hy).trans (le_max_right 0 Z))
            (norm_nonneg _) (div_nonneg hC (pow_pos hw _).le))
      let u := ψ * (H ∘ z)
      have hud : DifferentiableAt ℝ u y := (hψ.differentiable (by simp) y).mul hHd'
      have hu : ‖fderiv ℝ u y‖ ≤ (A * C * (1 + max 0 Z)) * (w ^ 4)⁻¹ := by
        refine (norm_fderiv_joinedMiddle_mul (hψ.differentiable (by simp) y) hHd').trans ?_
        calc
          _ ≤ A * ((C / w ^ 4) * max 0 Z) + (C / w ^ 4) * A :=
            add_le_add (mul_le_mul (hψ₀ y) hcomp (norm_nonneg _) hA)
              (mul_le_mul (hjet₀ y hy) (hψ₁ y) (norm_nonneg _) (div_nonneg hC (pow_pos hw _).le))
          _ = _ := by simp only [div_eq_mul_inv]; ring
      have hmul := norm_fderiv_joinedMiddle_mul hud (hP.differentiable (by simp) y)
      have hscale : 0 ≤ A * C * (1 + max 0 Z) :=
        mul_nonneg (mul_nonneg hA hC) (add_nonneg zero_le_one hZ₀)
      change ‖fderiv ℝ (u * P) y‖ ≤ _
      refine hmul.trans ?_
      rw [hP₀, one_mul]
      calc
        _ ≤ ((A * C) * (w ^ 4)⁻¹) * (w * F) +
            (A * C * (1 + max 0 Z)) * (w ^ 4)⁻¹ :=
          add_le_add (mul_le_mul (hval y hy)
            ((hP₁ y).trans (mul_le_mul_of_nonneg_right hlw hF))
              (norm_nonneg _) (by positivity)) hu
        _ = (A * C * F) * (w ^ 3)⁻¹ + (A * C * (1 + max 0 Z)) * (w ^ 4)⁻¹ := by
          rw [← hrate]
          ring
        _ ≤ (A * C * F) * (w ^ 3)⁻¹ +
            (A * C * (1 + max 0 Z)) * (w ^ 3)⁻¹ :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hrate' hscale)
        _ = B / w ^ 3 := by
          change _ = (A * C * (1 + max 0 Z + F)) / w ^ 3
          rw [div_eq_mul_inv]
          ring
    · rw [(hout y hy).fderiv_eq, fderiv_const_apply, norm_zero]
      exact div_nonneg hB (pow_pos hw _).le

/-- The part of the middle operator (5.31) which belongs to a single direction. -/
noncomputable def joinedIncidentMiddleHarmonic (N : ℕ) (Λ : ℝ)
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Space → ProfilePoint) (χ J : Space → ℝ)
    (σ : ℝ) (l : ℤ) : End :=
  ((-4 * σ : ℝ) : ℂ) • waveConeDirectionMultiplier (angularRadial N Λ i)
    (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J
    (CM (joinedMiddleHarmonicCoefficient N Λ lam i z χ l)).toLinearMap

private theorem norm_joinedMiddle_ordered (A P L : End) (c : ℂ) {d q : ℝ}
    (hd : 0 ≤ d) (hq : 0 ≤ q) (gA : WaveGain p 0 2 A) (gL : WaveGain p 2 d L)
    (hplus : ∀ v, p 1 (P v) ≤ 3 * q * p 1 v)
    (hminus : ∀ v, p (-1) (P v) ≤ 3 * q * p (-1) v) (v : S) :
    p 1 ((c • waveOrderedMultiplier A P L) v) ≤ ‖c‖ * (12 * d * q) * p (-1) v := by
  have hA (s : ℤ) (f : S) : p s (A f) ≤ 2 * p s f := by
    simpa only [add_zero] using gA s f
  have hL (f : S) : p 1 (L f) ≤ d * p (-1) f := by
    simpa only [Int.reduceAdd] using gL (-1) f
  have hq' : 0 ≤ 3 * q := by positivity
  have hleft : p 1 (A (P (L v))) ≤ 2 * (3 * q * (d * p (-1) v)) :=
    (hA 1 _).trans (mul_le_mul_of_nonneg_left
      ((hplus _).trans (mul_le_mul_of_nonneg_left (hL v) hq')) zero_le_two)
  have hright : p 1 (L (P (A v))) ≤ d * (3 * q * (2 * p (-1) v)) :=
    (hL _).trans (mul_le_mul_of_nonneg_left
      ((hminus _).trans (mul_le_mul_of_nonneg_left (hA (-1) v) hq')) hd)
  change p 1 (c • (A (P (L v)) + L (P (A v)))) ≤ _
  rw [map_smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left
    ((map_add_le_add (p 1) _ _).trans (add_le_add hleft hright)) (norm_nonneg _)).trans_eq
      (by ring)

private theorem inner_joinedMiddle_ordered (A P P' L : End) (r : ℝ)
    (hA : ∀ f g, ⟪e (A f), e g⟫_ℂ = ⟪e f, e (A g)⟫_ℂ)
    (hL : ∀ f g, ⟪e (L f), e g⟫_ℂ = ⟪e f, e (L g)⟫_ℂ)
    (hP : ∀ f g, ⟪e (P f), e g⟫_ℂ = ⟪e f, e (P' g)⟫_ℂ) (u v : S) :
    ⟪e (((r : ℂ) • waveOrderedMultiplier A P L) u), e v⟫_ℂ =
      ⟪e u, e (((r : ℂ) • waveOrderedMultiplier A P' L) v)⟫_ℂ := by
  have hleft : ⟪e (A (P (L u))), e v⟫_ℂ = ⟪e u, e (L (P' (A v)))⟫_ℂ := by
    rw [hA, hP, hL]
  have hright : ⟪e (L (P (A u))), e v⟫_ℂ = ⟪e u, e (A (P' (L v)))⟫_ℂ := by
    rw [hL, hP, hA]
  change ⟪e ((r : ℂ) • (A (P (L u)) + L (P (A u)))), e v⟫_ℂ =
    ⟪e u, e ((r : ℂ) • (A (P' (L v)) + L (P' (A v))))⟫_ℂ
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_add,
    inner_add_left, inner_add_right, hleft, hright]
  exact congrArg (fun k : ℂ => (r : ℂ) * k) (add_comm _ _)

private theorem norm_joinedIncidentMiddleHarmonic {N : ℕ} {Λ : ℝ}
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Space → ProfilePoint) (χ J : Space → ℝ)
    (σ : ℝ) (l : ℤ) {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q)
    (gA : WaveGain p 0 2 (FM (fun ξ => 1 + (J ξ : ℂ))).toLinearMap)
    (gL : WaveGain p 2 d (FM (waveCancellationQuotient (angularRadial N Λ i)
      (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J)).toLinearMap)
    (ha : (joinedMiddleHarmonicCoefficient N Λ lam i z χ l).HasTemperateGrowth)
    (ha' : (joinedMiddleHarmonicCoefficient N Λ lam i z χ (-l)).HasTemperateGrowth)
    (h₀ : ∀ y, ‖joinedMiddleHarmonicCoefficient N Λ lam i z χ l y‖ ≤ q)
    (h₁ : ∀ y, ‖fderiv ℝ (joinedMiddleHarmonicCoefficient N Λ lam i z χ l) y‖ ≤ q)
    (h₀' : ∀ y, ‖joinedMiddleHarmonicCoefficient N Λ lam i z χ (-l) y‖ ≤ q)
    (h₁' : ∀ y, ‖fderiv ℝ (joinedMiddleHarmonicCoefficient N Λ lam i z χ (-l)) y‖ ≤ q)
    (v : S) :
    p 1 (joinedIncidentMiddleHarmonic N Λ lam i z χ J σ l v) ≤
      ‖((-4 * σ : ℝ) : ℂ)‖ * (12 * d * q) * p (-1) v := by
  exact norm_joinedMiddle_ordered _ _ _ _ hd hq gA gL
    (norm_joinedMiddle_mul_orderOne ha hq h₀ h₁)
    (norm_joinedMiddle_mul_orderNegOne ha ha'
      (joinedMiddleHarmonicCoefficient_neg N Λ lam i z χ l) hq h₀' h₁') v

private theorem inner_joinedIncidentMiddleHarmonic {N : ℕ} {Λ : ℝ}
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (z : Space → ProfilePoint) (χ J : Space → ℝ)
    (σ : ℝ) (l : ℤ)
    (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hLt : (waveCancellationQuotient (angularRadial N Λ i)
      (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J).HasTemperateGrowth)
    (ha : (joinedMiddleHarmonicCoefficient N Λ lam i z χ l).HasTemperateGrowth)
    (ha' : (joinedMiddleHarmonicCoefficient N Λ lam i z χ (-l)).HasTemperateGrowth)
    (u v : S) :
    ⟪e (joinedIncidentMiddleHarmonic N Λ lam i z χ J σ l u), e v⟫_ℂ =
      ⟪e u, e (joinedIncidentMiddleHarmonic N Λ lam i z χ J σ (-l) v)⟫_ℂ := by
  let A := fun ξ : Space => 1 + (J ξ : ℂ)
  let L := waveCancellationQuotient (angularRadial N Λ i)
    (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J
  have hA (f g : S) : ⟪e (FM A f), e g⟫_ℂ = ⟪e f, e (FM A g)⟫_ℂ := by
    have hAt : A.HasTemperateGrowth := (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
    have he : A = Complex.ofReal ∘ (fun ξ => 1 + J ξ) := by
      funext ξ
      simp [A, Complex.ofReal_add]
    rw [he] at hAt ⊢
    exact inner_wave_realFourierMultiplier hAt f g
  let qL : Space → ℝ := fun ξ =>
    (1 - J ξ) / waveShiftDenominator (angularRadial N Λ i)
      (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 ξ
  have hqL : (Complex.ofReal ∘ qL).HasTemperateGrowth := hLt
  have hL (f g : S) : ⟪e (FM L f), e g⟫_ℂ = ⟪e f, e (FM L g)⟫_ℂ :=
    inner_wave_realFourierMultiplier hqL f g
  exact inner_joinedMiddle_ordered (FM A).toLinearMap _ _ (FM L).toLinearMap
    (-4 * σ) hA hL (inner_joinedMiddle_mul ha ha'
      (joinedMiddleHarmonicCoefficient_neg N Λ lam i z χ l)) u v

private theorem summable_joinedMiddle_weight :
    Summable fun l : ℤ => 1 / ω[l] ^ 2 := by
  have h : Summable fun l : ℤ => |(l : ℝ)| ^ (-(2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num)
  apply h.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with l hl
  have hl₁ : (1 : ℝ) ≤ |(l : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hl
  have hp : 0 < |(l : ℝ)| := zero_lt_one.trans_le hl₁
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le
    (le_add_of_nonneg_left zero_le_one) 2)

private theorem joinedMiddle_summable_majorant {K : ℝ} (hK : 0 ≤ K) :
    let b := fun l : ℤ => K / ω[l] ^ 3
    (∀ l, 0 ≤ b l) ∧ Summable b ∧ Summable (fun l : ℤ => |(l : ℝ)| * b l) := by
  intro b
  have hb (l : ℤ) : 0 ≤ b l := div_nonneg hK (by positivity)
  have hw (l : ℤ) : 0 < ω[l] := by positivity
  have hmajor (l : ℤ) : ω[l] * b l = K * (1 / ω[l] ^ 2) := by
    dsimp only [b]
    field_simp [(hw l).ne']
  have hsum := summable_joinedMiddle_weight.mul_left K
  refine ⟨hb, hsum.of_nonneg_of_le hb (fun l => ?_),
    hsum.of_nonneg_of_le (fun l => mul_nonneg (abs_nonneg _) (hb l)) (fun l => ?_)⟩
  · rw [← hmajor]
    exact le_mul_of_one_le_left (hb l) (le_add_of_nonneg_right (abs_nonneg _))
  · rw [← hmajor]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hb l)

/-- Lemma 5.5, (5.31) and (5.6). The actual incident middle harmonics supply the summable
order-minus-one to order-one bounds and the opposite-harmonic adjoints of
`exists_joinedWaveIncidentSandwichFamily`. -/
theorem exists_joinedIncidentMiddleHarmonic_bounds {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N)
        (z : Space → ProfilePoint) (χ J : Space → ℝ) (σ : ℝ),
        ContDiff ℝ ∞ z → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ y ∈ tsupport χ, z y ∈ interior (profileDomain (1 - δ))) →
        (∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) → (Complex.ofReal ∘ J).HasTemperateGrowth →
        let L := waveCancellationQuotient (angularRadial N Λ i)
          (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J
        L.HasTemperateGrowth → ∀ (d : ℝ), 0 ≤ d →
        (∀ ξ, ‖L ξ‖ ≤ d * sobolevWeight (-2) ξ) →
        let M := joinedIncidentMiddleHarmonic N Λ lam i z χ J σ
        ∃ b : ℤ → ℝ, (∀ l, 0 ≤ b l) ∧ Summable b ∧
          (Summable fun l : ℤ => |(l : ℝ)| * b l) ∧
          (∀ l v, p 1 (M l v) ≤ b l * p (-1) v) ∧
          ∀ l u v, ⟪e (M l u), e v⟫_ℂ = ⟪e u, e (M (-l) v)⟫_ℂ := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_joinedMiddleHarmonicCoefficient_bounds hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro lam hlam hc hr i z χ J σ hz hχ hcχ hs hJ hJt L hLt d hd hL M
  obtain ⟨B, hB, hBnd⟩ := hcoeff lam hlam hc hr i z χ hz hχ hcχ hs
  let A := fun ξ : Space => 1 + (J ξ : ℂ)
  have hAt : A.HasTemperateGrowth := (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  have gA := wave_gain_fourierMultiplier (g := 0) hAt zero_le_two (by
    simpa only [neg_zero, sobolevWeight, zpow_zero, Real.sqrt_one, mul_one] using
      norm_wave_add_cutoff_le hJ)
  have gL := wave_gain_fourierMultiplier (g := 2) hLt hd hL
  let K := ‖((-4 * σ : ℝ) : ℂ)‖ * (12 * d * B)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let b := fun l : ℤ => K / ω[l] ^ 3
  obtain ⟨hb, hsum, hsum'⟩ := joinedMiddle_summable_majorant hK
  refine ⟨b, hb, hsum, hsum', ?_, ?_⟩
  · intro l v
    let q := B / ω[l] ^ 3
    have hq : 0 ≤ q := div_nonneg hB (by positivity)
    obtain ⟨ht, h₀, h₁⟩ := hBnd l
    obtain ⟨ht', h₀', h₁'⟩ := hBnd (-l)
    refine (norm_joinedIncidentMiddleHarmonic lam i z χ J σ l hd hq gA gL
      ht ht' h₀ h₁ ?_ ?_ v).trans_eq ?_
    · simpa only [Int.cast_neg, abs_neg] using h₀'
    · simpa only [Int.cast_neg, abs_neg] using h₁'
    · change ‖((-4 * σ : ℝ) : ℂ)‖ * (12 * d * (B / ω[l] ^ 3)) * p (-1) v =
        ((‖((-4 * σ : ℝ) : ℂ)‖ * (12 * d * B)) / ω[l] ^ 3) * p (-1) v
      simp only [div_eq_mul_inv]
      ring
  · intro l u v
    exact inner_joinedIncidentMiddleHarmonic lam i z χ J σ l hJt hLt
      (hBnd l).1 (hBnd (-l)).1 u v

end NLW
