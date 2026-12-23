module

public import NLW.Radial.JoinedSphericalCore

import all NLW.Radial.JoinedMiddleHarmonics
import all NLW.Angular.OrderShift
import all NLW.Angular.WaveMetricCommutator
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplication gains with explicit constants at all integer orders

Lemma B.2 (multiplication operators), and the summation over the harmonics in step 2 of the proof of
Lemma 5.5. Multiplication by a smooth coefficient whose first `n` derivatives are bounded by `G` is
bounded by `3 ^ n * G` in every integer Sobolev order `s` with `|s| ≤ n`. The constant does not see
the support of the coefficient. This is what makes the sum over harmonics and the chart cutoffs
uniform in `ε`.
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
local notation "∂[" i "]" => joinedMiddleCoordinateDeriv i

private theorem wavePacket_weight_succ (n : ℕ) (ξ : Space) :
    sobolevWeight ((n + 1 : ℕ) : ℤ) ξ ^ 2 =
      sobolevWeight (n : ℤ) ξ ^ 2 * (1 + ∑ i : Fin 3, ξ i ^ 2) := by
  simp only [sobolevWeight]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), zpow_natCast, zpow_natCast,
    pow_succ, EuclideanSpace.real_norm_sq_eq]

private theorem wavePacket_seminorm_sq (s : ℤ) (f : S) :
    p s f ^ 2 = ∫ ξ : Space, ‖schwartzWeightedFourier s f ξ‖ ^ 2 := by
  have h2 : (2 : ENNReal) ≠ 0 := by norm_num
  rw [schwartzWaveSeminorm_apply, schwartzSobolevNorm, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change RCLike.re (inner ℂ ((schwartzWeightedFourier s f).toLp 2 volume)
    ((schwartzWeightedFourier s f).toLp 2 volume)) = _
  rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [(schwartzWeightedFourier s f).coeFn_toLp h2 volume] with ξ h
  rw [h, inner_self_eq_norm_sq]

/-- The order `n + 1` weight is the order `n` weight of the function and of its
three normalized derivatives. -/
private theorem wavePacket_seminorm_succ_sq (n : ℕ) (f : S) :
    p ((n + 1 : ℕ) : ℤ) f ^ 2 = p (n : ℤ) f ^ 2 + ∑ i : Fin 3, p (n : ℤ) (∂[i] f) ^ 2 := by
  simp only [wavePacket_seminorm_sq]
  rw [← integral_finsetSum _ (fun i _ => integrable_joinedMiddle_sq _),
    ← integral_add (integrable_joinedMiddle_sq _)
      (integrable_finsetSum _ fun i _ => integrable_joinedMiddle_sq _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [schwartzWeightedFourier_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_fourier_joinedMiddleCoordinateDeriv, wavePacket_weight_succ, Fin.sum_univ_three]
  ring

private theorem wavePacket_seminorm_nonneg (s : ℤ) (f : S) : 0 ≤ p s f := by
  rw [schwartzWaveSeminorm_apply, schwartzSobolevNorm]
  exact norm_nonneg _

/-- The normalized directional derivative of a coefficient. -/
private noncomputable def wavePacketCoeffDeriv (i : Fin 3) (a : Space → ℂ) : Space → ℂ :=
  fun y => (↑((2 * Real.pi)⁻¹ : ℝ) : ℂ) • fderiv ℝ a y (EuclideanSpace.single i (1 : ℝ))

private theorem wavePacketCoeffDeriv_bound {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (i : Fin 3)
    (j : ℕ) (y : Space) :
    ‖iteratedFDeriv ℝ j (wavePacketCoeffDeriv i a) y‖ ≤ ‖iteratedFDeriv ℝ (j + 1) a y‖ := by
  let v : Space := EuclideanSpace.single i (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ a y v) :=
    (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h := norm_iteratedFDeriv_shift_direction_le ha v j y
  rw [hv, mul_one] at h
  have hc : ‖(↑((2 * Real.pi)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi])
  change ‖iteratedFDeriv ℝ j (fun y => (↑((2 * Real.pi)⁻¹ : ℝ) : ℂ) • fderiv ℝ a y v) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hd.of_le (by simp)).contDiffAt, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h

private theorem wavePacketCoeffDeriv_smooth {a : Space → ℂ} (ha : ContDiff ℝ ∞ a) (i : Fin 3) :
    ContDiff ℝ ∞ (wavePacketCoeffDeriv i a) :=
  ContDiff.const_smul _ ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem wavePacketCoeffDeriv_temperate {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    (i : Fin 3) : (wavePacketCoeffDeriv i a).HasTemperateGrowth := by
  refine ⟨wavePacketCoeffDeriv_smooth ha.1 i, fun n => ?_⟩
  obtain ⟨k, C, h⟩ := ha.2 (n + 1)
  exact ⟨k, C, fun x => (wavePacketCoeffDeriv_bound ha.1 i n x).trans (h x)⟩

private theorem wavePacket_deriv_mul {a : Space → ℂ} (ha : a.HasTemperateGrowth) (i : Fin 3)
    (f : S) : ∂[i] (CM a f) = CM a (∂[i] f) + CM (wavePacketCoeffDeriv i a) f := by
  ext y
  have hg : (CM a f : Space → ℂ) = a * (f : Space → ℂ) :=
    funext fun y => SchwartzMap.smulLeftCLM_apply_apply ha f y
  rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply (wavePacketCoeffDeriv_temperate ha i)]
  simp only [joinedMiddleCoordinateDeriv, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, hg,
    wavePacketCoeffDeriv, smul_eq_mul]
  rw [fderiv_mul (ha.1.differentiable (by simp) y) f.differentiableAt]
  change _ * (a y * fderiv ℝ f y _ + f y * fderiv ℝ a y _) = _
  ring

private theorem wavePacket_mul_nat (n : ℕ) :
    ∀ {a : Space → ℂ}, a.HasTemperateGrowth → ∀ {G : ℝ},
      (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G) → ∀ f : S,
      p (n : ℤ) (CM a f) ≤ 3 ^ n * G * p (n : ℤ) f := by
  induction n with
  | zero =>
    intro a ha G hG f
    have hb (y : Space) : ‖a y‖ ≤ G := by
      simpa only [norm_iteratedFDeriv_zero] using hG 0 le_rfl y
    have hz (v : S) : p ((0 : ℕ) : ℤ) v = ‖v.toLp 2 volume‖ := schwartzWaveSeminorm_zero v
    rw [hz, hz, pow_zero, one_mul, toLp_waveCoefficient ha hb]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_mulCoefficientL2 a ha.1.continuous.measurable hb (f.toLp 2 volume)]
      with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  | succ n ih =>
    intro a ha G hG f
    have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (Nat.zero_le _) 0)
    let B : ℝ := 3 ^ n * G
    have hB : 0 ≤ B := by positivity
    have h₀ (u : S) : p (n : ℤ) (CM a u) ≤ B * p (n : ℤ) u :=
      ih ha (fun j hj => hG j (hj.trans (Nat.le_succ n))) u
    have h₁ (i : Fin 3) (u : S) : p (n : ℤ) (CM (wavePacketCoeffDeriv i a) u) ≤ B * p (n : ℤ) u :=
      ih (wavePacketCoeffDeriv_temperate ha i) (fun j hj y =>
        (wavePacketCoeffDeriv_bound ha.1 i j y).trans (hG (j + 1) (Nat.succ_le_succ hj) y)) u
    have hn (u : S) := wavePacket_seminorm_nonneg (n : ℤ) u
    have hd (i : Fin 3) : p (n : ℤ) (∂[i] (CM a f)) ^ 2 ≤
        2 * B ^ 2 * (p (n : ℤ) (∂[i] f) ^ 2 + p (n : ℤ) f ^ 2) := by
      have h : p (n : ℤ) (∂[i] (CM a f)) ≤ B * p (n : ℤ) (∂[i] f) + B * p (n : ℤ) f := by
        rw [wavePacket_deriv_mul ha]
        exact (map_add_le_add _ _ _).trans (add_le_add (h₀ _) (h₁ i f))
      exact (pow_le_pow_left₀ (hn _) h 2).trans (by
        nlinarith only [sq_nonneg (B * p (n : ℤ) (∂[i] f) - B * p (n : ℤ) f)])
    have hv : p (n : ℤ) (CM a f) ^ 2 ≤ B ^ 2 * p (n : ℤ) f ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hn _) (h₀ f) 2
    have hs := wavePacket_seminorm_nonneg ((n + 1 : ℕ) : ℤ)
    apply (sq_le_sq₀ (hs _) (mul_nonneg (by positivity) (hs _))).mp
    rw [mul_pow, wavePacket_seminorm_succ_sq, wavePacket_seminorm_succ_sq]
    have he : (3 ^ (n + 1) * G) ^ 2 = 9 * B ^ 2 := by dsimp only [B]; ring
    rw [he]
    have hsum := add_le_add hv (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hd i)
    refine hsum.trans ?_
    simp only [Fin.sum_univ_three]
    have q (u : S) : 0 ≤ B ^ 2 * p (n : ℤ) u ^ 2 := by positivity
    linarith only [q f, q (∂[0] f), q (∂[1] f), q (∂[2] f)]

private theorem wavePacket_mul_neg (n : ℕ) {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    {G : ℝ} (hG : ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G) (f : S) :
    p (-(n : ℤ)) (CM a f) ≤ 3 ^ n * G * p (-(n : ℤ)) f := by
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (Nat.zero_le _) 0)
  let a' : Space → ℂ := conj ∘ a
  have hb (j : ℕ) (y : Space) : ‖iteratedFDeriv ℝ j a' y‖ = ‖iteratedFDeriv ℝ j a y‖ :=
    Complex.conjLIE.norm_iteratedFDeriv_comp_left a y j
  have ha' : a'.HasTemperateGrowth := by
    refine ⟨Complex.conjCLE.contDiff.comp ha.1, fun m => ?_⟩
    obtain ⟨k, C, h⟩ := ha.2 m
    exact ⟨k, C, fun x => (hb m x).trans_le (h x)⟩
  let g := (schwartzSobolevNorm (-(n : ℤ)) (CM a f))⁻¹ • schwartzOrderShift (-(n : ℤ)) (CM a f)
  obtain ⟨hg, he⟩ := schwartzSobolevNorm_duality_attained (-(n : ℤ)) (CM a f)
  change schwartzSobolevNorm (- -(n : ℤ)) g ≤ 1 at hg
  change ‖schwartzSobolevInner 0 (CM a f) g‖ = schwartzSobolevNorm (-(n : ℤ)) (CM a f) at he
  rw [neg_neg] at hg
  have hpair : schwartzSobolevInner 0 (CM a f) g = schwartzSobolevInner 0 f (CM a' g) := by
    rw [schwartzSobolevInner_zero, schwartzSobolevInner_zero]
    exact inner_joinedMiddle_mul ha ha' (fun _ => rfl) f g
  have hbound := norm_schwartzSobolevInner_zero_le (-(n : ℤ)) f (CM a' g)
  rw [neg_neg] at hbound
  have hpos : 0 ≤ schwartzSobolevNorm (-(n : ℤ)) f := norm_nonneg _
  have h' := wavePacket_mul_nat n ha' (fun j hj y => (hb j y).trans_le (hG j hj y)) g
  simp only [schwartzWaveSeminorm_apply] at h' ⊢
  calc
    _ = ‖schwartzSobolevInner 0 f (CM a' g)‖ := by rw [← hpair, he]
    _ ≤ schwartzSobolevNorm (-(n : ℤ)) f * schwartzSobolevNorm n (CM a' g) := hbound
    _ ≤ schwartzSobolevNorm (-(n : ℤ)) f * ((3 ^ n * G) * schwartzSobolevNorm n g) :=
      mul_le_mul_of_nonneg_left h' hpos
    _ = ((3 ^ n * G) * schwartzSobolevNorm (-(n : ℤ)) f) * schwartzSobolevNorm n g := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hg

/-- Lemma B.2: multiplication by a smooth coefficient with `n` bounded derivatives acts at every
integer order `|s| ≤ n`, with constant `3 ^ n * G`. Assumed: temperate growth and `‖∂ʲ a‖ ≤ G` for
`j ≤ n`. -/
theorem waveGainOn_smulLeftCLM_of_iteratedFDeriv_le (n : ℕ) {a : Space → ℂ}
    (ha : a.HasTemperateGrowth) {G : ℝ} (hG : ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ G) :
    WaveGainOn (-(n : ℤ)) n 0 (3 ^ n * G) (CM a).toLinearMap := by
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (Nat.zero_le _) 0)
  intro s hs hs' v
  rw [add_zero]
  have hmono {m : ℕ} (hm : m ≤ n) (t : ℤ) :
      3 ^ m * G * p t v ≤ 3 ^ n * G * p t v :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hm) hG₀) (wavePacket_seminorm_nonneg _ _)
  obtain ⟨m, rfl | rfl⟩ := s.eq_nat_or_neg
  · have hm : m ≤ n := by exact_mod_cast hs'
    exact (wavePacket_mul_nat m ha (fun j hj => hG j (hj.trans hm)) v).trans (hmono hm _)
  · have hm : m ≤ n := by omega
    exact (wavePacket_mul_neg m ha (fun j hj => hG j (hj.trans hm)) v).trans (hmono hm _)

end NLW
