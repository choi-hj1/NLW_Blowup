module

public import NLW.Radial.JoinedConeRemainder
public import NLW.Radial.JoinedMiddleHarmonics
public import NLW.Scalar.ShiftWeight

import all NLW.Radial.JoinedMiddleHarmonics
import all NLW.Radial.JoinedWaveTransfer
import NLW.Scalar.WeylBound
import NLW.Scalar.JoinCycles

import Mathlib.Tactic.NoncommRing

/-! # Smooth-core realization of the joined wave test with a cut primitive

Lemma 5.5, step 4 of the proof: the pairing identity on the interval holds for every smooth `F`,
without a condition on the primitive `F` near the ends, because the multipliers are cut off there.

We make this precise on the common Schwartz core of a shell chart.
`WaveGainAt` and `WaveGainOn` separate the input orders actually tested
from the gain in derivatives. The order-zero flux correction gives the
chart cancellation in the form used by the principal identification.
The cutoff and metric multiplication bounds use weighted Fourier moments,
including measures supported on the radial line or the angular plane.

* `re_inner_waveTest_eq_commutator_of_cut`: the integration-by-parts identity
  of the wave test only needs that the middle multiplier kills the angular
  load of the mismatch `X f + i u`, not `X f = -i u`.
* `shellWaveChart_radial_mismatch_eq_zero`: the chart representatives of a
  primitive `F` and of `U` satisfy `X f + i u = 0` at every point whose radial
  coordinate lies in the interval where `∂ₜ F = U`.
* `smulLeftCLM_shellWave_mismatch_eq_zero`: a radial cutoff vanishing off
  that slab kills the mismatch.
* `exists_abs_re_inner_localized_wave_le_of_cut`: the localized wave test
  with metric and cutoff budget, with the exact primitive relation replaced
  by the cut relation. The metric discrepancy `E` enters only through the
  paired commutator `waveSpatialDifference X (C M C) E`, never through the
  radial derivative.
* `wave_gain_localized_shell_metric_sum`: the quantitative metric and cutoff
  bound for `waveSpatialDifference X (C M C) (∑ Aᵢ Wᵢ)`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

section CommonDomainCut

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (e : V →ₗ[ℂ] H)

local notation "End" => Module.End ℂ V
local notation "[" x "," y "]ₑ" => inner ℂ (e x) (e y)

/-- Lemma 5.5: the common-domain integration-by-parts identity with a cut primitive. The primitive
enters only through `M (K (X f + i u)) = 0`, i.e. the middle multiplier kills the angular load of
the primitive mismatch. -/
theorem re_inner_waveTest_eq_commutator_of_cut (X M K T : End)
    (hX : ∀ a b, [X a, b]ₑ = [a, X b]ₑ)
    (hM : ∀ a b, [M a, b]ₑ = [a, M b]ₑ)
    (hK : ∀ a b, [K a, b]ₑ = [a, K b]ₑ)
    (hT : ∀ a b, [T a, b]ₑ = -[a, T b]ₑ)
    (hXT : Commute X T) (hXK : Commute X K) {f u : V}
    (hcut : M (K (X f + Complex.I • u)) = 0) :
    2 * ([T u - (1 / 4 : ℂ) • K f, (X * M * X) u]ₑ).re =
      ([(waveTestCommutator X M K T) u, u]ₑ).re := by
  have hXT' : X (T u) = T (X u) := LinearMap.congr_fun hXT.eq u
  have hXK' : X (K f) = K (X f) := LinearMap.congr_fun hXK.eq f
  have ht₁ : [X (M (T (X u))), u]ₑ = [T u, X (M (X u))]ₑ := by
    rw [hX, hM, ← hXT', hX]
  have ht₂ : [X (T (M (X u))), u]ₑ = -[M (X u), T (X u)]ₑ := by
    rw [hX, hT]
  have hs₁ : [X (M (K u)), u]ₑ = [K u, M (X u)]ₑ := by rw [hX, hM]
  have hs₂ : [K (M (X u)), u]ₑ = [M (X u), K u]ₑ := by rw [hK]
  have hm : M (K (X f)) = -Complex.I • M (K u) := by
    simp only [map_add, map_smul] at hcut
    rw [eq_neg_of_add_eq_zero_left hcut, neg_smul]
  have hprim' : [K f, X (M (X u))]ₑ = Complex.I * [K u, M (X u)]ₑ := by
    rw [← hX, hXK', ← hM, hm, map_smul, inner_smul_left, map_neg, Complex.conj_I,
      neg_neg, hM]
  have hre : [M (X u), T (X u)]ₑ.re = [T u, X (M (X u))]ₑ.re :=
    (inner_re_symm (𝕜 := ℂ) (e (M (X u))) (e (T (X u)))).trans
      (congrArg Complex.re (by rw [← hXT', hX]))
  have him := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (e (K u)) (e (M (X u))))
  simp only [Complex.conj_im] at him
  rw [waveTestCommutator, waveSpatialDifference]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
    inner_smul_left, ht₁, ht₂, hs₁, hs₂, Complex.add_re, Complex.sub_re, Complex.neg_re]
  rw [hprim']
  norm_num [map_div₀, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_im]
  linarith only [hre, him]

end CommonDomainCut

section ChartMismatch

local notation "S" => 𝓢(Space, ℂ)

/-- Lemma 5.5, spherical realization on the smooth core: the chart representatives of a primitive
`F` and of `U` satisfy `Dₓ f + i u = 0` wherever the radial coordinate lies in the interval on which
`∂ₜ F = U`. Nothing is assumed about `F` outside the interval. -/
theorem shellWaveChart_radial_mismatch_eq_zero {J a b : ℝ} (y : UnitSphere)
    {F U : UnitSphere × ℝ → ℂ} {f u : S} {x : Space}
    (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    (hD : ∀ w, ∀ r ∈ Ioo a b, HasDerivAt (fun t => F (w, t)) (U (w, r)) r)
    (hf : ∀ v, f v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        F (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    (hu : ∀ v, u v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        U (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    {v : Space} (hr : v 0 ∈ Ioo a b) :
    (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x) f + Complex.I • u) v = 0 := by
  have hd : fderiv ℝ (f : Space → ℂ) v x = u v := by
    have hline : HasDerivAt (fun t : ℝ => v + t • x) x 0 := by
      simpa only [zero_add, one_smul, Pi.add_def, id_eq] using
        (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const x)
    have hfline : HasDerivAt (fun t : ℝ => f (v + t • x)) (fderiv ℝ (f : Space → ℂ) v x) 0 :=
      (f.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
    apply hfline.unique
    let z : ℝ × ℝ := (v 1, v 2)
    let c : ℂ := (Real.sqrt (frameChartAreaDensity J z : ℝ) : ℂ)
    have harg (t : ℝ) : ((((v + t • x) 1, (v + t • x) 2) : ℝ × ℝ), (v + t • x) 0) =
        (z, v 0 + t) := by
      simp [z, PiLp.add_apply, PiLp.smul_apply, hx₀, hx₁, hx₂]
    by_cases hz : z ∈ frameChartDisk J
    · have hv (t : ℝ) : f (v + t • x) = c * F (frameChartDirection y J z, v 0 + t) := by
        rw [hf, harg, indicator_of_mem (show (z, v 0 + t) ∈ frameChartDisk J ×ˢ univ from
          ⟨hz, mem_univ _⟩)]
      rw [funext hv, hu, indicator_of_mem (show (z, v 0) ∈ frameChartDisk J ×ˢ univ from
        ⟨hz, mem_univ _⟩)]
      have hshift : HasDerivAt (fun t : ℝ => v 0 + t) 1 0 := by
        simpa only [zero_add, Pi.add_def, id_eq] using
          (hasDerivAt_const (0 : ℝ) (v 0)).add (hasDerivAt_id (0 : ℝ))
      have hbase : HasDerivAt (fun t : ℝ => F (frameChartDirection y J z, t))
          (U (frameChartDirection y J z, v 0)) ((fun t : ℝ => v 0 + t) 0) := by
        simpa only [add_zero] using hD (frameChartDirection y J z) (v 0) hr
      simpa only [one_smul, Function.comp_apply] using (hbase.scomp 0 hshift).const_mul c
    · have hn (s : ℝ) : (z, s) ∉ frameChartDisk J ×ˢ (univ : Set ℝ) := fun h => hz h.1
      have hv (t : ℝ) : f (v + t • x) = 0 := by
        rw [hf, harg, indicator_of_notMem (hn _)]
      rw [funext hv, hu, indicator_of_notMem (hn _)]
      exact hasDerivAt_const _ _
  rw [add_apply, smul_apply,
    waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ (f : Space → ℂ) v x + Complex.I • u v = 0
  rw [hd, smul_eq_mul]
  ring

/-- Localization of the primitive mismatch: a radial cutoff vanishing off the
slab of the shell interval kills `Dₓ f + i u` on the smooth core. -/
theorem smulLeftCLM_shellWave_mismatch_eq_zero {J a b : ℝ} (y : UnitSphere)
    {F U : UnitSphere × ℝ → ℂ} {f u : S} {x : Space}
    (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    (hD : ∀ w, ∀ r ∈ Ioo a b, HasDerivAt (fun t => F (w, t)) (U (w, r)) r)
    (hf : ∀ v, f v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        F (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    (hu : ∀ v, u v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        U (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    {ζ : Space → ℂ} (hζ : ζ.HasTemperateGrowth) (hζ₀ : ∀ v : Space, v 0 ∉ Ioo a b → ζ v = 0) :
    SchwartzMap.smulLeftCLM ℂ ζ
      (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x) f + Complex.I • u) = 0 := by
  ext v
  rw [SchwartzMap.smulLeftCLM_apply_apply hζ, smul_eq_mul, zero_apply]
  by_cases hr : v 0 ∈ Ioo a b
  · rw [shellWaveChart_radial_mismatch_eq_zero y hx₀ hx₁ hx₂ hD hf hu hr, mul_zero]
  · rw [hζ₀ v hr, zero_mul]

end ChartMismatch

section LocalizedCut

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm
local notation "jw" => shellWaveEmbedding

/-- A gain tested at just one input order. -/
@[expose] def WaveGainAt (s g : ℤ) (B : ℝ) (M : End) : Prop :=
  ∀ v, p (s + g) (M v) ≤ B * p s v

/-- A single constant for the finitely many integer input orders in `[l,u]`. -/
@[expose] def WaveGainOn (l u g : ℤ) (B : ℝ) (M : End) : Prop :=
  ∀ s, l ≤ s → s ≤ u → WaveGainAt s g B M

namespace WaveGainAt

theorem comp {s g h : ℤ} {B C : ℝ} {M N : End}
    (hM : WaveGainAt (s + h) g B M) (hN : WaveGainAt s h C N) (hB : 0 ≤ B) :
    WaveGainAt s (g + h) (B * C) (M * N) := by
  intro v
  rw [show s + (g + h) = s + h + g by omega, mul_assoc]
  exact (hM (N v)).trans (mul_le_mul_of_nonneg_left (hN v) hB)

theorem comp_zero {s g : ℤ} {B C : ℝ} {M N : End}
    (hM : WaveGainAt s g B M) (hN : WaveGainAt s 0 C N) (hB : 0 ≤ B) :
    WaveGainAt s g (B * C) (M * N) := by
  intro v
  rw [mul_assoc]
  exact (hM (N v)).trans (mul_le_mul_of_nonneg_left (by simpa only [add_zero] using hN v) hB)

theorem add {s g : ℤ} {B C : ℝ} {M N : End}
    (hM : WaveGainAt s g B M) (hN : WaveGainAt s g C N) :
    WaveGainAt s g (B + C) (M + N) := fun v =>
  (map_add_le_add (p (s + g)) (M v) (N v)).trans
    ((add_le_add (hM v) (hN v)).trans_eq (add_mul B C _).symm)

theorem sub {s g : ℤ} {B C : ℝ} {M N : End}
    (hM : WaveGainAt s g B M) (hN : WaveGainAt s g C N) :
    WaveGainAt s g (B + C) (M - N) := by
  intro v
  rw [LinearMap.sub_apply, sub_eq_add_neg]
  exact (map_add_le_add (p (s + g)) (M v) (-(N v))).trans
    (by rw [map_neg_eq_map]; exact (add_le_add (hM v) (hN v)).trans_eq (add_mul B C _).symm)

theorem smul {s g : ℤ} {B : ℝ} {M : End} (h : WaveGainAt s g B M) (z : ℂ) :
    WaveGainAt s g (‖z‖ * B) (z • M) := by
  intro v
  rw [LinearMap.smul_apply, map_smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)

theorem mono {s g g' : ℤ} {B B' : ℝ} {M : End} (h : WaveGainAt s g B M)
    (hg : g' ≤ g) (hB : B ≤ B') : WaveGainAt s g' B' M := fun v =>
  (schwartzWaveSeminorm_mono (by omega) _).trans
    ((h v).trans (mul_le_mul_of_nonneg_right hB (apply_nonneg _ _)))

theorem sum {ι : Type*} (I : Finset ι) {s g : ℤ} (B : ι → ℝ) (M : ι → End)
    (h : ∀ i ∈ I, WaveGainAt s g (B i) (M i)) :
    WaveGainAt s g (∑ i ∈ I, B i) (∑ i ∈ I, M i) := by
  classical
  induction I using Finset.induction_on with
  | empty => intro v; simp
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i J)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WaveGainAt

/-- Lemma 5.5: the cutoff calculation at a single target input order uses only the nearby shifted
input orders of its factors. -/
theorem wave_gain_at_shell_chart_transfer {X M K T C E : End} (s : ℤ)
    {b a β δ c k x : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hCT : Commute C T) (hC : WaveGainOn (s - 2) (s + 2) 0 c C)
    (hX : WaveGainOn (s - 2) (s + 2) (-1) x X)
    (hK : WaveGainOn (s - 2) (s + 2) (-2) k K)
    (hM : WaveGainOn (s - 2) (s + 2) 2 b M)
    (hMT : WaveGainOn (s - 2) (s + 2) 2 b (M * T - T * M))
    (hXC : WaveGainOn (s - 2) (s + 2) 0 a (X * C - C * X))
    (hKC : WaveGainOn (s - 2) (s + 2) (-1) β (K * C - C * K))
    (hE : WaveGainAt s 0 δ (waveSpatialDifference X (C * M * C) E)) :
    WaveGainAt s 0 (2 * b * c * a * x + (2 * b * c * (a * k + x * β) + δ) / 4)
      (waveTestCommutator X (C * M * C) (K + E) T - C * waveTestCommutator X M K T * C) := by
  let U := X * C - C * X
  let V := K * C - C * K
  let H := M * T - T * M
  have ht : WaveGainAt s 1 (2 * b * c * a * x) (U * H * X * C - X * C * H * U) := by
    have h₁ := (((hXC (s + (-1) + 2) (by omega) (by omega)).comp
      (hMT (s + (-1)) (by omega) (by omega)) ha).comp
      (hX s (by omega) (by omega)) (by positivity)).comp_zero (hC s (by omega) (by omega)) (by positivity)
    have h₂ := (((hX (s + 2) (by omega) (by omega)).comp_zero
      (hC (s + 2) (by omega) (by omega)) hx).comp
      (hMT s (by omega) (by omega)) (by positivity)).comp_zero (hXC s (by omega) (by omega)) (by positivity)
    convert h₁.sub h₂ using 1 <;> ring
  have hz : WaveGainAt s 0 (2 * b * c * (a * k + x * β))
      (U * M * K * C - X * C * M * V - V * M * X * C + K * C * M * U) := by
    have h₁ := (((hXC (s + (-2) + 2) (by omega) (by omega)).comp
      (hM (s + (-2)) (by omega) (by omega)) ha).comp
      (hK s (by omega) (by omega)) (by positivity)).comp_zero (hC s (by omega) (by omega)) (by positivity)
    have h₂ := (((hX (s + (-1) + 2) (by omega) (by omega)).comp_zero
      (hC (s + (-1) + 2) (by omega) (by omega)) hx).comp
      (hM (s + (-1)) (by omega) (by omega)) (by positivity)).comp
      (hKC s (by omega) (by omega)) (by positivity)
    have h₃ := (((hKC (s + (-1) + 2) (by omega) (by omega)).comp
      (hM (s + (-1)) (by omega) (by omega)) hβ).comp
      (hX s (by omega) (by omega)) (by positivity)).comp_zero (hC s (by omega) (by omega)) (by positivity)
    have h₄ := (((hK (s + 2) (by omega) (by omega)).comp_zero
      (hC (s + 2) (by omega) (by omega)) hk).comp
      (hM s (by omega) (by omega)) (by positivity)).comp_zero (hXC s (by omega) (by omega)) (by positivity)
    convert ((h₁.sub h₂).sub h₃).add h₄ using 1 <;> ring
  have htem := wave_temporal_difference_sandwich X M T C hCT
  have hsp := wave_spatial_difference_sandwich X M K C
  have he : waveTestCommutator X (C * M * C) (K + E) T - C * waveTestCommutator X M K T * C =
      (U * H * X * C - X * C * H * U) + (Complex.I / 4 : ℂ) •
        (U * M * K * C - X * C * M * V - V * M * X * C + K * C * M * U +
          waveSpatialDifference X (C * M * C) E) := by
    have hs : waveSpatialDifference X (C * M * C) (K + E) =
        waveSpatialDifference X (C * M * C) K + waveSpatialDifference X (C * M * C) E := by
      unfold waveSpatialDifference
      noncomm_ring
    unfold waveTestCommutator
    rw [hs, htem, hsp]
    dsimp [U, V, H]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
      show C * K - K * C = -(K * C - C * K) by abel, mul_neg, smul_neg]
    abel
  rw [he]
  have hi : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by rw [norm_div, Complex.norm_I]; norm_num
  convert (ht.mono (show (0 : ℤ) ≤ 1 by decide) (le_refl _)).add
    ((hz.add hE).smul (Complex.I / 4)) using 1
  rw [hi]
  ring

/-- Lemma 5.5: localizing the flux-corrected planar commutator uses just the order-zero spatial
comparison and finitely many shifted gains. -/
theorem wave_gain_at_joinedWaveTransfer_corrected_cutoff (x : Space)
    (M K M₁ C E : End) {b b₁ a β δ c k : ℝ}
    (hb : 0 ≤ b) (hb₁ : 0 ≤ b₁) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hC : WaveGainOn (-2) 2 0 c C) (hK : WaveGainOn (-2) 2 (-2) k K)
    (hM : WaveGainOn (-2) 2 2 b M) (hM₁ : WaveGainOn (-2) 2 2 b₁ M₁)
    (hKC : WaveGainOn (-2) 2 (-1) β (K * C - C * K)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let d := 2 * Real.pi * ‖x‖
    WaveGainAt 0 0 δ (waveSpatialDifference X (C * M * C) E) →
    WaveGainOn (-2) 2 0 a (X * C - C * X) →
    WaveGainAt 0 0 (2 * b * c * a * d + (2 * b * c * (a * k + d * β) + δ) / 4 + 2 * b₁ * c * a * d)
      (waveTestCommutator X (C * M * C) (K + E) 0 - X * (C * M₁ * C) * X -
        C * (waveTestCommutator X M K 0 - X * M₁ * X) * C) := by
  intro X d hE hXC
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hX (s : ℤ) : WaveGainAt s (-1) d X := wave_gain_momentum x s
  have hz : WaveGainOn (-2) 2 2 b (M * 0 - 0 * M) := by
    intro s _ _ v
    simp only [mul_zero, zero_mul, sub_zero, LinearMap.zero_apply, map_zero]
    positivity
  have hsp := wave_gain_at_shell_chart_transfer 0 hb ha hβ hc hk hd (Commute.zero_right C)
    hC (fun s _ _ => hX s) hK hM hz hXC hKC hE
  have h₁ := (((hXC 1 (by decide) (by decide)).comp (hM₁ (-1) (by decide) (by decide)) ha).comp_zero
    (hC (-1) (by decide) (by decide)) (mul_nonneg ha hb₁)).comp (hX 0) (by positivity)
  have h₂ := (((hC 1 (by decide) (by decide)).comp (hX 2) hc).comp
    (hM₁ 0 (by decide) (by decide)) (mul_nonneg hc hd)).comp_zero
    (hXC 0 (by decide) (by decide)) (by positivity)
  have hph : WaveGainAt 0 1 (2 * b₁ * c * a * d)
      ((X * C - C * X) * M₁ * C * X - C * X * M₁ * (X * C - C * X)) := by
    convert h₁.sub h₂ using 1 <;> ring
  convert hsp.sub (hph.mono (show (0 : ℤ) ≤ 1 by decide) (le_refl _)) using 1
  noncomm_ring

/-- The momentum sandwich needs the middle gain only at order `-1`. -/
theorem exists_waveMomentumSandwich_extension_at (x : Space) {M : End} {B : ℝ}
    (hB : 0 ≤ B) (hM : WaveGainAt (-1) 2 B M) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    ∃ A : Op, ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * B ∧
      ∀ v : S, A (jw v) = jw ((X * M * X) v) := by
  dsimp only
  let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
  let d := 2 * Real.pi * ‖x‖
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hX (s : ℤ) : WaveGainAt s (-1) d X := wave_gain_momentum x s
  have h := ((hX 1).comp hM hd).comp (hX 0) (mul_nonneg hd hB)
  apply exists_wave_l2_extension _ (show 0 ≤ d ^ 2 * B by positivity)
  intro v
  have hv := h v
  change p 0 ((X * M * X) v) ≤ (d * B * d) * p 0 v at hv
  rwa [show d * B * d = d ^ 2 * B by ring] at hv

/-- Lemma 5.5, with a cut primitive: the localized chart wave pairing with explicit metric and
cutoff budget. The physical cutoff factors as `C = Y * Z`, where `Z` commutes with the
density-coordinate angular operator `K + E` (a radial cutoff), and the primitive is only required to
satisfy `Z (Dₓ f + i u) = 0`. The metric discrepancy `E` is estimated in the paired commutator
`waveSpatialDifference X (C M C) E`. -/
theorem exists_abs_re_inner_localized_wave_le_of_cut (x : Space)
    {M K T C E Y Z : End} {F W P : Op} {b a β δ c k σ r q : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let dX := 2 * Real.pi * ‖x‖
    let budget := 2 * b * c * a * dX + (2 * b * c * (a * k + dX * β) + δ) / 4
    Commute C T → WaveGainOn (-2) 2 0 c C → WaveGainOn (-2) 2 (-2) k K →
    WaveGainOn (-2) 2 2 b M → WaveGainOn (-2) 2 2 b (M * T - T * M) →
    WaveGainOn (-2) 2 0 a (X * C - C * X) → WaveGainOn (-2) 2 (-1) β (K * C - C * K) →
    WaveGainAt 0 0 δ (waveSpatialDifference X (C * M * C) E) →
    (∀ v, jw (waveTestCommutator X M K T v) = F (jw v)) →
    ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r →
    (∀ v, ‖⟪P v, v⟫_ℂ‖ ≤ q * ‖v‖ ^ 2) →
    (∀ v w, ⟪jw (C v), jw w⟫_ℂ = ⟪jw v, jw (C w)⟫_ℂ) →
    (∀ v w, ⟪jw (M v), jw w⟫_ℂ = ⟪jw v, jw (M w)⟫_ℂ) →
    (∀ v w, ⟪jw ((K + E) v), jw w⟫_ℂ = ⟪jw v, jw ((K + E) w)⟫_ℂ) →
    (∀ v w, ⟪jw (T v), jw w⟫_ℂ = -⟪jw v, jw (T w)⟫_ℂ) →
    Commute X T → Commute X (K + E) →
    C = Y * Z → Commute Z (K + E) →
    ∃ A : Op, ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (c * b * c) ∧
      IsSelfAdjoint A ∧
      (∀ v, A (jw v) = jw ((X * (C * M * C) * X) v)) ∧
      ∀ f u : S, Z (X f + Complex.I • u) = 0 →
        |(⟪jw (T u - (1 / 4 : ℂ) • (K + E) f), A (jw u)⟫_ℂ).re +
          σ * (⟪W (jw (C u)), jw (C u)⟫_ℂ).re| ≤
          (r / 2 + |σ| * q) * ‖jw (C u)‖ ^ 2 + budget / 2 * ‖jw u‖ ^ 2 := by
  dsimp only
  intro hCT hC hK hM hMT hXC hKC hE hFcore hF hP hCs hMs hKs hTs hXT hXK hCYZ hZK
  let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
  let G := waveTestCommutator X (C * M * C) (K + E) T - C * waveTestCommutator X M K T * C
  let dX := 2 * Real.pi * ‖x‖
  have hdX : 0 ≤ dX := by dsimp [dX]; positivity
  let d := 2 * b * c * a * dX + (2 * b * c * (a * k + dX * β) + δ) / 4
  have hG : WaveGainAt 0 0 d G := wave_gain_at_shell_chart_transfer 0 hb ha hβ hc hk hdX
    hCT hC (fun s _ _ => wave_gain_momentum x s) hK hM hMT hXC hKC hE
  obtain ⟨R, hR, hRv⟩ := exists_wave_l2_extension G (show 0 ≤ d by dsimp [d]; positivity) hG
  obtain ⟨A, hA, hAv⟩ := exists_waveMomentumSandwich_extension_at x (by positivity)
    (((hC 1 (by decide) (by decide)).comp (hM (-1) (by decide) (by decide)) hc).comp_zero
      (hC (-1) (by decide) (by decide)) (mul_nonneg hc hb))
  have hAs : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff'.2
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_localizedWaveMomentumSandwich hCs hMs hAv)).symm
  have hCr : ∀ w, Z w = 0 → C ((K + E) w) = 0 := fun w hw => by
    rw [hCYZ]
    change Y (Z ((K + E) w)) = 0
    rw [show Z ((K + E) w) = (K + E) (Z w) from LinearMap.congr_fun hZK.eq w, hw,
      map_zero, map_zero]
  refine ⟨A, hA, hAs, hAv, fun f u hf => ?_⟩
  have hX (v w : S) : ⟪jw (X v), jw w⟫_ℂ = ⟪jw v, jw (X w)⟫_ℂ :=
    inner_wave_realFourierMultiplier (waveMomentumSymbol_hasTemperateGrowth x) v w
  have hCM (v w : S) : ⟪jw ((C * M * C) v), jw w⟫_ℂ = ⟪jw v, jw ((C * M * C) w)⟫_ℂ := by
    change ⟪jw (C (M (C v))), jw w⟫_ℂ = ⟪jw v, jw (C (M (C w)))⟫_ℂ
    rw [hCs, hMs, hCs]
  have hcut : (C * M * C) ((K + E) (X f + Complex.I • u)) = 0 := by
    have h0 := hCr _ hf
    change C (M (C ((K + E) (X f + Complex.I • u)))) = 0
    rw [h0, map_zero, map_zero]
  have hpair := re_inner_waveTest_eq_commutator_of_cut jw X (C * M * C) (K + E) T
    hX hCM hKs hTs hXT hXK hcut
  have hsplit : jw (waveTestCommutator X (C * M * C) (K + E) T u) =
      R (jw u) + jw (C (waveTestCommutator X M K T (C u))) := by
    have he : R (jw u) = jw (G u) := hRv u
    rw [he]
    change _ = jw (_ - _) + _
    rw [map_sub]
    exact (sub_add_cancel _ _).symm
  rw [hsplit, inner_add_left, Complex.add_re, hCs, hFcore] at hpair
  have hrewrite : (⟪jw (T u - (1 / 4 : ℂ) • (K + E) f), A (jw u)⟫_ℂ).re +
      σ * (⟪W (jw (C u)), jw (C u)⟫_ℂ).re =
      ((⟪F (jw (C u)), jw (C u)⟫_ℂ).re / 2 + σ * (⟪W (jw (C u)), jw (C u)⟫_ℂ).re) +
      (⟪R (jw u), jw u⟫_ℂ).re / 2 := by
    have he : A (jw u) = jw ((X * (C * M * C) * X) u) := hAv u
    rw [he]
    linarith only [hpair]
  rw [hrewrite]
  refine (abs_add_le _ _).trans (add_le_add (abs_re_inner_waveCancellation_add_le hF (hP _)) ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR _) (norm_nonneg _)

/-- The two-order commutator with the radial derivative at one input order. -/
theorem wave_gain_at_localized_derivative_commutator {X M C : End} {s : ℤ} {c b d e : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hC : WaveGainOn s (s + 2) 0 c C) (hM : WaveGainAt s 2 b M)
    (hXC : WaveGainOn s (s + 2) 0 d (X * C - C * X))
    (hXM : WaveGainAt s 2 e (X * M - M * X)) :
    WaveGainAt s 2 (2 * c * b * d + c ^ 2 * e) (X * (C * M * C) - (C * M * C) * X) := by
  have hsplit : X * (C * M * C) - (C * M * C) * X =
      (X * C - C * X) * M * C + C * (X * M - M * X) * C + C * M * (X * C - C * X) := by
    noncomm_ring
  rw [hsplit]
  have h₁ := ((hXC (s + 2) (by omega) le_rfl).comp hM hd).comp_zero
    (hC s le_rfl (by omega)) (mul_nonneg hd hb)
  have h₂ := ((hC (s + 2) (by omega) le_rfl).comp hXM hc).comp_zero
    (hC s le_rfl (by omega)) (mul_nonneg hc he)
  have h₃ := ((hC (s + 2) (by omega) le_rfl).comp hM hc).comp_zero
    (hXC s le_rfl (by omega)) (mul_nonneg hc hb)
  convert (h₁.add h₂).add h₃ using 1 <;> ring

/-- The ordered cone term needs its multiplication factors only at the
input order and the order two steps above it. -/
theorem wave_gain_at_orderedMultiplier {J P L : End} {s : ℤ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hJ₀ : WaveGainAt s 0 a J) (hJ₂ : WaveGainAt (s + 2) 0 a J)
    (hP₀ : WaveGainAt s 0 b P) (hP₂ : WaveGainAt (s + 2) 0 b P)
    (hL : WaveGainAt s 2 c L) : WaveGainAt s 2 (2 * a * b * c) (waveOrderedMultiplier J P L) := by
  unfold waveOrderedMultiplier
  have h₁ := (hJ₂.comp_zero hP₂ ha).comp hL (mul_nonneg ha hb)
  have h₂ := (hL.comp_zero hP₀ hc).comp_zero hJ₀ (mul_nonneg hc hb)
  convert h₁.add h₂ using 1 <;> ring

/-- Radial commutation of the ordered cone term uses the same finite
orders, with the differentiated middle coefficient. -/
theorem wave_gain_at_orderedMultiplier_radial {X J P L : End} {s : ℤ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hXJ : Commute X J) (hXL : Commute X L)
    (hJ₀ : WaveGainAt s 0 a J) (hJ₂ : WaveGainAt (s + 2) 0 a J)
    (hP₀ : WaveGainAt s 0 b (X * P - P * X))
    (hP₂ : WaveGainAt (s + 2) 0 b (X * P - P * X))
    (hL : WaveGainAt s 2 c L) : WaveGainAt s 2 (2 * a * b * c)
      (X * waveOrderedMultiplier J P L - waveOrderedMultiplier J P L * X) := by
  have he : X * waveOrderedMultiplier J P L - waveOrderedMultiplier J P L * X =
      waveOrderedMultiplier J (X * P - P * X) L := by
    unfold waveOrderedMultiplier
    calc
      _ = (X * J) * P * L + (X * L) * P * J -
          (J * P * (L * X) + L * P * (J * X)) := by noncomm_ring
      _ = J * X * P * L + L * X * P * J -
          (J * P * (X * L) + L * P * (X * J)) := by rw [hXJ.eq, hXL.eq]
      _ = _ := by noncomm_ring
  rw [he]
  exact wave_gain_at_orderedMultiplier ha hb hc hJ₀ hJ₂ hP₀ hP₂ hL

private theorem commute_joinedCore_fourierMultipliers {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth) :
    Commute (SchwartzMap.fourierMultiplierCLM ℂ a).toLinearMap
      (SchwartzMap.fourierMultiplierCLM ℂ b).toLinearMap := by
  apply LinearMap.ext
  intro v
  change SchwartzMap.fourierMultiplierCLM ℂ a (SchwartzMap.fourierMultiplierCLM ℂ b v) =
    SchwartzMap.fourierMultiplierCLM ℂ b (SchwartzMap.fourierMultiplierCLM ℂ a v)
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply ha hb,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hb ha, mul_comm a b]

/-- Lemma 5.5, (5.31): testing the actual ordered cone symbols and their radial commutator uses the
coefficient at just `u` and `u + 2`. -/
theorem wave_gain_at_coneDirectionMultiplier {s k₁ k₂ : ℝ} {J : Space → ℝ} {P : End}
    (x : Space) (u : ℤ) {b d l : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hJ : ∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hLt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth)
    (hL : ∀ ξ, ‖waveCancellationQuotient s k₁ k₂ J ξ‖ ≤ l * sobolevWeight (-2) ξ)
    (hP : WaveGainOn u (u + 2) 0 b P) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let M := waveConeDirectionMultiplier s k₁ k₂ J P
    WaveGainOn u (u + 2) 0 d (X * P - P * X) →
    WaveGainAt u 2 (2 * 2 * b * l) M ∧ WaveGainAt u 2 (2 * 2 * d * l) (X * M - M * X) := by
  intro X M hXP
  have hAt : (fun ξ => 1 + (J ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  have hA := wave_gain_fourierMultiplier (g := 0) hAt zero_le_two (by
    simpa only [neg_zero, sobolevWeight, zpow_zero, Real.sqrt_one, mul_one] using
      norm_wave_add_cutoff_le hJ)
  have hL' := wave_gain_fourierMultiplier hLt hl hL
  have hXt := waveMomentumSymbol_hasTemperateGrowth x
  exact ⟨wave_gain_at_orderedMultiplier zero_le_two hb hl (hA u) (hA (u + 2))
      (hP u le_rfl (by omega)) (hP (u + 2) (by omega) le_rfl) (hL' u),
    wave_gain_at_orderedMultiplier_radial zero_le_two hd hl
      (commute_joinedCore_fourierMultipliers hXt hAt) (commute_joinedCore_fourierMultipliers hXt hLt)
      (hA u) (hA (u + 2)) (hXP u le_rfl (by omega)) (hXP (u + 2) (by omega) le_rfl) (hL' u)⟩

/-- Both the localized momentum sandwich and its commutator extend using
only the middle order `-1` and cutoff orders between `-1` and `1`. -/
theorem exists_localizedWaveMomentumSandwich_extensions_at (x : Space) {C M : End}
    {c b d e : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hC : WaveGainOn (-1) 1 0 c C) (hM : WaveGainAt (-1) 2 b M) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    WaveGainOn (-1) 1 0 d (X * C - C * X) →
    WaveGainAt (-1) 2 e (X * M - M * X) →
    let F := X * (C * M * C) * X
    ∃ A D : Op,
      ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (c * b * c) ∧
      ‖D‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (2 * c * b * d + c ^ 2 * e) ∧
      (∀ v : S, A (jw v) = jw (F v)) ∧
      (∀ v : S, D (jw v) = jw ((X * F - F * X) v)) := by
  dsimp only
  intro hXC hXM
  obtain ⟨A, hA, hAv⟩ := exists_waveMomentumSandwich_extension_at x (by positivity)
    (((hC 1 (by decide) le_rfl).comp hM hc).comp_zero
      (hC (-1) le_rfl (by decide)) (mul_nonneg hc hb))
  obtain ⟨D, hD, hDv⟩ := exists_waveMomentumSandwich_extension_at x (by positivity)
    (wave_gain_at_localized_derivative_commutator hc hb hd he hC hM hXC hXM)
  refine ⟨A, D, hA, hD, hAv, fun v => ?_⟩
  rw [hDv]
  congr 1
  noncomm_ring

/-- A derivative-type word `W` commuted through the localized multiplier:
the cutoff commutator of `W` costs one order less than `W`, and the interior
commutator is used between the cutoffs. -/
theorem wave_gain_localized_word_commutator {M C W : End} {s m : ℤ} {c b γ η : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hC₀ : WaveGainAt s 0 c C) (hC₁ : WaveGainAt (s + (3 - m)) 0 c C)
    (hM₀ : WaveGainAt s 2 b M) (hM₁ : WaveGainAt (s + (1 - m)) 2 b M)
    (hCW₀ : WaveGainAt s (1 - m) γ (C * W - W * C))
    (hCW₁ : WaveGainAt (s + 2) (1 - m) γ (C * W - W * C))
    (hMW : WaveGainAt s (3 - m) η (M * W - W * M)) :
    WaveGainAt s (3 - m) (2 * c * b * γ + c ^ 2 * η) ((C * M * C) * W - W * (C * M * C)) := by
  have hsplit : (C * M * C) * W - W * (C * M * C) =
      C * M * (C * W - W * C) + C * (M * W - W * M) * C + (C * W - W * C) * M * C := by
    noncomm_ring
  rw [hsplit]
  have hC₁' : WaveGainAt (s + (1 - m) + 2) 0 c C := by
    rwa [show s + (1 - m) + 2 = s + (3 - m) by omega]
  have h₁ := (hC₁'.comp hM₁ hc).comp hCW₀ (mul_nonneg hc hb)
  have h₂ := (hC₁.comp hMW hc).comp_zero hC₀ (mul_nonneg hc hη)
  have h₃ := (hCW₁.comp hM₀ hγ).comp_zero hC₀ (mul_nonneg hγ hb)
  have h₁' : WaveGainAt s (3 - m) (c * b * γ) (C * M * (C * W - W * C)) := by
    convert h₁ using 1; omega
  have h₂' : WaveGainAt s (3 - m) (c * η * c) (C * (M * W - W * M) * C) := by
    convert h₂ using 1; omega
  have h₃' : WaveGainAt s (3 - m) (γ * b * c) ((C * W - W * C) * M * C) := by
    convert h₃ using 1; omega
  convert (h₁'.add h₂').add h₃' using 1
  ring

/-- Lemma 5.5, step 4 of the proof: the quantitative metric and cutoff bound for the localized
multiplier `C M C`, in the form of the metric premise of
`exists_abs_re_inner_localized_wave_le_of_cut`. The density-coordinate metric discrepancy `E = ∑ Aᵢ
Wᵢ` (coefficient times angular word of order `mᵢ ≤ 2`) is estimated in the paired commutator `Dₓ M₀
E - E M₀ Dₓ = [Dₓ, M₀] E + [M₀, E] Dₓ`; no factorization through the radial derivative is used. -/
theorem wave_gain_localized_shell_metric_sum {ι : Type*} (I : Finset ι) {X M C : End}
    (A W : ι → End) (m : ι → ℤ) {c b dC eX δ x w D bA γ η : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hdC : 0 ≤ dC) (heX : 0 ≤ eX) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hD : 0 ≤ D) (hbA : 0 ≤ bA) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hC : WaveGainOn (-3) 2 0 c C) (hM : WaveGainOn (-2) 0 2 b M) (hX : WaveGainAt 0 (-1) x X)
    (hXC : WaveGainOn (-2) 2 0 dC (X * C - C * X))
    (hXM : WaveGainOn (-2) 0 2 eX (X * M - M * X))
    (hm : ∀ i ∈ I, 0 ≤ m i ∧ m i ≤ 2) (hXA : ∀ i ∈ I, Commute X (A i))
    (hXW : ∀ i ∈ I, Commute X (W i)) (hW : ∀ i ∈ I, WaveGainOn (-1) 0 (-m i) w (W i))
    (hA : ∀ i ∈ I, WaveGainOn (-2) 2 0 δ (A i)) (hCA : ∀ i ∈ I, Commute C (A i))
    (hMA : ∀ i ∈ I, WaveGainAt (-1 + -m i) 3 bA (M * A i - A i * M))
    (hCW : ∀ i ∈ I, WaveGainOn (-1) 1 (1 - m i) γ (C * W i - W i * C))
    (hMW : ∀ i ∈ I, WaveGainAt (-1) (3 - m i) η (M * W i - W i * M))
    (hDA : c ^ 2 * bA ≤ D * δ) (hDW : 2 * c * b * γ + c ^ 2 * η ≤ 2 * D) :
    WaveGainAt 0 0 ((I.card : ℝ) * (δ * ((2 * c * b * dC + c ^ 2 * eX) * w + D * x * (w + 2))))
      (waveSpatialDifference X (C * M * C) (∑ i ∈ I, A i * W i)) := by
  let L := C * M * C
  let d := 2 * c * b * dC + c ^ 2 * eX
  have hsplit : waveSpatialDifference X L (∑ i ∈ I, A i * W i) =
      ∑ i ∈ I, waveSpatialDifference X L (A i * W i) := by
    simp only [waveSpatialDifference, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [hsplit]
  have hterm (i : ι) (hi : i ∈ I) :
      WaveGainAt 0 0 (δ * (d * w + D * x * (w + 2))) (waveSpatialDifference X L (A i * W i)) := by
    obtain ⟨hm₀, hm₂⟩ := hm i hi
    rw [wave_spatial_difference_metric_term L (hXA i hi) (hXW i hi)]
    have hL : WaveGainAt (0 + -m i) 2 d (X * L - L * X) :=
      wave_gain_at_localized_derivative_commutator hc hb hdC heX
        (fun s hs ht => hC s (by omega) (by omega)) (hM _ (by omega) (by omega))
        (fun s hs ht => hXC s (by omega) (by omega)) (hXM _ (by omega) (by omega))
    have h₁ := (hL.comp_zero (hA i hi _ (by omega) (by omega)) (by dsimp [d]; positivity)).comp
      (hW i hi 0 (by decide) le_rfl) (by dsimp [d]; positivity)
    have he : L * A i - A i * L = C * (M * A i - A i * M) * C := by
      change C * M * C * A i - A i * (C * M * C) = _
      calc
        _ = C * M * (C * A i) - (A i * C) * M * C := by noncomm_ring
        _ = C * M * (A i * C) - (A i * C) * M * C := by rw [(hCA i hi).eq]
        _ = C * M * (A i * C) - (C * A i) * M * C := by rw [← (hCA i hi).eq]
        _ = _ := by noncomm_ring
    have hLA : WaveGainAt (-1 + -m i) 3 (D * δ) (L * A i - A i * L) := by
      rw [he]
      have hh := ((hC ((-1 + -m i) + 3) (by omega) (by omega)).comp (hMA i hi) hc).comp_zero
        (hC (-1 + -m i) (by omega) (by omega)) (mul_nonneg hc hbA)
      exact hh.mono le_rfl (by rw [show c * bA * c = c ^ 2 * bA by ring]; exact hDA)
    have h₂ := (hLA.comp (hW i hi (-1) le_rfl (by decide)) (by positivity)).comp hX (by positivity)
    have hLW : WaveGainAt (-1) (3 - m i) (2 * D) (L * W i - W i * L) :=
      (wave_gain_localized_word_commutator hc hb hγ hη
        (hC _ (by omega) (by omega)) (hC _ (by omega) (by omega))
        (hM _ (by omega) (by omega)) (hM _ (by omega) (by omega))
        (hCW i hi _ (by omega) (by omega)) (hCW i hi _ (by omega) (by omega)) (hMW i hi)).mono le_rfl hDW
    have h₃ := ((hA i hi (-1 + (3 - m i)) (by omega) (by omega)).comp hLW hδ).comp hX (by positivity)
    have h₁' : WaveGainAt 0 (2 - m i) (d * δ * w) ((X * L - L * X) * A i * W i) := by
      convert h₁ using 1; omega
    have h₂' : WaveGainAt 0 (2 - m i) (D * δ * w * x) ((L * A i - A i * L) * W i * X) := by
      convert h₂ using 1; omega
    have h₃' : WaveGainAt 0 (2 - m i) (δ * (2 * D) * x) (A i * (L * W i - W i * L) * X) := by
      convert h₃ using 1; omega
    exact ((h₁'.add h₂').add h₃').mono (by omega) (by ring_nf; exact le_rfl)
  simpa only [Finset.sum_const, nsmul_eq_mul, d] using
    WaveGainAt.sum I _ _ hterm

/-- Lemma 5.5: the planar correction is extended from a single order-zero bound. -/
theorem exists_joinedWaveCorrectedCommutator_of_planar_at (X M K M₁ G : End)
    (D F₀ W P : Op) {δ r σ : ℝ} (hδ : 0 ≤ δ)
    (hD : ∀ z : S, D (jw z) = jw ((X * M₁ * X) z))
    (hF₀ : ∀ z : S, F₀ (jw z) = jw (G z))
    (hg : WaveGainAt 0 0 δ (waveTestCommutator X M K 0 - X * M₁ * X - G))
    (hF : ‖F₀ - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r) :
    ∃ F : Op, ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r + δ ∧
      ∀ z : S, F (jw z) = jw (waveTestCommutator X M K 0 z) - D (jw z) := by
  obtain ⟨E, hE, hEz⟩ := exists_wave_l2_extension _ hδ hg
  refine ⟨E + F₀, ?_, fun z => ?_⟩
  · rw [add_sub_assoc]
    exact (norm_add_le _ _).trans ((add_le_add hE hF).trans_eq (add_comm _ _))
  · have he : E (jw z) = jw ((waveTestCommutator X M K 0 - X * M₁ * X - G) z) := hEz z
    rw [add_apply, he, hF₀, hD]
    simp only [LinearMap.sub_apply, map_sub, sub_add_cancel]

/-- Proposition 5.7, (5.40): the chartwise cone inequality consumed by
`joined_basic_B_of_principal_identification`, using only order zero for the planar comparison. -/
theorem abs_re_inner_joinedConeRemainder_local_le_at {ι : Type*} {N j : ℕ} {ε R Δ Q : ℝ}
    (A D W : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (i : ι) (θ : OuterTorus) (w load : L²)
    (X M K M₁ G : End) (F₀ : Op) (P V : AngularIndex N → Op)
    (z f : S) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (hD : ∀ z', D i θ (jw z') = jw ((X * M₁ * X) z'))
    (hF₀ : ∀ z', F₀ (jw z') = jw (G z'))
    (hg : WaveGainAt 0 0 (Δ * ε ^ (7 / 8 : ℝ))
      (waveTestCommutator X M K 0 - X * M₁ * X - G))
    (hF : ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
      (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ R * ε ^ (7 / 8 : ℝ))
    (hP : JoinedConeProjectedBound P V (joinedConeFormCost N Q ε))
    (hW : W i θ = ∑ k : AngularIndex N, V k)
    (hX : ∀ a b, ⟪jw (X a), jw b⟫_ℂ = ⟪jw a, jw (X b)⟫_ℂ)
    (hM : ∀ a b, ⟪jw (M a), jw b⟫_ℂ = ⟪jw a, jw (M b)⟫_ℂ)
    (hK : ∀ a b, ⟪jw (K a), jw b⟫_ℂ = ⟪jw a, jw (K b)⟫_ℂ)
    (hXK : Commute X K) (hf : M (K (X f + Complex.I • z)) = 0)
    (hw : w = jw z) (huz : u i θ = jw z) (hAz : A i θ (jw z) = jw ((X * M * X) z))
    (hload : load = v i θ - (1 / 4 : ℂ) • jw (K f)) :
    |(⟪load, A i θ w⟫_ℂ).re + ((j : ℝ) + 1 / 2) * (⟪W i θ w, w⟫_ℂ).re -
      joinedWaveTransferFluxJet A D u v i θ / 2| ≤ joinedConeLocalCost ε j N R Δ Q * ‖w‖ ^ 2 := by
  let Y := ∑ k : AngularIndex N, P k * V k * P k
  have hf' : ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) • (W i θ - Y)‖ ≤
      R * ε ^ (7 / 8 : ℝ) := by
    rw [hW, ← Finset.sum_sub_distrib]
    exact hF
  have hp' : ‖⟪Y (jw z), jw z⟫_ℂ‖ ≤ joinedConeFormCost N Q ε * ‖jw z‖ ^ 2 := by
    open ContinuousLinearMap in
    simpa only [Y, sum_apply, sum_inner, mul_apply_eq_comp, joinedConeProjectedForm] using hP (jw z)
  obtain ⟨F, hFn, hFc⟩ := exists_joinedWaveCorrectedCommutator_of_planar_at X M K M₁ G
    (D i θ) F₀ (W i θ) Y (mul_nonneg hΔ (Real.rpow_nonneg hε _)) hD hF₀ hg hf'
  have h := abs_re_inner_waveCancellation_add_le hFn hp'
  have hsp := re_inner_joinedWave_metric_eq_commutator jw X M K hX hM hK hXK hf
  have hzero : waveTestCommutator X M K 0 = (Complex.I / 4 : ℂ) • waveSpatialDifference X M K := by
    simp [waveTestCommutator]
  have hc : (⟪F (jw z), jw z⟫_ℂ).re =
      2 * (⟪-(1 / 4 : ℂ) • jw (K f), A i θ (jw z)⟫_ℂ).re - (⟪jw z, D i θ (jw z)⟫_ℂ).re := by
    have hre : (⟪D i θ (jw z), jw z⟫_ℂ).re = (⟪jw z, D i θ (jw z)⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    rw [hFc, hzero, inner_sub_left, Complex.sub_re, hre]
    change (⟪jw ((Complex.I / 4 : ℂ) • (waveSpatialDifference X M K) z), jw z⟫_ℂ).re - _ = _
    rw [← hsp, map_smul, hAz]
  have he : (⟪load, A i θ w⟫_ℂ).re - joinedWaveTransferFluxJet A D u v i θ / 2 =
      (⟪F (jw z), jw z⟫_ℂ).re / 2 := by
    rw [hload, hw, inner_sub_left, Complex.sub_re, hc]
    simp only [joinedWaveTransferFluxJet, ContinuousMap.coe_mk, huz, neg_smul, inner_neg_left,
      Complex.neg_re]
    ring
  have hj : 0 ≤ (j : ℝ) + 1 / 2 := by positivity
  rw [add_sub_right_comm, he, hw]
  simpa only [abs_of_nonneg hj, joinedConeLocalCost] using h

/-- Proposition 5.7, (5.40): order-zero smooth-core data furnish precisely the almost-everywhere
 chart cancellation premise of the principal identification. -/
theorem ae_joinedConeRemainder_le_at {ι : Type*} (I : Finset ι) {N j : ℕ} {ε R Δ Q r : ℝ}
    (A D W : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (w load : OuterTorus → ι → L²) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (hr : joinedConeLocalCost ε j N R Δ Q ≤ r)
    (hchart : ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      ∃ (X M K M₁ G : End) (F₀ : Op) (P V : AngularIndex N → Op) (z f : S),
        (∀ z', D i θ (jw z') = jw ((X * M₁ * X) z')) ∧
        (∀ z', F₀ (jw z') = jw (G z')) ∧
        WaveGainAt 0 0 (Δ * ε ^ (7 / 8 : ℝ))
          (waveTestCommutator X M K 0 - X * M₁ * X - G) ∧
        ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
          (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ R * ε ^ (7 / 8 : ℝ) ∧
        JoinedConeProjectedBound P V (joinedConeFormCost N Q ε) ∧
        W i θ = (∑ k : AngularIndex N, V k) ∧
        (∀ a b, ⟪jw (X a), jw b⟫_ℂ = ⟪jw a, jw (X b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (M a), jw b⟫_ℂ = ⟪jw a, jw (M b)⟫_ℂ) ∧
        (∀ a b, ⟪jw (K a), jw b⟫_ℂ = ⟪jw a, jw (K b)⟫_ℂ) ∧
        Commute X K ∧ M (K (X f + Complex.I • z)) = 0 ∧
        w θ i = jw z ∧ u i θ = jw z ∧ A i θ (jw z) = jw ((X * M * X) z) ∧
        load θ i = v i θ - (1 / 4 : ℂ) • jw (K f)) :
    ∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I,
      |(⟪load θ i, A i θ (w θ i)⟫_ℂ).re +
        ((j : ℝ) + 1 / 2) * (⟪W i θ (w θ i), w θ i⟫_ℂ).re -
        joinedWaveTransferFluxJet A D u v i θ / 2| ≤ r * ‖w θ i‖ ^ 2 := by
  filter_upwards [hchart] with θ hθ i hi
  obtain ⟨X, M, K, M₁, G, F₀, P, V, z, f, hD, hG, hg, hF, hP, hW, hX, hM, hK, hXK,
    hf, hw, huz, hAz, hl⟩ := hθ i hi
  exact (abs_re_inner_joinedConeRemainder_local_le_at A D W u v i θ (w θ i) (load θ i)
    X M K M₁ G F₀ P V z f hε hΔ hD hG hg hF hP hW hX hM hK hXK hf hw huz hAz hl).trans
    (mul_le_mul_of_nonneg_right hr (sq_nonneg _))

end LocalizedCut

section Coefficients

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ

private theorem joinedCore_weight_eq (s : ℤ) (ξ : Space) :
    sobolevWeight s ξ = japaneseBracket ξ ^ (s : ℝ) := by
  rw [sobolevWeight, japaneseBracket, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_intCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]

private theorem joinedCore_norm_eq (s : ℤ) (v : S) :
    schwartzWaveSeminorm s v = lpNorm (fun ξ ↦ japaneseBracket ξ ^ (s : ℝ) • 𝓕 v ξ) 2 volume := by
  rw [schwartzWaveSeminorm_apply, schwartzSobolevNorm_eq_fourier_eLpNorm]
  rw [← toReal_eLpNorm, SchwartzMap.toLp_fourier_eq]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [(𝓕 v : S).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with ξ hξ
  change Real.sqrt ((1 + ‖ξ‖ ^ 2) ^ s) • ((𝓕 v : S).toLp 2 volume) ξ = _
  rw [hξ, ← joinedCore_weight_eq]
  rfl

/-- A coefficient represented by Fourier shifts of finite weighted mass
acts at every order in the fixed interval `[-n,n]`. The shift measure may
be supported on a line for a radial slab cutoff. -/
theorem waveGainOn_smulLeftCLM_of_shift {a c : Space → ℂ} {μ : Measure Space} (n : ℕ)
    (hc : Measurable c)
    (hm : Integrable (fun z ↦ ‖c z‖ * (2 * japaneseBracket z) ^ (n : ℝ)) μ)
    (hrep : ∀ (v : S) ξ, 𝓕 (CM a v) ξ = ∫ z, c z * 𝓕 v (ξ - z) ∂μ) :
    WaveGainOn (-(n : ℤ)) n 0 (∫ z, ‖c z‖ * (2 * japaneseBracket z) ^ (n : ℝ) ∂μ)
      (CM a).toLinearMap := by
  intro s hl hu v
  rw [add_zero, joinedCore_norm_eq, joinedCore_norm_eq]
  have horder : |(s : ℝ)| ≤ (n : ℝ) := abs_le.mpr
    ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hle (z : Space) : ‖c z‖ * (2 * japaneseBracket z) ^ |(s : ℝ)| ≤
      ‖c z‖ * (2 * japaneseBracket z) ^ (n : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le _ horder
    linarith only [one_le_japaneseBracket z]
  have h₀ (z : Space) : 0 ≤ ‖c z‖ * (2 * japaneseBracket z) ^ |(s : ℝ)| :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)
  have hs : Integrable (fun z ↦ ‖c z‖ * (2 * japaneseBracket z) ^ |(s : ℝ)|) μ := by
    refine hm.mono' (hc.norm.mul ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).pow_const _)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (h₀ z)]
    exact hle z
  have hv := (schwartzWeightedFourier s v).memLp 2 (by norm_num)
  change MemLp (fun ξ ↦ schwartzWeightedFourier s v ξ) 2 volume at hv
  simp_rw [schwartzWeightedFourier_apply, joinedCore_weight_eq] at hv
  have hh := (memLp_weylShiftIntegral (μ := μ) (q := fun z _ ↦ c z) (A := fun z ↦ ‖c z‖)
    (s : ℝ) 0 (hc.comp measurable_fst) (.of_forall fun _ _ ↦ by rw [Real.rpow_zero, mul_one])
    (by simpa only [sub_zero, abs_zero, add_zero] using hs) hv).2.2
  refine (show _ ≤ (∫ z, ‖c z‖ * (2 * japaneseBracket z) ^ |(s : ℝ)| ∂μ) * _ from ?_).trans
    (mul_le_mul_of_nonneg_right (integral_mono hs hm hle) lpNorm_nonneg)
  change lpNorm (fun ξ ↦ japaneseBracket ξ ^ (s : ℝ) • 𝓕 (CM a v) ξ) 2 volume ≤ _
  simpa only [sub_zero, abs_zero, add_zero, weylShiftIntegral, hrep] using hh

private theorem integrable_joinedCore_bracket_moment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] (c : 𝓢(E, ℂ)) (n : ℕ) :
    Integrable (fun ξ ↦ ‖c ξ‖ * (2 * japaneseBracket ξ) ^ (n : ℝ)) μ := by
  have h := ((c.integrable (μ := μ)).norm.add (c.integrable_pow_mul μ n)).const_mul (4 ^ n : ℝ)
  refine h.mono' (c.continuous.measurable.norm.mul
    ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).pow_const _)).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  have hb : japaneseBracket ξ ≤ 2 * max 1 ‖ξ‖ := by
    have hp := japaneseBracket_add_le (0 : E) ξ
    rw [zero_add, show japaneseBracket (0 : E) = 1 by simp [japaneseBracket]] at hp
    linarith only [hp, le_max_left 1 ‖ξ‖, le_max_right 1 ‖ξ‖]
  have hbr : 0 ≤ 2 * japaneseBracket ξ := by positivity [japaneseBracket_pos ξ]
  rw [Real.rpow_natCast, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hbr _))]
  calc
    _ ≤ ‖c ξ‖ * (2 * (2 * max 1 ‖ξ‖)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbr (mul_le_mul_of_nonneg_left hb (by norm_num)) n)
        (norm_nonneg _)
    _ = (4 : ℝ) ^ n * (max 1 ‖ξ‖ ^ n * ‖c ξ‖) := by
      rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_pow]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hx : ‖ξ‖ ≤ 1
      · rw [max_eq_left hx, one_pow, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [max_eq_right (le_of_not_ge hx)]
        exact le_add_of_nonneg_left (norm_nonneg _)

/-- Lemma 5.5: a compact smooth chart coefficient has the required finite order-zero gains, with a
constant given by its weighted Fourier moment. -/
theorem exists_waveGainOn_smulLeftCLM_of_hasCompactSupport (n : ℕ) {a : Space → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B (CM a).toLinearMap := by
  let f := hs.toSchwartzMap ha
  let c : S := 𝓕 f
  refine ⟨_, integral_nonneg (fun z ↦ mul_nonneg (norm_nonneg (c z))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)),
    waveGainOn_smulLeftCLM_of_shift n c.continuous.measurable
      (integrable_joinedCore_bracket_moment (μ := volume) c n) (fun v ξ ↦ ?_)⟩
  rw [SchwartzMap.fourier_coe]
  have he : (CM a v : Space → ℂ) = fun x ↦ f x * v x :=
    funext fun x ↦ SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth v x
  rw [he, fourier_schwartz_mul_eq_complexConvolution, complexConvolution,
    ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]

private theorem fourier_joinedCore_lift_shift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (f : 𝓢(H, ℂ)) (v : S) (P : Space →L[ℝ] H) (L : H →L[ℝ] Space)
    (hPL : ∀ x t, inner ℝ x (L t) = inner ℝ t (P x)) (ξ : Space) :
    𝓕 (CM (fun x ↦ f (P x)) v) ξ = ∫ t : H, (𝓕 f) t * 𝓕 v (ξ - L t) := by
  let c : 𝓢(H, ℂ) := 𝓕 f
  let E (x : Space) (t : H) := Complex.exp (↑(-2 * Real.pi * inner ℝ x (ξ - L t)) * Complex.I)
  have hf : (fun x ↦ f (P x)).HasTemperateGrowth :=
    f.hasTemperateGrowth.comp P.hasTemperateGrowth
  have hE : Continuous (Function.uncurry E) := by
    dsimp [E, Function.uncurry]
    fun_prop
  have hnorm (x : Space) (t : H) : ‖E x t‖ = 1 := by
    dsimp only [E]
    rw [Complex.norm_exp]
    simp
  have hint : Integrable (Function.uncurry fun x t ↦ c t * (E x t * v x))
      ((volume : Measure Space).prod (volume : Measure H)) := by
    refine (v.integrable.norm.mul_prod c.integrable.norm).mono' ?_ (.of_forall fun z ↦ ?_)
    · exact ((c.continuous.comp continuous_snd).mul (hE.mul (v.continuous.comp continuous_fst))).aestronglyMeasurable
    · rcases z with ⟨x,t⟩
      simp only [Function.uncurry, norm_mul, hnorm, one_mul, mul_comm]
      exact le_rfl
  calc
    _ = ∫ x : Space, ∫ t : H, c t * (E x t * v x) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        dsimp only
        rw [SchwartzMap.smulLeftCLM_apply_apply hf]
        have hfinv : f (P x) = (𝓕⁻ (c : H → ℂ)) (P x) := by
          rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
        rw [hfinv, Real.fourierInv_eq']
        simp only [smul_eq_mul]
        rw [← integral_mul_const, ← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun t ↦ by
          have he : E x t = Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) *
              Complex.exp (↑(2 * Real.pi * inner ℝ t (P x)) * Complex.I) := by
            dsimp only [E]
            rw [← Complex.exp_add, inner_sub_right, hPL]
            push_cast
            congr 1
            ring
          dsimp only
          rw [he]
          ring
    _ = ∫ t : H, ∫ x : Space, c t * (E x t * v x) := integral_integral_swap hint
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun t ↦ by
        dsimp only
        rw [integral_const_mul]
        have hv : (𝓕 v) (ξ - L t) = ∫ x : Space, E x t * v x := by
          rw [SchwartzMap.fourier_coe, Real.fourier_eq']; rfl
        rw [hv]

/-- Finite-order multiplication bounds for a smooth compact coefficient
lifted by an orthogonal coordinate projection. The coefficient is compact
only in the selected coordinates. -/
theorem exists_waveGainOn_smulLeftCLM_comp_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (n : ℕ) (P : Space →L[ℝ] H) (L : H →L[ℝ] Space)
    (hPL : ∀ x t, inner ℝ x (L t) = inner ℝ t (P x)) (hL₀ : ∀ t, P (L t) = t)
    {a : H → ℂ} (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B (CM (a ∘ P)).toLinearMap := by
  let f := hs.toSchwartzMap ha
  let F : 𝓢(H, ℂ) := 𝓕 f
  let c (z : Space) := F (P z)
  let μ := Measure.map L (volume : Measure H)
  have hL := L.continuous.measurable
  have hc : Continuous c := F.continuous.comp P.continuous
  have hLn (t : H) : ‖L t‖ = ‖t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [← real_inner_self_eq_norm_sq, hPL, hL₀, real_inner_self_eq_norm_sq]
  have hm : Integrable (fun z ↦ ‖c z‖ * (2 * japaneseBracket z) ^ (n : ℝ)) μ := by
    apply (integrable_map_measure ((hc.norm.mul
      ((lipschitzWith_japaneseBracket.continuous.const_mul 2).rpow_const (fun _ ↦ Or.inr (by positivity)))).aestronglyMeasurable)
      hL.aemeasurable).2
    change Integrable (fun t : H ↦ ‖c (L t)‖ * (2 * japaneseBracket (L t)) ^ (n : ℝ)) volume
    simpa only [c, hL₀, japaneseBracket, hLn] using
      integrable_joinedCore_bracket_moment (μ := volume) F n
  refine ⟨_, integral_nonneg (fun z ↦ mul_nonneg (norm_nonneg (c z))
    (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)),
    waveGainOn_smulLeftCLM_of_shift n hc.measurable hm (fun v ξ ↦ ?_)⟩
  have hmeas : Continuous (fun z : Space ↦ c z * 𝓕 v (ξ - z)) :=
    hc.mul ((𝓕 v : S).continuous.comp (continuous_const.sub continuous_id))
  rw [integral_map hL.aemeasurable hmeas.aestronglyMeasurable]
  simp only [c, hL₀]
  exact fourier_joinedCore_lift_shift f v P L hPL ξ

/-- Lemma 5.5: a smooth compactly supported one-dimensional cutoff gives finite gains on the full
slab, without any compactness in the two transverse coordinates. -/
theorem exists_waveGainOn_radial_cutoff (n : ℕ) {ζ : ℝ → ℂ}
    (hζ : ContDiff ℝ ∞ ζ) (hs : HasCompactSupport ζ) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B (CM (fun x : Space ↦ ζ (x 0))).toLinearMap := by
  let u : Space := EuclideanSpace.single 0 (1 : ℝ)
  let P : Space →L[ℝ] ℝ := innerSL ℝ u
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hp (x : Space) : P x = x 0 := by simp [P, u, EuclideanSpace.inner_single_left]
  have hl (t : ℝ) : L t = t • u := rfl
  exact (show (fun x : Space ↦ ζ (x 0)) = ζ ∘ P by funext x; rw [Function.comp_apply, hp]) ▸
    exists_waveGainOn_smulLeftCLM_comp_projection n P L
      (fun x t ↦ by rw [hl, real_inner_smul_right, ← real_inner_comm x u]; simp [P, RCLike.inner_apply, mul_comm])
      (fun t ↦ by rw [hp, hl]; simp [u, PiLp.smul_apply]) hζ hs

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem hasCompactSupport_joinedCore_of_zero {a : Plane → ℂ} (r : ℝ)
    (ha : ∀ z, r ≤ ‖z‖ → a z = 0) : HasCompactSupport a := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
  intro z hz
  by_contra hn
  apply hz
  exact ha z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hn))

/-- Lemma 5.5: the product of the angular and slab tapers has finite gains in the spatial
coordinates, with no transverse support assumption on the slab factor. -/
theorem exists_waveGainOn_joinedChartCutoff (n : ℕ) (P : Space →L[ℝ] Plane)
    (hP : ∀ t, P (P.adjoint t) = t) {χ : Plane → ℝ} {ζ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B
      (CM (fun x : Space ↦ (↑(χ (P x) * ζ (x 0)) : ℂ))).toLinearMap := by
  let Y := Complex.ofReal ∘ χ ∘ P
  let Z := fun x : Space ↦ (↑(ζ (x 0)) : ℂ)
  have hχ' : ContDiff ℝ ∞ (Complex.ofReal ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
  have hζ' : ContDiff ℝ ∞ (Complex.ofReal ∘ ζ) := Complex.ofRealCLM.contDiff.comp hζ
  have hsχ := hχc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hsζ := hζc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨b, hb, hY⟩ := exists_waveGainOn_smulLeftCLM_comp_projection n P P.adjoint
    (fun x t ↦ (P.adjoint_inner_right x t).trans (real_inner_comm _ _)) hP hχ' hsχ
  obtain ⟨c, hc, hZ⟩ := exists_waveGainOn_radial_cutoff n hζ' hsζ
  have hYt : Y.HasTemperateGrowth := ((hsχ.toSchwartzMap hχ').hasTemperateGrowth).comp P.hasTemperateGrowth
  have hZt : Z.HasTemperateGrowth := by
    let u : Space := EuclideanSpace.single 0 (1 : ℝ)
    have he : Z = (Complex.ofReal ∘ ζ) ∘ innerSL ℝ u := by
      funext x
      simp [Z, u, EuclideanSpace.inner_single_left]
    rw [he]
    exact ((hsζ.toSchwartzMap hζ').hasTemperateGrowth).comp (innerSL ℝ u).hasTemperateGrowth
  have hprod : (CM (fun x : Space ↦ (↑(χ (P x) * ζ (x 0)) : ℂ))).toLinearMap =
      (CM Y).toLinearMap * (CM Z).toLinearMap := by
    apply LinearMap.ext
    intro v
    change CM _ v = CM Y (CM Z v)
    rw [SchwartzMap.smulLeftCLM_smulLeftCLM_apply hYt hZt]
    have he : (fun x : Space ↦ (↑(χ (P x) * ζ (x 0)) : ℂ)) = Y * Z :=
      funext fun x ↦ Complex.ofReal_mul _ _
    rw [he]
  rw [hprod]
  exact ⟨b * c, mul_nonneg hb hc, fun s hl hu => (hY s hl hu).comp_zero (hZ s hl hu) hb⟩

private theorem hasTemperateGrowth_joinedCore_chartCutoff (P : Space →L[ℝ] Plane)
    {χ : Plane → ℝ} {ζ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    (fun x : Space ↦ (↑(χ (P x) * ζ (x 0)) : ℂ)).HasTemperateGrowth := by
  let u : Space := EuclideanSpace.single 0 (1 : ℝ)
  let P₀ : Space →L[ℝ] ℝ := innerSL ℝ u
  have hp (x : Space) : P₀ x = x 0 := by simp [P₀, u, EuclideanSpace.inner_single_left]
  have hY := (Complex.hasTemperateGrowth_ofReal.comp (hχc.toSchwartzMap hχ).hasTemperateGrowth).comp
    P.hasTemperateGrowth
  have hZ := (Complex.hasTemperateGrowth_ofReal.comp (hζc.toSchwartzMap hζ).hasTemperateGrowth).comp
    P₀.hasTemperateGrowth
  have he : (fun x : Space ↦ (↑(χ (P x) * ζ (x 0)) : ℂ)) =
      (Complex.ofReal ∘ χ ∘ P) * (Complex.ofReal ∘ ζ ∘ P₀) := by
    funext x
    simpa only [Pi.mul_apply, Function.comp_apply, hp] using Complex.ofReal_mul (χ (P x)) (ζ (x 0))
  rw [he]
  exact hY.mul hZ

/-- Lemma 5.5: commuting the radial momentum with the physical product cutoff retains finite
order-zero gains, because only the slab factor is differentiated. -/
theorem exists_waveGainOn_joinedChartCutoff_radial_commutator (n : ℕ)
    (P : Space →L[ℝ] Plane) (x : Space) (hx : P x = 0) (hP : ∀ t, P (P.adjoint t) = t)
    {χ : Plane → ℝ} {ζ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let C := (CM (fun y : Space ↦ (↑(χ (P y) * ζ (y 0)) : ℂ))).toLinearMap
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B (X * C - C * X) := by
  intro X C
  let a := fun y : Space ↦ (↑(χ (P y) * ζ (y 0)) : ℂ)
  let b := fun y : Space ↦ (↑(χ (P y) * deriv ζ (y 0)) : ℂ)
  let d : ℂ := -Complex.I * ↑(x 0)
  have hζ' : ContDiff ℝ ∞ (deriv ζ) := ContDiff.deriv' (by simpa using hζ)
  have ha := hasTemperateGrowth_joinedCore_chartCutoff P hχ hχc hζ hζc
  have hb := hasTemperateGrowth_joinedCore_chartCutoff P hχ hχc hζ' hζc.deriv
  have he : X * C - C * X = d • (CM b).toLinearMap := by
    apply LinearMap.ext
    intro v
    ext y
    change (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x) (CM a v) -
      CM a (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x) v)) y = (d • CM b v) y
    rw [sub_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ha,
      SchwartzMap.smulLeftCLM_apply_apply hb, smul_eq_mul, smul_eq_mul,
      waveMomentumSymbol_apply_eq_shiftMomentumDerivation,
      waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply,
      shift_momentum_derivation_apply]
    change -Complex.I * fderiv ℝ (CM a v : Space → ℂ) y x - a y * (-Complex.I * fderiv ℝ (v : Space → ℂ) y x) =
      d * (b y * v y)
    have hav : (CM a v : Space → ℂ) = a * (v : Space → ℂ) :=
      funext fun z ↦ SchwartzMap.smulLeftCLM_apply_apply ha v z
    rw [hav, fderiv_mul ((ha.1.differentiable (by simp)) y) v.differentiableAt]
    have hd : fderiv ℝ a y x = (↑(x 0) : ℂ) * b y := by
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • x) x 0 := by
        simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const x).const_add y)
      apply ((ha.1.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
        (by simp : y = y + (0 : ℝ) • x)).unique
      have harg : HasDerivAt (fun t : ℝ ↦ y 0 + t * x 0) (x 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (x 0)).const_add (y 0))
      have hval : HasDerivAt ζ (deriv ζ (y 0)) ((fun t : ℝ ↦ y 0 + t * x 0) 0) := by
        simpa using (hζ.differentiable (by simp) (y 0)).hasDerivAt
      have hval' := ((hval.scomp 0 harg).const_mul (χ (P y))).ofReal_comp
      have harg' : (fun t : ℝ ↦ a (y + t • x)) =
          fun t : ℝ ↦ (↑(χ (P y) * ζ (y 0 + t * x 0)) : ℂ) := by
        funext t
        simp [a, map_add, map_smul, hx, PiLp.add_apply, PiLp.smul_apply]
      change HasDerivAt (fun t : ℝ ↦ a (y + t • x)) _ 0
      rw [harg']
      simpa only [Function.comp_apply, b, smul_eq_mul, Complex.ofReal_mul,
        mul_left_comm (χ (P y)) (x 0)] using hval'
    change -Complex.I * (a y * fderiv ℝ (v : Space → ℂ) y x + v y * fderiv ℝ a y x) -
      a y * (-Complex.I * fderiv ℝ (v : Space → ℂ) y x) = d * (b y * v y)
    rw [hd]
    dsimp only [d]
    ring
  rw [he]
  obtain ⟨B, hB, hh⟩ := exists_waveGainOn_joinedChartCutoff n P hP hχ hχc hζ' hζc.deriv
  exact ⟨‖d‖ * B, mul_nonneg (norm_nonneg _) hB, fun s hl hu => (hh s hl hu).smul d⟩

/-- Lemma 5.5, step 4 of the proof: the actual enlarged angular taper has finite-order gains when
lifted to the spatial chart. -/
theorem exists_waveGainOn_chartMetricCutoff (n : ℕ) (P : Space →L[ℝ] Plane)
    (hP : ∀ t, P (P.adjoint t) = t) {d : ℝ} (hd : 0 < d) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B
      (CM (Complex.ofReal ∘ chartMetricCutoff d ∘ P)).toLinearMap :=
  exists_waveGainOn_smulLeftCLM_comp_projection n P P.adjoint
    (fun x t ↦ (P.adjoint_inner_right x t).trans (real_inner_comm _ _)) hP
    (Complex.ofRealCLM.contDiff.comp (contDiff_chartMetricCutoff d))
    (hasCompactSupport_joinedCore_of_zero (6 * d) (fun z hz ↦ by
      change (↑(chartMetricCutoff d z) : ℂ) = 0
      rw [chart_metric_cutoff_eq_zero hd hz, Complex.ofReal_zero]))

/-- Lemma 5.5, step 4 of the proof: the actual density-conjugated metric coefficients have finite
order-zero gains. Compact support is used only on the angular plane. -/
theorem exists_waveGainOn_liftedWaveMetricCoefficient (n : ℕ) (P : Space →L[ℝ] Plane)
    (hP : ∀ t, P (P.adjoint t) = t) {R d : ℝ} (hd : 0 < d) (hR : 12 * d ≤ R)
    (term : ChartMetricTerm) :
    ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B
      (CM (liftedWaveMetricCoefficient P R d term)).toLinearMap :=
  exists_waveGainOn_smulLeftCLM_comp_projection n P P.adjoint
    (fun x t ↦ (P.adjoint_inner_right x t).trans (real_inner_comm _ _)) hP
    (Complex.ofRealCLM.contDiff.comp (contDiff_extendedChartMetricCoefficient hd hR term))
    (hasCompactSupport_joinedCore_of_zero (6 * d) (fun z hz ↦ by
      change (↑(extendedChartMetricCoefficient R d term z) : ℂ) = 0
      rw [extended_chart_metric_coefficient_eq_zero hd term hz, Complex.ofReal_zero]))

/-- Lemma 5.5, step 4 of the proof: the single-symbol metric commutator has a common constant on the
orders used in the chart calculation. The metric smallness factor is retained, rather than absorbed
into a fixed-scale existence bound. -/
theorem exists_waveGainOn_liftedWaveMetric_commutator {q : ℤ} (hq : q = -2 ∨ q = 0) :
    ∃ B ≥ (0 : ℝ), ∀ (P : Space →L[ℝ] Plane), ‖P‖ ≤ 1 →
      ∀ {R d : ℝ}, 1 ≤ d → 12 * d ≤ R → ∀ (term : ChartMetricTerm)
      {A : Space → ℂ}, A.HasTemperateGrowth → ∀ {C : ℝ}, 0 ≤ C →
      (∀ j : ℕ, j ≤ 3 → ∀ ξ : Space, ‖iteratedFDeriv ℝ j A ξ‖ ≤
        C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) - (j : ℝ))) →
      let F := (SchwartzMap.fourierMultiplierCLM ℂ A).toLinearMap
      let E := (CM (liftedWaveMetricCoefficient P R d term)).toLinearMap
      WaveGainOn (-5) 5 (1 - q) (B * C * (R ^ 2)⁻¹ * (1 + d) ^ 2) (F * E - E * F) := by
  let I := Finset.Icc (-5 : ℤ) 5
  have hI (s : I) : |(s : ℤ)| ≤ 5 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp s.property
    exact abs_le.mpr ⟨hl, hu⟩
  choose D hD h using fun s : I ↦ exists_schwartzSobolevNorm_waveMetric_commutator_le (hI s) hq
  refine ⟨∑ s ∈ I.attach, D s, Finset.sum_nonneg (fun s _ ↦ hD s), ?_⟩
  intro P hP R d hd hR term A hA C hC horder F E s hl hu
  let t : I := ⟨s, Finset.mem_Icc.mpr ⟨hl, hu⟩⟩
  have hB : D t ≤ ∑ t ∈ I.attach, D t :=
    Finset.single_le_sum (f := D) (fun t _ ↦ hD t) (Finset.mem_attach I t)
  have ht : WaveGainAt s (1 - q) (D t * C * (R ^ 2)⁻¹ * (1 + d) ^ 2) (F * E - E * F) := by
    intro v
    have he : s + (1 - q) = s - q + 1 := by omega
    rw [he, schwartzWaveSeminorm_apply, schwartzWaveSeminorm_apply]
    exact h t P hP hd hR term hA hC horder v
  exact ht.mono le_rfl (by gcongr)

/-- Lemma 5.5, (5.31): each actual tapered incident harmonic coefficient has finite order-zero gains
on the spatial chart. The bound here is for one harmonic at fixed scales. -/
theorem exists_waveGainOn_joinedMiddleHarmonicCoefficient {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N)
      (z : Space → ProfilePoint) (χ : Space → ℝ), ContDiff ℝ ∞ z → ContDiff ℝ ∞ χ →
      HasCompactSupport χ → (∀ y ∈ tsupport χ, z y ∈ interior (profileDomain (1 - δ))) →
      ∀ (l : ℤ) (n : ℕ), ∃ B ≥ 0, WaveGainOn (-(n : ℤ)) n 0 B
        (CM (joinedMiddleHarmonicCoefficient N Λ lam i z χ l)).toLinearMap := by
  obtain ⟨δ, hδ, hjets⟩ := exists_joinedActualWave_incident_harmonic_jets hN hΛ
  refine ⟨δ, hδ, fun lam hlam hlamc hrange i z χ hz hχ hχc hloc l n ↦ ?_⟩
  let a := joinedMiddleHarmonicCoefficient N Λ lam i z χ l
  have hs : tsupport a ⊆ tsupport χ := by
    apply closure_mono
    intro y hy
    change χ y ≠ 0
    intro h
    apply hy
    by_cases hl : l = 0 <;> simp [a, joinedMiddleHarmonicCoefficient, hl, h]
  apply exists_waveGainOn_smulLeftCLM_of_hasCompactSupport n _
    (hχc.of_isClosed_subset (isClosed_tsupport a) hs)
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · by_cases hl : l = 0
    · have he : a = fun _ => (0 : ℂ) := by
        funext x
        simp [a, joinedMiddleHarmonicCoefficient, hl]
      rw [he]
      exact contDiffAt_const
    · have hH := (hjets lam hlam hlamc hrange i).1 l
      have hH' := (hH.contDiffAt (mem_interior_iff_mem_nhds.mp (hloc y hy))).comp y hz.contDiffAt
      have hψ : ContDiff ℝ ∞ (fun y ↦ (↑(χ y * (z y).1 ^ 2) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hχ.mul ((contDiff_fst.comp hz).pow 2))
      let w := (l : ℝ) • waveShiftVector (angularRadial N Λ i)
        (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2
      have he : a = fun y ↦ (↑(χ y * (z y).1 ^ 2) : ℂ) *
          joinedActualWaveIncidentHarmonic N Λ lam i l (z y) * fourierPlaneWave w y := by
        funext y
        simp only [a, joinedMiddleHarmonicCoefficient, hl, ite_false, l2ModulationPhase_waveShiftFrequency]
        rfl
      rw [he]
      exact (hψ.contDiffAt.mul hH').mul (hasTemperateGrowth_fourierPlaneWave w).1.contDiffAt
  · have hcompl : (tsupport χ)ᶜ ∈ nhds y := (isClosed_tsupport χ).isOpen_compl.mem_nhds hy
    exact (show ContDiffAt ℝ ∞ (fun _ : Space ↦ (0 : ℂ)) y from contDiffAt_const).congr_of_eventuallyEq (by
      filter_upwards [hcompl] with x hx
      exact image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hs hx')))

end Coefficients

end NLW
