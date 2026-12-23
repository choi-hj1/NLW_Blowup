module

public import NLW.Radial.JoinedBasicCoercivity

import Mathlib.Tactic.NoncommRing
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Shell wave-test transfer

We construct the bounded momentum sandwich, estimate its real wave pairing
with separate metric and cutoff budgets, and transfer the pairing through
adjoint chart maps and symmetric contractions. The common-domain chart
realization of the physical derivatives is kept separate from these estimates.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm
/-- The planar Schwartz core embedded in spatial complex `L²`. -/
@[expose] noncomputable def shellWaveEmbedding : S →ₗ[ℂ] L² :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap

local notation "j" => shellWaveEmbedding

private theorem wave_spatial_cutoff_gain {X M K C : End} {b a β c k x : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hX : WaveGain p (-1) x X) (hK : WaveGain p (-2) k K) (hC : WaveGain p 0 c C)
    (hM : WaveGain p 2 b M) (hXC : WaveGain p 0 a (X * C - C * X))
    (hKC : WaveGain p (-1) β (K * C - C * K)) :
    WaveGain p 0 (2 * b * c * (a * k + x * β))
      (waveSpatialDifference X (C * M * C) K - C * waveSpatialDifference X M K * C) := by
  rw [wave_spatial_difference_sandwich]
  have he : C * waveSpatialDifference X M K * C +
      (X * C - C * X) * M * K * C + X * C * M * (C * K - K * C) -
      (K * C - C * K) * M * X * C + K * C * M * (X * C - C * X) -
      C * waveSpatialDifference X M K * C =
      (X * C - C * X) * M * K * C - X * C * M * (K * C - C * K) -
      (K * C - C * K) * M * X * C + K * C * M * (X * C - C * X) := by noncomm_ring
  rw [he]
  have h₁ := ((hXC.comp hM ha).comp hK (by positivity)).comp hC (by positivity)
  have h₂ := ((hX.comp hC hx).comp hM (by positivity)).comp hKC (by positivity)
  have h₃ := ((hKC.comp hM hβ).comp hX (by positivity)).comp hC (by positivity)
  have h₄ := ((hK.comp hC hk).comp hM (by positivity)).comp hXC (by positivity)
  convert ((h₁.sub h₂).sub h₃).add h₄ using 1 <;> ring

private theorem wave_temporal_cutoff_gain {X M T C : End} {b a c x : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hCT : Commute C T) (hX : WaveGain p (-1) x X) (hC : WaveGain p 0 c C)
    (hMT : WaveGain p 2 b (M * T - T * M)) (hXC : WaveGain p 0 a (X * C - C * X)) :
    WaveGain p 0 (2 * b * c * a * x)
      (X * (C * M * C * T - T * (C * M * C)) * X -
        C * (X * (M * T - T * M) * X) * C) := by
  rw [wave_temporal_difference_sandwich X M T C hCT]
  have he : C * (X * (M * T - T * M) * X) * C +
      (X * C - C * X) * (M * T - T * M) * X * C -
      X * C * (M * T - T * M) * (X * C - C * X) -
      C * (X * (M * T - T * M) * X) * C =
      (X * C - C * X) * (M * T - T * M) * X * C -
      X * C * (M * T - T * M) * (X * C - C * X) := by noncomm_ring
  rw [he]
  have h₁ := ((hXC.comp hMT ha).comp hX (by positivity)).comp hC (by positivity)
  have h₂ := ((hX.comp hC hx).comp hMT (by positivity)).comp hXC (by positivity)
  have h : WaveGain p 1 (2 * b * c * a * x)
      ((X * C - C * X) * (M * T - T * M) * X * C -
        X * C * (M * T - T * M) * (X * C - C * X)) := by
    convert h₁.sub h₂ using 1 <;> ring
  intro s v
  exact (schwartzWaveSeminorm_mono (by omega) _).trans (h s v)

/-- Lemma 5.5: localization with the actual momentum and Laplacian norm constants, without
normalizing the Fourier convention. -/
theorem wave_gain_shell_chart_transfer {X M K T C E : End} {b a β δ c k x : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hc : 0 ≤ c) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hCT : Commute C T) (hC : WaveGain p 0 c C)
    (hX : WaveGain p (-1) x X) (hK : WaveGain p (-2) k K)
    (hM : WaveGain p 2 b M) (hMT : WaveGain p 2 b (M * T - T * M))
    (hXC : WaveGain p 0 a (X * C - C * X)) (hKC : WaveGain p (-1) β (K * C - C * K))
    (hE : WaveGain p 0 δ (waveSpatialDifference X (C * M * C) E)) :
    WaveGain p 0 (2 * b * c * a * x + (2 * b * c * (a * k + x * β) + δ) / 4)
      (waveTestCommutator X (C * M * C) (K + E) T - C * waveTestCommutator X M K T * C) := by
  have he : waveTestCommutator X (C * M * C) (K + E) T -
      C * waveTestCommutator X M K T * C =
      (X * (C * M * C * T - T * (C * M * C)) * X -
        C * (X * (M * T - T * M) * X) * C) +
      (Complex.I / 4 : ℂ) •
        (waveSpatialDifference X (C * M * C) K -
          C * waveSpatialDifference X M K * C + waveSpatialDifference X (C * M * C) E) := by
    ext v
    simp only [waveTestCommutator, waveSpatialDifference, LinearMap.add_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      map_add, map_sub, map_smul, smul_add, smul_sub]
    abel_nf
  rw [he]
  have ht := wave_temporal_cutoff_gain hb ha hc hx hCT hX hC hMT hXC
  have hz := wave_spatial_cutoff_gain hb ha hβ hc hk hx hX hK hC hM hXC hKC
  have hi : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by rw [norm_div, Complex.norm_I]; norm_num
  convert ht.add ((hz.add hE).smul (Complex.I / 4)) using 1
  rw [hi]
  ring

private theorem wave_gain_shell_metric_term {X M A W : End} {m : ℤ}
    {d dX δ x w : ℝ} (hd : 0 ≤ d) (hdX : 0 ≤ dX) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hm : m ≤ 2) (hXA : Commute X A) (hXW : Commute X W)
    (hX : WaveGain p (-1) x X) (hW : WaveGain p (-m) w W)
    (hA : WaveGain p 0 δ A) (hXM : WaveGain p 2 dX (X * M - M * X))
    (hMA : WaveGain p 3 (d * δ) (M * A - A * M))
    (hMW : WaveGain p (3 - m) (2 * d) (M * W - W * M)) :
    WaveGain p 0 (δ * (dX * w + d * x * (w + 2))) (waveSpatialDifference X M (A * W)) := by
  rw [wave_spatial_difference_metric_term M hXA hXW]
  have h₁ := (hXM.comp hA hdX).comp hW (by positivity)
  have h₂ := (hMA.comp hW (by positivity)).comp hX (by positivity)
  have h₃ := (hA.comp hMW hδ).comp hX (by positivity)
  have h₁' : WaveGain p (2 - m) (dX * δ * w) ((X * M - M * X) * A * W) := by
    simpa only [add_zero, sub_eq_add_neg] using h₁
  have h₂' : WaveGain p (2 - m) (d * δ * w * x) ((M * A - A * M) * W * X) := by
    convert h₂ using 1
    omega
  have h₃' : WaveGain p (2 - m) (δ * (2 * d) * x) (A * (M * W - W * M) * X) := by
    convert h₃ using 1
    omega
  have h : WaveGain p (2 - m) (δ * (dX * w + d * x * (w + 2)))
      ((X * M - M * X) * A * W + (M * A - A * M) * W * X + A * (M * W - W * M) * X) := by
    convert (h₁'.add h₂').add h₃' using 1
    ring
  intro s v
  exact (schwartzWaveSeminorm_mono (by omega) _).trans (h s v)

/-- The spatial metric cost from an expansion into angular monomials of
length at most two. The mixed commutators spend three orders on the
coefficient term and only two on the second-order angular word. -/
theorem wave_gain_shell_metric_sum {ι : Type*} {X M : End} (I : Finset ι)
    (A W : ι → End) (m : ι → ℤ) {d dX δ x w : ℝ}
    (hd : 0 ≤ d) (hdX : 0 ≤ dX) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    (hX : WaveGain p (-1) x X) (hXM : WaveGain p 2 dX (X * M - M * X))
    (hm : ∀ i ∈ I, m i ≤ 2) (hXA : ∀ i ∈ I, Commute X (A i))
    (hXW : ∀ i ∈ I, Commute X (W i)) (hW : ∀ i ∈ I, WaveGain p (-m i) w (W i))
    (hA : ∀ i ∈ I, WaveGain p 0 δ (A i))
    (hMA : ∀ i ∈ I, WaveGain p 3 (d * δ) (M * A i - A i * M))
    (hMW : ∀ i ∈ I, WaveGain p (3 - m i) (2 * d) (M * W i - W i * M)) :
    WaveGain p 0 ((I.card : ℝ) * (δ * (dX * w + d * x * (w + 2))))
      (waveSpatialDifference X M (∑ i ∈ I, A i * W i)) := by
  have he : waveSpatialDifference X M (∑ i ∈ I, A i * W i) =
      ∑ i ∈ I, waveSpatialDifference X M (A i * W i) := by
    simp only [waveSpatialDifference, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [he]
  have h := WaveGain.sum I (fun i => waveSpatialDifference X M (A i * W i))
    (fun _ => δ * (dX * w + d * x * (w + 2))) fun i hi =>
      wave_gain_shell_metric_term hd hdX hδ hw (hm i hi) (hXA i hi) (hXW i hi)
        hX (hW i hi) (hA i hi) hXM (hMA i hi) (hMW i hi)
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

/-- Lemma 5.5: the localized chart wave pairing, with `K + E` the density-coordinate negative
angular Laplacian. The signed gain is tested on the cutoff field; the metric and cutoff budget
measures the uncut input. The bounded sandwich is constructed from the two-order gain. -/
theorem exists_abs_re_inner_localized_wave_le (x : Space)
    {M K T C E : End} {F W P : Op} {b a β δ c k σ r q : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let dX := 2 * Real.pi * ‖x‖
    let budget := 2 * b * c * a * dX + (2 * b * c * (a * k + dX * β) + δ) / 4
    Commute C T → WaveGain p 0 c C → WaveGain p (-2) k K →
    WaveGain p 2 b M → WaveGain p 2 b (M * T - T * M) →
    WaveGain p 0 a (X * C - C * X) → WaveGain p (-1) β (K * C - C * K) →
    WaveGain p 0 δ (waveSpatialDifference X (C * M * C) E) →
    (∀ v, j (waveTestCommutator X M K T v) = F (j v)) →
    ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r →
    (∀ v, ‖⟪P v, v⟫_ℂ‖ ≤ q * ‖v‖ ^ 2) →
    (∀ v w, ⟪j (C v), j w⟫_ℂ = ⟪j v, j (C w)⟫_ℂ) →
    (∀ v w, ⟪j (M v), j w⟫_ℂ = ⟪j v, j (M w)⟫_ℂ) →
    (∀ v w, ⟪j ((K + E) v), j w⟫_ℂ = ⟪j v, j ((K + E) w)⟫_ℂ) →
    (∀ v w, ⟪j (T v), j w⟫_ℂ = -⟪j v, j (T w)⟫_ℂ) →
    Commute X T → Commute X (K + E) →
    ∃ A : Op, ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (c * b * c) ∧
      IsSelfAdjoint A ∧
      (∀ v, A (j v) = j ((X * (C * M * C) * X) v)) ∧
      ∀ f u : S, X f = -Complex.I • u →
        |(⟪j (T u - (1 / 4 : ℂ) • (K + E) f), A (j u)⟫_ℂ).re +
          σ * (⟪W (j (C u)), j (C u)⟫_ℂ).re| ≤
          (r / 2 + |σ| * q) * ‖j (C u)‖ ^ 2 + budget / 2 * ‖j u‖ ^ 2 := by
  dsimp only
  intro hCT hC hK hM hMT hXC hKC hE hFcore hF hP hCs hMs hKs hTs hXT hXK
  let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
  let G := waveTestCommutator X (C * M * C) (K + E) T - C * waveTestCommutator X M K T * C
  let dX := 2 * Real.pi * ‖x‖
  have hdX : 0 ≤ dX := by dsimp [dX]; positivity
  let d := 2 * b * c * a * dX + (2 * b * c * (a * k + dX * β) + δ) / 4
  have hG : WaveGain p 0 d G := wave_gain_shell_chart_transfer hb ha hβ hc hk hdX
    hCT hC (wave_gain_momentum x) hK hM hMT hXC hKC hE
  obtain ⟨R, hR, hRv⟩ := exists_wave_l2_extension G (show 0 ≤ d by dsimp [d]; positivity)
    (fun v => by simpa only [zero_add] using hG 0 v)
  obtain ⟨A, hA, hAv⟩ := exists_waveMomentumSandwich_extension x (by positivity)
    ((hC.comp hM hc).comp hC (mul_nonneg hc hb))
  have hAs : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff'.2
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (inner_localizedWaveMomentumSandwich hCs hMs hAv)).symm
  refine ⟨A, hA, hAs, hAv, fun f u hf => ?_⟩
  have hX (v w : S) : ⟪j (X v), j w⟫_ℂ = ⟪j v, j (X w)⟫_ℂ :=
    inner_wave_realFourierMultiplier (waveMomentumSymbol_hasTemperateGrowth x) v w
  have hCM (v w : S) : ⟪j ((C * M * C) v), j w⟫_ℂ = ⟪j v, j ((C * M * C) w)⟫_ℂ := by
    change ⟪j (C (M (C v))), j w⟫_ℂ = ⟪j v, j (C (M (C w)))⟫_ℂ
    rw [hCs, hMs, hCs]
  have hpair := re_inner_waveTest_eq_commutator j X (C * M * C) (K + E) T
    hX hCM hKs hTs hXT hXK hf
  have hsplit : j (waveTestCommutator X (C * M * C) (K + E) T u) =
      R (j u) + j (C (waveTestCommutator X M K T (C u))) := by
    have he : R (j u) = j (G u) := hRv u
    rw [he]
    change _ = j (_ - _) + _
    rw [map_sub]
    exact (sub_add_cancel _ _).symm
  rw [hsplit, inner_add_left, Complex.add_re, hCs, hFcore] at hpair
  have hrewrite : (⟪j (T u - (1 / 4 : ℂ) • (K + E) f), A (j u)⟫_ℂ).re +
      σ * (⟪W (j (C u)), j (C u)⟫_ℂ).re =
      ((⟪F (j (C u)), j (C u)⟫_ℂ).re / 2 + σ * (⟪W (j (C u)), j (C u)⟫_ℂ).re) +
      (⟪R (j u), j u⟫_ℂ).re / 2 := by
    have he : A (j u) = j ((X * (C * M * C) * X) u) := hAv u
    rw [he]
    linarith only [hpair]
  rw [hrewrite]
  refine (abs_add_le _ _).trans (add_le_add (abs_re_inner_waveCancellation_add_le hF (hP _)) ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (R.le_of_opNorm_le hR _) (norm_nonneg _)

section FiniteTransfer

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Proposition 5.7, (5.40): sum the unaveraged chart tests at the averaged input. The wave load may
have a transfer defect `e` in chart coordinates; its cost uses only the square sum of its local
norms and the boundedness of the test. The estimate does not differentiate the average. -/
theorem abs_re_inner_averaged_waveChartSum_add_le (I : Finset ι)
    (B : ι → H →L[ℂ] L²) (A W : ι → Op) (Pi : H →L[ℂ] H)
    (hPi : ∀ v w, ⟪Pi v, w⟫_ℂ = ⟪v, Pi w⟫_ℂ) (hPin : ‖Pi‖ ≤ 1)
    (L U : H) (v e : ι → L²) {σ k b r d : ℝ}
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hB : ∑ i ∈ I, ‖B i (Pi U)‖ ^ 2 ≤ k * ‖Pi U‖ ^ 2)
    (hA : ∀ i ∈ I, ‖A i‖ ≤ b)
    (hL : ∀ i ∈ I, B i (Pi L) = v i + e i)
    (he : ∑ i ∈ I, ‖e i‖ ^ 2 ≤ d ^ 2)
    (hlocal : ∀ i ∈ I, |(⟪v i, A i (B i (Pi U))⟫_ℂ).re +
      σ * (⟪W i (B i (Pi U)), B i (Pi U)⟫_ℂ).re| ≤ r * ‖B i (Pi U)‖ ^ 2) :
    |(⟪L, Pi (chartOperatorSum I B A (Pi U))⟫_ℂ).re +
      σ * (⟪Pi (chartOperatorSum I B W (Pi U)), U⟫_ℂ).re| ≤
      r * k * ‖U‖ ^ 2 + b * d * (Real.sqrt k * ‖U‖) := by
  have hn : ‖Pi U‖ ≤ ‖U‖ := (Pi.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hPin)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) hk)
  have hcs : ∑ i ∈ I, ‖e i‖ * ‖B i (Pi U)‖ ≤ d * (Real.sqrt k * ‖U‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hk]
    exact (Finset.sum_mul_sq_le_sq_mul_sq I _ _).trans
      (mul_le_mul he hB' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have herr : ∀ i ∈ I, |(⟪e i, A i (B i (Pi U))⟫_ℂ).re| ≤
      b * (‖e i‖ * ‖B i (Pi U)‖) := fun i hi =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((A i).le_of_opNorm_le (hA i hi) _) (norm_nonneg _)).trans_eq
        (by ring)))
  have hre (v w : H) : (⟪v, w⟫_ℂ).re = (⟪w, v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [← hPi L, hPi (chartOperatorSum I B W (Pi U)), hre (Pi L),
    inner_chartOperatorSum, inner_chartOperatorSum]
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, (r * ‖B i (Pi U)‖ ^ 2 + b * (‖e i‖ * ‖B i (Pi U)‖)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hrev : (⟪A i (B i (Pi U)), B i (Pi L)⟫_ℂ).re =
          (⟪B i (Pi L), A i (B i (Pi U))⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      rw [hrev, hL i hi, inner_add_left, Complex.add_re, add_right_comm]
      exact (abs_add_le _ _).trans (add_le_add (hlocal i hi) (herr i hi))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc r k, mul_assoc b d]
      exact add_le_add (mul_le_mul_of_nonneg_left hB' hr) (mul_le_mul_of_nonneg_left hcs hb)

end FiniteTransfer

section Coordinates

local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

private theorem measurePreserving_shellWaveCoordinates :
    MeasurePreserving
      (fun v : Space => (((v 1, v 2) : ℝ × ℝ), v 0)) volume
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact Measure.measurePreserving_swap.comp (h₃.comp (h₂.comp h₁))

/-- The spatial joint chart, in the order `(x,z₁,z₂)`, retaining the radial frequency and using the
physical square-root surface density. The radial input is on the line, as in step 1 of the proof of
Lemma 5.5. -/
noncomputable def l2ShellWaveChart {J : ℝ} (hJ : 0 < J) (y : UnitSphere) :
    Lp ℂ 2 ((physicalSphereArea J).prod (volume : Measure ℝ)) →L[ℂ] L² :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_shellWaveCoordinates).toContinuousLinearMap ∘L
    l2PhysicalFrameChartProd volume hJ y

/-- The zero-extended joint chart representative, including its density.
In particular its weight is independent of the radial coordinate `v 0`. -/
theorem l2ShellWaveChart_coeFn {J : ℝ} (hJ : 0 < J) (y : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod (volume : Measure ℝ))) :
    l2ShellWaveChart hJ y u =ᵐ[volume]
      fun v : Space => (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
        (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
          u (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0) := by
  have h₁ := Lp.coeFn_compMeasurePreserving (l2PhysicalFrameChartProd volume hJ y u)
    measurePreserving_shellWaveCoordinates
  have h₂ := measurePreserving_shellWaveCoordinates.quasiMeasurePreserving.ae_eq_comp
    (l2PhysicalFrameChartProd_coeFn (volume : Measure ℝ) hJ y u)
  exact h₁.trans h₂

/-- The radial relation `Dₓ F = -i U` survives density transfer and angular
zero extension. Only existence of the Schwartz representatives is needed;
there is no chart regularity assumption on the angular zero extension in
the proof of the radial derivative. -/
theorem shellWaveChart_radial_momentum {J : ℝ} (y : UnitSphere)
    {F U : UnitSphere × ℝ → ℂ} {f u : S} {x : Space}
    (hx₀ : x 0 = 1) (hx₁ : x 1 = 0) (hx₂ : x 2 = 0)
    (hD : ∀ w r, HasDerivAt (fun t => F (w, t)) (U (w, r)) r)
    (hf : ∀ v, f v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        F (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0))
    (hu : ∀ v, u v = (frameChartDisk J ×ˢ (univ : Set ℝ)).indicator
      (fun z => (Real.sqrt (frameChartAreaDensity J z.1 : ℝ) : ℂ) *
        U (frameChartDirection y J z.1, z.2)) (((v 1, v 2) : ℝ × ℝ), v 0)) :
    SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x) f = -Complex.I • u := by
  apply SchwartzMap.ext
  intro v
  rw [waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply]
  change -Complex.I * fderiv ℝ (f : Space → ℂ) v x = -Complex.I * u v
  congr 1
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
      simpa only [add_zero] using hD (frameChartDirection y J z) (v 0)
    simpa only [one_smul, Function.comp_apply] using (hbase.scomp 0 hshift).const_mul c
  · have hn (s : ℝ) : (z, s) ∉ frameChartDisk J ×ˢ (univ : Set ℝ) := fun h => hz h.1
    have hv (t : ℝ) : f (v + t • x) = 0 := by
      rw [hf, harg, indicator_of_notMem (hn _)]
    rw [funext hv, hu, indicator_of_notMem (hn _)]
    exact hasDerivAt_const _ _

/-- The joint chart loses no norm except that off the angular chart. -/
theorem norm_l2ShellWaveChart {J : ℝ} (hJ : 0 < J) (y : UnitSphere)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod (volume : Measure ℝ))) :
    ‖l2ShellWaveChart hJ y u‖ =
      (eLpNorm u 2 (((physicalSphereArea J).prod (volume : Measure ℝ)).restrict
        (frameChartUnitHemisphere y ×ˢ univ))).toReal := by
  change ‖Lp.compMeasurePreservingₗᵢ ℂ _ measurePreserving_shellWaveCoordinates
      (l2PhysicalFrameChartProd volume hJ y u)‖ = _
  rw [LinearIsometry.norm_map, norm_l2PhysicalFrameChartProd]

/-- A finite chart cover costs only its squared cutoff overlap. This estimate
applies to the chart input of the averaged test, not just the original field. -/
theorem sum_norm_sq_l2ShellWaveChart_le {ι : Type*} (I : Finset ι) {J : ℝ}
    (hJ : 0 < J) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    {k : ℝ} (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ),
      ∑ i ∈ I, (χ i z) ^ 2 ≤ k)
    (u : Lp ℂ 2 ((physicalSphereArea J).prod (volume : Measure ℝ))) :
    ∑ i ∈ I, ‖l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i) u‖ ^ 2 ≤
      k * ‖u‖ ^ 2 := by
  apply sum_norm_sq_l2ChartMap_le_of_overlap I _ _ χ hχ hχb hk
  intro i _
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, norm_l2ShellWaveChart, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure v Measure.restrict_le_self)

/-- Proposition 5.7, (5.40): finite physical spatial chart assembly of the averaged wave test. The
planar test and the principal gain are pulled back by the same maps. `v` is the chart wave load to
which the local cancellation applies; `e` measures any difference from transferring the averaged
load. A disjoint family can use overlap one. -/
theorem abs_re_inner_averaged_physicalShellWave_add_le {ι : Type*} (I : Finset ι) {J : ℝ}
    (hJ : 0 < J) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    {k : ℝ} (hk₀ : 0 ≤ k) (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ),
      ∑ i ∈ I, (χ i z) ^ 2 ≤ k)
    (A W : ι → Op) (Pi : Shell[J] →L[ℂ] Shell[J])
    (hPi : ∀ v w, ⟪Pi v, w⟫_ℂ = ⟪v, Pi w⟫_ℂ) (hPin : ‖Pi‖ ≤ 1)
    (L U : Shell[J]) (v e : ι → L²) {σ b r d : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) (hA : ∀ i ∈ I, ‖A i‖ ≤ b)
    (he : ∑ i ∈ I, ‖e i‖ ^ 2 ≤ d ^ 2) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    (∀ i ∈ I, B i (Pi L) = v i + e i) →
    (∀ i ∈ I, |(⟪v i, A i (B i (Pi U))⟫_ℂ).re +
      σ * (⟪W i (B i (Pi U)), B i (Pi U)⟫_ℂ).re| ≤ r * ‖B i (Pi U)‖ ^ 2) →
    |(⟪L, Pi (chartOperatorSum I B A (Pi U))⟫_ℂ).re +
      σ * (⟪Pi (chartOperatorSum I B W (Pi U)), U⟫_ℂ).re| ≤
      r * k * ‖U‖ ^ 2 + b * d * (Real.sqrt k * ‖U‖) := by
  dsimp only
  intro hL hlocal
  exact abs_re_inner_averaged_waveChartSum_add_le I _ A W Pi hPi hPin L U v e
    hk₀ hb hr hd (sum_norm_sq_l2ShellWaveChart_le I hJ y χ hχ hχb hk (Pi U)) hA hL he hlocal

end Coordinates

end NLW
