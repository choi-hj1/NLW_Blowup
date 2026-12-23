module

public import NLW.Radial.JoinedPhaseWaveTest
public import NLW.Radial.JoinedShellWaveGain

import NLW.Angular.CircleDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! # Phase flux in the joined wave test

The spatial commutator estimate in Section 5.3 can be taken at a fixed phase, but the *uncorrected*
wave pairing cannot. Its temporal integration by parts leaves a phase flux on each fibre. This file
isolates that flux and its removal by signed integration. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace ContDiff BigOperators

namespace NLW

section PhaseFlux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Section 5.3, Lemma 5.5: differentiation along the phase flow. The commutator term is the
negative coefficient derivative. The other term is a flux and must not be dropped at a single phase.
-/
theorem hasDerivAt_joinedWavePhaseFlux {A : ℝ → H →L[ℂ] H} {u : ℝ → H}
    {t : ℝ} {B : H →L[ℂ] H} {v : H}
    (hA : HasDerivAt A B t) (hu : HasDerivAt u v t)
    (hs : ∀ a b : H, ⟪A t a, b⟫_ℂ = ⟪a, A t b⟫_ℂ) :
    HasDerivAt (fun s => (⟪u s, A s (u s)⟫_ℂ).re)
      (2 * (⟪v, A t (u t)⟫_ℂ).re + (⟪u t, B (u t)⟫_ℂ).re) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have hAr := R.hasFDerivAt.comp_hasDerivAt t hA
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ (hAr.clm_apply hu))
  change HasDerivAt _ ((⟪u t, B (u t) + A t v⟫_ℂ + ⟪v, A t (u t)⟫_ℂ).re) t at h
  have hre : (⟪A t (u t), v⟫_ℂ).re = (⟪v, A t (u t)⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [inner_add_right, ← hs, Complex.add_re, Complex.add_re, hre] at h
  exact h.congr_deriv (by ring)

/-- Section 5.3, Lemma 5.5: the fibre identity with the phase flux retained. `D` is the spatial
realization of the negative phase derivative of the sandwich. The purely spatial part uses the
existing chart identity with zero phase generator. -/
theorem re_inner_joinedFibreWave_sub_phaseFlux
    {V : Type*} [AddCommGroup V] [Module ℂ V] (j : V →ₗ[ℂ] H)
    (X M K : Module.End ℂ V)
    (hX : ∀ a b, ⟪j (X a), j b⟫_ℂ = ⟪j a, j (X b)⟫_ℂ)
    (hM : ∀ a b, ⟪j (M a), j b⟫_ℂ = ⟪j a, j (M b)⟫_ℂ)
    (hK : ∀ a b, ⟪j (K a), j b⟫_ℂ = ⟪j a, j (K b)⟫_ℂ)
    (hXK : Commute X K) {f u : V} (hf : X f = -Complex.I • u)
    {A : ℝ → H →L[ℂ] H} {w : ℝ → H} {t : ℝ} {B : H →L[ℂ] H} {v : H}
    (hA : HasDerivAt A B t) (hw : HasDerivAt w v t)
    (hs : ∀ a b : H, ⟪A t a, b⟫_ℂ = ⟪a, A t b⟫_ℂ)
    (hwu : w t = j u) (hAu : A t (j u) = j ((X * M * X) u)) :
    2 * (⟪v - (1 / 4 : ℂ) • j (K f), A t (j u)⟫_ℂ).re -
      deriv (fun s => (⟪w s, A s (w s)⟫_ℂ).re) t =
      (⟪j (waveTestCommutator X M K 0 u) - B (j u), j u⟫_ℂ).re := by
  have hz : Commute X (0 : Module.End ℂ V) := Commute.zero_right X
  have hsp := re_inner_waveTest_eq_commutator j X M K 0 hX hM hK
    (fun a b => by simp) hz hXK hf
  have hd := (hasDerivAt_joinedWavePhaseFlux hA hw hs).deriv
  rw [hwu] at hd
  have hre : (⟪j u, B (j u)⟫_ℂ).re = (⟪B (j u), j u⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) _ _
  rw [hd, inner_sub_left, Complex.sub_re, inner_sub_left, Complex.sub_re, hre, hAu]
  simp only [LinearMap.zero_apply, zero_sub, map_neg, map_smul, inner_neg_left,
    Complex.neg_re] at hsp
  linarith only [hsp]

local notation "S" => SchwartzMap Space ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "j" => shellWaveEmbedding

/-- Section 5.3, Lemma 5.5: corrected estimate on a single chart. The bounded realization `F`
includes the spatial, metric and cutoff commutators and the negative phase derivative of the test.
No skew-adjointness of the phase derivative on the spatial fibre is used. -/
theorem abs_re_inner_joinedFibreWave_sub_phaseFlux_le
    (X M K : Module.End ℂ S)
    (hX : ∀ a b, ⟪j (X a), j b⟫_ℂ = ⟪j a, j (X b)⟫_ℂ)
    (hM : ∀ a b, ⟪j (M a), j b⟫_ℂ = ⟪j a, j (M b)⟫_ℂ)
    (hK : ∀ a b, ⟪j (K a), j b⟫_ℂ = ⟪j a, j (K b)⟫_ℂ)
    (hXK : Commute X K) {f u : S} (hf : X f = -Complex.I • u)
    {A : ℝ → Op} {w : ℝ → L²} {t : ℝ} {B : Op} {v : L²}
    (hA : HasDerivAt A B t) (hw : HasDerivAt w v t)
    (hs : ∀ a b : L², ⟪A t a, b⟫_ℂ = ⟪a, A t b⟫_ℂ)
    (hwu : w t = j u) (hAu : A t (j u) = j ((X * M * X) u))
    {F W P : Op} {σ r q : ℝ}
    (hcore : ∀ z : S, F (j z) = j (waveTestCommutator X M K 0 z) - B (j z))
    (hF : ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r)
    (hP : ‖⟪P (j u), j u⟫_ℂ‖ ≤ q * ‖j u‖ ^ 2) :
    |(⟪v - (1 / 4 : ℂ) • j (K f), A t (j u)⟫_ℂ).re + σ * (⟪W (j u), j u⟫_ℂ).re -
      deriv (fun s => (⟪w s, A s (w s)⟫_ℂ).re) t / 2| ≤
      (r / 2 + |σ| * q) * ‖j u‖ ^ 2 := by
  have he := re_inner_joinedFibreWave_sub_phaseFlux j X M K hX hM hK hXK hf hA hw hs hwu hAu
  rw [← hcore u] at he
  convert abs_re_inner_waveCancellation_add_le hF hP using 2
  linarith only [he]

end PhaseFlux

section PhysicalTransfer

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

/-- Section 5.3, Lemma 5.5: assemble the corrected chart estimates on sphere times shell. A finite
square partition has overlap one. The fluxes are summed with their signs, before taking the absolute
value. The chart load defects are measured relative to the original input. -/
theorem abs_re_inner_averaged_physicalShellWave_sub_phaseFlux_le {ι : Type*}
    (I : Finset ι) {J : ℝ} (hJ : 0 < J) (y : ι → UnitSphere)
    (χ : ι → UnitSphere × ℝ → ℝ) (hχ : ∀ i, Measurable (χ i))
    (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A W : ι → L² →L[ℂ] L²) (Pi : Shell[J] →L[ℂ] Shell[J])
    (hPi : ∀ v w, ⟪Pi v, w⟫_ℂ = ⟪v, Pi w⟫_ℂ) (hPin : ‖Pi‖ ≤ 1)
    (L U : Shell[J]) (v e : ι → L²) (dFlux : ι → ℝ) {σ b r d : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hd : 0 ≤ d) (hA : ∀ i ∈ I, ‖A i‖ ≤ b)
    (he : ∑ i ∈ I, ‖e i‖ ^ 2 ≤ d ^ 2 * ‖U‖ ^ 2) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    (∀ i ∈ I, B i (Pi L) = v i + e i) →
    (∀ i ∈ I, |(⟪v i, A i (B i (Pi U))⟫_ℂ).re +
        σ * (⟪W i (B i (Pi U)), B i (Pi U)⟫_ℂ).re - dFlux i / 2| ≤
      r * ‖B i (Pi U)‖ ^ 2) →
    |(⟪L, Pi (chartOperatorSum I B A (Pi U))⟫_ℂ).re +
      σ * (⟪Pi (chartOperatorSum I B W (Pi U)), U⟫_ℂ).re - (∑ i ∈ I, dFlux i) / 2| ≤
      (r + b * d) * ‖U‖ ^ 2 := by
  dsimp only
  intro hL hlocal
  let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
  have hn : ‖Pi U‖ ≤ ‖U‖ := (Pi.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hPin)
  have hB : ∑ i ∈ I, ‖B i (Pi U)‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    simpa only [one_mul] using (sum_norm_sq_l2ShellWaveChart_le I hJ y χ hχ hχb hk (Pi U)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) zero_le_one)
  have hcs : ∑ i ∈ I, ‖e i‖ * ‖B i (Pi U)‖ ≤ d * ‖U‖ ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, pow_two (‖U‖ ^ 2), ← mul_assoc]
    exact (Finset.sum_mul_sq_le_sq_mul_sq I _ _).trans
      (mul_le_mul he hB (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have herr (i) (hi : i ∈ I) : |(⟪e i, A i (B i (Pi U))⟫_ℂ).re| ≤
      b * (‖e i‖ * ‖B i (Pi U)‖) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((A i).le_of_opNorm_le (hA i hi) _) (norm_nonneg _)).trans_eq
        (by ring)))
  have hre (a w : Shell[J]) : (⟪a, w⟫_ℂ).re = (⟪w, a⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  change |(⟪L, Pi (chartOperatorSum I B A (Pi U))⟫_ℂ).re +
      σ * (⟪Pi (chartOperatorSum I B W (Pi U)), U⟫_ℂ).re - (∑ i ∈ I, dFlux i) / 2| ≤ _
  rw [← hPi L, hPi (chartOperatorSum I B W (Pi U)), hre (Pi L),
    inner_chartOperatorSum, inner_chartOperatorSum, Finset.sum_div]
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, (r * ‖B i (Pi U)‖ ^ 2 + b * (‖e i‖ * ‖B i (Pi U)‖)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hrev : (⟪A i (B i (Pi U)), B i (Pi L)⟫_ℂ).re =
          (⟪B i (Pi L), A i (B i (Pi U))⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      rw [hrev, show B i (Pi L) = v i + e i from hL i hi, inner_add_left, Complex.add_re]
      rw [add_right_comm, add_sub_right_comm]
      exact (abs_add_le _ _).trans (add_le_add (hlocal i hi) (herr i hi))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul, mul_assoc b d]
      exact add_le_add (mul_le_mul_of_nonneg_left hB hr) (mul_le_mul_of_nonneg_left hcs hb)

end PhysicalTransfer

section Obstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Section 5.3, Lemma 5.5: even a smooth periodic modulation can leave the spatial input fixed
while making the temporal pairing arbitrarily large. `L₀` represents the fixed spatial part of the
load. -/
theorem exists_periodic_joinedFibreWave_violation (A : H →L[ℝ] H)
    (u L₀ : H) (c budget : ℝ) (hu : A u ≠ 0) :
    ∃ w : ℝ → H, ContDiff ℝ ∞ w ∧ Function.Periodic w (2 * Real.pi) ∧ w 0 = u ∧
      budget * ‖u‖ ^ 2 < |⟪deriv w 0 + L₀, A u⟫_ℝ + c| := by
  let k := (budget * ‖u‖ ^ 2 + 1 - (⟪L₀, A u⟫_ℝ + c)) / ‖A u‖ ^ 2
  let w : ℝ → H := fun t => u + (k * Real.sin t) • A u
  have hd : HasDerivAt w (k • A u) 0 := by
    change HasDerivAt ((fun _ : ℝ => u) + fun t => (k * Real.sin t) • A u) _ _
    simpa only [Real.cos_zero, mul_one, zero_add] using (hasDerivAt_const (0 : ℝ) u).add
      (((Real.hasDerivAt_sin 0).const_mul k).smul_const (A u))
  refine ⟨w, contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const),
    fun t => by simp only [w, Real.sin_add_two_pi], by simp [w], ?_⟩
  rw [hd.deriv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hkn : k * ‖A u‖ ^ 2 = budget * ‖u‖ ^ 2 + 1 - (⟪L₀, A u⟫_ℝ + c) :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))
  exact (by linarith only [hkn] : budget * ‖u‖ ^ 2 < k * ‖A u‖ ^ 2 + ⟪L₀, A u⟫_ℝ + c).trans_le
    (le_abs_self _)

/-- The obstruction also occurs with the radial constraint imposed for the
whole phase family. `R` can be the radial derivative from the smooth
primitive core. The value `f` of the primitive and its phase jet `g`
may be chosen independently in that core. -/
theorem exists_periodic_joinedFibreWave_violation_of_radial
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] H) (A : H →L[ℝ] H) (f g : V) (L₀ : H) (c budget : ℝ)
    (hfg : ⟪R g, A (R f)⟫_ℝ ≠ 0) :
    ∃ F : ℝ → V, Function.Periodic F (2 * Real.pi) ∧ F 0 = f ∧
      ContDiff ℝ ∞ (R ∘ F) ∧
      budget * ‖R f‖ ^ 2 < |⟪deriv (R ∘ F) 0 + L₀, A (R f)⟫_ℝ + c| := by
  let k := (budget * ‖R f‖ ^ 2 + 1 - (⟪L₀, A (R f)⟫_ℝ + c)) / ⟪R g, A (R f)⟫_ℝ
  let F : ℝ → V := fun t => f + (k * Real.sin t) • g
  have hR : (R ∘ F) = fun t => R f + (k * Real.sin t) • R g := by
    funext t
    simp only [Function.comp_apply, F, map_add, map_smul]
  have hd : HasDerivAt (R ∘ F) (k • R g) 0 := by
    rw [hR]
    change HasDerivAt ((fun _ : ℝ => R f) + fun t => (k * Real.sin t) • R g) _ _
    simpa only [Real.cos_zero, mul_one, zero_add] using (hasDerivAt_const (0 : ℝ) (R f)).add
      (((Real.hasDerivAt_sin 0).const_mul k).smul_const (R g))
  refine ⟨F, fun t => by simp only [F, Real.sin_add_two_pi], by simp [F], ?_, ?_⟩
  · rw [hR]
    exact contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
  · rw [hd.deriv, inner_add_left, real_inner_smul_left]
    have hk : k * ⟪R g, A (R f)⟫_ℝ = budget * ‖R f‖ ^ 2 + 1 - (⟪L₀, A (R f)⟫_ℝ + c) :=
      div_mul_cancel₀ _ hfg
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith only [hk]

end Obstruction

section Integration

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}

/-- The derivative of a real `L¹` phase flux under a measure-preserving phase flow has zero signed
integral. This does not require periodic flow lines (which need not exist for the paper's phase
direction). -/
theorem integral_joinedWavePhaseFlux_deriv_eq_zero
    (shift : ℝ → Θ → Θ) (hm : ∀ s, MeasurePreserving (shift s) μ μ)
    {E D : Lp ℝ 1 μ} {t : ℝ}
    (hd : HasDerivAt (fun s => Lp.compMeasurePreserving (shift s) (hm s) E) D t) :
    ∫ θ, D θ ∂μ = 0 := by
  have h := (L1.integralCLM (α := Θ) (E := ℝ) (μ := μ)).hasFDerivAt.comp_hasDerivAt t hd
  have he : (fun s => L1.integralCLM (Lp.compMeasurePreserving (shift s) (hm s) E)) =
      fun _ => ∫ θ, E θ ∂μ := by
    funext s
    rw [← L1.integral_eq, L1.integral_eq_integral]
    refine (integral_congr_ae (Lp.coeFn_compMeasurePreserving E (hm s))).trans ?_
    change (∫ θ, E (shift s θ) ∂μ) = ∫ θ, E θ ∂μ
    have hmeas : AEStronglyMeasurable (E : Θ → ℝ) (μ.map (shift s)) := by
      rw [(hm s).map_eq]
      exact Lp.aestronglyMeasurable E
    rw [← integral_map (hm s).measurable.aemeasurable hmeas, (hm s).map_eq]
  change HasDerivAt (fun s => L1.integralCLM (Lp.compMeasurePreserving (shift s) (hm s) E))
    (L1.integralCLM D) t at h
  rw [he] at h
  rw [← L1.integral_eq_integral, L1.integral_eq]
  exact h.unique (hasDerivAt_const t _)

/-- Section 5.3, Lemma 5.5: the corrected fibre estimate can be integrated in signed form. In
contrast to `abs_inner_add_le_of_ae_fiber`, this allows the derivative of the phase flux on the
left. -/
theorem abs_inner_add_le_of_ae_fiber_sub_phaseFlux
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L T WU U : Lp G 2 μ) {c B : ℝ} (D : Lp ℝ 1 μ)
    (shift : ℝ → Θ → Θ) (hm : ∀ s, MeasurePreserving (shift s) μ μ)
    (E : Lp ℝ 1 μ) {t : ℝ}
    (hd : HasDerivAt (fun s => Lp.compMeasurePreserving (shift s) (hm s) E) D t)
    (h : ∀ᵐ θ ∂μ, |⟪L θ, T θ⟫_ℝ + c * ⟪WU θ, U θ⟫_ℝ - D θ / 2| ≤ B * ‖U θ‖ ^ 2) :
    |⟪L, T⟫_ℝ + c * ⟪WU, U⟫_ℝ| ≤ B * ‖U‖ ^ 2 := by
  have hU : ‖U‖ ^ 2 = ∫ θ, ‖U θ‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hA := L2.integrable_inner (𝕜 := ℝ) L T
  have hW := (L2.integrable_inner (𝕜 := ℝ) WU U).const_mul c
  have hAW : Integrable (fun θ => ⟪L θ, T θ⟫_ℝ + c * ⟪WU θ, U θ⟫_ℝ) μ := hA.add hW
  have hD : Integrable (fun θ => D θ / 2) μ := (L1.integrable_coeFn D).div_const 2
  have hI : (∫ θ, (⟪L θ, T θ⟫_ℝ + c * ⟪WU θ, U θ⟫_ℝ - D θ / 2) ∂μ) =
      ⟪L, T⟫_ℝ + c * ⟪WU, U⟫_ℝ := by
    rw [integral_sub hAW hD, integral_add hA hW, integral_const_mul,
      integral_div, integral_joinedWavePhaseFlux_deriv_eq_zero shift hm hd, zero_div, sub_zero,
      L2.inner_def, L2.inner_def]
  have hint : Integrable (fun θ => B * ‖U θ‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner U U).const_mul B
  rw [← hI, hU, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hint (h.mono fun θ hθ => by rwa [Real.norm_eq_abs])

end Integration

section Coefficients

/-- The left cutoff of Lemma 5.1 in the shell coordinate. The affine slope is `ε / width`, i.e.
`ε^(7/8)` for width `ε^(1/8)`. All positive derivative orders gain at least one power of this slope
when its magnitude is at most one. -/
theorem abs_iteratedDeriv_joinedWave_leftTaper_le (χ : ℝ → ℝ) (n : ℕ)
    {slope offset C : ℝ} (hχ : ContDiff ℝ n χ) (hn : 1 ≤ n)
    (hs : |slope| ≤ 1) (hC : ∀ t, |iteratedDeriv n χ t| ≤ C) (x : ℝ) :
    |iteratedDeriv n (fun t => χ (offset + slope * t)) x| ≤ |slope| * C := by
  let g := fun t => χ (offset + t)
  have hg : ContDiff ℝ n g := hχ.comp (contDiff_const.add contDiff_id)
  change |iteratedDeriv n (fun t => g (slope * t)) x| ≤ _
  rw [iteratedDeriv_comp_const_mul hg, abs_mul, abs_pow]
  have hCg : |iteratedDeriv n g (slope * x)| ≤ C := by
    dsimp only [g]
    rw [iteratedDeriv_comp_const_add]
    exact hC _
  have hp : |slope| ^ n ≤ |slope| := by
    simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg slope) hs hn
  exact mul_le_mul hp hCg (abs_nonneg _) (abs_nonneg _)

/-- Section 6.1, the large coefficient in the proof of Lemma 6.2. Insert the left, right and spatial
tapers into `κ² qᵢᶦⁿ`. A uniform bound on the weighted incident profile and on its fast derivative
gives the pointwise `pᵢ` and `Wᵢ` bounds, including the `1/N` uniform in phase. The tapers are
independent of the fast phase. -/
theorem abs_joinedWave_taperedProfile_le {Θ Y : Type*}
    (q : ℝ → Y → ℝ → ℝ) (κ s : ℝ) (y : Y) (phase : Θ → ℝ)
    {χ χK χS C C₁ Smax : ℝ} {N : ℕ}
    (hχ : |χ| ≤ 1) (hχK : |χK| ≤ 1) (hχS : |χS| ≤ 1)
    (hq : ∀ t, |κ ^ 2 * q κ y t| ≤ C) (hs : |s| ≤ Smax)
    (hqt : ∀ t, |κ ^ 2 * deriv (q κ y) t| ≤ C₁ / N) :
    ∀ θ, |(χ * χK * χS) * (κ ^ 2 * q κ y (phase θ))| ≤ C ∧
      |(-s) * ((χ * χK * χS) * (κ ^ 2 * deriv (q κ y) (phase θ)))| ≤ Smax * (C₁ / N) := by
  have hb : |χ * χK * χS| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hχS).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hχK).trans hχ)
  intro θ
  constructor
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (hq _)
  · rw [show (-s) * (χ * χK * χS * (κ ^ 2 * deriv (q κ y) (phase θ))) =
      -(χ * χK * χS * (s * (κ ^ 2 * deriv (q κ y) (phase θ)))) by ring, abs_neg, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb).trans ?_
    rw [abs_mul]
    exact mul_le_mul hs (hqt _) (abs_nonneg _) ((abs_nonneg _).trans hs)

/-- Section 5.1, (5.6): phase-uniform weighted Fourier bounds from the fast derivatives of the
tapered profile and of any one of its slow jets. In the application `a` is the tapered weighted
incident profile at fixed slow coordinates, and `g` is a positive-order spatial jet of that profile
before the plane wave is inserted. `δ = ε^(7/8)` is the slow-jet scale. -/
theorem joinedWave_fourierCoeff_slowBounds {T δ C₀ Cₙ G₀ Gₙ : ℝ} {a g : ℝ → ℂ}
    (hT : 0 < T) (n : ℕ) (ha : ContDiff ℝ n a) (hg : ContDiff ℝ n g)
    (hap : Function.Periodic a T) (hgp : Function.Periodic g T)
    (ha₀ : ∀ t ∈ Set.Icc 0 T, ‖a t‖ ≤ C₀)
    (haₙ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDeriv n a t‖ ≤ Cₙ)
    (hg₀ : ∀ t ∈ Set.Icc 0 T, ‖g t‖ ≤ δ * G₀)
    (hgₙ : ∀ t ∈ Set.Icc 0 T, ‖iteratedDeriv n g t‖ ≤ δ * Gₙ) (hδ : 0 ≤ δ) (l : ℤ) :
    (1 + |(l : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT a l‖ ≤
      max C₀ ((T / Real.pi) ^ n * Cₙ) ∧
    (1 + |(l : ℝ)|) ^ n * ‖AddCircle.fourierCoeffOn hT g l‖ ≤
      δ * max G₀ ((T / Real.pi) ^ n * Gₙ) := by
  refine ⟨one_add_abs_pow_mul_norm_fourierCoeffOn_le hT hap n ha ha₀ haₙ l, ?_⟩
  refine (one_add_abs_pow_mul_norm_fourierCoeffOn_le hT hgp n hg hg₀ hgₙ l).trans ?_
  apply max_le
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hδ
  · rw [← mul_left_comm δ ((T / Real.pi) ^ n) Gₙ]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ

end Coefficients

end NLW
