module

public import NLW.Radial.JoinedWaveTestMultiplier
public import NLW.Angular.WaveMetricCommutator
public import NLW.Angular.WaveSeparatedCones

import Mathlib.Tactic.NoncommRing

/-! # Joint wave-test multiplier: planar extension and shell localization

Lemma 5.5. The two radial momenta use the same spatial Sobolev scale as the angular cone symbols. We
give bounded extensions on the common planar domain, the signed pairing algebra, and the
operator-norm translation rule for shell localization. An ordered-product model verifies the latter
rule for a nonconstant radial amplitude.

The ordered-product shell model is not identified with the operator `Dₓ M₀ Dₓ` of Lemma 5.5 (`𝒬` in
the paper). In particular this module does not realize the planar core commutator in the
density-weighted shell charts, with its metric and cutoff errors. A bounded commutator on the planar
core is not by itself an operator-norm derivative of the translation orbit.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NLW

section Planar

open scoped FourierTransform

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "End" => Module.End ℂ S
local notation "p" => schwartzWaveSeminorm

/-- Spending the two-order gain on the two radial momenta gives a bounded
operator with the prescribed action on the Schwartz core. -/
theorem exists_waveMomentumSandwich_extension (x : Space) {M : End} {B : ℝ}
    (hB : 0 ≤ B) (hM : WaveGain p 2 B M) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    ∃ A : Op, ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * B ∧
      ∀ v : S, A (v.toLp 2 volume) = ((X * M * X) v).toLp 2 volume := by
  dsimp only
  let c := 2 * Real.pi * ‖x‖
  have hc : 0 ≤ c := by positivity
  have hX := wave_gain_momentum x
  have h := (hX.comp hM hc).comp hX (mul_nonneg hc hB)
  apply exists_wave_l2_extension _ (by positivity)
  intro v
  have hv := h 0 v
  norm_num at hv
  convert hv using 1
  ring

/-- Symmetry on the Schwartz core determines symmetry of the extension. -/
theorem inner_wave_l2_extension {F : End} {A : Op}
    (hA : ∀ u : S, A (u.toLp 2 volume) = (F u).toLp 2 volume)
    (hF : ∀ u v : S, ⟪(F u).toLp 2 volume, v.toLp 2 volume⟫_ℂ =
      ⟪u.toLp 2 volume, (F v).toLp 2 volume⟫_ℂ) (u v : L²) :
    ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := Space) (F := ℂ) («p» := 2)
    (μ := (volume : Measure Space)) ENNReal.ofNat_ne_top
  refine hd.induction_on u (isClosed_eq (A.continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) (fun x => ?_)
  refine hd.induction_on v (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner A.continuous)) (fun y => ?_)
  change ⟪A (x.toLp 2 volume), y.toLp 2 volume⟫_ℂ =
    ⟪x.toLp 2 volume, A (y.toLp 2 volume)⟫_ℂ
  rw [hA, hA, hF]

/-- A real joint Fourier symbol is symmetric on the Schwartz domain, even
when the momentum itself is unbounded on `L²`. -/
theorem inner_wave_realFourierMultiplier {a : Space → ℝ}
    (ha : (Complex.ofReal ∘ a).HasTemperateGrowth) (u v : S) :
    let F := SchwartzMap.fourierMultiplierCLM ℂ (Complex.ofReal ∘ a)
    ⟪(F u).toLp 2 volume, v.toLp 2 volume⟫_ℂ =
      ⟪u.toLp 2 volume, (F v).toLp 2 volume⟫_ℂ := by
  dsimp only
  rw [← (Lp.fourierTransformₗᵢ Space ℂ).inner_map_map,
    ← (Lp.fourierTransformₗᵢ Space ℂ).inner_map_map (u.toLp 2 volume)]
  change ⟪(𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ _ u).toLp 2 volume) : L²),
    (𝓕 (v.toLp 2 volume) : L²)⟫_ℂ =
    ⟪(𝓕 (u.toLp 2 volume) : L²),
      (𝓕 ((SchwartzMap.fourierMultiplierCLM ℂ _ v).toLp 2 volume) : L²)⟫_ℂ
  simp only [SchwartzMap.toLp_fourier_eq, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, L2.inner_def]
  apply integral_congr_ae
  let F := SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ a)
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  filter_upwards [(F (𝓕 u)).coeFn_toLp hp volume, (F (𝓕 v)).coeFn_toLp hp volume,
    (𝓕 u : S).coeFn_toLp hp volume, (𝓕 v : S).coeFn_toLp hp volume] with x hu hv hu' hv'
  rw [hu, hv, hu', hv', SchwartzMap.smulLeftCLM_apply_apply ha,
    SchwartzMap.smulLeftCLM_apply_apply ha, inner_smul_left, inner_smul_right]
  exact congrArg (fun z : ℂ => z * ⟪(𝓕 u : S) x, (𝓕 v : S) x⟫_ℂ) (Complex.conj_ofReal _)

/-- Lemma 5.5: bounded extensions on the chart both for `Dₓ C M C Dₓ` and for its commutator with
the radial momentum. The latter includes the derivative of the interior amplitude (`hXM`), not just
the cutoff derivatives. These are common-domain statements, not assertions about operator-norm
differentiation of a translation orbit. -/
theorem exists_localizedWaveMomentumSandwich_extensions (x : Space) {C M : End}
    {c b d e : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hC : WaveGain p 0 c C) (hM : WaveGain p 2 b M)
    (hXC : WaveGain p 0 d
      ((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap * C -
       C * (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap))
    (hXM : WaveGain p 2 e
      ((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap * M -
       M * (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let F := X * (C * M * C) * X
    ∃ A D : Op,
      ‖A‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (c * b * c) ∧
      ‖D‖ ≤ (2 * Real.pi * ‖x‖) ^ 2 * (2 * c * b * d + c ^ 2 * e) ∧
      (∀ v : S, A (v.toLp 2 volume) = (F v).toLp 2 volume) ∧
      (∀ v : S, D (v.toLp 2 volume) = ((X * F - F * X) v).toLp 2 volume) := by
  dsimp only
  let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
  have hgain : WaveGain p 2 (c * b * c) (C * M * C) :=
    (hC.comp hM hc).comp hC (mul_nonneg hc hb)
  obtain ⟨A, hA, hAv⟩ := exists_waveMomentumSandwich_extension x (by positivity) hgain
  obtain ⟨D, hD, hDv⟩ := exists_waveMomentumSandwich_extension x (by positivity)
    (wave_gain_localized_derivative_commutator hc hb hd he hC hM hXC hXM)
  refine ⟨A, D, hA, hD, hAv, fun v => ?_⟩
  rw [hDv]
  congr 1
  change (X * (X * (C * M * C) - (C * M * C) * X) * X) v = _
  rw [show X * (X * (C * M * C) - (C * M * C) * X) * X =
    X * (X * (C * M * C) * X) - X * (C * M * C) * X * X by noncomm_ring]

/-- The two momenta and the two cutoffs preserve symmetry of the middle
operator. Symmetry persists when passing to the bounded extension. -/
theorem inner_localizedWaveMomentumSandwich {x : Space} {C M : End} {A : Op}
    (hC : ∀ u v : S, ⟪(C u).toLp 2 volume, v.toLp 2 volume⟫_ℂ =
      ⟪u.toLp 2 volume, (C v).toLp 2 volume⟫_ℂ)
    (hM : ∀ u v : S, ⟪(M u).toLp 2 volume, v.toLp 2 volume⟫_ℂ =
      ⟪u.toLp 2 volume, (M v).toLp 2 volume⟫_ℂ)
    (hA : let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
      ∀ v : S, A (v.toLp 2 volume) = ((X * (C * M * C) * X) v).toLp 2 volume)
    (u v : L²) : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
  let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
  have hX (y z : S) : ⟪(X y).toLp 2 volume, z.toLp 2 volume⟫_ℂ =
      ⟪y.toLp 2 volume, (X z).toLp 2 volume⟫_ℂ :=
    inner_wave_realFourierMultiplier (waveMomentumSymbol_hasTemperateGrowth x) y z
  refine inner_wave_l2_extension hA (fun y z => ?_) u v
  change ⟪(X (C (M (C (X y))))).toLp 2 volume, z.toLp 2 volume⟫_ℂ =
    ⟪y.toLp 2 volume, (X (C (M (C (X z))))).toLp 2 volume⟫_ℂ
  rw [hX, hC, hM, hC, hX]

/-- The two orderings in (5.31), before inserting the physical cutoffs. Here `J` represents the
symbol `1 + Jᵢ` (`1 + π_i` in the paper). -/
noncomputable def waveOrderedMultiplier (J P L : End) : End := J * P * L + L * P * J

theorem wave_gain_orderedMultiplier {J P L : End} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hJ : WaveGain p 0 a J) (hP : WaveGain p 0 b P) (hL : WaveGain p 2 c L) :
    WaveGain p 2 (2 * a * b * c) (waveOrderedMultiplier J P L) := by
  have h₁ := (hJ.comp hP ha).comp hL (mul_nonneg ha hb)
  have h₂ := (hL.comp hP hc).comp hJ (mul_nonneg hc hb)
  unfold waveOrderedMultiplier
  rw [show 2 * a * b * c = a * b * c + c * b * a by ring]
  exact h₁.add h₂

/-- Radial commutation of the ordered cone correction retains the two-order
gain. Only the middle coefficient is differentiated. -/
theorem wave_gain_orderedMultiplier_radial {X J P L : End} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hXJ : Commute X J) (hXL : Commute X L)
    (hJ : WaveGain p 0 a J) (hP : WaveGain p 0 b (X * P - P * X))
    (hL : WaveGain p 2 c L) :
    WaveGain p 2 (2 * a * b * c)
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
  exact wave_gain_orderedMultiplier ha hb hc hJ hP hL

private theorem commute_waveFourierMultipliers {a b : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hb : b.HasTemperateGrowth) :
    Commute (SchwartzMap.fourierMultiplierCLM ℂ a).toLinearMap
      (SchwartzMap.fourierMultiplierCLM ℂ b).toLinearMap := by
  apply LinearMap.ext
  intro v
  change SchwartzMap.fourierMultiplierCLM ℂ a (SchwartzMap.fourierMultiplierCLM ℂ b v) =
    SchwartzMap.fourierMultiplierCLM ℂ b (SchwartzMap.fourierMultiplierCLM ℂ a v)
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply ha hb,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply hb ha, mul_comm a b]

/-- A single direction in the joint cone correction. The arguments of both
Fourier symbols are the full spatial frequency including its radial slot. -/
noncomputable def waveConeDirectionMultiplier (s k₁ k₂ : ℝ) (J : Space → ℝ) (P : End) : End :=
  waveOrderedMultiplier
    (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ => 1 + (J ξ : ℂ))).toLinearMap P
    (SchwartzMap.fourierMultiplierCLM ℂ (waveCancellationQuotient s k₁ k₂ J)).toLinearMap

/-- For the specified cone symbols, the gain of the correction and of its
radial commutator follows from just the scalar coefficient estimates.
The symbol bounds are those supplied by the separated cone construction. -/
theorem wave_gain_coneDirectionMultiplier {s k₁ k₂ : ℝ} {J : Space → ℝ} {P : End}
    (x : Space) {b d l : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hJ : ∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) (hJt : (Complex.ofReal ∘ J).HasTemperateGrowth)
    (hLt : (waveCancellationQuotient s k₁ k₂ J).HasTemperateGrowth)
    (hL : ∀ ξ, ‖waveCancellationQuotient s k₁ k₂ J ξ‖ ≤ l * sobolevWeight (-2) ξ)
    (hP : WaveGain p 0 b P)
    (hXP : WaveGain p 0 d ((SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap * P -
      P * (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap)) :
    let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
    let M := waveConeDirectionMultiplier s k₁ k₂ J P
    WaveGain p 2 (2 * 2 * b * l) M ∧ WaveGain p 2 (2 * 2 * d * l) (X * M - M * X) := by
  have hAt : (fun ξ => 1 + (J ξ : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (1 : ℂ)).add hJt
  have hA := wave_gain_fourierMultiplier (g := 0) hAt zero_le_two (by
    simpa only [neg_zero, sobolevWeight, zpow_zero, Real.sqrt_one, mul_one] using
      norm_wave_add_cutoff_le hJ)
  have hL' := wave_gain_fourierMultiplier hLt hl hL
  have hXt := waveMomentumSymbol_hasTemperateGrowth x
  exact ⟨wave_gain_orderedMultiplier zero_le_two hb hl hA hP hL',
    wave_gain_orderedMultiplier_radial zero_le_two hd hl
      (commute_waveFourierMultipliers hXt hAt) (commute_waveFourierMultipliers hXt hLt) hA hXP hL'⟩

/-- The remainder and the projected form bounds in `WaveSeparatedCones`
combine with the signed coefficient, before chart transfer. -/
theorem abs_re_inner_waveCancellation_add_le {F W P : Op} {σ r q : ℝ}
    (hF : ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r)
    {u : L²} (hP : ‖⟪P u, u⟫_ℂ‖ ≤ q * ‖u‖ ^ 2) :
    |(⟪F u, u⟫_ℂ).re / 2 + σ * (⟪W u, u⟫_ℂ).re| ≤
      (r / 2 + |σ| * q) * ‖u‖ ^ 2 := by
  let E := F - ((-2 * σ : ℝ) : ℂ) • (W - P)
  have hE : |(⟪E u, u⟫_ℂ).re| ≤ r * ‖u‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (E.le_of_opNorm_le hF _) (norm_nonneg _)))
  have he : (⟪F u, u⟫_ℂ).re / 2 + σ * (⟪W u, u⟫_ℂ).re =
      (⟪E u, u⟫_ℂ).re / 2 + σ * (⟪P u, u⟫_ℂ).re := by
    change _ = (⟪F u - ((-2 * σ : ℝ) : ℂ) • (W u - P u), u⟫_ℂ).re / 2 + _
    simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
      Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (r * ‖u‖ ^ 2) / 2 + |σ| * (q * ‖u‖ ^ 2) :=
      add_le_add (div_le_div_of_nonneg_right hE (by norm_num))
        (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hP) (abs_nonneg _))
    _ = _ := by ring

/-- The finite direction sum in `exists_wave_cancellation_separated_cones`
contributes the inverse-square-root term with the signed coefficient. The
variables `r` and `q` can include the slow-amplitude errors of that theorem. -/
theorem abs_re_inner_waveConeSum_add_le {ι : Type*} (I : Finset ι)
    (Q W : ι → Op) {F : Op} {σ r q : ℝ} {u : L²}
    (hF : ‖F - ((-2 * σ : ℝ) : ℂ) • (∑ i ∈ I, (W i - Q i * W i * Q i))‖ ≤ r)
    (hQ : ‖∑ i ∈ I, ⟪Q i (W i (Q i u)), u⟫_ℂ‖ ≤ q * ‖u‖ ^ 2) :
    |(⟪F u, u⟫_ℂ).re / 2 + σ * (⟪(∑ i ∈ I, W i) u, u⟫_ℂ).re| ≤
      (r / 2 + |σ| * q) * ‖u‖ ^ 2 := by
  apply abs_re_inner_waveCancellation_add_le (P := ∑ i ∈ I, Q i * W i * Q i)
  · rwa [Finset.sum_sub_distrib] at hF
  · simpa only [sum_apply, sum_inner, mul_apply_eq_comp] using hQ

end Planar

section CommonDomain

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (j : V →ₗ[ℂ] H)

local notation "End" => Module.End ℂ V
local notation "[" x "," y "]ⱼ" => inner ℂ (j x) (j y)

/-- Lemma 5.5: the common-domain integration-by-parts identity. `T` is the skew phase derivative,
`K` the negative angular Laplacian and `X` the self-adjoint radial momentum. The primitive is only
used through `X f = -i u`. -/
theorem re_inner_waveTest_eq_commutator (X M K T : End)
    (hX : ∀ a b, [X a, b]ⱼ = [a, X b]ⱼ)
    (hM : ∀ a b, [M a, b]ⱼ = [a, M b]ⱼ)
    (hK : ∀ a b, [K a, b]ⱼ = [a, K b]ⱼ)
    (hT : ∀ a b, [T a, b]ⱼ = -[a, T b]ⱼ)
    (hXT : Commute X T) (hXK : Commute X K) {f u : V} (hf : X f = -Complex.I • u) :
    2 * ([T u - (1 / 4 : ℂ) • K f, (X * M * X) u]ⱼ).re =
      ([(waveTestCommutator X M K T) u, u]ⱼ).re := by
  have hXT' : X (T u) = T (X u) := LinearMap.congr_fun hXT.eq u
  have hXK' : X (K f) = K (X f) := LinearMap.congr_fun hXK.eq f
  have ht₁ : [X (M (T (X u))), u]ⱼ = [T u, X (M (X u))]ⱼ := by
    rw [hX, hM, ← hXT', hX]
  have ht₂ : [X (T (M (X u))), u]ⱼ = -[M (X u), T (X u)]ⱼ := by
    rw [hX, hT]
  have hs₁ : [X (M (K u)), u]ⱼ = [K u, M (X u)]ⱼ := by rw [hX, hM]
  have hs₂ : [K (M (X u)), u]ⱼ = [M (X u), K u]ⱼ := by rw [hK]
  have hprim : [K f, X (M (X u))]ⱼ = [-Complex.I • K u, M (X u)]ⱼ := by
    rw [← hX, hXK', hf, map_smul]
  have hre : [M (X u), T (X u)]ⱼ.re = [T u, X (M (X u))]ⱼ.re :=
    (inner_re_symm (𝕜 := ℂ) (j (M (X u))) (j (T (X u)))).trans
      (congrArg Complex.re (by rw [← hXT', hX]))
  have him := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (j (K u)) (j (M (X u))))
  simp only [Complex.conj_im] at him
  rw [waveTestCommutator, waveSpatialDifference]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
    inner_smul_left, ht₁, ht₂, hs₁, hs₂, Complex.add_re, Complex.sub_re, Complex.neg_re]
  have hprim' : [K f, X (M (X u))]ⱼ = Complex.I * [K u, M (X u)]ⱼ := by
    rw [hprim, map_smul, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  rw [hprim']
  norm_num [map_div₀, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_im]
  linarith only [hre, him]

end CommonDomain

section PlanarPairing

local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "End" => Module.End ℂ S

/-- Lemma 5.5: signed pairing on the common chart domain. `F` is the bounded planar cancellation
operator and `E` accounts for the cutoff and metric transfer errors. The realization identity
`hcore` is needed to apply this bound to a physical shell chart. -/
theorem abs_re_inner_waveTest_add_le (X M K T : End)
    (hX : ∀ a b : S, ⟪(X a).toLp 2 volume, b.toLp 2 volume⟫_ℂ =
      ⟪a.toLp 2 volume, (X b).toLp 2 volume⟫_ℂ)
    (hM : ∀ a b : S, ⟪(M a).toLp 2 volume, b.toLp 2 volume⟫_ℂ =
      ⟪a.toLp 2 volume, (M b).toLp 2 volume⟫_ℂ)
    (hK : ∀ a b : S, ⟪(K a).toLp 2 volume, b.toLp 2 volume⟫_ℂ =
      ⟪a.toLp 2 volume, (K b).toLp 2 volume⟫_ℂ)
    (hT : ∀ a b : S, ⟪(T a).toLp 2 volume, b.toLp 2 volume⟫_ℂ =
      -⟪a.toLp 2 volume, (T b).toLp 2 volume⟫_ℂ)
    (hXT : Commute X T) (hXK : Commute X K) {f u : S} (hf : X f = -Complex.I • u)
    {F E W P : Op} {σ r q δ : ℝ}
    (hcore : ∀ v : S, ((waveTestCommutator X M K T) v).toLp 2 volume =
      F (v.toLp 2 volume) + E (v.toLp 2 volume))
    (hE : ‖E‖ ≤ δ) (hF : ‖F - ((-2 * σ : ℝ) : ℂ) • (W - P)‖ ≤ r)
    (hP : ‖⟪P (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ‖ ≤ q * ‖u.toLp 2 volume‖ ^ 2) :
    let v := u.toLp 2 volume
    |(⟪(T u - (1 / 4 : ℂ) • K f).toLp 2 volume, ((X * M * X) u).toLp 2 volume⟫_ℂ).re +
      σ * (⟪W v, v⟫_ℂ).re| ≤ ((r + δ) / 2 + |σ| * q) * ‖v‖ ^ 2 := by
  dsimp only
  have h := re_inner_waveTest_eq_commutator
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Space)).toLinearMap
    X M K T hX hM hK hT hXT hXK hf
  change 2 * (⟪(T u - (1 / 4 : ℂ) • K f).toLp 2 volume,
    ((X * M * X) u).toLp 2 volume⟫_ℂ).re =
    (⟪((waveTestCommutator X M K T) u).toLp 2 volume, u.toLp 2 volume⟫_ℂ).re at h
  rw [hcore, inner_add_left, Complex.add_re] at h
  have he : (⟪(T u - (1 / 4 : ℂ) • K f).toLp 2 volume,
    ((X * M * X) u).toLp 2 volume⟫_ℂ).re =
    (⟪(F + E) (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ).re / 2 := by
    change _ = (⟪F (u.toLp 2 volume) + E (u.toLp 2 volume), u.toLp 2 volume⟫_ℂ).re / 2
    rw [inner_add_left, Complex.add_re, ← h]
    ring
  rw [he]
  apply abs_re_inner_waveCancellation_add_le _ hP
  rw [add_comm F E, add_sub_assoc]
  exact (norm_add_le E _).trans ((add_le_add hE hF).trans_eq (add_comm _ _))

end PlanarPairing

section Shell

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "H" => Lp V 2 (volume : Measure ℝ)
local notation "L" => H →L[ℝ] H

/-- A radially varying amplitude between two bounded spatial operators.
The operators can mix radial and transverse variables. -/
noncomputable def waveAmplitudeProduct (B D : L) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (t : ℝ) : L :=
  B.comp ((cutoffMul φ hφ hφc t).comp D)

/-- Differentiating a translated ordered product differentiates its
amplitude, not its translation-invariant factors. -/
theorem hasDerivAt_transConj_waveAmplitudeProduct {B D : L}
    (hB : ∀ t w, B (pairTranslate t w) = pairTranslate t (B w))
    (hD : ∀ t w, D (pairTranslate t w) = pairTranslate t (D w))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 (deriv φ))
    (hφc : HasCompactSupport φ) :
    HasDerivAt (transConj pairTranslate (waveAmplitudeProduct B D φ hφ.continuous hφc 0))
      (waveAmplitudeProduct B D (deriv φ) hφ.continuous_deriv_one hφc.deriv 0) 0 := by
  have hfun (t : ℝ) :
      transConj pairTranslate (waveAmplitudeProduct B D φ hφ.continuous hφc 0) t =
        waveAmplitudeProduct B D φ hφ.continuous hφc t := by
    rw [waveAmplitudeProduct, transConj_pair_comp, transConj_pair_comp,
      transConj_of_comm hB, transConj_of_comm hD, transConj_cutoffMul]
    rfl
  rw [funext hfun]
  change HasDerivAt (fun t => B.comp ((cutoffMul φ hφ.continuous hφc t).comp D)) _ 0
  have h := (hasDerivAt_const (0 : ℝ) B).clm_comp
    ((hasDerivAt_cutoffMul (V := V) hφ hφ' hφc).clm_comp (hasDerivAt_const (0 : ℝ) D))
  simpa only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    add_zero, zero_add, waveAmplitudeProduct] using h

variable {s : Set ℝ} (hs : MeasurableSet s)
local notation "E" => LinearIsometry.toContinuousLinearMap (pairZeroExtend (V := V) s hs)
local notation "R" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s

/-- The derivative of the localized line representative, including the
interior translation derivative. The latter need not vanish. -/
noncomputable def localizedWaveTranslationDeriv (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (A A' : L) : L :=
  cutoffConjDeriv χ hχ hc A + cutoffConj χ hχ.continuous hc A'

/-- Lemma 5.5: generalization of `hasDerivAt_transConj_waveTestMultiplier` to a norm-differentiable
interior translation orbit. In particular the interior contribution is `χ A' χ`. The line
representative and its derivative are both supported in the shell. -/
theorem hasDerivAt_transConj_localizedWaveTest {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ' : ContDiff ℝ 1 (deriv χ))
    (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ s) {A A' : L}
    (hA : HasDerivAt (transConj pairTranslate A) A' 0) :
    HasDerivAt (transConj pairTranslate
      ((E).comp ((waveTestMultiplier hs χ hχ.continuous hc A).comp R)))
      ((E).comp (((R).comp ((localizedWaveTranslationDeriv χ hχ hc A A').comp E)).comp R)) 0 := by
  have h0 := not_mem_imp_eq_zero_of_tsupport hχs
  have h0' := not_mem_imp_deriv_eq_zero_of_tsupport hχs
  have hloc (U : L) : (E).comp ((waveTestMultiplier hs χ hχ.continuous hc U).comp R) =
      cutoffConj χ hχ.continuous hc U := by
    refine pairZeroExtend_comp_restrict_eq hs _
      (fun w => pairZeroExtend_restrict_cutoffMul hs _ _ h0 _) (fun w => ?_)
    change cutoffMul χ _ hc 0 (U (cutoffMul χ _ hc 0 (pairZeroExtend s hs (R w)))) = _
    rw [cutoffMul_zeroExtend_restrict hs _ _ h0]
    rfl
  have hloc' : (E).comp (((R).comp ((localizedWaveTranslationDeriv χ hχ hc A A').comp E)).comp R) =
      localizedWaveTranslationDeriv χ hχ hc A A' := by
    refine pairZeroExtend_comp_restrict_eq hs _ (fun w => ?_) (fun w => ?_)
    · change pairZeroExtend s hs (R ((cutoffMul (deriv χ) _ hc.deriv 0 (A (cutoffMul χ _ hc 0 w)) +
          cutoffMul χ _ hc 0 (A (cutoffMul (deriv χ) _ hc.deriv 0 w))) +
          cutoffMul χ _ hc 0 (A' (cutoffMul χ _ hc 0 w)))) = _
      simp only [map_add, pairZeroExtend_restrict_cutoffMul hs _ _ h0',
        pairZeroExtend_restrict_cutoffMul hs _ _ h0]
      rfl
    · change (cutoffMul (deriv χ) _ hc.deriv 0 (A (cutoffMul χ _ hc 0 (pairZeroExtend s hs (R w)))) +
          cutoffMul χ _ hc 0 (A (cutoffMul (deriv χ) _ hc.deriv 0 (pairZeroExtend s hs (R w))))) +
          cutoffMul χ _ hc 0 (A' (cutoffMul χ _ hc 0 (pairZeroExtend s hs (R w)))) = _
      rw [cutoffMul_zeroExtend_restrict hs _ _ h0, cutoffMul_zeroExtend_restrict hs _ _ h0']
      rfl
  rw [hloc, hloc']
  have hfun (t : ℝ) : transConj pairTranslate (cutoffConj χ hχ.continuous hc A) t =
      (cutoffMul χ hχ.continuous hc t).comp
        ((transConj pairTranslate A t).comp (cutoffMul χ hχ.continuous hc t)) := by
    rw [cutoffConj, transConj_pair_comp, transConj_pair_comp, transConj_cutoffMul]
  rw [funext hfun]
  have hM := hasDerivAt_cutoffMul (V := V) hχ hχ' hc
  have hz : transConj pairTranslate A 0 = A := by
    ext1 v
    simp only [transConj, neg_zero, ContinuousLinearMap.comp_apply, pairTranslate_zero_apply]
  have h := hM.clm_comp (hA.clm_comp hM)
  rw [hz, ContinuousLinearMap.comp_add] at h
  convert h using 1
  unfold localizedWaveTranslationDeriv cutoffConjDeriv cutoffConj
  abel

/-- The symmetric ordered product is the sum of a product and its reverse. -/
noncomputable def symmWaveAmplitudeProduct (B D : L) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) : L :=
  waveAmplitudeProduct B D φ hφ hφc 0 + waveAmplitudeProduct D B φ hφ hφc 0

theorem inner_symmWaveAmplitudeProduct {B D : L}
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hD : ∀ u v, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (u v : H) :
    ⟪symmWaveAmplitudeProduct B D φ hφ hc u, v⟫_ℝ =
      ⟪u, symmWaveAmplitudeProduct B D φ hφ hc v⟫_ℝ := by
  let P : L := cutoffMul φ hφ hc 0
  change ⟪B (P (D u)) + D (P (B u)), v⟫_ℝ = ⟪u, B (P (D v)) + D (P (B v))⟫_ℝ
  rw [inner_add_left, inner_add_right, hB, hD (P (B u)),
    inner_cutoffMul hφ hc 0 (D u), inner_cutoffMul hφ hc 0 (B u), hD, hB, add_comm]

theorem norm_symmWaveAmplitudeProduct_le (B D : L) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {b : ℝ} (hb : 0 ≤ b)
    (hφb : ∀ x, |φ x| ≤ b) :
    ‖symmWaveAmplitudeProduct B D φ hφ hc‖ ≤ 2 * b * ‖B‖ * ‖D‖ := by
  let P : L := cutoffMul φ hφ hc 0
  have hP : ‖P‖ ≤ b := norm_cutoffMul_le hφ hc hb hφb 0
  have h (A C : L) : ‖A.comp (P.comp C)‖ ≤ ‖A‖ * (b * ‖C‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg C))) (norm_nonneg A))
  change ‖B.comp (P.comp D) + D.comp (P.comp B)‖ ≤ _
  calc
    ‖B.comp (P.comp D) + D.comp (P.comp B)‖ ≤ ‖B‖ * (b * ‖D‖) + ‖D‖ * (b * ‖B‖) :=
      (norm_add_le (B.comp (P.comp D)) (D.comp (P.comp B))).trans (add_le_add (h B D) (h D B))
    _ = 2 * b * ‖B‖ * ‖D‖ := by ring

theorem hasDerivAt_transConj_symmWaveAmplitudeProduct {B D : L}
    (hB : ∀ t w, B (pairTranslate t w) = pairTranslate t (B w))
    (hD : ∀ t w, D (pairTranslate t w) = pairTranslate t (D w))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 (deriv φ))
    (hc : HasCompactSupport φ) :
    HasDerivAt (transConj pairTranslate (symmWaveAmplitudeProduct B D φ hφ.continuous hc))
      (symmWaveAmplitudeProduct B D (deriv φ) hφ.continuous_deriv_one hc.deriv) 0 := by
  let A := waveAmplitudeProduct B D φ hφ.continuous hc 0
  let A' := waveAmplitudeProduct D B φ hφ.continuous hc 0
  have he : transConj pairTranslate (A + A') =
      fun t => transConj pairTranslate A t + transConj pairTranslate A' t := by
    funext t
    ext1 w
    change pairTranslate t (A (pairTranslate (-t) w) + A' (pairTranslate (-t) w)) = _
    rw [map_add]
    rfl
  change HasDerivAt (transConj pairTranslate (A + A')) _ 0
  rw [he]
  exact (hasDerivAt_transConj_waveAmplitudeProduct hB hD hφ hφ' hc).add
    (hasDerivAt_transConj_waveAmplitudeProduct hD hB hφ hφ' hc)

end Shell

section Joined

variable {a b S : ℝ}
local notation "Vj" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "H" => Lp Vj 2 (volume : Measure ℝ)
local notation "J" => JoinedPhysicalShellScalarL2 a b S

/-- A joined-shell model with a varying interior amplitude and two ordered
bounded spatial factors. This model does not identify those factors with the
localized cone construction on density-weighted sphere charts. -/
noncomputable def joinedWaveAmplitudeTest (B D : H →L[ℝ] H)
    (χ φ : ℝ → ℝ) (hχ : Continuous χ) (hφ : Continuous φ)
    (hc : HasCompactSupport χ) (hφc : HasCompactSupport φ) : J →L[ℝ] J :=
  waveTestMultiplier measurableSet_Ioc χ hχ hc (symmWaveAmplitudeProduct B D φ hφ hφc)

theorem inner_joinedWaveAmplitudeTest {B D : H →L[ℝ] H}
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) (hD : ∀ u v, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ)
    {χ φ : ℝ → ℝ} (hχ : Continuous χ) (hφ : Continuous φ)
    (hc : HasCompactSupport χ) (hφc : HasCompactSupport φ) (hs : tsupport χ ⊆ Ioc a b) (u v : J) :
    ⟪joinedWaveAmplitudeTest B D χ φ hχ hφ hc hφc u, v⟫_ℝ =
      ⟪u, joinedWaveAmplitudeTest B D χ φ hχ hφ hc hφc v⟫_ℝ :=
  waveTestMultiplier_symm measurableSet_Ioc hχ hc hs (inner_symmWaveAmplitudeProduct hB hD hφ hφc) u v

theorem norm_joinedWaveAmplitudeTest_le (B D : H →L[ℝ] H)
    {χ φ : ℝ → ℝ} (hχ : Continuous χ) (hφ : Continuous φ)
    (hc : HasCompactSupport χ) (hφc : HasCompactSupport φ)
    {c d : ℝ} (hc₀ : 0 ≤ c) (hd₀ : 0 ≤ d)
    (hcb : ∀ x, |χ x| ≤ c) (hdb : ∀ x, |φ x| ≤ d) :
    ‖joinedWaveAmplitudeTest (a := a) (b := b) B D χ φ hχ hφ hc hφc‖ ≤
      c ^ 2 * (2 * d * ‖B‖ * ‖D‖) := by
  refine (norm_waveTestMultiplier_le measurableSet_Ioc hχ hc _ hc₀ hcb).trans ?_
  rw [show c ^ 2 * (2 * d * ‖B‖ * ‖D‖) = c * ((2 * d * ‖B‖ * ‖D‖) * c) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (norm_symmWaveAmplitudeProduct_le B D hφ hφc hd₀ hdb) hc₀) hc₀

local notation "R" => LpToLpRestrictCLM ℝ Vj ℝ (volume : Measure ℝ) 2 (Ioc a b)
local notation "E" => LinearIsometry.toContinuousLinearMap (pairZeroExtend (V := Vj) (Ioc a b) measurableSet_Ioc)

/-- Shell compression of the three differentiated terms of the model. -/
noncomputable def joinedWaveAmplitudeTestDeriv (B D : H →L[ℝ] H)
    (χ φ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport χ) (hφc : HasCompactSupport φ) : J →L[ℝ] J :=
  (R).comp ((localizedWaveTranslationDeriv χ hχ hc
    (symmWaveAmplitudeProduct B D φ hφ.continuous hφc)
    (symmWaveAmplitudeProduct B D (deriv φ) hφ.continuous_deriv_one hφc.deriv)).comp E)

/-- Section 5.4, (5.36): uniform radial average commutator estimate for the ordered-product shell
model, including differentiation of `φ`. -/
theorem norm_joinedWaveAmplitudeTest_comm_deriv_le {B D : H →L[ℝ] H}
    (hB : ∀ t w, B (pairTranslate t w) = pairTranslate t (B w))
    (hD : ∀ t w, D (pairTranslate t w) = pairTranslate t (D w))
    {χ φ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ' : ContDiff ℝ 1 (deriv χ))
    (hφ : ContDiff ℝ 1 φ) (hφ' : ContDiff ℝ 1 (deriv φ))
    (hc : HasCompactSupport χ) (hφc : HasCompactSupport φ) (hs : tsupport χ ⊆ Ioc a b)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {τ : ℝ} (hτ : τ ≠ 0)
    {u u' : J} (hu : HasDerivAt (fun t : ℝ => pairTranslate t (E u)) (E u') 0) :
    let A := joinedWaveAmplitudeTest (a := a) (b := b) B D χ φ hχ.continuous hφ.continuous hc hφc
    let A' := joinedWaveAmplitudeTestDeriv (a := a) (b := b) B D χ φ hχ hφ hc hφc
    let P := pairShellAverage (V := Vj) (Ioc a b) measurableSet_Ioc ψ
      (hψ.continuous.integrable_of_hasCompactSupport hψc) τ
    ‖id (α := J) (P (A u')) - A (P u')‖ ≤
      ‖A'‖ * (∫ v : ℝ, (‖deriv ψ v‖ * |v| + ‖ψ v‖)) * ‖u‖ :=
  norm_joinedPairShellAverage_comm_deriv_le hψ hψc hτ _ _
    (hasDerivAt_transConj_localizedWaveTest measurableSet_Ioc hχ hχ' hc hs
      (hasDerivAt_transConj_symmWaveAmplitudeProduct hB hD hφ hφ' hφc)) hu

end Joined

end NLW
