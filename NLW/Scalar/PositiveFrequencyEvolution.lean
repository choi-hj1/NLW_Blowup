module

public import NLW.Scalar.PositiveMetricRemainder
public import NLW.Scalar.PositiveMetricProduct
public import NLW.Scalar.AdjointPair
public import NLW.Scalar.LowCarrierTransition

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Positive-frequency evolution

The carrier consists of the Weyl dispersion applied to the high displacement
and the high drift velocity. Absolute shift estimates for this pair use the
spatial energy of the displacement and the saturated velocity norm.
-/

public section

namespace NLW

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff SchwartzMap

local notation "J" => japaneseBracket
local notation:max "N₂ " f:arg => lpNorm f 2 (volume : Measure Space)

/-- The Fourier representative of `(Λ P₁ w, P₁ Dw)` on a time slice. -/
@[expose] noncomputable def positiveFrequencyState (ν : Measure Space)
    (q : Space → Space → ℂ) (χ : ℝ → ℝ) (H : ℝ) (w v : Space → ℂ) :
    (Space → ℂ) × (Space → ℂ) :=
  (weylFourierOp ν q (fun ξ ↦ carrierP χ H ξ • w ξ), fun ξ ↦ carrierP χ H ξ • v ξ)

/-- Both components use only the displacement energy and the saturated drift
velocity, with constants uniform over the high half-line. -/
theorem memLp_positiveFrequencyState {ν : Measure Space}
    {q : Space → Space → ℂ} {χ : ℝ → ℝ} {H a : ℝ} {w v : Space → ℂ} {A : Space → ℝ}
    (hH : 0 ≤ H) (ha : 0 < a) (hχm : Measurable χ) (hv : Measurable v)
    (hχ : ∀ t, |χ t| ≤ 1) (hz : ∀ t, t ≤ a → χ t = 0)
    (hq : Measurable (Function.uncurry q))
    (hqA : ∀ᵐ z ∂ν, ∀ x, ‖q z x‖ ≤ A z * J x)
    (hA : Integrable (fun z ↦ A z * (2 * J z)) ν)
    (hw : MemLp (fun x ↦ J x • w x) 2 volume)
    (hv₂ : MemLp (fun x ↦ carrierR H x • v x) 2 volume) :
    let Z := positiveFrequencyState ν q χ H w v
    MemLp Z.1 2 volume ∧ MemLp Z.2 2 volume ∧
      N₂ Z.1 + N₂ Z.2 ≤ (∫ z, A z * (2 * J z) ∂ν) * N₂ (fun x ↦ J x • w x) +
        (Real.sqrt 2 / min 1 a) * N₂ (fun x ↦ carrierR H x • v x) := by
  obtain ⟨h₁, hn₁⟩ := memLp_weyl_high_carrierP_field (H := H) hχm hχ hq hqA hA hw
  obtain ⟨h₂, hn₂⟩ := memLp_high_carrierP_velocity hH ha hχm hv hχ hz hv₂
  exact ⟨h₁, h₂, add_le_add hn₁ hn₂⟩

/-- The exact spatial commutator of the drift with the high multiplier,
optionally with a bounded Fourier multiplier on its output. -/
@[expose] noncomputable def positiveVelocityCommutator (μ : Measure Space)
    (H : ℝ) (χ ℓ : ℝ → ℝ) (d : Space → Space → ℂ) (v : Space → ℂ) (x : Space) : ℂ :=
  Complex.I * ∫ z, highCutoffCommutatorKernel H χ ℓ d v x z ∂μ

/-- The velocity commutator is bounded globally on the saturated velocity space.
A left multiplier above the transition gains a power of the scale per extra shift moment. -/
theorem memLp_positiveVelocityCommutator {μ : Measure Space} [SFinite μ]
    {H b gap A : ℝ} {L : ℝ≥0} {χ ℓ : ℝ → ℝ} {d : Space → Space → ℂ} {v : Space → ℂ}
    (m : ℕ) (hH : 0 < H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hgap : 0 < gap) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hℓm : Measurable ℓ) (hv : Measurable v)
    (hℓ : ∀ t, |ℓ t| ≤ 1) (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hleft : ∀ t, t < b + gap → ℓ t = 0)
    (hd : Measurable (Function.uncurry d)) (hdA : ∀ z x, ‖d z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (3 + m)) μ)
    (hv₂ : MemLp (fun x ↦ carrierR H x • v x) 2 volume) :
    let G := fun x ↦ carrierR H x • v x
    let C := A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2)
    MemLp (positiveVelocityCommutator μ H χ (fun _ ↦ 1) d v) 2 volume ∧
    N₂ (positiveVelocityCommutator μ H χ (fun _ ↦ 1) d v) ≤
      (C * ∫ z, J z ^ (3 : ℕ) ∂μ) * N₂ G ∧
    MemLp (positiveVelocityCommutator μ H χ ℓ d v) 2 volume ∧
    N₂ (positiveVelocityCommutator μ H χ ℓ d v) ≤
      (C * (H / gap) ^ m * ∫ z, J z ^ (3 + m) ∂μ) * N₂ G := by
  obtain ⟨_, hglob, hgn⟩ := memLp_high_cutoff_commutator_saturated
    (σ := μ) (ℓ := fun _ ↦ 1) (q := d) (v := v) 0 hH.le hH₁ hb hA hχ
    measurable_const hv (fun _ ↦ by norm_num) hplateau hd
    (by simpa only [Nat.zero_add, pow_one] using hdA)
    (integrable_japaneseBracket_pow_of_le hM (Nat.le_add_right 3 m))
    (by simpa only [pow_zero, one_smul] using hv₂)
  obtain ⟨hloc, hln⟩ := norm_high_cutoff_commutator_saturated_tail_le
    (σ := μ) (q := d) (v := v) 0 m hH hH₁ hb hgap hA hχ hℓm hv hℓ hplateau hleft hd
    (by simpa only [Nat.zero_add, pow_one] using hdA)
    (by simpa only [Nat.zero_add] using hM)
    (by simpa only [pow_zero, one_smul] using hv₂)
  refine ⟨hglob.const_smul Complex.I, ?_, hloc.const_smul Complex.I, ?_⟩
  · change N₂ (Complex.I • (fun x ↦ ∫ z,
        highCutoffCommutatorKernel H χ (fun _ ↦ 1) d v x z ∂μ)) ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
    simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using hgn
  · change N₂ (Complex.I • (fun x ↦ ∫ z,
        highCutoffCommutatorKernel H χ ℓ d v x z ∂μ)) ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul]
    simpa only [Nat.zero_add, pow_one, pow_zero, one_smul] using hln

/-- Above both plateaus the velocity is exactly independent of the choice of
cutoff. The displacement difference is bounded by the separated shift tail. -/
theorem positiveFrequencyState_localized_sub {ν : Measure Space} [SFinite ν]
    {q : Space → Space → ℂ} {χ ψ ℓ : ℝ → ℝ} {H b gap A : ℝ} {w v : Space → ℂ}
    (m : ℕ) (hH : 0 < H) (hgap : 0 < gap) (hA : 0 ≤ A)
    (hχm : Measurable χ) (hψm : Measurable ψ) (hℓm : Measurable ℓ)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hψ : ∀ t, ψ t ∈ Icc (0 : ℝ) 1)
    (hℓ : ∀ t, |ℓ t| ≤ 1)
    (hχ₁ : ∀ t, b ≤ t → χ t = 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (hleft : ∀ t, t < b + gap → ℓ t = 0)
    (hq : Measurable (Function.uncurry q)) (hqA : ∀ z x, ‖q z x‖ ≤ A * J x)
    (hwm : Measurable w) (hw : MemLp (fun x ↦ J x • w x) 2 volume)
    (hM : Integrable (fun z : Space ↦ J z ^ (1 + m)) ν) :
    let Z := positiveFrequencyState ν q χ H w v
    let Y := positiveFrequencyState ν q ψ H w v
    let F := fun x ↦ (carrierP ℓ H x : ℂ) * (Z.1 x - Y.1 x)
    MemLp F 2 volume ∧ N₂ F ≤
      2 * ((A * 2 * (H / gap) ^ m * ∫ z, J z ^ (1 + m) ∂ν) *
        N₂ (fun x ↦ J x • w x)) ∧
    ∀ x, carrierP ℓ H x • (Z.2 x - Y.2 x) = 0 := by
  obtain ⟨_, hχ₂, hχn⟩ := memLp_high_cutoff_commutator (σ := ν) (q := q) (v := w)
    1 m hH hgap hA hχm hℓm hwm hχ hℓ hχ₁ hleft hq
    (by simpa only [pow_one] using hqA) hM (by simpa only [pow_one] using hw)
  obtain ⟨_, hψ₂, hψn⟩ := memLp_high_cutoff_commutator (σ := ν) (q := q) (v := w)
    1 m hH hgap hA hψm hℓm hwm hψ hℓ hψ₁ hleft hq
    (by simpa only [pow_one] using hqA) hM (by simpa only [pow_one] using hw)
  have hmom := integrable_japaneseBracket_pow_of_le hM (Nat.le_add_right 1 m)
  have hAw : Integrable (fun z : Space ↦ A * (2 * J z) ^ (|(1 : ℝ) - 1| + |(1 : ℝ)|)) ν := by
    simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one, pow_one, mul_assoc,
      mul_left_comm A 2] using hmom.const_mul (A * 2)
  have hInt := (memLp_weylShiftIntegral (μ := ν) (v := w) 1 1 hq
    (.of_forall fun z x ↦ by simpa only [Real.rpow_one] using hqA z x) hAw
    (by simpa only [Real.rpow_one] using hw)).1
  let Kχ := highCutoffCommutatorKernel H χ ℓ q w
  let Kψ := highCutoffCommutatorKernel H ψ ℓ q w
  intro Z Y F
  have hOut (x : Space) (hx : carrierP ℓ H x ≠ 0) : b ≤ H * J x :=
    le_trans (le_add_of_nonneg_right hgap.le)
      (le_of_not_gt fun hs ↦ hx (hleft _ hs))
  have hEq : F =ᵐ[volume] (fun x ↦ ∫ z, Kχ x z ∂ν) - fun x ↦ ∫ z, Kψ x z ∂ν := by
    filter_upwards [hInt] with x hx
    have hi (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ : ∀ t, φ t ∈ Icc (0 : ℝ) 1) :
        Integrable (fun z ↦ q z (x - (1 / 2 : ℝ) • z) *
          ((carrierP φ H (x - z) : ℂ) * w (x - z))) ν := by
      have hPm : Measurable (fun z : Space ↦ (carrierP φ H (x - z) : ℂ)) :=
        ((hφm.comp (lipschitzWith_japaneseBracket.continuous.measurable.const_mul H)).comp
          (measurable_const.sub measurable_id)).complex_ofReal
      refine hx.bdd_mul hPm.aestronglyMeasurable (c := 1) (.of_forall fun z ↦ ?_) |>.congr
        (.of_forall fun z ↦ by ring)
      rw [Complex.norm_real, Real.norm_eq_abs, carrierP, abs_of_nonneg (hφ _).1]
      exact (hφ _).2
    change F x = (∫ z, Kχ x z ∂ν) - ∫ z, Kψ x z ∂ν
    dsimp only [Kχ, Kψ]
    rw [integral_high_cutoff_commutator_eq _ _ _ _ _ _ hx (hi χ hχm hχ),
      integral_high_cutoff_commutator_eq _ _ _ _ _ _ hx (hi ψ hψm hψ)]
    change (carrierP ℓ H x : ℂ) * (Z.1 x - Y.1 x) = _
    by_cases he : carrierP ℓ H x = 0
    · simp only [he, Complex.ofReal_zero, zero_mul, sub_self]
    have houtχ : carrierP χ H x = 1 := hχ₁ _ (hOut x he)
    have houtψ : carrierP ψ H x = 1 := hψ₁ _ (hOut x he)
    simp only [houtχ, houtψ, Complex.ofReal_one, one_mul]
    change _ = (carrierP ℓ H x : ℂ) * (Z.1 x - _) -
      (carrierP ℓ H x : ℂ) * (Y.1 x - _)
    ring
  refine ⟨(hχ₂.sub hψ₂).ae_eq hEq.symm, ?_, ?_⟩
  · rw [← toReal_eLpNorm, eLpNorm_congr_ae hEq, toReal_eLpNorm]
    exact (lpNorm_sub_le hχ₂ (by norm_num)).trans (by simpa only [pow_one, two_mul] using (add_le_add hχn hψn))
  · intro x
    by_cases hx : carrierP ℓ H x = 0
    · simp only [hx, zero_smul]
    · change carrierP ℓ H x • (carrierP χ H x • v x - carrierP ψ H x • v x) = 0
      rw [show carrierP χ H x = 1 from hχ₁ _ (hOut x hx),
        show carrierP ψ H x = 1 from hψ₁ _ (hOut x hx), sub_self, smul_zero]

local notation "S" => 𝓢(Space, ℂ)
local notation "U" => unitaryAngularFourier

/-- The coefficient multiplying the high-displacement energy in the metric
Taylor error. -/
@[expose] noncomputable def positiveMetricErrorConstant (ν : Measure Space)
    (b : Fin 3 → Fin 3 → S) {q : Space → Space → ℂ} (hq : WeylAmplitudeBounds q 1) : ℝ :=
  1 + Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) *
      (∫ z, ‖U (positiveMetricCorrectionCoefficient b) z‖) +
    weylSquareRemainderConstant hq * (∫ z, (2 * J z) ^ (6 : ℕ) ∂ν) ^ 2

/-- The absolute shift coefficient in the second-order reciprocal product error. -/
@[expose] noncomputable def positiveReciprocalErrorConstant (μ ν : Measure Space)
    {q p : Space → Space → ℂ} (hp : WeylAmplitudeBounds p (-1))
    (hq : WeylAmplitudeBounds q 1) : ℝ :=
  ((hp.C₂ * hq.C₀ + hp.C₀ * hq.C₂) / 8 + hp.C₁ * hq.C₁ / 4) *
    ((∫ z, weylPairMoment (-2) (-2) z ∂μ) * (∫ z, weylPairMoment (-2) (-2) z ∂ν))

/-- The second-row metric and reciprocal Taylor errors, with the physical
prefactor `H⁻²` retained on the reciprocal Taylor remainder. -/
@[expose] noncomputable def positiveMetricPotentialError (μ ν : Measure Space)
    (b : Fin 3 → Fin 3 → S) (q p : Space → Space → ℂ) (H : ℝ) (V : ℂ) (u : S) :
    Space → ℂ :=
  -(fun x ↦ U (positiveMetricCorrection b u) x -
    weylPairIntegral ν ν (weylSquareRemainderAmplitude q) (U u) x) +
    V • ((H ^ 2)⁻¹ • weylPairIntegral μ ν (weylPairRemainderAmplitude p q) (U u))

/-- The combined metric and scaled reciprocal error costs one scale times the
displacement energy plus the unweighted high displacement. The estimate is
global and allows any measurable contractive left localization. -/
theorem memLp_positiveMetricPotentialError {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q p : Space → Space → ℂ} {H a : ℝ} {V : ℂ} {ℓ : Space → ℂ}
    (b : Fin 3 → Fin 3 → S) (u : S)
    (hq : WeylAmplitudeBounds q 1) (hp : WeylAmplitudeBounds p (-1))
    (hH : 0 < H) (ha : 0 < a)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν)
    (hM : Integrable (weylPairMoment (-2) (-2)) μ)
    (hN : Integrable (weylPairMoment (-2) (-2)) ν)
    (hu₁ : MemLp (fun y ↦ J y • U u y) 2 volume)
    (hzero : ∀ x, H * J x < a → U u x = 0)
    (hℓ : Measurable ℓ) (hℓ₁ : ∀ x, ‖ℓ x‖ ≤ 1) :
    let C := positiveMetricErrorConstant ν b hq
    let K := positiveReciprocalErrorConstant μ ν hp hq
    let F := fun x ↦ ℓ x * positiveMetricPotentialError μ ν b q p H V u x
    MemLp F 2 volume ∧ N₂ F ≤
      C * ((H / a) * N₂ (fun y ↦ J y • U u y)) + ‖V‖ * ((K / a ^ 2) * N₂ (U u)) := by
  intro C K F
  obtain ⟨hm, hn⟩ := memLp_left_positiveMetric_error_of_high_input b u hq hH.le ha
    hν hu₁ hzero hℓ hℓ₁
  obtain ⟨hr, hrn⟩ := memLp_high_reciprocal_pair_remainder hH ha hp hq hM hN
    (U u).continuous.measurable ((U u).memLp 2 (by norm_num)) hzero
  let R := V • ((H ^ 2)⁻¹ • weylPairIntegral μ ν (weylPairRemainderAmplitude p q) (U u))
  have hR : MemLp R 2 volume := (hr.const_smul ((H ^ 2)⁻¹)).const_smul V
  have hdom (x : Space) : ‖ℓ x * R x‖ ≤ ‖R x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hℓ₁ x)
  have hloc := hR.mono (hℓ.aestronglyMeasurable.mul hR.aestronglyMeasurable) (.of_forall hdom)
  have hlocn : N₂ (fun x ↦ ℓ x * R x) ≤ N₂ R := by
    simpa only [lpNorm_norm hR.aestronglyMeasurable] using lpNorm_mono_real hR.norm hdom
  have hRn : N₂ R ≤ ‖V‖ * ((K / a ^ 2) * N₂ (U u)) := by
    dsimp only [R]
    rw [lpNorm_const_smul, coe_nnNorm]
    exact mul_le_mul_of_nonneg_left hrn (norm_nonneg _)
  have hF : F = -(fun x ↦ ℓ x * (U (positiveMetricCorrection b u) x -
      weylPairIntegral ν ν (weylSquareRemainderAmplitude q) (U u) x)) +
      fun x ↦ ℓ x * R x := by
    funext x
    simp only [F, positiveMetricPotentialError, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, R]
  rw [hF]
  exact ⟨hm.neg.add hloc, (lpNorm_add_le hm.neg (by norm_num)).trans
    (by rw [lpNorm_neg]; exact add_le_add hn (hlocn.trans hRn))⟩

private theorem positive_transport_preserves_tests {n : ℕ}
    {B : Fin n → ScalarCoordinates n → ℝ} {p : ScalarCoordinates n → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    ContDiff ℝ ∞ (scalarTransport B p) ∧ HasCompactSupport (scalarTransport B p) := by
  have hdir {f : ScalarCoordinates n → ℂ} (hf : ContDiff ℝ ∞ f)
      (hfc : HasCompactSupport f) (d : ScalarCoordinates n) :
      ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x d) ∧ HasCompactSupport (fun x ↦ fderiv ℝ f x d) :=
    ⟨(hf.fderiv_right (by simp)).clm_apply contDiff_const, hfc.fderiv_apply ℝ d⟩
  have hskew (i : Fin n) : ContDiff ℝ ∞ (scalarSkewDirection (scalarSpatialDirection i) (B i) p) ∧
      HasCompactSupport (scalarSkewDirection (scalarSpatialDirection i) (B i) p) := by
    obtain ⟨hs, hc⟩ := hdir hp hpc (scalarSpatialDirection i)
    obtain ⟨hs', hc'⟩ := hdir ((hB i).smul hp) hpc.smul_left (scalarSpatialDirection i)
    have hc₀ : HasCompactSupport (B i • fun x ↦ fderiv ℝ p x (scalarSpatialDirection i)) :=
      hc.smul_left
    change ContDiff ℝ ∞ ((1 / 2 : ℝ) • _) ∧ HasCompactSupport ((1 / 2 : ℝ) • _)
    exact ⟨(((hB i).smul hs).add hs').const_smul (1 / 2 : ℝ), (hc₀.add hc').smul_left⟩
  have hsum : ∀ s : Finset (Fin n),
      ContDiff ℝ ∞ (∑ i ∈ s, scalarSkewDirection (scalarSpatialDirection i) (B i) p) ∧
      HasCompactSupport (∑ i ∈ s, scalarSkewDirection (scalarSpatialDirection i) (B i) p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (show ContDiff ℝ ∞ (0 : ScalarCoordinates n → ℂ) ∧ HasCompactSupport
          (0 : ScalarCoordinates n → ℂ) from ⟨contDiff_const, HasCompactSupport.zero⟩)
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ⟨(hskew i).1.add ih.1, (hskew i).2.add ih.2⟩
  exact ⟨(hdir hp hpc (1, 0)).1.add (hsum Finset.univ).1,
    (hdir hp hpc (1, 0)).2.add (hsum Finset.univ).2⟩

/-- Split the scalar adjoint identity directly on compact tests. If `v`
represents `(D+c)w` by transposition, its shifted derivative has the metric
and potential of the physical equation. The potential can include the full
time-dependent inverse-square weight. -/
theorem positive_shifted_velocity_weak_of_adjoint {n : ℕ}
    {B : Fin n → ScalarCoordinates n → ℝ} {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {c : ℝ} {V : ScalarCoordinates n → ℝ} {w v f : ScalarCoordinates n → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : LocallyIntegrable w volume)
    (hv : ∀ p : ScalarCoordinates n → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∫ x, v x * star (p x)) =
        -(∫ x, w x * star ((scalarTransport B p - c • p) x)))
    (hweak : ∀ p : ScalarCoordinates n → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∫ x, w x * star (scalarShiftedOperator B g V (-c) p x)) = ∫ x, f x * star (p x))
    (p : ScalarCoordinates n → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hMp : Continuous (scalarDivergenceOperator g p + V • p))
    (hMpc : HasCompactSupport (scalarDivergenceOperator g p + V • p)) :
    -(∫ x, v x * star ((scalarTransport B p - c • p) x)) +
      (∫ x, w x * star ((scalarDivergenceOperator g p + V • p) x)) =
      ∫ x, f x * star (p x) := by
  let P := scalarTransport B p - c • p
  have hD := positive_transport_preserves_tests hB hp hpc
  have hP : ContDiff ℝ ∞ P := hD.1.sub (hp.const_smul c)
  have hPc : HasCompactSupport P := hD.2.sub (show HasCompactSupport ((fun _ : ScalarCoordinates n ↦ c) • p) from hpc.smul_left)
  have hDP := positive_transport_preserves_tests hB hP hPc
  let Q := scalarTransport B P - c • P
  have hQ : Continuous Q := hDP.1.continuous.sub (hP.continuous.const_smul c)
  have hQc : HasCompactSupport Q := hDP.2.sub (show HasCompactSupport ((fun _ : ScalarCoordinates n ↦ c) • P) from hPc.smul_left)
  have hI (u : ScalarCoordinates n → ℂ) (hu : Continuous u) (huc : HasCompactSupport u) :
      Integrable (fun x ↦ w x * star (u x)) := by
    exact hw.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_conj.comp hu) (huc.comp_left (star_zero ℂ))
  have hsplit : (fun x ↦ w x * star (scalarShiftedOperator B g V (-c) p x)) =
      (fun x ↦ w x * star (Q x)) +
      fun x ↦ w x * star ((scalarDivergenceOperator g p + V • p) x) := by
    funext x
    simp only [scalarShiftedOperator, neg_smul, ← sub_eq_add_neg, P, Q, Pi.add_apply,
      star_add, mul_add, add_assoc]
  rw [hv P hP hPc, neg_neg, ← integral_add (hI Q hQ hQc) (hI _ hMp hMpc)]
  exact (congrArg (fun u : ScalarCoordinates n → ℂ ↦ ∫ x, u x) hsplit).symm.trans (hweak p hp hpc)

/-- The exact moving-cutoff term `[D,P₁]u`, before the left
dispersion is applied to the displacement entry. -/
@[expose] noncomputable def positiveCutoffDrift (μ : Measure Space) (H δ : ℝ)
    (χ : ℝ → ℝ) (d : Space → Space → ℂ) (u : Space → ℂ) (x : Space) : ℂ :=
  (↑(deriv χ (H * J x) * (-δ * (H * J x))) : ℂ) * u x +
    positiveVelocityCommutator μ H χ (fun _ ↦ 1) d u x

/-- First row of the positive-frequency evolution on compact Fourier slices.
The exact error is the moving-cutoff commutator followed by the dispersion,
plus the drift factor remainder on the high displacement. -/
theorem ae_positiveFrequencyState_displacement_drift
    {μ ρ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ : ℝ} (hχ : Differentiable ℝ χ)
    (w : ℝ → Space → ℂ)
    (hwd : ∀ x, DifferentiableAt ℝ (fun t ↦ w t x) a)
    (hdw : ∀ x, Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * w a (x - z)) μ)
    (hdP : ∀ x, Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) * w a (x - z))) μ)
    (f : S)
    (hf : ∀ x, f x = (carrierP χ (carrierScale h δ a) x : ℂ) * w a x)
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hfs : HasCompactSupport (f : Space → ℂ))
    (ht : let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hvt : let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      deriv (fun t ↦ v t (x - z)) a) ν)
    (hvd : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      weylFourierOp μ (d a) f (x - z)) ν)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqtI : ∀ η, Integrable (fun z ↦ qt z η) ν)
    (hBracketI : ∀ η, Integrable (fun p ↦ weylPairPoissonAmplitude (d a) (q a) p η) (μ.prod ν))
    (hrI : ∀ η, Integrable (fun z ↦ r z η) ρ)
    (hqI : ∀ η, Integrable (fun z ↦ q a z η) ν)
    (hT : ∀ g : S, Integrable (fun p : Space × Space ↦ qt p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      (f (p.2 - p.1) * star (g p.2))) (ν.prod volume))
    (hB : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      weylPairPoissonAmplitude (d a) (q a) p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hP : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      (r p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
       q a p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2))) *
        (f (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((ρ.prod ν).prod volume))
    (hTl : LocallyIntegrable (weylFourierOp ν qt f) volume)
    (hBl : LocallyIntegrable (weylPairIntegral μ ν (weylPairPoissonAmplitude (d a) (q a)) f) volume)
    (hPl : LocallyIntegrable (weylPairIntegral ρ ν (fun p η ↦ r p.1 η * q a p.2 η) f) volume)
    (hvel : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) *
        weylFourierDrift μ d w a (x - z))) ν)
    (hcut : ∀ x, Integrable (fun z ↦ q a z (x - (1 / 2 : ℝ) • z) *
      positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a) (x - z)) ν) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t)
      (weylFourierDrift μ d w t)
    let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
    weylFourierDrift μ d (fun t ↦ (Z t).1) a =ᵐ[volume]
      weylFourierOp ν (q a) (Z a).2 + weylFourierOp ρ r (Z a).1 +
        (weylFourierOp ν (q a)
          (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a)) := by
  intro Z v
  have hf' : v a = (f : Space → ℂ) := funext fun x ↦ (hf x).symm
  have hfac := ae_weylFourierDrift_sub_eq_metric_factor (v := v) hd hr hq hμ hρ hν
    (hf'.symm ▸ f.continuous) (hf'.symm ▸ hfs) ht hvt
    (by simpa only [hf'] using hvd) f hf' hrRec hqNonzero hqtI hBracketI hrI hqI
    hT hB hP hTl hBl hPl
  have hc (x : Space) : weylFourierDrift μ d v a x =
      (Z a).2 x + positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a) x := by
    have he := weylFourierDrift_carrierP_sub hχ (h := h) (δ := δ) d w x
      (hwd x) (hdw x) (hdP x)
    have he' := sub_eq_iff_eq_add.mp he
    rw [add_comm] at he'
    exact he'
  have hsplit (x : Space) :
      weylFourierOp ν (q a) (weylFourierDrift μ d v a) x =
        weylFourierOp ν (q a) (Z a).2 x +
          weylFourierOp ν (q a)
            (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) x := by
    simp only [weylFourierOp, hc, mul_add]
    exact integral_add (hvel x) (hcut x)
  filter_upwards [hfac] with x hx
  simp only [Pi.add_apply] at hx ⊢
  rw [hsplit x] at hx
  change weylFourierDrift μ d (fun t ↦ (Z t).1) a x - _ = _ at hx
  have hZ : weylFourierOp ν (q a) (v a) = (Z a).1 := by
    congr 1
  rw [hZ] at hx
  linear_combination hx

/-- The spatial velocity commutator has a global spacetime bound and a
spacetime bound with an explicit gain above the transition. The time support
and the upper output frequency do not enter either estimate. -/
theorem memLp_positiveVelocityCommutator_spacetime {τ : Measure ℝ} [SFinite τ]
    {μ : Measure Space} [SFinite μ] {H : ℝ → ℝ} {ε b gap A : ℝ} {L : ℝ≥0}
    {χ ℓ : ℝ → ℝ} {d : ℝ → Space → Space → ℂ} {v : ℝ × Space → ℂ}
    (m : ℕ) (hε : 0 ≤ ε) (hb : 0 ≤ b) (hgap : 0 < gap) (hA : 0 ≤ A)
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ H t ≤ ε)
    (hχ : LipschitzWith L χ) (hℓm : Measurable ℓ) (hv : Measurable v)
    (hℓ : ∀ t, |ℓ t| ≤ 1) (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hleft : ∀ t, t < b + gap → ℓ t = 0)
    (hd : ∀ᵐ t ∂τ, Measurable (Function.uncurry (d t)) ∧
      ∀ z x, ‖d t z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (3 + m)) μ)
    (hv₂ : MemLp (fun x : ℝ × Space ↦ carrierR (H x.1) x.2 • v x) 2 (τ.prod volume))
    (hGm : Measurable (fun x : ℝ × Space ↦ positiveVelocityCommutator μ (H x.1) χ
      (fun _ ↦ 1) (d x.1) (fun y ↦ v (x.1, y)) x.2))
    (hFm : Measurable (fun x : ℝ × Space ↦ positiveVelocityCommutator μ (H x.1) χ
      ℓ (d x.1) (fun y ↦ v (x.1, y)) x.2)) :
    let W := fun x : ℝ × Space ↦ carrierR (H x.1) x.2 • v x
    let G := fun x : ℝ × Space ↦ positiveVelocityCommutator μ (H x.1) χ
      (fun _ ↦ 1) (d x.1) (fun y ↦ v (x.1, y)) x.2
    let F := fun x : ℝ × Space ↦ positiveVelocityCommutator μ (H x.1) χ
      ℓ (d x.1) (fun y ↦ v (x.1, y)) x.2
    let C := A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2)
    (MemLp G 2 (τ.prod volume) ∧
      lpNorm G 2 (τ.prod volume) ≤ (C * ∫ z, J z ^ (3 : ℕ) ∂μ) * lpNorm W 2 (τ.prod volume)) ∧
    (MemLp F 2 (τ.prod volume) ∧ lpNorm F 2 (τ.prod volume) ≤
      (C * (ε / gap) ^ m * ∫ z, J z ^ (3 + m) ∂μ) * lpNorm W 2 (τ.prod volume)) := by
  intro W G F C
  have hWm := hv₂.aestronglyMeasurable
  have hs : ∀ᵐ t ∂τ, MemLp (fun x ↦ W (t, x)) 2 volume := by
    have hi := (memLp_two_iff_integrable_sq_norm hWm).mp hv₂
    filter_upwards [hWm.prodMk_left, hi.prod_right_ae] with t hmt hit
    exact (memLp_two_iff_integrable_sq_norm hmt).mpr hit
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM₀ (k : ℕ) : 0 ≤ ∫ z : Space, J z ^ k ∂μ :=
    integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le k
  have hh : ∀ᵐ t ∂τ,
      (MemLp (fun x ↦ G (t, x)) 2 volume ∧
        N₂ (fun x ↦ G (t, x)) ≤ (C * ∫ z, J z ^ (3 : ℕ) ∂μ) * N₂ (fun x ↦ W (t, x))) ∧
      (MemLp (fun x ↦ F (t, x)) 2 volume ∧ N₂ (fun x ↦ F (t, x)) ≤
        (C * (ε / gap) ^ m * ∫ z, J z ^ (3 + m) ∂μ) * N₂ (fun x ↦ W (t, x))) := by
    filter_upwards [hH, hd, hs] with t ht hdt hWt
    obtain ⟨hg, hgn, hf, hfn⟩ := memLp_positiveVelocityCommutator (μ := μ) (v := fun x ↦ v (t,x))
      m ht.1 ht.2.1 hb hgap hA hχ hℓm (hv.comp measurable_prodMk_left) hℓ hplateau
      hleft hdt.1 hdt.2 hM hWt
    refine ⟨⟨hg, hgn⟩, hf, hfn.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    apply mul_le_mul_of_nonneg_right _ (hM₀ _)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ht.1.le hgap.le)
        (div_le_div_of_nonneg_right ht.2.2 hgap.le) m) hC
  exact ⟨memLp_metric_remainder_of_slice_bound (mul_nonneg hC (hM₀ 3)) hv₂ hGm
      (hh.mono fun _ ht ↦ ht.1),
    memLp_metric_remainder_of_slice_bound
      (mul_nonneg (mul_nonneg hC (pow_nonneg (div_nonneg hε hgap.le) m)) (hM₀ (3 + m)))
      hv₂ hFm (hh.mono fun _ ht ↦ ht.2)⟩

/-- The two compact-test equations for the unshifted velocity have the
physical divergence and potential, with transport damping `-2c Dw` and
zeroth-order term `-c² w`. The weak velocity hypothesis is precisely the
definition of the distributional derivative along the skew transport. -/
theorem positive_velocity_weak_of_adjoint {n : ℕ}
    {B : Fin n → ScalarCoordinates n → ℝ} {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {c : ℝ} {V : ScalarCoordinates n → ℝ} {w v f : ScalarCoordinates n → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hw : LocallyIntegrable w volume)
    (hv : LocallyIntegrable v volume)
    (hvelocity : ∀ p : ScalarCoordinates n → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∫ x, v x * star (p x)) = -(∫ x, w x * star (scalarTransport B p x)))
    (hweak : ∀ p : ScalarCoordinates n → ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
      (∫ x, w x * star (scalarShiftedOperator B g V (-c) p x)) = ∫ x, f x * star (p x))
    (p : ScalarCoordinates n → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hMp : Continuous (scalarDivergenceOperator g p + V • p))
    (hMpc : HasCompactSupport (scalarDivergenceOperator g p + V • p)) :
    -(∫ x, v x * star (scalarTransport B p x)) =
      (∫ x, f x * star (p x)) - (∫ x, w x * star ((scalarDivergenceOperator g p + V • p) x)) -
      (2 * (c : ℂ)) * (∫ x, v x * star (p x)) - (c : ℂ) ^ 2 * (∫ x, w x * star (p x)) := by
  let P (u p : ScalarCoordinates n → ℂ) : ℂ := ∫ x, u x * star (p x)
  let D : (ScalarCoordinates n → ℂ) → ScalarCoordinates n → ℂ := scalarTransport B
  let u := v + c • w
  have hi {u p : ScalarCoordinates n → ℂ} (hu : LocallyIntegrable u volume)
      (hp : Continuous p) (hpc : HasCompactSupport p) : Integrable (fun x ↦ u x * star (p x)) :=
    hu.integrable_smul_right_of_hasCompactSupport (Complex.continuous_conj.comp hp)
      (hpc.comp_left (star_zero ℂ))
  have hP₁ {r : ScalarCoordinates n → ℂ} (hr : Continuous r) (hrc : HasCompactSupport r) :
      P u r = P v r + (c : ℂ) * P w r := by
    change (∫ x, (v x + c • w x) * star (r x)) =
      (∫ x, v x * star (r x)) + (c : ℂ) * ∫ x, w x * star (r x)
    simp only [add_mul, Complex.real_smul, mul_assoc]
    rw [integral_add (hi hv hr hrc) ((hi hw hr hrc).const_mul _), integral_const_mul]
  have hP₂ {w' r : ScalarCoordinates n → ℂ} (hw' : LocallyIntegrable w' volume)
      (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r) :
      P w' (D r - c • r) = P w' (D r) - (c : ℂ) * P w' r := by
    have hD := positive_transport_preserves_tests hB hr hrc
    have hcstar : star (c : ℂ) = c := Complex.conj_ofReal c
    simp only [P, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, star_sub, star_mul',
      hcstar, mul_sub, mul_left_comm (w' _) (c : ℂ)]
    rw [integral_sub (hi hw' hD.1.continuous hD.2)
      ((hi hw' hr.continuous hrc).const_mul _), integral_const_mul]
  have hshift (r : ScalarCoordinates n → ℂ) (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r) :
      P u r = -P w (D r - c • r) := by
    rw [hP₁ hr.continuous hrc, hP₂ hw hr hrc]
    have hv' : P v r = - P w (D r) := hvelocity r hr hrc
    rw [hv']
    ring
  have hsys := positive_shifted_velocity_weak_of_adjoint (v := u) hB hw
    (fun r hr hrc ↦ hshift r hr hrc) hweak p hp hpc hMp hMpc
  change -P u (D p - c • p) + P w (scalarDivergenceOperator g p + V • p) = P f p at hsys
  have hD := positive_transport_preserves_tests hB hp hpc
  have hu : LocallyIntegrable u volume := hv.add (hw.smul c)
  rw [hP₂ hu hp hpc, hP₁ hD.1.continuous hD.2, hP₁ hp.continuous hpc] at hsys
  have hv' : P v p = -P w (D p) := hvelocity p hp hpc
  change -P v (D p) = P f p - P w (scalarDivergenceOperator g p + V • p) -
    (2 * (c : ℂ)) * P v p - (c : ℂ) ^ 2 * P w p
  linear_combination hsys + (c : ℂ) * hv'

/-- Integrate the metric and inverse-square potential errors against the spatial
energy and the unweighted displacement, respectively. Only an upper bound
on the carrier scale over the time domain enters the estimate. -/
theorem memLp_positiveMetricPotentialError_spacetime {τ : Measure ℝ} [SFinite τ]
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q p : ℝ → Space → Space → ℂ} {H : ℝ → ℝ} {a ε C K : ℝ}
    {V : ℝ → ℂ} {ℓ : ℝ × Space → ℂ}
    (b : ℝ → Fin 3 → Fin 3 → S) (u : ℝ → S)
    (hq : ∀ t, WeylAmplitudeBounds (q t) 1) (hp : ∀ t, WeylAmplitudeBounds (p t) (-1))
    (ha : 0 < a) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ ε)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν)
    (hM : Integrable (weylPairMoment (-2) (-2)) μ)
    (hN : Integrable (weylPairMoment (-2) (-2)) ν)
    (hMC : ∀ᵐ t ∂τ, positiveMetricErrorConstant ν (b t) (hq t) ≤ C)
    (hPC : ∀ᵐ t ∂τ, ‖V t‖ * (positiveReciprocalErrorConstant μ ν (hp t) (hq t) / a ^ 2) ≤ K)
    (hu₀ : MemLp (fun z : ℝ × Space ↦ U (u z.1) z.2) 2 (τ.prod volume))
    (hu₁ : MemLp (fun z : ℝ × Space ↦ J z.2 • U (u z.1) z.2) 2 (τ.prod volume))
    (hzero : ∀ᵐ t ∂τ, ∀ x, H t * J x < a → U (u t) x = 0)
    (hℓ : Measurable ℓ) (hℓ₁ : ∀ z, ‖ℓ z‖ ≤ 1)
    (hMm : Measurable (fun z : ℝ × Space ↦ ℓ z *
      (U (positiveMetricCorrection (b z.1) (u z.1)) z.2 -
        weylPairIntegral ν ν (weylSquareRemainderAmplitude (q z.1)) (U (u z.1)) z.2)))
    (hPm : Measurable (fun z : ℝ × Space ↦ ℓ z *
      (V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1)) (U (u z.1)))) z.2)) :
    let F := fun z : ℝ × Space ↦ ℓ z *
      positiveMetricPotentialError μ ν (b z.1) (q z.1) (p z.1) (H z.1) (V z.1) (u z.1) z.2
    MemLp F 2 (τ.prod volume) ∧ lpNorm F 2 (τ.prod volume) ≤
      (C * (ε / a)) * lpNorm (fun z : ℝ × Space ↦ J z.2 • U (u z.1) z.2) 2 (τ.prod volume) +
      K * lpNorm (fun z : ℝ × Space ↦ U (u z.1) z.2) 2 (τ.prod volume) := by
  intro F
  have hMs := memLp_metric_remainder_of_slice_bound
    (mul_nonneg hC (div_nonneg hε ha.le)) hu₁ hMm
  have hMbound : ∀ᵐ t ∂τ,
      MemLp (fun x ↦ ℓ (t, x) * (U (positiveMetricCorrection (b t) (u t)) x -
        weylPairIntegral ν ν (weylSquareRemainderAmplitude (q t)) (U (u t)) x)) 2 volume ∧
      N₂ (fun x ↦ ℓ (t, x) * (U (positiveMetricCorrection (b t) (u t)) x -
        weylPairIntegral ν ν (weylSquareRemainderAmplitude (q t)) (U (u t)) x)) ≤
        C * (ε / a) * N₂ (fun x ↦ J x • U (u t) x) := by
    have hs := (memLp_two_iff_integrable_sq_norm hu₁.aestronglyMeasurable).mp hu₁
    filter_upwards [hH, hMC, hzero, hu₁.aestronglyMeasurable.prodMk_left, hs.prod_right_ae]
      with t ht htC htz htm hti
    have ht₁ := (memLp_two_iff_integrable_sq_norm htm).mpr hti
    obtain ⟨hm, hn⟩ := memLp_left_positiveMetric_error_of_high_input (b t) (u t) (hq t)
      ht.1.le ha hν ht₁ htz (hℓ.comp measurable_prodMk_left) (fun x ↦ hℓ₁ (t, x))
    refine ⟨hm, hn.trans ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right htC
      (mul_nonneg (div_nonneg ht.1.le ha.le) lpNorm_nonneg)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ht.2 ha.le) lpNorm_nonneg) hC)
  have hPs := memLp_metric_remainder_of_slice_bound hK hu₀ hPm
  have hPbound : ∀ᵐ t ∂τ,
      MemLp (fun x ↦ ℓ (t, x) * (V t • ((H t ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p t) (q t)) (U (u t)))) x) 2 volume ∧
      N₂ (fun x ↦ ℓ (t, x) * (V t • ((H t ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p t) (q t)) (U (u t)))) x) ≤
        K * N₂ (U (u t)) := by
    filter_upwards [hH, hPC, hzero] with t ht htK htz
    obtain ⟨hr, hn⟩ := memLp_high_reciprocal_pair_remainder ht.1 ha (hp t) (hq t) hM hN
      (U (u t)).continuous.measurable ((U (u t)).memLp 2 (by norm_num)) htz
    let R := V t • ((H t ^ 2)⁻¹ •
      weylPairIntegral μ ν (weylPairRemainderAmplitude (p t) (q t)) (U (u t)))
    have hm : MemLp R 2 volume := (hr.const_smul ((H t ^ 2)⁻¹)).const_smul _
    have hd (x : Space) : ‖ℓ (t, x) * R x‖ ≤ ‖R x‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hℓ₁ (t, x))
    have hL : N₂ (fun x ↦ ℓ (t, x) * R x) ≤ N₂ R := by
      simpa only [lpNorm_norm hm.aestronglyMeasurable] using lpNorm_mono_real hm.norm hd
    refine ⟨hm.mono ((hℓ.comp measurable_prodMk_left).aestronglyMeasurable.mul
      hm.aestronglyMeasurable) (.of_forall hd), hL.trans ?_⟩
    change lpNorm (V t • _) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnNorm]
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htK lpNorm_nonneg)
  obtain ⟨hm, hmn⟩ := hMs hMbound
  obtain ⟨hp', hpn⟩ := hPs hPbound
  have hF : F = -(fun z : ℝ × Space ↦ ℓ z *
      (U (positiveMetricCorrection (b z.1) (u z.1)) z.2 -
        weylPairIntegral ν ν (weylSquareRemainderAmplitude (q z.1)) (U (u z.1)) z.2)) +
      (fun z : ℝ × Space ↦ ℓ z * (V z.1 • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral μ ν (weylPairRemainderAmplitude (p z.1) (q z.1)) (U (u z.1)))) z.2) := by
    funext z
    simp only [F, positiveMetricPotentialError, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg]
  rw [hF]
  exact ⟨hm.neg.add hp', (lpNorm_add_le hm.neg (by norm_num)).trans
    (by rw [lpNorm_neg]; exact add_le_add hmn hpn)⟩

/-- Reconstruct the Poisson amplitude as a sum of products of the spatial
and frequency derivative integrals. Each summand uses two separate shifts. -/
theorem weylPairShiftSymbol_poisson_eq_basis_sum
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (p q : Space → Space → ℂ) (y ξ : Space)
    (e : OrthonormalBasis (Fin 3) ℝ Space) :
    let A := fun r i z ↦ radianPhase y z * fderiv ℝ (r z) ξ (e i)
    let B := fun r i z ↦ radianPhase y z * (Complex.I * (e.repr z i : ℂ) * r z ξ)
    (∀ i, Integrable (A p i) μ) → (∀ i, Integrable (B p i) μ) →
    (∀ i, Integrable (A q i) ν) → (∀ i, Integrable (B q i) ν) →
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ =
      ∑ i, ((∫ z, A p i z ∂μ) * (∫ z, B q i z ∂ν) -
        (∫ z, B p i z ∂μ) * (∫ z, A q i z ∂ν)) := by
  intro A B hpA hpB hqA hqB
  have hterm (s : Space × Space) :
      radianPhase y (s.1 + s.2) * weylPairPoissonAmplitude p q s ξ =
        ∑ i, (A p i s.1 * B q i s.2 - B p i s.1 * A q i s.2) := by
    have hlinear (r : Space → Space → ℂ) (z t : Space) :
        fderiv ℝ (r z) ξ t = ∑ i, (e.repr t i : ℂ) * fderiv ℝ (r z) ξ (e i) := by
      nth_rw 1 [← e.sum_repr t]
      simp only [map_sum, map_smul, Complex.real_smul]
    rw [weylPairPoissonAmplitude, hlinear p, hlinear q, radianPhase_add,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [A, B]
    ring
  simp_rw [weylPairShiftSymbol, hterm]
  have hi (i : Fin 3) : Integrable (fun z : Space × Space ↦
      A p i z.1 * B q i z.2 - B p i z.1 * A q i z.2) (μ.prod ν) :=
    ((hpA i).mul_prod (hqB i)).sub ((hpB i).mul_prod (hqA i))
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub ((hpA i).mul_prod (hqB i)) ((hpB i).mul_prod (hqA i)),
    integral_prod_mul (A p i) (B q i), integral_prod_mul (B p i) (A q i)]

/-- The Fourier shift bracket of a dispersion and a scalar function of that
dispersion vanishes when their shift derivatives realize the corresponding
physical derivatives. In particular the scalar function may be the smoothly
extended reciprocal. -/
theorem weylPairShiftSymbol_poisson_eq_zero_of_comp
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (p q : Space → Space → ℂ) (y ξ : Space)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (lam : Space → Space → ℝ)
    (ψ : ℝ → ℝ) (hψ : DifferentiableAt ℝ ψ (lam y ξ)) :
    let A := fun r i z ↦ radianPhase y z * fderiv ℝ (r z) ξ (e i)
    let B := fun r i z ↦ radianPhase y z * (Complex.I * (e.repr z i : ℂ) * r z ξ)
    (∀ i, Integrable (A p i) μ) → (∀ i, Integrable (B p i) μ) →
    (∀ i, Integrable (A q i) ν) → (∀ i, Integrable (B q i) ν) →
    (∀ i, DifferentiableAt ℝ (fun t : ℝ ↦ lam y (ξ + t • e i)) 0) →
    (∀ i, DifferentiableAt ℝ (fun t : ℝ ↦ lam (y + t • e i) ξ) 0) →
    (∀ i, (∫ z, A p i z ∂μ) = ↑(deriv (fun t : ℝ ↦ ψ (lam y (ξ + t • e i))) 0)) →
    (∀ i, (∫ z, B p i z ∂μ) = ↑(deriv (fun t : ℝ ↦ ψ (lam (y + t • e i) ξ)) 0)) →
    (∀ i, (∫ z, A q i z ∂ν) = ↑(deriv (fun t : ℝ ↦ lam y (ξ + t • e i)) 0)) →
    (∀ i, (∫ z, B q i z ∂ν) = ↑(deriv (fun t : ℝ ↦ lam (y + t • e i) ξ) 0)) →
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ = 0 := by
  intro A B hpA hpB hqA hqB hξ hy hpξ hpy hqξ hqy
  rw [weylPairShiftSymbol_poisson_eq_basis_sum p q y ξ e hpA hpB hqA hqB]
  apply Finset.sum_eq_zero
  intro i _
  rw [hpξ i, hpy i, hqξ i, hqy i]
  have h₁ : HasDerivAt ψ (deriv ψ (lam y ξ)) (lam y ((ξ : Space) + (0 : ℝ) • e i)) := by
    simpa only [zero_smul, add_zero] using hψ.hasDerivAt
  have h₂ : HasDerivAt ψ (deriv ψ (lam y ξ)) (lam (y + (0 : ℝ) • e i) ξ) := by
    simpa only [zero_smul, add_zero] using hψ.hasDerivAt
  have hξ' : deriv (fun t : ℝ ↦ ψ (lam y (ξ + t • e i))) 0 =
      deriv ψ (lam y ξ) * deriv (fun t : ℝ ↦ lam y (ξ + t • e i)) 0 :=
    (h₁.comp 0 (hξ i).hasDerivAt).deriv
  have hy' : deriv (fun t : ℝ ↦ ψ (lam (y + t • e i) ξ)) 0 =
      deriv ψ (lam y ξ) * deriv (fun t : ℝ ↦ lam (y + t • e i) ξ) 0 :=
    (h₂.comp 0 (hy i).hasDerivAt).deriv
  rw [hξ', hy', Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- A constant reconstructed Weyl symbol acts by ordinary scalar
multiplication, even when represented by a two-shift amplitude. -/
theorem ae_weylPairIntegral_eq_const_mul_of_symbol
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (A : Space × Space → Space → ℂ) (f : S) (c : ℂ)
    (hA : ∀ ξ, Integrable (fun p ↦ A p ξ) (μ.prod ν))
    (hrec : ∀ y ξ, weylPairShiftSymbol μ ν A y ξ = c)
    (hI : ∀ g : S, Integrable (fun p : (Space × Space) × Space ↦
      A p.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        (f (p.2 - (p.1.1 + p.1.2)) * star (g p.2))) ((μ.prod ν).prod volume))
    (hL : LocallyIntegrable (weylPairIntegral μ ν A f) volume) :
    weylPairIntegral μ ν A f =ᵐ[volume] fun x ↦ c * f x := by
  apply ae_eq_of_integral_contDiff_smul_eq hL
    (((f.memLp 2 (by norm_num)).const_smul c).locallyIntegrable (by norm_num))
  intro g hg hgc
  let gℂ := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  let s : Space × Space → Space := fun z ↦ z.1 + z.2
  let σ : Measure Space := Measure.dirac 0
  have hdirac : Integrable (fun p : Space × Space ↦ c *
      (f (p.2 - p.1) * star (gℂ p.2))) (σ.prod volume) := by
    let E : Space → Space × Space := Prod.mk 0
    have hm : MeasurableEmbedding E := measurableEmbedding_prodMk_left _
    simp only [σ, Measure.dirac_prod]
    apply hm.integrable_map_iff.mpr
    refine (((f.memLp 2 (by norm_num)).integrable_mul (gℂ.memLp 2 (by norm_num)).star).const_mul c).congr
      (.of_forall fun x ↦ ?_)
    change c * ((f : Space → ℂ) * star (gℂ : Space → ℂ)) x = c * (f (x - 0) * star (gℂ x))
    rw [Pi.mul_apply, Pi.star_apply, sub_zero]
  have ha := integral_radian_weyl_pairing (σ := μ.prod ν) s (measurable_fst.add measurable_snd)
    A f gℂ hA (hI gℂ)
  have hb := integral_radian_weyl_pairing (σ := σ) id measurable_id (fun _ _ ↦ c) f gℂ
    (fun _ ↦ integrable_const _) hdirac
  have hbr (y : Space) : (∫ z, radianPhase y (id z) * c ∂σ) = c := by
    simp only [σ, integral_dirac, id_eq, radianPhase, inner_zero_right, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
  simp_rw [hbr] at hb
  simp_rw [show ∀ y ξ, (∫ z, radianPhase y (s z) * A z ξ ∂(μ.prod ν)) = c from hrec] at ha
  have hab := ha.trans hb.symm
  have hgℂ (ξ : Space) : star (gℂ ξ) = (g ξ : ℂ) := Complex.conj_ofReal _
  simpa only [s, starRingEnd_apply, hgℂ, id_eq, σ, integral_dirac, sub_zero, Complex.real_smul,
    weylPairIntegral, mul_assoc, mul_comm (↑(g _) : ℂ)] using hab

/-- The first Weyl correction is a scalar multiple of the reconstructed
Poisson bracket. The remaining term is the pointwise product of the two
reconstructed symbols. -/
theorem weylPairShiftSymbol_taylor_eq_mul_add_poisson
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] (p q : Space → Space → ℂ)
    (y ξ : Space)
    (hp : Integrable (fun z ↦ radianPhase y z * p z ξ) μ)
    (hq : Integrable (fun z ↦ radianPhase y z * q z ξ) ν)
    (hB : Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude p q z ξ) (μ.prod ν)) :
    weylPairShiftSymbol μ ν (weylPairTaylorAmplitude p q) y ξ =
      weylShiftSymbol μ p y ξ * weylShiftSymbol ν q y ξ +
        (-(Complex.I / 2)) * weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ := by
  have hpt (z : Space × Space) :
      radianPhase y (z.1 + z.2) * weylPairTaylorAmplitude p q z ξ =
        (radianPhase y z.1 * p z.1 ξ) * (radianPhase y z.2 * q z.2 ξ) +
          (-(Complex.I / 2)) *
            (radianPhase y (z.1 + z.2) * weylPairPoissonAmplitude p q z ξ) := by
    simp only [weylPairTaylorAmplitude, weylShiftCorrection, weylPairPoissonAmplitude,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      radianPhase_add]
    linear_combination (radianPhase y z.1 * radianPhase y z.2 *
      (fderiv ℝ (p z.1) ξ z.2 * q z.2 ξ - p z.1 ξ * fderiv ℝ (q z.2) ξ z.1) / 2) *
      Complex.I_sq
  simp_rw [weylPairShiftSymbol, hpt]
  rw [integral_add (hp.mul_prod hq) (hB.const_mul _), integral_const_mul,
    integral_prod_mul (fun z ↦ radianPhase y z * p z ξ) (fun z ↦ radianPhase y z * q z ξ)]
  rfl

/-- The reciprocal product on a compact Fourier slice after cancellation of the
Poisson term. The same inverse-square scale multiplies the physical potential
and the second-order pair error. -/
theorem ae_scaled_weyl_reciprocal_pair_sub
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : Space → Space → ℂ} (f : S) (H : ℝ) (V : ℂ)
    (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    (hμ : Integrable (weylPairMoment (-2) (-2)) μ)
    (hν : Integrable (weylPairMoment (-2) (-2)) ν)
    (hfs : HasCompactSupport (f : Space → ℂ))
    (hpI : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * p z ξ) μ)
    (hqI : ∀ y ξ, Integrable (fun z ↦ radianPhase y z * q z ξ) ν)
    (hBI : ∀ y ξ, Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude p q z ξ) (μ.prod ν))
    (hrec : ∀ y ξ, weylShiftSymbol μ p y ξ * weylShiftSymbol ν q y ξ = 1)
    (hB : ∀ y ξ, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ = 0)
    (hA : ∀ ξ, Integrable (fun z ↦ weylPairTaylorAmplitude p q z ξ) (μ.prod ν))
    (hI : ∀ g : S, Integrable (fun z : (Space × Space) × Space ↦
      weylPairTaylorAmplitude p q z.1 (z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2)) *
        (f (z.2 - (z.1.1 + z.1.2)) * star (g z.2))) ((μ.prod ν).prod volume))
    (hL : LocallyIntegrable (weylPairIntegral μ ν (weylPairTaylorAmplitude p q) f) volume) :
    (fun x ↦ V • ((H ^ 2)⁻¹ • (weylFourierOp μ p (weylFourierOp ν q f) x - f x)))
      =ᵐ[volume] V • ((H ^ 2)⁻¹ • weylPairIntegral μ ν (weylPairRemainderAmplitude p q) f) := by
  have hsym (y ξ : Space) : weylPairShiftSymbol μ ν (weylPairTaylorAmplitude p q) y ξ = 1 := by
    rw [weylPairShiftSymbol_taylor_eq_mul_add_poisson p q y ξ (hpI y ξ) (hqI y ξ)
      (hBI y ξ), hrec, hB, mul_zero, add_zero]
  have hPrincipal := ae_weylPairIntegral_eq_const_mul_of_symbol
    (weylPairTaylorAmplitude p q) f 1 hA hsym hI hL
  have ho : (-1 : ℝ) + 1 - 2 = -2 := by norm_num
  filter_upwards [hPrincipal] with x hx
  simp only [one_mul] at hx
  rw [weyl_fourier_op_comp_eq_pair_taylor_add_remainder (-2) hp hq
    (by norm_num) (by norm_num) (by rwa [ho]) (by rwa [ho])
    f.continuous.measurable hfs (f.norm_le_seminorm ℝ) x, hx, add_sub_cancel_left]
  rfl

/-- Changing an order-minus-one amplitude below a scaled threshold contributes
only separated shifts when the order-one factor acts first on a high input.
Even with the inverse-square prefactor, the error gains one power of the scale
per moment beyond three. The left output can include the whole frequency space. -/
theorem memLp_scaled_reciprocal_extension_error
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {d q : Space → Space → ℂ} {f : Space → ℂ} {H b gap A B : ℝ}
    (m : ℕ) (hH : 0 < H) (hgap : 0 < gap) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : Measurable (Function.uncurry d)) (hq : Measurable (Function.uncurry q))
    (hdA : ∀ z x, ‖d z x‖ ≤ A / J x) (hqB : ∀ z x, ‖q z x‖ ≤ B * J x)
    (hdzero : ∀ z x, b ≤ H * J x → d z x = 0)
    (hfzero : ∀ x, H * J x < b + gap → f x = 0)
    (hf : Measurable f) (hf₂ : MemLp f 2 volume)
    (hμ : Integrable (fun z : Space ↦ (2 * J z) ^ (m + 3)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (m + 3)) ν) :
    let R := (H ^ 2)⁻¹ • weylPairIntegral μ ν
      (fun s ξ ↦ weylComposeAmplitude d q s.1 s.2 ξ) f
    MemLp R 2 volume ∧ N₂ R ≤
      (A * B * ((H / gap) ^ m / gap ^ 2) *
        ((∫ z, (2 * J z) ^ (m + 3) ∂μ) * (∫ z, (2 * J z) ^ (m + 3) ∂ν))) * N₂ f := by
  let W (z : Space) := 2 * J z
  let C := A * B * ((H / gap) ^ m / gap ^ 2)
  let s (p : Space × Space) := p.1 + p.2
  let K (x : Space) (p : Space × Space) :=
    (H ^ 2)⁻¹ • (weylComposeAmplitude d q p.1 p.2 (x - (1 / 2 : ℝ) • s p) *
      f (x - s p))
  let M (p : Space × Space) := C * (W p.1 ^ (m + 3) * W p.2 ^ (m + 3))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW (z : Space) : 1 + ‖z‖ ≤ W z := by
    simpa only [W, two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
  have hW₀ (z : Space) : 0 ≤ W z := (add_nonneg zero_le_one (norm_nonneg _)).trans (hW z)
  have hWs (z w : Space) : 1 + ‖z‖ + ‖w‖ ≤ W z * W w := by
    calc
      _ ≤ (1 + ‖z‖) * (1 + ‖w‖) := by nlinarith only [mul_nonneg (norm_nonneg z) (norm_nonneg w)]
      _ ≤ _ := mul_le_mul (hW z) (hW w) (by positivity) (hW₀ _)
  have hKm : Measurable (Function.uncurry K) := by
    dsimp only [Function.uncurry, K, s, weylComposeAmplitude]
    fun_prop
  have hMm : Measurable M := by
    have hWm : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2
    exact (((hWm.comp measurable_fst).pow_const _).mul ((hWm.comp measurable_snd).pow_const _)).const_mul C
  have hdom (x : Space) (p : Space × Space) : ‖K x p‖ ≤ M p * ‖f (x - s p)‖ := by
    let y := x - s p
    let η := x - (1 / 2 : ℝ) • s p
    let ηd := η + (1 / 2 : ℝ) • p.2
    let ηq := η - (1 / 2 : ℝ) • p.1
    change ‖(H ^ 2)⁻¹ • (d p.1 ηd * q p.2 ηq * f y)‖ ≤ M p * ‖f y‖
    by_cases hy : f y = 0
    · simp only [hy, mul_zero, smul_zero, norm_zero, le_refl]
    by_cases hz : b ≤ H * J ηd
    · rw [hdzero _ _ hz, zero_mul, zero_mul, smul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC (mul_nonneg (pow_nonneg (hW₀ _) _) (pow_nonneg (hW₀ _) _)))
        (norm_nonneg _)
    have hdist (u v : Space) : |J u - J v| ≤ ‖u - v‖ := by
      simpa only [add_comm v (u - v), sub_add_cancel] using abs_japaneseBracket_add_sub_le v (u - v)
    have hd₁ : ‖y - ηd‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      have he : y - ηd = -(1 / 2 : ℝ) • p.1 - p.2 := by dsimp only [y, ηd, η, s]; module
      rw [he]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    have hd₂ : ‖ηq - ηd‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      have he : ηq - ηd = -(1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.2 := by
        dsimp only [ηq, ηd]; module
      rw [he]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
        (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
    have hgap' : gap / H ≤ W p.1 * W p.2 := by
      rw [div_le_iff₀ hH]
      have hy' := le_of_not_gt (fun h ↦ hy (hfzero y h))
      have hbr := (le_abs_self (J y - J ηd)).trans ((hdist y ηd).trans hd₁)
      have hu := mul_le_mul_of_nonneg_left hbr hH.le
      have hv := mul_le_mul_of_nonneg_left (hWs p.1 p.2) hH.le
      linarith only [lt_of_not_ge hz, hy', hu, hv, hH]
    have hcmp : J ηq ≤ J ηd * (W p.1 * W p.2) := by
      calc
        _ ≤ J ηd + (‖p.1‖ + ‖p.2‖) := by
          have hb' := (le_abs_self (J ηq - J ηd)).trans ((hdist ηq ηd).trans hd₂)
          linarith only [hb']
        _ ≤ J ηd * (1 + ‖p.1‖ + ‖p.2‖) := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr (one_le_japaneseBracket ηd))
            (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hWs p.1 p.2) (japaneseBracket_pos _).le
    have hdq : ‖d p.1 ηd‖ * ‖q p.2 ηq‖ ≤ A * B * (W p.1 * W p.2) := by
      calc
        _ ≤ (A / J ηd) * (B * J ηq) :=
          mul_le_mul (hdA _ _) (hqB _ _) (norm_nonneg _) (div_nonneg hA (japaneseBracket_pos _).le)
        _ ≤ (A / J ηd) * (B * (J ηd * (W p.1 * W p.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp hB)
            (div_nonneg hA (japaneseBracket_pos _).le)
        _ = _ := by field_simp [(japaneseBracket_pos ηd).ne']
    have hfac : 1 ≤ (H / gap) * (W p.1 * W p.2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hgap, one_mul]
      exact (div_le_iff₀ hH).mp hgap' |>.trans_eq (mul_comm _ _)
    have hinv : (H ^ 2)⁻¹ ≤ ((H / gap) ^ m / gap ^ 2) * (W p.1 * W p.2) ^ (m + 2) := by
      calc
        _ ≤ (H ^ 2)⁻¹ * ((H / gap) * (W p.1 * W p.2)) ^ (m + 2) :=
          le_mul_of_one_le_right (inv_nonneg.mpr (sq_nonneg _)) (one_le_pow₀ hfac)
        _ = _ := by rw [mul_pow, pow_add (H / gap)]; field_simp [hH.ne', hgap.ne']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg H)), norm_mul, norm_mul]
    calc
      _ ≤ (((H / gap) ^ m / gap ^ 2) * (W p.1 * W p.2) ^ (m + 2)) *
          (A * B * (W p.1 * W p.2) * ‖f y‖) :=
        mul_le_mul hinv (mul_le_mul_of_nonneg_right hdq (norm_nonneg _)) (by positivity)
          (mul_nonneg (div_nonneg (pow_nonneg (div_nonneg hH.le hgap.le) _) (sq_nonneg _))
            (pow_nonneg (mul_nonneg (hW₀ _) (hW₀ _)) _))
      _ = M p * ‖f y‖ := by
        dsimp only [M, C]
        rw [show m + 3 = (m + 2) + 1 by omega, ← mul_pow, pow_succ]
        ring
  obtain ⟨_, hm, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := μ.prod ν) (s := s) (K := K) (B := M) (measurable_fst.add measurable_snd)
    hKm hMm ((hμ.mul_prod hν).const_mul C)
    (fun p ↦ mul_nonneg hC (mul_nonneg (pow_nonneg (hW₀ _) _) (pow_nonneg (hW₀ _) _)))
    hf hf₂ hdom
  intro R
  have hR : R = fun x ↦ ∫ p, K x p ∂(μ.prod ν) := by
    funext x
    simp only [R, Pi.smul_apply, weylPairIntegral, K, s, integral_smul]
  rw [hR]
  refine ⟨hm, hn.trans_eq ?_⟩
  dsimp only [M]
  rw [integral_const_mul, integral_prod_mul (fun z ↦ W z ^ (m + 3)) (fun z ↦ W z ^ (m + 3))]

/-- On a compact Fourier slice the metric and unextended reciprocal errors
are the physical second-row correction. The physical divergence retains its
full order-zero correction, and the reciprocal composition retains the same
inverse-square prefactor as the physical potential. -/
theorem ae_positiveMetricPotentialError_eq_operator_difference
    {μ : Measure Space} [IsFiniteMeasure μ] {p q : Space → Space → ℂ}
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S)
    (a : Space → S) (L : Space → ℂ) (u : S) (H : ℝ) (V : ℂ)
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ z, 0 ≤ ρ z) (hρi : Integrable ρ)
    (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    (hatom : ∀ η, q 0 η = L η)
    (hdensity : ∀ z ≠ 0, ∀ η, ρ z • q z η =
      (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) : ℂ) * U (a η) z)
    (hconstant : ∀ η, L η ^ 2 = 1 + ∑ i : Fin 3, ∑ j : Fin 3,
      b₀ i j * (η i : ℂ) * (η j : ℂ))
    (hsquare : ∀ η y : Space, (L η + a η y) ^ 2 = L η ^ 2 +
      ∑ i : Fin 3, ∑ j : Fin 3, ((η i : ℂ) * (η j : ℂ)) * b i j y) :
    let ν : Measure Space := Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    Integrable (fun z : Space ↦ (2 * J z) ^ (6 : ℕ)) ν →
    Integrable (weylPairMoment (-2) (-2)) μ →
    Integrable (weylPairMoment (-2) (-2)) ν →
    HasCompactSupport (U u : Space → ℂ) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y z * p z ξ) μ) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y z * q z ξ) ν) →
    (∀ y ξ, Integrable (fun z ↦ radianPhase y (z.1 + z.2) *
      weylPairPoissonAmplitude p q z ξ) (μ.prod ν)) →
    (∀ y ξ, weylShiftSymbol μ p y ξ * weylShiftSymbol ν q y ξ = 1) →
    (∀ y ξ, weylPairShiftSymbol μ ν (weylPairPoissonAmplitude p q) y ξ = 0) →
    (∀ ξ, Integrable (fun z ↦ weylPairTaylorAmplitude p q z ξ) (μ.prod ν)) →
    (∀ g : S, Integrable (fun z : (Space × Space) × Space ↦
      weylPairTaylorAmplitude p q z.1 (z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2)) *
        (U u (z.2 - (z.1.1 + z.1.2)) * star (g z.2))) ((μ.prod ν).prod volume)) →
    LocallyIntegrable (weylPairIntegral μ ν (weylPairTaylorAmplitude p q) (U u)) volume →
    let Z := weylFourierOp ν q (U u)
    positiveMetricPotentialError μ ν b q p H V u =ᵐ[volume]
      fun x ↦ (weylFourierOp ν q Z x - U (positiveMetricDivergence b₀ b u) x) +
        V • ((H ^ 2)⁻¹ • (weylFourierOp μ p Z x - U u x)) := by
  intro ν hν hM hN hfs hpI hqI hBI hrec hB hA hI hL Z
  have hρf : IsFiniteMeasure (volume.withDensity (fun z : Space ↦ ENNReal.ofReal (ρ z))) :=
    isFiniteMeasure_withDensity_ofReal hρi.hasFiniteIntegral
  have : IsFiniteMeasure ν := by
    change IsFiniteMeasure (Measure.dirac 0 + volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    infer_instance
  have hP := ae_scaled_weyl_reciprocal_pair_sub (U u) H V hp hq hM hN hfs
    hpI hqI hBI hrec hB hA hI hL
  filter_upwards [hP] with x hx
  have hM' := fourier_positiveMetric_sub_weyl_square b₀ b a L u x hq hρ hρ₀ hρi
    hν hatom hdensity hconstant hsquare
  change U (positiveMetricDivergence b₀ b u) x - weylFourierOp ν q Z x =
    U (positiveMetricCorrection b u) x -
      weylPairIntegral ν ν (weylSquareRemainderAmplitude q) (U u) x at hM'
  change V • ((H ^ 2)⁻¹ • (weylFourierOp μ p Z x - U u x)) = _ at hx
  simp only [positiveMetricPotentialError, Pi.add_apply, Pi.neg_apply]
  rw [← hx, ← hM', neg_sub]

/-- The cutoff is constant near every output strictly above its plateau.
Consequently the localized moving-cutoff commutator is exactly the spatial
kernel with the left multiplier inserted. -/
theorem positiveCutoffDrift_left_eq_velocityCommutator
    (μ : Measure Space) {χ ℓ : ℝ → ℝ} {H δ b gap : ℝ}
    (hgap : 0 < gap) (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hleft : ∀ t, t < b + gap → ℓ t = 0)
    (d : Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    (carrierP ℓ H x : ℂ) * positiveCutoffDrift μ H δ χ d v x =
      positiveVelocityCommutator μ H χ ℓ d v x := by
  have hK (z : Space) :
      highCutoffCommutatorKernel H χ ℓ d v x z =
        (carrierP ℓ H x : ℂ) * highCutoffCommutatorKernel H χ (fun _ ↦ 1) d v x z := by
    simp only [highCutoffCommutatorKernel, show carrierP (fun _ ↦ 1) H x = 1 from rfl,
      Complex.ofReal_one, one_mul]
    ring
  simp only [positiveCutoffDrift, positiveVelocityCommutator, hK, integral_const_mul]
  by_cases hx : H * J x < b + gap
  · have hl : carrierP ℓ H x = 0 := hleft _ hx
    simp only [hl, Complex.ofReal_zero, zero_mul, mul_zero]
  · have hb : b < H * J x := (lt_add_of_pos_right b hgap).trans_le (le_of_not_gt hx)
    have hχ : deriv χ (H * J x) = 0 := by
      apply HasDerivAt.deriv
      exact (hasDerivAt_const (H * J x) (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi b, Ioi_mem_nhds hb, fun t ht ↦ hplateau t (le_of_lt ht)⟩)
    rw [hχ, zero_mul, Complex.ofReal_zero, zero_mul, zero_add]
    ring

/-- The second component of the positive-frequency state has the exact
moving-cutoff commutator when the transport is moved through the multiplier. -/
theorem positiveFrequencyState_velocity_drift {μ ν : Measure Space}
    {χ : ℝ → ℝ} {h δ a : ℝ} (hχ : Differentiable ℝ χ)
    (d q : ℝ → Space → Space → ℂ) (w v : ℝ → Space → ℂ) (x : Space)
    (hv : DifferentiableAt ℝ (fun t ↦ v t x) a)
    (h₀ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) μ)
    (h₁ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) * v a (x - z))) μ) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t) (v t)
    let H := carrierScale h δ a
    weylFourierDrift μ d (fun t ↦ (Z t).2) a x =
      (carrierP χ H x : ℂ) * weylFourierDrift μ d v a x +
        positiveCutoffDrift μ H δ χ (d a) (v a) x := by
  intro Z H
  have hw := sub_eq_iff_eq_add.mp (weylFourierDrift_carrierP_sub hχ
    (h := h) (δ := δ) d v x hv h₀ h₁)
  rw [add_comm] at hw
  exact hw

/-- Exact velocity-row cutoff identity with the physical divergence and
potential on the high displacement. Here the source is the residual of the
uncut scalar operator. The spatial metric commutator uses its exact
midpoint amplitude, including the zeroth-order correction. -/
theorem positiveFrequencyState_velocity_physical_row {μ ν : Measure Space}
    {χ : ℝ → ℝ} {h δ a : ℝ} (hχ : Differentiable ℝ χ)
    (d q : ℝ → Space → Space → ℂ) (w : ℝ → Space → ℂ) (v : ℝ → Space → ℂ)
    (b₀ : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → Fin 3 → S)
    (u u₁ : S) (c V : ℂ) (g : Space → ℂ)
    (hu : ∀ x, w a x = U u x)
    (hu₁ : ∀ x, U u₁ x = (carrierP χ (carrierScale h δ a) x : ℂ) * U u x)
    (x : Space)
    (hv : DifferentiableAt ℝ (fun t ↦ v t x) a)
    (h₀ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) * v a (x - z)) μ)
    (h₁ : Integrable (fun z ↦ d a z (x - (1 / 2 : ℝ) • z) *
      ((carrierP χ (carrierScale h δ a) (x - z) : ℂ) * v a (x - z))) μ) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t) (v t)
    let H := carrierScale h δ a
    let V₂ := V * ((H : ℂ) ^ 2)⁻¹
    let f := fun y ↦ weylFourierDrift μ d v a y + (2 * c) * v a y +
      U (positiveMetricDivergence b₀ b u) y + V₂ * w a y + g y
    weylFourierDrift μ d (fun t ↦ (Z t).2) a x =
      -U (positiveMetricDivergence b₀ b u₁) x - V₂ * U u₁ x - (2 * c) * (Z a).2 x +
        ((carrierP χ H x : ℂ) * (f x - g x) + positiveCutoffDrift μ H δ χ (d a) (v a) x +
        ∑ i : Fin 3, ∑ j : Fin 3, lowCarrierCommutator volume H χ
          (lowCarrierMetricAmplitude (b i j) i j) (U u) x) := by
  intro Z H V₂ f
  have hvel := positiveFrequencyState_velocity_drift (ν := ν) hχ d q w v x hv h₀ h₁
  have hM := fourier_positiveMetricDivergence_carrierP_sub b₀ b H χ u u₁ hu₁ x
  change weylFourierDrift μ d (fun t ↦ (Z t).2) a x =
    (carrierP χ H x : ℂ) * weylFourierDrift μ d v a x +
      positiveCutoffDrift μ H δ χ (d a) (v a) x at hvel
  rw [hvel]
  dsimp only [f]
  rw [show (Z a).2 x = (carrierP χ H x : ℂ) * v a x from Complex.real_smul,
    hu x, show U u₁ x = (carrierP χ H x : ℂ) * U u x from hu₁ x]
  linear_combination -hM

/-- The entire velocity cutoff commutator, including its time derivative,
is bounded on the saturated velocity space. -/
theorem memLp_positiveCutoffDrift_velocity {μ : Measure Space} [SFinite μ]
    {H δ b A : ℝ} {L : ℝ≥0} {χ : ℝ → ℝ} {d : Space → Space → ℂ} {v : Space → ℂ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hχ : LipschitzWith L χ) (hplateau : ∀ t, b ≤ t → χ t = 1)
    (hd : Measurable (Function.uncurry d)) (hdA : ∀ z x, ‖d z x‖ ≤ A * J x)
    (hM : Integrable (fun z : Space ↦ J z ^ (3 : ℕ)) μ)
    (hv : Measurable v) (hv₂ : MemLp (fun x ↦ carrierR H x • v x) 2 volume) :
    MemLp (positiveCutoffDrift μ H δ χ d v) 2 volume ∧
    N₂ (positiveCutoffDrift μ H δ χ d v) ≤
      (((L : ℝ) * |δ| * max 1 b * Real.sqrt 2) +
        A * 2 * ((L : ℝ) * (2 + b) * Real.sqrt 2) * (∫ z, J z ^ (3 : ℕ) ∂μ)) *
        N₂ (fun x ↦ carrierR H x • v x) := by
  let T (x : Space) := (↑(deriv χ (H * J x) * (-δ * (H * J x))) : ℂ) * v x
  let C := (L : ℝ) * |δ| * max 1 b * Real.sqrt 2
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (mul_nonneg L.coe_nonneg (abs_nonneg _))
      (zero_le_one.trans (le_max_left _ _))) (Real.sqrt_nonneg _)
  have hJm : Measurable (fun x : Space ↦ H * J x) :=
    lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
  have hTm : Measurable T :=
    (((measurable_deriv χ).comp hJm).mul (hJm.const_mul (-δ))).complex_ofReal.mul hv
  have hdom (x : Space) : ‖T x‖ ≤ ‖(C • (fun y ↦ carrierR H y • v y)) x‖ := by
    let t := H * J x
    have ht : 0 ≤ t := mul_nonneg hH.le (japaneseBracket_pos x).le
    by_cases hbt : b < t
    · have hχ' : deriv χ t = 0 := by
        exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi b, Ioi_mem_nhds hbt, fun y hy ↦ hplateau y (le_of_lt hy)⟩)).deriv
      change ‖(↑(deriv χ t * (-δ * t)) : ℂ) * v x‖ ≤ _
      rw [hχ', zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
      exact norm_nonneg _
    · have ht' : t ≤ max 1 b * min 1 t := by
        by_cases htle : t ≤ 1
        · rw [min_eq_right htle]
          exact le_mul_of_one_le_left ht (le_max_left _ _)
        · rw [min_eq_left (le_of_not_ge htle), mul_one]
          exact (le_of_not_gt hbt).trans (le_max_right _ _)
      have hR : 0 ≤ carrierR H x := mul_nonneg hH.le (carrierQ_pos_le_bracket H x).1.le
      have hder : |deriv χ t| ≤ (L : ℝ) := by
        simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) hχ)
      have hcomp := ht'.trans (mul_le_mul_of_nonneg_left (carrierR_compare hH.le x).1
        (zero_le_one.trans (le_max_left _ _)))
      change ‖(↑(deriv χ t * (-δ * t)) : ℂ) * v x‖ ≤ _
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht,
        Pi.smul_apply, norm_smul, abs_of_nonneg hC, abs_of_nonneg hR]
      rw [← mul_assoc C]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ ((L : ℝ) * |δ|) * (max 1 b * (Real.sqrt 2 * carrierR H x)) := by
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hder (abs_nonneg _)) hcomp ht
            (mul_nonneg L.coe_nonneg (abs_nonneg _))
        _ = C * carrierR H x := by dsimp only [C]; ring
  have hscaled := hv₂.const_smul C
  have hT : MemLp T 2 volume := hscaled.mono hTm.aestronglyMeasurable (.of_forall hdom)
  have hTn := lpNorm_mono_real hscaled.norm hdom
  rw [lpNorm_norm hscaled.aestronglyMeasurable, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hTn
  obtain ⟨hK, hKn, _, _⟩ := memLp_positiveVelocityCommutator (μ := μ)
    (ℓ := fun _ ↦ 0) (gap := 1) 0 hH hH₁ hb zero_lt_one hA hχ measurable_const hv
    (fun _ ↦ by norm_num) hplateau (fun _ _ ↦ rfl) hd hdA hM hv₂
  refine ⟨hT.add hK, (lpNorm_add_le hT (by norm_num)).trans ?_⟩
  rw [add_mul]
  exact add_le_add hTn hKn

/-- Cutoff independence in joint time-frequency norm. Both cutoff choices
act on the same displacement and velocity, and the bound permits an
unbounded left frequency region. -/
theorem positiveFrequencyState_localized_sub_spacetime {τ : Measure ℝ} [SFinite τ]
    {ν : Measure Space} [SFinite ν]
    {q : ℝ → Space → Space → ℂ} {χ ψ ℓ : ℝ → ℝ} {H : ℝ → ℝ}
    {ε b gap A : ℝ} {w v : ℝ × Space → ℂ}
    (m : ℕ) (hε : 0 ≤ ε) (hgap : 0 < gap) (hA : 0 ≤ A)
    (hH : ∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ ε)
    (hχm : Measurable χ) (hψm : Measurable ψ) (hℓm : Measurable ℓ)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hψ : ∀ t, ψ t ∈ Icc (0 : ℝ) 1)
    (hℓ : ∀ t, |ℓ t| ≤ 1)
    (hχ₁ : ∀ t, b ≤ t → χ t = 1) (hψ₁ : ∀ t, b ≤ t → ψ t = 1)
    (hleft : ∀ t, t < b + gap → ℓ t = 0)
    (hq : ∀ᵐ t ∂τ, Measurable (Function.uncurry (q t)) ∧ ∀ z x, ‖q t z x‖ ≤ A * J x)
    (hwm : Measurable w) (hw : MemLp (fun x : ℝ × Space ↦ J x.2 • w x) 2 (τ.prod volume))
    (hM : Integrable (fun z : Space ↦ J z ^ (1 + m)) ν) :
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (H t) (fun x ↦ w (t, x)) (fun x ↦ v (t, x))
    let Y := fun t ↦ positiveFrequencyState ν (q t) ψ (H t) (fun x ↦ w (t, x)) (fun x ↦ v (t, x))
    let F := fun x : ℝ × Space ↦ (carrierP ℓ (H x.1) x.2 : ℂ) * ((Z x.1).1 x.2 - (Y x.1).1 x.2)
    Measurable F →
    MemLp F 2 (τ.prod volume) ∧ lpNorm F 2 (τ.prod volume) ≤
      (2 * (A * 2 * (ε / gap) ^ m * ∫ z, J z ^ (1 + m) ∂ν)) *
        lpNorm (fun x : ℝ × Space ↦ J x.2 • w x) 2 (τ.prod volume) ∧
    ∀ x : ℝ × Space, carrierP ℓ (H x.1) x.2 • ((Z x.1).2 x.2 - (Y x.1).2 x.2) = 0 := by
  intro Z Y F hFm
  have hM₀ : 0 ≤ ∫ z : Space, J z ^ (1 + m) ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (japaneseBracket_pos _).le _
  have hC : 0 ≤ 2 * (A * 2 * (ε / gap) ^ m * ∫ z : Space, J z ^ (1 + m) ∂ν) := by
    positivity
  have hi := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  obtain ⟨hF₂, hFn⟩ := memLp_metric_remainder_of_slice_bound hC hw hFm (by
    filter_upwards [hH, hq, hw.aestronglyMeasurable.prodMk_left, hi.prod_right_ae]
      with t ht hqt hwm' hwi
    have hw₂ := (memLp_two_iff_integrable_sq_norm hwm').mpr hwi
    obtain ⟨hm, hn, _⟩ := positiveFrequencyState_localized_sub (ν := ν) (v := fun x ↦ v (t, x))
      m ht.1 hgap hA hχm hψm hℓm hχ hψ hℓ hχ₁ hψ₁ hleft hqt.1 hqt.2
      (hwm.comp measurable_prodMk_left) hw₂ hM
    refine ⟨hm, hn.trans ?_⟩
    rw [mul_assoc (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
    apply mul_le_mul_of_nonneg_right _ hM₀
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ht.1.le hgap.le)
        (div_le_div_of_nonneg_right ht.2 hgap.le) m) (mul_nonneg hA (by norm_num)))
  refine ⟨hF₂, hFn, ?_⟩
  intro x
  by_cases hx : H x.1 * J x.2 < b + gap
  · have he : carrierP ℓ (H x.1) x.2 = 0 := hleft _ hx
    rw [he, zero_smul]
  · have hb : b ≤ H x.1 * J x.2 :=
      (le_add_of_nonneg_right hgap.le).trans (le_of_not_gt hx)
    change carrierP ℓ (H x.1) x.2 •
      (carrierP χ (H x.1) x.2 • v x - carrierP ψ (H x.1) x.2 • v x) = 0
    rw [show carrierP χ (H x.1) x.2 = 1 from hχ₁ _ hb,
      show carrierP ψ (H x.1) x.2 = 1 from hψ₁ _ hb, sub_self, smul_zero]

end NLW
