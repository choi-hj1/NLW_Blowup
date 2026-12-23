module

public import NLW.Scalar.LevelGapCommutatorDecomposition
public import NLW.Scalar.LevelGapTruncationFull
public import NLW.Acoustic.GraphLevelPotentialBounds
public import NLW.Scalar.PhysicalLinearDriftBracket
public import NLW.Scalar.AdjointCarrierCycles

import NLW.Scalar.WeylMetricGradient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Physical factors of the level-gap commutator

The scale in the displacement variable is frozen at the time slice.
The drift composition consequently uses one scaled spatial derivative.
The shift estimates are taken on the coefficient tail before any activation.
-/

public section

namespace NLW

open MeasureTheory Metric Set
open scoped ContDiff FourierTransform Topology

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

private theorem levelKernelTest_const_mul (k : ST × Space → ℝ) (c : ℝ)
    (u : ST → ℝ) (z : ST) :
    physicalLevelKernelTest k (fun y ↦ c * u y) z = c * physicalLevelKernelTest k u z := by
  simp only [physicalLevelKernelTest, ← integral_const_mul]
  congr 1
  funext y
  ring

private theorem levelSpatialDerivative_const_mul (i : Fin 3) {u : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    physicalLevelSpatialDerivative i (fun y ↦ c * u y) =
      fun z ↦ c * physicalLevelSpatialDerivative i u z := by
  funext z
  simp only [physicalLevelSpatialDerivative, fderiv_const_mul (hu.differentiable (by simp) z),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem levelVelocity_const_mul (B : Fin 3 → ST → ℝ) (b c : ℝ)
    {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (z : ST) :
    physicalLevelVelocityCoefficient B b (fun y ↦ c * u y) z =
      c * physicalLevelVelocityCoefficient B b u z := by
  simp only [physicalLevelVelocityCoefficient, levelSpatialDerivative_const_mul _ hu,
    mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

private theorem levelDisplacement_const_mul (B : Fin 3 → ST → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ) (b c : ℝ)
    {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (z : ST) :
    physicalLevelDisplacementCoefficient B g V b (fun y ↦ c * u y) z =
      c * physicalLevelDisplacementCoefficient B g V b u z := by
  have hd (i : Fin 3) : ContDiff ℝ ∞ (physicalLevelSpatialDerivative i u) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  simp only [physicalLevelDisplacementCoefficient, levelSpatialDerivative_const_mul _ hu,
    levelSpatialDerivative_const_mul _ (hd _), mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  · ring

/-- The untruncated commutator on the rescaled displacement and transport velocity.
The velocity row is applied to the spatial drift of the rescaled displacement
with exactly one factor of the scale. The two kernel time jets are taken before
freezing the scale in the input. -/
theorem physical_level_high_kernel_commutator_rescaled
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {k : ST × Space → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) {H : ℝ} (hH : H ≠ 0) (b a : ℝ) (x : Space) :
    let P := physicalLevelOperator B g V b
    let K := physicalLevelKernelTest k
    let Q := fun u : ST → ℝ ↦ u - K u
    let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
    let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
    let F := physicalLevelVelocityCoefficient B b
    let G := physicalLevelDisplacementCoefficient B g V b
    let S := physicalLevelSpatialTransport B
    let Z₁ := fun z ↦ H⁻¹ * w z
    let Z₂ := physicalLevelTimeDerivative w + S w
    let v := Z₂ - (fun z ↦ H * S Z₁ z)
    let z := (a, x)
    P (Q w) z - Q (P w) z =
      -(2 * K₁ v z + (F (K v) z - K (F v) z) +
        H * (K₂ Z₁ z + F (K₁ Z₁) z + (G (K Z₁) z - K (G Z₁) z))) := by
  intro P K Q K₁ K₂ F G S Z₁ Z₂ v z
  have h₁ : ContDiff ℝ ∞ Z₁ := contDiff_const.mul hw
  have h₁c : HasCompactSupport Z₁ := hwc.mul_left (f := fun _ ↦ H⁻¹)
  have hw₁ : (fun y ↦ H * Z₁ y) = w := by
    funext y
    simp only [Z₁, ← mul_assoc, mul_inv_cancel₀ hH, one_mul]
  have hS : (fun y ↦ H * S Z₁ y) = S w := by
    conv_rhs => rw [← hw₁]
    funext y
    simp only [S, physicalLevelSpatialTransport, levelSpatialDerivative_const_mul _ h₁,
      mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring
  have hv : v = Z₂ - S w := congrArg (Z₂ - ·) hS
  have hk₁ := contDiff_levelMidpointTimeDerivative hk
  have hKw : K w = fun y ↦ H * K Z₁ y := by
    conv_lhs => rw [← hw₁]
    exact funext (levelKernelTest_const_mul k H Z₁)
  have hK₁w : K₁ w = fun y ↦ H * K₁ Z₁ y := by
    conv_lhs => rw [← hw₁]
    exact funext (levelKernelTest_const_mul _ H Z₁)
  have hK₂w : K₂ w z = H * K₂ Z₁ z := by
    conv_lhs => rw [← hw₁]
    exact levelKernelTest_const_mul _ H Z₁ z
  have hGw : G w = fun y ↦ H * G Z₁ y := by
    conv_lhs => rw [← hw₁]
    exact funext (levelDisplacement_const_mul B g V b H h₁)
  have hF₁ : F (K₁ w) z = H * F (K₁ Z₁) z := by
    rw [hK₁w]
    exact levelVelocity_const_mul B b H (contDiff_physicalLevelKernelTest hk₁ h₁ h₁c) z
  have hG₁ : G (K w) z = H * G (K Z₁) z := by
    rw [hKw]
    exact levelDisplacement_const_mul B g V b H
      (contDiff_physicalLevelKernelTest hk h₁ h₁c) z
  have hKG₁ : K (G w) z = H * K (G Z₁) z := by
    rw [hGw]
    exact levelKernelTest_const_mul k H (G Z₁) z
  have he := physical_level_high_kernel_commutator_spatial_coefficients hB hg hV hw hwc hk b a x
  change P (Q w) z - Q (P w) z = _ at he
  rw [hv, he]
  change -(2 * K₁ (Z₂ - S w) z + (F (K (Z₂ - S w)) z - K (F (Z₂ - S w)) z) +
    K₂ w z + F (K₁ w) z + (G (K w) z - K (G w) z)) = _
  rw [hK₂w, hF₁, hG₁, hKG₁]
  ring

private theorem level_global_jets_sub_const {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {f : ST → ℝ} (hf : GraphAdjointGlobalJets s₀ ρ N f) (c : ℝ) :
    GraphAdjointGlobalJets s₀ ρ N (fun z ↦ f z - c) := by
  obtain ⟨A, hA, hbound⟩ := hf.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).sub contDiff_const,
    ⟨fun n ↦ A n + if n = 0 then ‖c‖ else 0, ?_, ?_⟩⟩
  · intro n
    exact add_nonneg (hA n) (by split <;> positivity)
  · intro n hn a ha x
    cases n with
    | zero =>
      simpa only [norm_iteratedFDeriv_zero, ite_true, pow_zero, mul_one] using
        (norm_sub_le (f (a, x)) c).trans (add_le_add_left
          (by simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hbound 0 hn a ha x) ‖c‖)
    | succ n =>
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
      simpa only [ite_eq_right (Nat.succ_ne_zero n), add_zero] using hbound (n + 1) hn a ha x

/-- A fixed exterior coefficient contributes a zero shift. The compact
deviation has uniform low moments and arbitrary inverse-scale tail orders.
The constants apply simultaneously to the whole time tail. -/
theorem GraphAdjointGlobalJets.exists_level_shift_moments_sub_const
    {s₀ : ℝ} {H : ℝ → ℝ} {N : WithTop ℕ} {f : ST → ℝ} {K : Set Space} {c : ℝ}
    (hK : IsCompact K) (hfc : ∀ s x, x ∉ K → f (s, x) = c)
    (h₀ : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) N f)
    (hfullJets : GraphAdjointGlobalJets s₀ (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ f)
    (hH : ∀ s > s₀, H s ∈ Ioc (0 : ℝ) 1) :
    let v := fun s q ↦ 𝓕 (fun x : Space ↦ ((f (s, x) - c : ℝ) : ℂ)) q
    ∃ C₀ C : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C n) ∧
      (∀ n : ℕ, ((n + 2 : ℕ) : WithTop ℕ) ≤ N →
        ∀ s > s₀, (∫ q, japaneseBracket q ^ n * ‖v s q‖) ≤ C₀ n) ∧
      (∀ s > s₀, ∀ n : ℕ, Integrable (fun q ↦ japaneseBracket q ^ n * ‖v s q‖) ∧
        (∫ q, japaneseBracket q ^ n * ‖v s q‖) ≤
          C n * H s ^ (-(((n + 2 : ℕ) : ℝ) / 2))) ∧
      (∀ s > s₀, ∀ k m : ℕ, ∀ r > 0,
        (∫ q in {q : Space | r / H s ≤ ‖q‖}, japaneseBracket q ^ k * ‖v s q‖) ≤
          (C (k + (2 * m + k + 2)) / r ^ (2 * m + k + 2)) * H s ^ m) := by
  intro v
  have hsupp (s : ℝ) (x : Space) (hx : x ∉ K) : f (s, x) - c = 0 :=
    sub_eq_zero.mpr (hfc s x hx)
  obtain ⟨C₀, hC₀, hlow⟩ :=
    (level_global_jets_sub_const h₀ c).exists_uniform_fourier_shift_moments hK hsupp
  obtain ⟨_, C, _, hC, hfull⟩ :=
    (level_global_jets_sub_const hfullJets c).exists_fourier_shift_bounds hK hsupp hH
  refine ⟨C₀, C, hC₀, hC, fun n hn s hs ↦ (hlow n hn s hs).2,
    fun s hs n ↦ (hfull s hs n).2, ?_⟩
  intro s hs k m r hr
  exact graph_level_fourier_tail_le_power (hH s hs).1 hr k m (hfull s hs k).2.1
    (hfull s hs _).2.1 (hfull s hs _).2.2

/-- A moment of the total shift in two successive actions is controlled by
putting the full derivative cost on one factor at a time. This permits
using a uniform zeroth moment on the other factor. -/
theorem level_pair_shift_moment_le
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {f g : Space → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ z, 0 ≤ f z)
    (hg₀ : ∀ z, 0 ≤ g z) (n : ℕ)
    (hfi : Integrable f μ) (hgi : Integrable g ν)
    (hfn : Integrable (fun z ↦ japaneseBracket z ^ n * f z) μ)
    (hgn : Integrable (fun z ↦ japaneseBracket z ^ n * g z) ν) :
    let F := fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ n * f p.1 * g p.2
    Integrable F (μ.prod ν) ∧
      (∫ p, F p ∂(μ.prod ν)) ≤ 2 ^ n *
        ((∫ z, japaneseBracket z ^ n * f z ∂μ) * (∫ z, g z ∂ν) +
          (∫ z, f z ∂μ) * (∫ z, japaneseBracket z ^ n * g z ∂ν)) := by
  intro F
  let A := fun p : Space × Space ↦ (japaneseBracket p.1 ^ n * f p.1) * g p.2
  let B := fun p : Space × Space ↦ f p.1 * (japaneseBracket p.2 ^ n * g p.2)
  have hA : Integrable A (μ.prod ν) := hfn.mul_prod hgi
  have hB : Integrable B (μ.prod ν) := hfi.mul_prod hgn
  have hAB : Integrable (fun p ↦ 2 ^ n * (A p + B p)) (μ.prod ν) :=
    (hA.add hB).const_mul _
  have hF₀ (p : Space × Space) : 0 ≤ F p :=
    mul_nonneg (mul_nonneg (pow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (hf₀ _))
      (hg₀ _)
  have hF (p : Space × Space) : F p ≤ 2 ^ n * (A p + B p) := by
    let a := japaneseBracket p.1
    let b := japaneseBracket p.2
    have ha : 0 ≤ a := (japaneseBracket_pos _).le
    have hb : 0 ≤ b := (japaneseBracket_pos _).le
    have hpow : (‖p.1‖ + ‖p.2‖) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
      rcases le_total a b with hab | hba
      · calc
          _ ≤ (2 * b) ^ n := pow_le_pow_left₀
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by linarith only [norm_le_japaneseBracket p.1, norm_le_japaneseBracket p.2, hab]) _
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
      · calc
          _ ≤ (2 * a) ^ n := pow_le_pow_left₀
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by linarith only [norm_le_japaneseBracket p.1, norm_le_japaneseBracket p.2, hba]) _
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)
    calc
      F p ≤ (2 ^ n * (a ^ n + b ^ n)) * f p.1 * g p.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hf₀ _)) (hg₀ _)
      _ = _ := by simp only [A, B, a, b]; ring
  have hFm : Measurable F :=
    (((measurable_fst.norm.add measurable_snd.norm).pow_const _).mul (hf.comp measurable_fst)).mul
      (hg.comp measurable_snd)
  have hFi := hAB.mono' hFm.aestronglyMeasurable (.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (hF₀ p)]
    exact hF p)
  refine ⟨hFi, (integral_mono hFi hAB hF).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hA hB]
  exact congrArg (fun t : ℝ ↦ 2 ^ n * t)
    (congrArg₂ (· + ·)
      (integral_prod_mul (μ := μ) (ν := ν) (fun z ↦ japaneseBracket z ^ n * f z) g)
      (integral_prod_mul (μ := μ) (ν := ν) f (fun z ↦ japaneseBracket z ^ n * g z)))

/-- The half-density drift in cycles covectors with the scale on its
midpoint momentum. The factor (2\pi) is part of the angular conversion. -/
@[expose] noncomputable def levelScaledGraphDriftAmplitude
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (z η : Space) : ℂ :=
  (H : ℂ) * adjointGraphDriftAmplitude B a
    (adjointAngularFrequency z) (adjointAngularFrequency η)

private theorem levelScaledGraphDriftAmplitude_eq_sum (B : Fin 3 → ST → ℝ)
    (a H : ℝ) (z η : Space) :
    levelScaledGraphDriftAmplitude B a H z η =
      ∑ i, ((H : ℂ) * 𝓕 (fun y ↦ (B i (a, y) : ℂ)) z) *
        (((adjointAngularFrequency η) i : ℂ) * Complex.I) := by
  simp only [levelScaledGraphDriftAmplitude, adjointGraphDriftAmplitude,
    MeasurableEquiv.symm_apply_apply, Finset.mul_sum, mul_assoc]

/-- The exact scaled drift in the displacement row acts in the same cycles
convention as the physical cutoff. -/
theorem fourier_levelScaledGraphDriftAmplitude
    (B : Fin 3 → ST → ℝ) (a H : ℝ) (b : Fin 3 → SchwartzMap Space ℂ)
    (hb : ∀ i y, b i y = (B i (a, y) : ℂ)) (u : SchwartzMap Space ℂ) (x : Space) :
    (H : ℂ) * (𝓕 (adjointSpatialDriftSlice b u) : SchwartzMap Space ℂ) x =
      weylFourierOp volume (levelScaledGraphDriftAmplitude B a H)
        (𝓕 u : SchwartzMap Space ℂ) x := by
  let q (z η : Space) :=
    adjointGraphDriftAmplitude B a (adjointAngularFrequency z) (adjointAngularFrequency η)
  rw [fourier_spatial_drift_eq_graph_weyl B a b hb]
  have hq : adjointGraphDriftAmplitude B a =
      fun z y ↦ q (adjointAngularFrequency.symm z) (adjointAngularFrequency.symm y) := by
    funext z y
    simp only [q, MeasurableEquiv.apply_symm_apply]
  rw [hq]
  refine (congrArg ((H : ℂ) * ·)
    (weylFourierOp_adjointAngularFrequency volume q (𝓕 u : SchwartzMap Space ℂ) x)).trans ?_
  simp only [weylFourierOp, levelScaledGraphDriftAmplitude, q, integral_const_mul, mul_assoc]

/-- The scaled drift vanishes at zero midpoint and its increment is
dominated by the zeroth shift density times the scaled frequency increment. -/
theorem norm_levelScaledGraphDriftAmplitude_sub_le
    (B : Fin 3 → ST → ℝ) (a : ℝ) {H : ℝ} (hH : 0 ≤ H) (z η η' : Space) :
    ‖levelScaledGraphDriftAmplitude B a H z η -
      levelScaledGraphDriftAmplitude B a H z η'‖ ≤
      H * (2 * Real.pi * ∑ i, ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖) * ‖η - η'‖ := by
  rw [levelScaledGraphDriftAmplitude_eq_sum, levelScaledGraphDriftAmplitude_eq_sum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [show H * (2 * Real.pi * ∑ i, ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖) * ‖η - η'‖ =
      ∑ i, H * (2 * Real.pi * ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖) * ‖η - η'‖ by
    simp only [Finset.mul_sum, Finset.sum_mul]]
  apply Finset.sum_le_sum
  intro i _
  have hη : adjointAngularFrequency η - adjointAngularFrequency η' =
      adjointAngularFrequency (η - η') := by simp only [adjointAngularFrequency_apply, smul_sub]
  rw [← mul_sub, ← sub_mul, ← Complex.ofReal_sub, ← PiLp.sub_apply, hη]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hH, adjointAngularFrequency_apply,
    PiLp.smul_apply, norm_smul, Real.norm_of_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)]
  calc
    _ = H * (2 * Real.pi * ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) z‖) * ‖(η - η') i‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (η - η') i) (by positivity)

/-- The actual extended graph drift and metric, including their first
three time jets, have coefficient-tail constants for the midpoint shift
estimates. The exterior identity is removed only at time order zero. -/
theorem graph_global_metric_level_shift_moments
    {t₀ η r R w d : ℝ} {H : ℝ → ℝ} {ψ : ST → ℝ} {N : WithTop ℕ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hH : ∀ a > t₀, H a ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    (hψ : GraphFixedJets t₀ R (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤ 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (m : ℕ) (hm : m ≤ 3) (i : Fin 3 ⊕ (Fin 3 × Fin 3)) :
    let f : ST → ℝ := i.elim
      (fun j z ↦ graphGlobalDrift t₀ η hr hrR ψ z j)
      (fun jk ↦ graphGlobalMatrix t₀ η hr hrR ψ jk.1 jk.2)
    let c : ℝ := i.elim (fun _ ↦ 0) (fun jk ↦ if jk.1 = jk.2 then 1 else 0)
    let v := fun a q ↦ 𝓕 (fun x : Space ↦
      ((graphAdjointTimeJet m f (a, x) - (if m = 0 then c else 0) : ℝ) : ℂ)) q
    ∃ C₀ C : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ (∀ n, 0 ≤ C n) ∧
      (∀ n : ℕ, ((n + 2 : ℕ) : WithTop ℕ) ≤ N →
        ∀ a > t₀ + 2 * η, (∫ q, japaneseBracket q ^ n * ‖v a q‖) ≤ C₀ n) ∧
      (∀ a > t₀ + 2 * η, ∀ n : ℕ, Integrable (fun q ↦ japaneseBracket q ^ n * ‖v a q‖) ∧
        (∫ q, japaneseBracket q ^ n * ‖v a q‖) ≤
          C n * H a ^ (-(((n + 2 : ℕ) : ℝ) / 2))) ∧
      (∀ a > t₀ + 2 * η, ∀ k n : ℕ, ∀ l > 0,
        (∫ q in {q : Space | l / H a ≤ ‖q‖}, japaneseBracket q ^ k * ‖v a q‖) ≤
          (C (k + (2 * n + k + 2)) / l ^ (2 * n + k + 2)) * H a ^ n) := by
  intro f c v
  let K := tsupport (graphSourceCutoff hr hrR)
  have hK : IsCompact K := (graph_source_cutoff_spec hr hrR).2.1
  have hρ (a : ℝ) (ha : a > t₀) : 1 ≤ H a ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_zero (H a)]
    exact Real.rpow_le_rpow_of_exponent_ge (hH a ha).1 (hH a ha).2 (by norm_num)
  have h₀ := graph_global_metric_jets hη hr hrR (fun _ _ ↦ le_rfl) (by simp : 0 ≤ N)
    hψ₀ hw hd hwlo hdlo hm
  have hfull := graph_global_metric_jets hη hr hrR hρ le_top hψ hw hd hwlo hdlo hm
  have hf (a : ℝ) (x : Space) (hx : x ∉ K) : f (a, x) = c := by
    have he := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η)
      hr hrR 0 ψ ψ H (fun _ ↦ 0) (z := (a, x)) hx
    cases i with
    | inl j =>
      change graphGlobalDrift t₀ η hr hrR ψ (a, x) j = 0
      rw [he.1]
      rfl
    | inr jk => exact he.2.1 jk.1 jk.2
  have hfc (a : ℝ) (x : Space) (hx : x ∉ K) :
      graphAdjointTimeJet m f (a, x) = if m = 0 then c else 0 := by
    cases m with
    | zero => exact hf a x hx
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m)]
      exact graphAdjointTimeJet_eq_zero_off_of_eq_const hK.isClosed hf m hx
  have hj₀ : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) N (graphAdjointTimeJet m f) := by
    cases i with
    | inl j => exact h₀.1 j
    | inr jk => exact h₀.2 jk.1 jk.2
  have hj : GraphAdjointGlobalJets (t₀ + 2 * η) (fun a ↦ H a ^ (-(1 / 2) : ℝ)) ⊤
      (graphAdjointTimeJet m f) := by
    cases i with
    | inl j => exact hfull.1 j
    | inr jk => exact hfull.2 jk.1 jk.2
  exact hj₀.exists_level_shift_moments_sub_const hK hfc hj
    (fun a ha ↦ hH a ((lt_add_of_pos_right _ (mul_pos two_pos hη)).trans ha))

/-- Composition of a localized velocity symbol with the physical scaled
drift. The principal displacement term uses the common midpoint of all
three shifts, with an annular defect and a separated tail. The positive
density is a choice of shift measure for the third factor. -/
theorem exists_level_pair_graph_drift_composition
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a : Space × Space → Space → ℂ} {G : Set Space} {H ρ K t : ℝ}
    {B C : Space × Space → ℝ} {W : Space → ℝ} {β : Fin 3 → ST → ℝ}
    (b : Fin 3 → SchwartzMap Space ℂ) (hb : ∀ i y, b i y = (β i (t, y) : ℂ))
    (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hK : 0 ≤ K) (hG : MeasurableSet G)
    (hWm : Measurable W) (hW : ∀ z, 0 < W z) (hWi : Integrable W)
    (ha : Measurable (Function.uncurry a)) (hBm : Measurable B) (hCm : Measurable C)
    (hB : ∀ p y, ‖a p y‖ ≤ B p)
    (haLip : ∀ p y y', ‖a p y - a p y'‖ ≤ H * C p * ‖y - y'‖)
    (haSupp : ∀ p y, a p y ≠ 0 → H * ‖y‖ ≤ K)
    (hbuffer : ∀ x ∉ G, ∀ p y, ‖y - x‖ ≤ ρ / H → a p y = 0) :
    let τ := (volume : Measure Space).withDensity (fun z ↦ ENNReal.ofReal (W z))
    let σ := (μ.prod ν).prod τ
    let χ := fun z y ↦ levelScaledGraphDriftAmplitude β t H z y / (W z : ℂ)
    let D := fun z ↦ (2 * Real.pi * ∑ i, ‖(𝓕 (b i) : SchwartzMap Space ℂ) z‖) / W z
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let size := fun r : (Space × Space) × Space ↦ ‖r.1.1‖ + ‖r.1.2‖ + ‖r.2‖
    let U := fun r : (Space × Space) × Space ↦
      D r.2 * (C r.1 * ‖r.2‖ * (K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2) +
        B r.1 * ‖r.1.1 + r.1.2‖) / 2
    Integrable (fun r : (Space × Space) × Space ↦
      B r.1 * D r.2 * (K + (‖r.2‖ + ‖r.1.1 + r.1.2‖) / 2)) σ →
    Integrable U σ →
    ∃ R E : L² →L[ℂ] L², ‖R‖ ≤ H * ∫ r, U r ∂σ ∧
      (∀ n : ℕ, Integrable (fun r ↦ U r * size r ^ n) σ →
        ‖E‖ ≤ H * ((H / ρ) ^ n * ∫ r, U r * size r ^ n ∂σ)) ∧
      (∀ u : L², (∃ M, ∀ y, ‖u y‖ ≤ M) →
        weylPairIntegral μ ν a (weylFourierOp volume (levelScaledGraphDriftAmplitude β t H) u)
          =ᵐ[volume] fun x ↦
            levelMidpointShiftIntegral σ s (fun r y ↦ a r.1 y * χ r.2 y) u x +
            (R u + E u : L²) x) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) := by
  intro τ σ χ D s size U hI hU
  let : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hWi.hasFiniteIntegral
  have hβ (i : Fin 3) : (fun y ↦ (β i (t, y) : ℂ)) = b i :=
    funext fun y ↦ (hb i y).symm
  have hd (z : Space) : 0 ≤ D z :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (hW z).le
  have hDm : Measurable D :=
    (measurable_const.mul (Finset.measurable_sum _
      fun i _ ↦ (𝓕 (b i) : SchwartzMap Space ℂ).continuous.measurable.norm)).div hWm
  have hχ : Measurable (Function.uncurry χ) := by
    have hnum : Measurable (fun p : Space × Space ↦ levelScaledGraphDriftAmplitude β t H p.1 p.2) := by
      simp only [levelScaledGraphDriftAmplitude_eq_sum, hβ, ← SchwartzMap.fourier_coe]
      apply Finset.measurable_sum
      intro i _
      exact (measurable_const.mul
        ((𝓕 (b i) : SchwartzMap Space ℂ).continuous.measurable.comp measurable_fst)).mul
        ((Complex.continuous_ofReal.measurable.comp
          ((EuclideanSpace.proj i).continuous.measurable.comp
            (adjointAngularFrequency.measurable.comp measurable_snd))).mul measurable_const)
    exact hnum.div (Complex.continuous_ofReal.measurable.comp (hWm.comp measurable_fst))
  have hzero (z : Space) : χ z 0 = 0 := by
    simp [χ, levelScaledGraphDriftAmplitude_eq_sum, adjointAngularFrequency_apply]
  have hlip (z y y' : Space) : ‖χ z y - χ z y'‖ ≤ H * D z * ‖y - y'‖ := by
    rw [show χ z y - χ z y' = (levelScaledGraphDriftAmplitude β t H z y -
      levelScaledGraphDriftAmplitude β t H z y') / (W z : ℂ) from (sub_div _ _ _).symm,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (hW z).le]
    have hh := norm_levelScaledGraphDriftAmplitude_sub_le β t hH.le z y y'
    simp only [hβ, ← SchwartzMap.fourier_coe] at hh
    exact (div_le_div_of_nonneg_right hh (hW z).le).trans_eq (by dsimp only [D]; ring)
  obtain ⟨R, E, hR, hE, _, hcomp, hin, _⟩ :=
    exists_level_pair_scaled_drift_decomposition hH hH₁ hρ hK hG ha hχ hBm hCm hDm hd
      hB hzero haLip hlip haSupp hbuffer hI hU
  refine ⟨R, E, hR, hE, ?_, hin⟩
  intro u hu
  rw [← weylFourierOp_withDensity_div hWm hW]
  exact hcomp u hu

private theorem levelKernelTest_sub_input {k : ST × Space → ℝ} (hk : Continuous k)
    {u v : ST → ℝ} (hu : Continuous u) (hv : Continuous v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    physicalLevelKernelTest k (u - v) =
      physicalLevelKernelTest k u - physicalLevelKernelTest k v := by
  have hi {f : ST → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (z : ST) :
      Integrable (fun y ↦ k (z, y) * f (z.1, y)) := by
    apply ((hk.comp (continuous_const.prodMk continuous_id)).mul
      (hf.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hfc.image continuous_snd)
    intro y hy
    by_contra hn
    have hz : f (z.1, y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hn ⟨(z.1, y), h, rfl⟩)
    exact hy (mul_eq_zero_of_right _ hz)
  funext z
  simp only [physicalLevelKernelTest, Pi.sub_apply, mul_sub, integral_sub (hi hu huc z) (hi hv hvc z)]

private theorem levelVelocity_sub_input (B : Fin 3 → ST → ℝ) (b : ℝ)
    {u v : ST → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    physicalLevelVelocityCoefficient B b (u - v) =
      physicalLevelVelocityCoefficient B b u - physicalLevelVelocityCoefficient B b v := by
  funext z
  simp only [physicalLevelVelocityCoefficient, physicalLevelSpatialDerivative, Pi.sub_apply,
    fderiv_sub (hu.differentiable (by simp) z) (hv.differentiable (by simp) z),
    sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem levelVelocity_test_support {B : Fin 3 → ST → ℝ} {u : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u) (b : ℝ) :
    ContDiff ℝ ∞ (physicalLevelVelocityCoefficient B b u) ∧
      tsupport (physicalLevelVelocityCoefficient B b u) ⊆ tsupport u := by
  have hd {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      ContDiff ℝ ∞ (physicalLevelSpatialDerivative i f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hsum : ContDiff ℝ ∞ (fun z ↦ ∑ i, (2 * B i z) * physicalLevelSpatialDerivative i u z) :=
    ContDiff.sum fun i _ ↦ (contDiff_const.mul (hB i)).mul (hd hu i)
  have hc : ContDiff ℝ ∞ (physicalLevelTransportCorrection B b) :=
    ((ContDiff.sum fun i _ ↦ hd (hB i) i).div_const 2).add contDiff_const
  refine ⟨hsum.add ((contDiff_const.mul hc).mul hu), closure_minimal ?_ (isClosed_tsupport _)⟩
  intro z hz
  by_contra hn
  have hU : u z = 0 := image_eq_zero_of_notMem_tsupport hn
  have hD (i : Fin 3) : physicalLevelSpatialDerivative i u z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh ↦ hn (tsupport_fderiv_apply_subset ℝ _ hh))
  exact hz (by simp only [physicalLevelVelocityCoefficient, hU, hD,
    mul_zero, Finset.sum_const_zero, add_zero])

/-- In the displacement row the velocity operator is composed on the right
with the scaled drift. The transport velocity is tested directly by the
same velocity operator, with the opposite sign. -/
theorem physical_level_high_kernel_commutator_rows
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {k : ST × Space → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) {H : ℝ} (hH : H ≠ 0) (b a : ℝ) (x : Space) :
    let P := physicalLevelOperator B g V b
    let K := physicalLevelKernelTest k
    let Q := fun u : ST → ℝ ↦ u - K u
    let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
    let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
    let F := physicalLevelVelocityCoefficient B b
    let G := physicalLevelDisplacementCoefficient B g V b
    let S := physicalLevelSpatialTransport B
    let Z₁ := fun z ↦ H⁻¹ * w z
    let Z₂ := physicalLevelTimeDerivative w + S w
    let z := (a, x)
    let velocity := fun u ↦ 2 * K₁ u z + (F (K u) z - K (F u) z)
    let displacement := fun u ↦ velocity (fun y ↦ H * S u y) -
      H * (K₂ u z + F (K₁ u) z + (G (K u) z - K (G u) z))
    P (Q w) z - Q (P w) z = displacement Z₁ - velocity Z₂ := by
  intro P K Q K₁ K₂ F G S Z₁ Z₂ z velocity displacement
  let s := fun y ↦ H * S Z₁ y
  have hsupp {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
      ContDiff ℝ ∞ (S u) ∧ HasCompactSupport (S u) := by
    have he : S u = fun y ↦ (1 / 2 : ℝ) * physicalLevelVelocityCoefficient B 0 u y := by
      funext y
      change physicalLevelSpatialTransport B u y = _
      rw [physicalLevelVelocityCoefficient_eq_spatialTransport]
      ring
    rw [he]
    obtain ⟨hd, ht⟩ := levelVelocity_test_support hB hu 0
    have hc : HasCompactSupport (physicalLevelVelocityCoefficient B 0 u) :=
      huc.of_isClosed_subset (isClosed_tsupport _) ht
    exact ⟨contDiff_const.mul hd, hc.mul_left (f := fun _ ↦ (1 / 2 : ℝ))⟩
  have h₁ : ContDiff ℝ ∞ Z₁ := contDiff_const.mul hw
  have h₁c : HasCompactSupport Z₁ := hwc.mul_left (f := fun _ ↦ H⁻¹)
  obtain ⟨hs₁, hs₁c⟩ := hsupp h₁ h₁c
  have hs : ContDiff ℝ ∞ s := contDiff_const.mul hs₁
  have hsc : HasCompactSupport s := hs₁c.mul_left (f := fun _ ↦ H)
  obtain ⟨hSw, hSwc⟩ := hsupp hw hwc
  obtain ⟨hdt, hdts⟩ := physicalLevelTimeDerivative_test hw
  have h₂ : ContDiff ℝ ∞ Z₂ := hdt.add hSw
  have hdtc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hdts
  have h₂c : HasCompactSupport Z₂ := hdtc.add hSwc
  have hsplit : velocity (Z₂ - s) = velocity Z₂ - velocity s := by
    have hf₂ := levelVelocity_test_support hB h₂ b
    have hfs := levelVelocity_test_support hB hs b
    dsimp only [velocity]
    rw [show K₁ (Z₂ - s) = K₁ Z₂ - K₁ s from levelKernelTest_sub_input
          (contDiff_levelMidpointTimeDerivative hk).continuous h₂.continuous hs.continuous h₂c hsc,
        show K (Z₂ - s) = K Z₂ - K s from
          levelKernelTest_sub_input hk.continuous h₂.continuous hs.continuous h₂c hsc,
        show F (K Z₂ - K s) = F (K Z₂) - F (K s) from
          levelVelocity_sub_input B b (contDiff_physicalLevelKernelTest hk h₂ h₂c)
            (contDiff_physicalLevelKernelTest hk hs hsc),
        show F (Z₂ - s) = F Z₂ - F s from levelVelocity_sub_input B b h₂ hs,
        show K (F Z₂ - F s) = K (F Z₂) - K (F s) from
          levelKernelTest_sub_input hk.continuous hf₂.1.continuous hfs.1.continuous
            (h₂c.of_isClosed_subset (isClosed_tsupport _) hf₂.2)
            (hsc.of_isClosed_subset (isClosed_tsupport _) hfs.2)]
    simp only [Pi.sub_apply]
    ring
  have he := physical_level_high_kernel_commutator_rescaled hB hg hV hw hwc hk hH b a x
  change P (Q w) z - Q (P w) z =
    -(velocity (Z₂ - s) + H * (K₂ Z₁ z + F (K₁ Z₁) z + (G (K Z₁) z - K (G Z₁) z))) at he
  rw [he, hsplit]
  dsimp only [displacement, s]
  ring

/-- Transfer an untruncated slice bound to the properly supported
commutator using the full truncation estimate, including its time jets. -/
theorem physical_level_commutator_reweight_of_untruncated
    {r b a H : ℝ} (hr : 0 < r) (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {p : ST × Space → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hp : ContDiff ℝ ∞ p)
    (hps : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (heven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s) {J : ℝ} {loss : ℕ}
    (hMa : M a ≤ J * (H ^ loss)⁻¹)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M z.1))
    (hVs : ∀ z, ‖V z‖ ≤ M z.1) (hbs : ∀ a, ‖b‖ ≤ M a)
    {S : Set Space} (hS : IsCompact S) {n d : ℕ} (hd : n + 2 * loss + 15 ≤ 2 * d)
    {A : ℝ} (hA : 0 ≤ A)
    {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ : ℕ → ℝ} {F₀ F C θ : ℝ} (hF : F₀ ≤ F) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {U : Space → ℂ} {D : ℝ} :
    let T := levelMidpointTimeDerivative
    let pjet : Fin 3 → ST × Space → ℝ := ![p, T p, T (T p)]
    let u := fun x ↦ (w (a, x) : ℂ)
    let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
    (∀ j z ξ, ξ ∉ S → pjet j ((a, z), H⁻¹ • ξ) = 0) →
    (∀ (j : Fin 3) (vs : List (Space × Space)), vs.length + (j : ℕ) ≤ 2 →
      (∀ e ∈ vs, e ∈ levelGapKernelDirections) →
      ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k
        (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
          (levelGapDifferenceAmplitude H r a (pjet j)) vs (z, η)) ξ‖ ≤ A) →
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • 𝓕 v ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
    let P := physicalLevelOperator B g V b
    let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
    let c := fun χ x ↦ (θ * (P (Q χ w) (a, x) - Q χ (P w) (a, x)) : ℝ)
    let free := fun x ↦ (c (fun _ ↦ 1) x : ℂ)
    let proper := fun x ↦ (c (levelMidpointDiagonal r) x : ℂ)
    Integrable free → MemLp (𝓕 free) 2 volume → Real.exp (-F) * norm₂ (𝓕 free) ≤ D →
    Integrable proper ∧ MemLp (𝓕 proper) 2 volume ∧ Real.exp (-F) * norm₂ (𝓕 proper) ≤
      D + (3840 * J ^ 2 * (compactFourierDecayConstant d S * A *
        (min (r / 2) 1)⁻¹ ^ (n + 2 * loss + 10)) * weylMomentConstant) * H ^ 3 *
        (annularTailX levels K Δ F₀ C H (𝓕 u) (𝓕 v) + annularTailY levels K Δ F₀ C H U) := by
  intro T pjet u v hS₀ hjet hu hv hU P Q c free proper hfree hLp hD
  obtain ⟨hE, hELp, hEn⟩ := physical_level_full_truncation_commutator_reweight
    hr hH hsmall hB hg hV hw hwc hp hps heven hM hMa hBs hgs hVs hbs hS hd hA hn hF hθ
    hcap (U := U) hS₀ hjet hu hv hU
  let E : Space → ℂ := fun x ↦ (θ * ((P (Q (levelMidpointDiagonal r) w) (a, x) -
      Q (levelMidpointDiagonal r) (P w) (a, x)) -
    (P (Q (fun _ ↦ 1) w) (a, x) - Q (fun _ ↦ 1) (P w) (a, x))) : ℝ)
  change Integrable E at hE
  change MemLp (𝓕 E) 2 volume at hELp
  change Real.exp (-F) * norm₂ (𝓕 E) ≤ _ at hEn
  have heq : proper = free + E := by
    funext x
    simp only [proper, free, c, E, Pi.add_apply, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hFourier : 𝓕 (free + E) = 𝓕 free + 𝓕 E := by
    funext ξ
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hfree)
      ((Real.fourierIntegral_convergent_iff ξ).2 hE)
  rw [heq, hFourier]
  refine ⟨hfree.add hE, hLp.add hELp, ?_⟩
  calc
    _ ≤ Real.exp (-F) * (norm₂ (𝓕 free) + norm₂ (𝓕 E)) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le hLp (by norm_num)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add hD hEn

/-- The common-midpoint commutator identity allows polynomial frequency
growth. Absolute shift moments of the two factors justify exchanging the
integrals even when one factor is a spatial differential symbol. -/
theorem weyl_fourier_commutator_eq_pairIntegral_of_polynomial_growth
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {Q F U : ℝ} {j l : ℕ}
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hu : Measurable u) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hqg : ∀ z y, ‖q z y‖ ≤ Q * (1 + ‖z‖ + ‖y‖) ^ j)
    (hfg : ∀ z y, ‖f z y‖ ≤ F * (1 + ‖z‖ + ‖y‖) ^ l)
    (hU : ∀ y, ‖u y‖ ≤ U)
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (j + l)) μ)
    (hν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (j + l)) ν) (x : Space) :
    weylFourierOp μ q (weylFourierOp ν f u) x - weylFourierOp ν f (weylFourierOp μ q u) x =
      weylPairIntegral μ ν (weylPairCommutatorAmplitude q f) u x := by
  have hlower {σ : Measure Space} (h : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (j + l)) σ)
      {k : ℕ} (hk : k ≤ j + l) : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ k) σ := by
    refine h.mono' ((continuous_const.add continuous_norm).pow _).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hz) _)]
    exact pow_le_pow_right₀ hz hk
  have hνl := hlower hν (Nat.le_add_left l j)
  have hμj := hlower hμ (Nat.le_add_right j l)
  have hν' : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (l + j)) ν := by rwa [Nat.add_comm l j]
  have h₁ := integrable_weyl_compose_integrand hq hf hu hQ hF hqg hfg hU hμ hνl x
  have h₂ := (integrable_weyl_compose_integrand hf hq hu hF hQ hfg hqg hU hν' hμj x).swap
  rw [weyl_fourier_op_comp hq hf hu hQ hF hqg hfg hU hμ hνl x,
    weyl_fourier_op_comp hf hq hu hF hQ hfg hqg hU hν' hμj x, ← integral_prod_swap
      (fun s : Space × Space ↦ weylComposeAmplitude f q s.1 s.2
        (x - (1 / 2 : ℝ) • (s.1 + s.2)) * u (x - (s.1 + s.2)))]
  change Integrable (fun p : Space × Space ↦ weylComposeAmplitude f q p.swap.1 p.swap.2
    (x - (1 / 2 : ℝ) • (p.swap.1 + p.swap.2)) * u (x - (p.swap.1 + p.swap.2))) (μ.prod ν) at h₂
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1, weylPairCommutatorAmplitude, sub_mul]

/-- The divided commutator with a polynomially growing spatial factor has
a bounded Poisson operator on the cutoff frequency window. Its cubic
remainder has two annular endpoints up to the separated shift tail. -/
theorem exists_level_differential_weyl_commutator_split
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {G : Set Space} {H ρ K Q F J : ℝ} {l : ℕ}
    {q f : Space → Space → ℂ} {M : Space × Space → ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hG : MeasurableSet G)
    (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hJ : 0 ≤ J)
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hqd : Measurable (fun zy : Space × Space ↦ fderiv ℝ (q zy.1) zy.2))
    (hfd : Measurable (fun zy : Space × Space ↦ fderiv ℝ (f zy.1) zy.2))
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    (hq : ∀ z y, K < H * ‖y‖ → q z y = 0)
    (hq₀ : ∀ z y, ‖q z y‖ ≤ Q) (hq₁ : ∀ z y, ‖fderiv ℝ (q z) y‖ ≤ Q * H)
    (hf₀ : ∀ z y, H * ‖y‖ ≤ K → ‖f z y‖ ≤ F)
    (hf₁ : ∀ z y, H * ‖y‖ ≤ K → ‖fderiv ℝ (f z) y‖ ≤ F * H)
    (hfg : ∀ z y, ‖f z y‖ ≤ J * (1 + ‖z‖ + ‖y‖) ^ l)
    (hflat : ∀ x ∉ G, ∃ c : ℂ,
      ∀ z t, ‖t - x‖ ≤ ρ / H → q z t = if z = 0 then c else 0)
    (hMm : Measurable M) (hMi : Integrable M (μ.prod ν))
    (hM : ∀ p y, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun u : ℝ ↦
        q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)))) t‖ ≤
          H ^ 3 * M p)
    (h₁ : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν))
    (hμ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ l) μ)
    (hν : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ l) ν) :
    let size := fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖
    ∃ A R E : L² →L[ℂ] L²,
      ‖A‖ ≤ Q * F * (∫ p, size p ∂(μ.prod ν)) ∧
      ‖R‖ ≤ H ^ 2 / 3 * (∫ p, M p ∂(μ.prod ν)) ∧
      (∀ n : ℕ, Integrable (fun p ↦ M p * size p ^ n) (μ.prod ν) →
        ‖E‖ ≤ H ^ 2 / 3 * ((H / ρ) ^ n * ∫ p, M p * size p ^ n ∂(μ.prod ν))) ∧
      (∀ u : L², A u =ᵐ[volume] weylPairIntegral μ ν (levelScaledWeylPoissonAmplitude H q f) u) ∧
      (∀ (u : L²) (v : Space → ℂ), Measurable v → (∃ U, ∀ y, ‖v y‖ ≤ U) →
        u =ᵐ[volume] v →
        (fun x ↦ (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f v) x -
          weylFourierOp ν f (weylFourierOp μ q v) x)) =ᵐ[volume] (A u + (R u + E u) : L²)) ∧
      (∀ u g : L², g =ᵐ[volume] G.indicator (⇑u) → R u = R g) := by
  intro size
  let a := levelScaledWeylPoissonAmplitude H q f
  let d := fun p y ↦ (H : ℂ)⁻¹ * (weylPairCommutatorAmplitude q f p y -
    weylPairPoissonAmplitude q f p y / Complex.I)
  let s := fun p : Space × Space ↦ p.1 + p.2
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hsize : Measurable size := measurable_fst.norm.add measurable_snd.norm
  have ha (p y) : ‖a p y‖ ≤ Q * F * size p :=
    norm_levelScaledWeylPoissonAmplitude_le_of_frequency_window hH hQ hF hq hq₀ hq₁ hf₀ hf₁ p y
  have ham : Measurable (Function.uncurry a) := by
    have hargsQ : Measurable (fun r : (Space × Space) × Space ↦ (r.1.1, r.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hargsF : Measurable (fun r : (Space × Space) × Space ↦ (r.1.2, r.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hq₀' := hqm.comp hargsQ
    have hf₀' := hfm.comp hargsF
    have happ : Measurable (fun p : (Space →L[ℝ] ℂ) × Space ↦ p.1 p.2) :=
      (continuous_fst.clm_apply continuous_snd).measurable
    have hdq := happ.comp ((hqd.comp hargsQ).prodMk measurable_fst.snd)
    have hdf := happ.comp ((hfd.comp hargsF).prodMk measurable_fst.fst)
    exact measurable_const.mul
      (((hdq.mul (measurable_const.mul hf₀')).sub ((measurable_const.mul hq₀').mul hdf)).div_const _)
  have hdm : Measurable (Function.uncurry d) := by
    have hq' (c : ℝ) : Measurable
        (fun r : (Space × Space) × Space ↦ q r.1.1 (r.2 + c • r.1.2)) :=
      hqm.comp (measurable_fst.fst.prodMk
        (measurable_snd.add (measurable_fst.snd.const_smul c)))
    have hf' (c : ℝ) : Measurable
        (fun r : (Space × Space) × Space ↦ f r.1.2 (r.2 + c • r.1.1)) :=
      hfm.comp (measurable_fst.snd.prodMk
        (measurable_snd.add (measurable_fst.fst.const_smul c)))
    have hc := ((hq' (1 / 2)).mul (hf' (-(1 / 2)))).sub
      ((hf' (1 / 2)).mul (hq' (-(1 / 2))))
    have h := ((measurable_const (a := (H : ℂ)⁻¹)).mul hc).sub ham
    convert h using 1
    funext r
    simp only [d, a, Function.uncurry, Pi.sub_apply, Pi.mul_apply,
      weylPairCommutatorAmplitude, weylComposeAmplitude, neg_smul, ← sub_eq_add_neg,
      levelScaledWeylPoissonAmplitude, mul_sub]
  have hd (p y) : ‖d p y‖ ≤ H ^ 2 / 3 * M p := by
    dsimp only [d]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_commutator_sub_poisson_le_third p y
      (hq₃ _) (hf₃ _) (hM p y)) (inv_nonneg.mpr hH.le)).trans_eq ?_
    field_simp
  have hzero p y (hsmall : size p ≤ ρ / H)
      (he : y - (1 / 2 : ℝ) • s p ∉ G ∨ y + (1 / 2 : ℝ) • s p ∉ G) : d p y = 0 := by
    apply scaled_weyl_commutator_cubic_defect_eq_zero_of_flat_endpoints (div_pos hρ hH) hsmall
    rcases he with he | he
    · obtain ⟨c, hc⟩ := hflat _ he
      exact ⟨_, c, Or.inl rfl, hc⟩
    · obtain ⟨c, hc⟩ := hflat _ he
      exact ⟨_, c, Or.inr rfl, hc⟩
  obtain ⟨A, hA, hAn⟩ := exists_weyl_pair_integral_clm ham
    (measurable_const.mul hsize) (h₁.const_mul _) ha
  obtain ⟨R, E, hR, hE, hRE, hIn, _⟩ := exists_level_midpoint_annular_split
    hH hρ hG hs hsize (fun p ↦ add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
    hdm (measurable_const.mul hMm) (hMi.const_mul _) hd hzero
  refine ⟨A, R, E, ?_, ?_, ?_, hA, ?_, hIn⟩
  · simpa only [Pi.mul_apply, integral_const_mul] using hAn
  · simpa only [Pi.mul_apply, integral_const_mul] using hR
  · intro n hn
    have h := hE n (by simpa only [Pi.mul_apply, mul_assoc] using hn.const_mul (H ^ 2 / 3))
    simpa only [Pi.mul_apply, mul_assoc, integral_const_mul, mul_left_comm ((H / ρ) ^ n) (H ^ 2 / 3)] using h
  · intro u v hv hV huv
    obtain ⟨U, hU⟩ := hV
    have hu := (Lp.stronglyMeasurable u).measurable
    have hAv := (hA u).trans (weyl_pair_integral_congr_ae hu hv huv)
    have hRv := (hRE u).trans (show levelMidpointShiftIntegral (μ.prod ν) s d u =ᵐ[volume]
        levelMidpointShiftIntegral (μ.prod ν) s d v from weyl_pair_integral_congr_ae hu hv huv)
    have hint {b : Space × Space → Space → ℂ} {D : Space × Space → ℝ}
        (hb : Measurable (Function.uncurry b)) (hDi : Integrable D (μ.prod ν))
        (hD : ∀ p y, ‖b p y‖ ≤ D p) (x : Space) :
        Integrable (fun p ↦ b p (x - (1 / 2 : ℝ) • s p) * v (x - s p)) (μ.prod ν) := by
      have h₀ : Measurable (fun p ↦ x - s p) := measurable_const.sub hs
      have hm : Measurable (fun p ↦ x - (1 / 2 : ℝ) • s p) :=
        measurable_const.sub (hs.fun_const_smul (1 / 2 : ℝ))
      refine (hDi.mul_const U).mono'
        ((hb.comp (measurable_id.prodMk hm)).mul (hv.comp h₀)).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hD _ _) (hU _) (norm_nonneg _) ((norm_nonneg _).trans (hD p 0))
    have hqg (z y : Space) : ‖q z y‖ ≤ Q * (1 + ‖z‖ + ‖y‖) ^ (0 : ℕ) := by
      simpa only [pow_zero, mul_one] using hq₀ z y
    filter_upwards [hAv, hRv, Lp.coeFn_add (A u) (R u + E u)] with x hAx hRx hx
    rw [weyl_fourier_commutator_eq_pairIntegral_of_polynomial_growth hqm hfm hv hQ hJ
      hqg hfg hU (by simpa only [Nat.zero_add] using hμ) (by simpa only [Nat.zero_add] using hν),
      hx, Pi.add_apply, hAx, hRx]
    simp only [weylPairIntegral, levelMidpointShiftIntegral, ← integral_const_mul]
    rw [← integral_add (hint ham (h₁.const_mul _) ha x) (hint hdm (hMi.const_mul _) hd x)]
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    dsimp only [a, d, s, levelScaledWeylPoissonAmplitude]
    ring

private theorem level_global_jets_mul {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {f g : ST → ℝ} (hf : GraphAdjointGlobalJets s₀ ρ N f)
    (hg : GraphAdjointGlobalJets s₀ ρ N g) :
    GraphAdjointGlobalJets s₀ ρ N (fun z ↦ f z * g z) := by
  obtain ⟨A, hA, hAb⟩ := hf.bounds
  obtain ⟨C, hC, hCb⟩ := hg.bounds
  let D (n : ℕ) := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * C (n - i)
  refine ⟨fun a ha ↦ (hf.smooth a ha).mul (hg.smooth a ha),
    ⟨D, fun n ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hC (n - i)), ?_⟩⟩
  intro n hn a ha x
  refine (norm_iteratedFDeriv_mul_le (hf.smooth a ha) (hg.smooth a ha) x (by simp)).trans ?_
  simp only [D, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hAi := hAb i ((WithTop.coe_le_coe.mpr hi').trans hn) a ha x
  have hCi := hCb (n - i) ((WithTop.coe_le_coe.mpr (Nat.sub_le n i)).trans hn) a ha x
  calc
    _ ≤ (n.choose i : ℝ) * ((A i * ρ a ^ i) * (C (n - i) * ρ a ^ (n - i))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hAi hCi (norm_nonneg _) ((norm_nonneg _).trans hAi)) (Nat.cast_nonneg _)
    _ = ((n.choose i : ℝ) * A i * C (n - i)) * (ρ a ^ i * ρ a ^ (n - i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

private theorem level_global_jets_sub {s₀ : ℝ} {ρ : ℝ → ℝ} {N : WithTop ℕ}
    {f g : ST → ℝ} (hf : GraphAdjointGlobalJets s₀ ρ N f)
    (hg : GraphAdjointGlobalJets s₀ ρ N g) :
    GraphAdjointGlobalJets s₀ ρ N (fun z ↦ f z - g z) := by
  obtain ⟨A, hA, hAb⟩ := hf.bounds
  obtain ⟨C, hC, hCb⟩ := hg.bounds
  refine ⟨fun a ha ↦ (hf.smooth a ha).sub (hg.smooth a ha),
    ⟨fun n ↦ A n + C n, fun n ↦ add_nonneg (hA n) (hC n), ?_⟩⟩
  intro n hn a ha x
  change ‖iteratedFDeriv ℝ n ((fun y ↦ f (a, y)) - fun y ↦ g (a, y)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.smooth a ha).contDiffAt.of_le (by simp))
    ((hg.smooth a ha).contDiffAt.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hAb n hn a ha x) (hCb n hn a ha x))

/-- The second-order coefficient of the actual physical displacement row
has the graph metric derivative budget. Its exterior is the negative
identity, so its remaining spatial coefficient has fixed compact support. -/
theorem graph_global_level_displacement_principal_jets
    {t₀ η r R w d : ℝ} {ρ : ℝ → ℝ} {ψ : ST → ℝ} {N : WithTop ℕ}
    (hη : 0 < η) (hr : 0 < r) (hrR : r < R) (hρ : ∀ a > t₀, 1 ≤ ρ a)
    (hN : 0 ≤ N) (hψ : GraphFixedJets t₀ R ρ N 4 ψ)
    (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (i j : Fin 3) :
    let f := fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i * graphGlobalDrift t₀ η hr hrR ψ z j -
      graphGlobalMatrix t₀ η hr hrR ψ i j z
    GraphAdjointGlobalJets (t₀ + 2 * η) ρ N f ∧
      (∀ a x, x ∉ tsupport (graphSourceCutoff hr hrR) → f (a, x) = -(if i = j then 1 else 0)) := by
  intro f
  have hjets := graph_global_metric_jets hη hr hrR hρ hN hψ hw hd hwlo hdlo
    (show 0 ≤ (3 : ℕ) from Nat.zero_le _)
  refine ⟨level_global_jets_sub (level_global_jets_mul (hjets.1 i) (hjets.1 j)) (hjets.2 i j), ?_⟩
  intro a x hx
  obtain ⟨hB, hg, _⟩ := graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η)
    hr hrR 0 ψ ψ (fun _ ↦ 1) (fun _ ↦ 0) (z := (a, x)) hx
  change graphGlobalDrift t₀ η hr hrR ψ (a, x) i * graphGlobalDrift t₀ η hr hrR ψ (a, x) j -
    graphGlobalMatrix t₀ η hr hrR ψ i j (a, x) = _
  rw [hB, hg i j]
  simp

private theorem norm_level_affine_iteratedFDeriv_le {f : Space → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (y e : Space) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ ↦ f (y + u • e)) t‖ ≤
      ‖iteratedFDeriv ℝ n f (y + t • e)‖ * ‖e‖ ^ n := by
  let L : ℝ →L[ℝ] Space := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let g := fun v : Space ↦ f (y + v)
  have hg : ContDiff ℝ n g := hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n (g ∘ L) t‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg t le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show ‖L‖ = ‖e‖ by
    simp only [L, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul]]
  rw [show iteratedFDeriv ℝ n g (L t) = iteratedFDeriv ℝ n f (y + L t) from
    iteratedFDeriv_comp_add_left n y (L t)]
  rfl

/-- When the cutoff factor is evaluated inside its support, the argument of
the differential factor is at most one total shift away. The scaled cubic
Taylor bound therefore needs only a polynomial moment of the total shift. -/
theorem norm_level_cutoff_differential_third_derivative_le
    {q f : Space → Space → ℂ} {H K Q F : ℝ} {l : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hF : 0 ≤ F)
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    (hqSupp : ∀ z y, K < H * ‖y‖ → q z y = 0)
    (hq : ∀ z y (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q z) y‖ ≤ Q * H ^ j)
    (hf : ∀ z y (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (f z) y‖ ≤
      F * H ^ j * (1 + H * ‖y‖ + H * ‖z‖) ^ l)
    (p : Space × Space) (y : Space) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖deriv (deriv (deriv (fun u : ℝ ↦
      q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)))) t‖ ≤
      H ^ 3 * (8 * Q * F * (1 + K + 2 * (‖p.1‖ + ‖p.2‖)) ^ l * (‖p.1‖ + ‖p.2‖) ^ 3) := by
  let e : Space := (1 / 2 : ℝ) • p.2
  let e' : Space := (-(1 / 2) : ℝ) • p.1
  let size := ‖p.1‖ + ‖p.2‖
  let L := 1 + K + 2 * size
  let q' := fun u : ℝ ↦ q p.1 (y + u • e)
  let f' := fun u : ℝ ↦ f p.2 (y + u • e')
  have hsize : 0 ≤ size := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have he : ‖e‖ = ‖p.2‖ / 2 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    ring
  have he' : ‖e'‖ = ‖p.1‖ / 2 := by
    simp only [e', norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    ring
  have hqe : (fun u : ℝ ↦ q p.1 (y + (u / 2) • p.2) * f p.2 (y - (u / 2) • p.1)) =
      fun u ↦ q' u * f' u := by
    funext u
    simp only [q', f', e, e', smul_smul, smul_neg, neg_smul, sub_eq_add_neg, div_eq_mul_inv, one_mul]
  have hthird : iteratedDeriv (2 + 1) (fun u ↦ q' u * f' u) =
      deriv (deriv (deriv (fun u ↦ q' u * f' u))) := by
    rw [iteratedDeriv_succ]
    congr 1
    change iteratedDeriv (1 + 1) (fun u ↦ q' u * f' u) = _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hqe, ← hthird]
  change ‖iteratedDeriv 3 (fun u ↦ q' u * f' u) t‖ ≤ H ^ 3 * (8 * Q * F * L ^ l * size ^ 3)
  by_cases hy : H * ‖y + t • e‖ ≤ K
  · have ht' : ‖t‖ ≤ 1 := abs_le.mpr ht
    have hdiff : ‖(y + t • e') - (y + t • e)‖ ≤ size := by
      rw [show (y + t • e') - (y + t • e) = t • e' - t • e by abel,
        ← smul_sub, norm_smul]
      calc
        _ ≤ ‖e' - e‖ := mul_le_of_le_one_left (norm_nonneg _) ht'
        _ ≤ ‖e'‖ + ‖e‖ := norm_sub_le _ _
        _ ≤ size := by rw [he, he']; linarith only [hsize]
    have hfre : 1 + H * ‖y + t • e'‖ + H * ‖p.2‖ ≤ L := by
      have htri : ‖y + t • e'‖ ≤ ‖(y + t • e') - (y + t • e)‖ + ‖y + t • e‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((y + t • e') - (y + t • e)) (y + t • e)
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left hdiff _)) hH.le
      rw [mul_add] at hmul
      have hsm := mul_le_of_le_one_left hsize hH₁
      have hp := mul_le_of_le_one_left (norm_nonneg p.2) hH₁
      dsimp only [L]
      linarith only [hmul, hy, hsm, hp, norm_nonneg p.1]
    have hqs : ContDiff ℝ 3 q' := (hq₃ _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hfs : ContDiff ℝ 3 f' := (hf₃ _).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hQj (j : ℕ) (hj : j ≤ 3) :
        ‖iteratedFDeriv ℝ j q' t‖ ≤ Q * (H * size) ^ j := by
      have h := norm_level_affine_iteratedFDeriv_le ((hq₃ p.1).of_le
        (show (j : ℕ∞ω) ≤ (3 : ℕ) from by exact_mod_cast hj)) y e t
      rw [mul_pow, ← mul_assoc]
      exact h.trans (mul_le_mul (hq _ _ _ hj)
        (pow_le_pow_left₀ (norm_nonneg _) (by rw [he]; dsimp only [size]; linarith only [norm_nonneg p.1, norm_nonneg p.2]) _)
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg hQ (pow_nonneg hH.le _)))
    have hFj (j : ℕ) (hj : j ≤ 3) :
        ‖iteratedFDeriv ℝ j f' t‖ ≤ F * L ^ l * (H * size) ^ j := by
      have h := norm_level_affine_iteratedFDeriv_le ((hf₃ p.2).of_le
        (show (j : ℕ∞ω) ≤ (3 : ℕ) from by exact_mod_cast hj)) y e' t
      have hbound := (hf p.2 (y + t • e') j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfre l)
          (mul_nonneg hF (pow_nonneg hH.le _)))
      have hE : ‖e'‖ ^ j ≤ size ^ j := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [he']
        dsimp only [size]
        linarith only [norm_nonneg p.1, norm_nonneg p.2]
      calc
        _ ≤ (F * H ^ j * L ^ l) * size ^ j :=
          h.trans (mul_le_mul hbound hE (pow_nonneg (norm_nonneg _) _) (by positivity))
        _ = _ := by rw [mul_pow]; ring
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_mul_le hqs hfs t le_rfl).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range 4, (Nat.choose 3 j : ℝ) * (Q * F * L ^ l * (H * size) ^ 3) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj₃ : j ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul (hQj j hj₃) (hFj (3 - j) (Nat.sub_le ..))
          (norm_nonneg _) (by positivity)).trans_eq ?_) (Nat.cast_nonneg _)
        calc
          _ = (Q * F * L ^ l) * ((H * size) ^ j * (H * size) ^ (3 - j)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj₃]
      _ = _ := by
        rw [← Finset.sum_mul]
        norm_num [Finset.sum_range_succ, mul_pow]
        ring
  · have hclosed : Continuous (fun u : ℝ ↦ H * ‖y + u • e‖) :=
      continuous_const.mul (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hz : (fun u ↦ q' u * f' u) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
      filter_upwards [continuousAt_const.eventually_lt hclosed.continuousAt (lt_of_not_ge hy)] with u hu
      rw [show q' u = 0 from hqSupp _ _ hu, zero_mul]
    rw [hz.iteratedDeriv_eq 3]
    change ‖iteratedDeriv 3 (0 : ℝ → ℂ) t‖ ≤ _
    rw [iteratedDeriv_const_zero, norm_zero]
    positivity

end NLW
