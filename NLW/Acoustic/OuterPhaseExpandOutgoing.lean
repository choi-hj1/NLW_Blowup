module

public import NLW.Acoustic.OuterPhaseExpandTwo
public import NLW.Angular.OutgoingPrimitive
public import NLW.Angular.OutgoingTrace
import all NLW.Angular.LayerSphericalOutgoingPrimitive
import all NLW.Angular.OutgoingIncident
import NLW.Angular.LayerActualMotionJets
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow derivatives of the outgoing waves

Section 4.1, (4.5) and the proof of Theorem 2 (Section 6.4). The primitive of an outgoing incident
wave is a fixed smooth function of the height, of the value of the envelope at the foot of the ray
and of the phase. Its first two derivatives are therefore bounded for `-1 ≤ κ ≤ 1 + δ`, uniformly in
all envelopes with given bounds of their derivatives. The constant depends on the frequencies.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {N Λ : ℕ}

/-- The primitive of the outgoing wave `i` as a function of the height, of the envelope value and of the
phase. -/
private def modeKernel (N Λ : ℕ) (i : AngularIndex N) (p : ℝ × ℝ × ℝ) : ℝ :=
  outgoingAngularPrimitive N Λ Prod.fst i (p.1,
    (p.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) p.1, p.2.2)

private theorem contDiff_translation (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) : ContDiff ℝ ∞
    (outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)) :=
  contDiff_outgoingTranslation (contDiff_extendedVelocity
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne' (angularWaveVector N Λ i))

private theorem contDiffAt_modeKernel (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) (p : ℝ × ℝ × ℝ)
    (hp : (p.1, (0, 0), p.2.2) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ (fun _ ↦ p.2.1))) : ContDiffAt ℝ ∞ (modeKernel N Λ i) p := by
  obtain ⟨hn, hk⟩ := layer_actual_outgoing_frequencies_pos hN hΛ i
  have hreg := outgoingModeKernel_region hN hΛ i p hp
  have ht := (contDiff_translation hN hΛ i).comp (contDiff_fst (E := ℝ) (F := ℝ × ℝ) (n := ∞))
  have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ (q.1, (q.2.1, 0) + outgoingIncidentTranslation
      (angularTemporal N i) (angularWaveVector N Λ i) q.1, q.2.2)) p :=
    contDiffAt_fst.prodMk
      (((contDiffAt_snd.fst.prodMk contDiffAt_const).add ht.contDiffAt).prodMk contDiffAt_snd.snd)
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ Prod.fst) :=
    (contDiff_const.mul contDiff_fst).div_const _
  exact (contDiffAt_outgoingIncidentPrimitive hn hk hA hreg).comp p hmap

/-- The image of `(κ, a, 0)` in the region of the primitive. -/
private def KernelRegion (N Λ : ℕ) (i : AngularIndex N) (q : ℝ × ℝ × ℝ) : Prop :=
  (q.1, (q.2.1, 0) + outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i) q.1,
    (0 : ℝ)) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ Prod.fst)

private theorem periodic_modeKernel (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) {q : ℝ × ℝ × ℝ}
    (hq : KernelRegion N Λ i q) :
    Function.Periodic (fun θ ↦ modeKernel N Λ i (q.1, q.2.1, θ)) (2 * Real.pi) := by
  unfold KernelRegion at hq
  have hper := periodic_outgoingIncidentPrimitive (A := incidentAmplitude N Λ Prod.fst)
    (layer_actual_outgoing_frequencies_pos hN hΛ i).1.ne'
    ((contDiff_const.mul contDiff_fst).div_const _) hq
  intro θ
  simpa only [modeKernel, outgoingAngularPrimitive] using hper θ

private theorem eventually_kernelRegion (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) {q : ℝ × ℝ × ℝ}
    (hq : KernelRegion N Λ i q) : ∀ᶠ q' in 𝓝 q, KernelRegion N Λ i q' := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1, (q.2.1, (0 : ℝ)) + outgoingIncidentTranslation
      (angularTemporal N i) (angularWaveVector N Λ i) q.1, (0 : ℝ)) :=
    continuous_fst.prodMk (((continuous_snd.fst.prodMk continuous_const).add
      ((contDiff_translation hN hΛ i).continuous.comp continuous_fst)).prodMk continuous_const)
  exact hc.continuousAt.eventually (IsOpen.mem_nhds isOpen_interior hq)

/-- The derivatives of a fixed order of the kernel are bounded, uniformly in the phase. -/
private theorem exists_modeKernel_bound (hN : 2457600 ≤ N) (hΛ : 0 < Λ) : ∃ δ > (0 : ℝ),
    ∀ i : AngularIndex N, ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      (∀ κ ∈ Icc (-1 : ℝ) (1 + δ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ φ : ℝ,
        ContDiffAt ℝ ∞ (modeKernel N Λ i) (κ, a, φ) ∧
          ∀ m, ‖iteratedFDeriv ℝ m (modeKernel N Λ i) (κ, a, φ)‖ ≤ C m) := by
  obtain ⟨δ, hδ, hreg⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  refine ⟨δ / 3, by positivity, fun i ↦ ?_⟩
  -- The envelope value `a` is admissible on an open neighborhood, by clamping.
  let K := Icc (-1 : ℝ) (1 + δ / 3) ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem (κ : ℝ) (hκ : κ ≤ 1 + δ / 3) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
      (κ, (0, 0), φ) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ (fun _ ↦ a)) :=
    hreg (fun _ ↦ a) contDiff_const (fun _ ↦ ha) i κ (hκ.trans_lt (by linarith only [hδ])) _ _
  have hsm (q : ℝ × ℝ × ℝ) (h₁ : q.1 ≤ 1 + δ / 3) (h₂ : q.2.1 ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (modeKernel N Λ i) q := contDiffAt_modeKernel hN₁ hΛ i q (hmem q.1 h₁ q.2.1 h₂ _)
  choose C hC using fun m ↦ hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ m (modeKernel N Λ i)) (fun q hq ↦
      ((hsm q hq.1.2 hq.2.1).differentiableAt_iteratedFDeriv (by simp)).continuousAt.continuousWithinAt)
  refine ⟨fun m ↦ max 0 (C m), fun m ↦ le_max_left _ _, fun κ hκ a ha φ ↦
    ⟨hsm (κ, a, φ) hκ.2 ha, fun m ↦ ?_⟩⟩
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let k := toIcoDiv hp 0 φ
  let ψ := φ - k • (2 * Real.pi)
  have hψ : ψ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self
    (by simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hp 0 φ)
  -- The region is open, so the kernel is periodic near the point as well.
  have hopen : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (κ, a, ψ), KernelRegion N Λ i q :=
    eventually_kernelRegion hN₁ hΛ i (outgoingModeKernel_region hN₁ hΛ i (κ, a, 0) (hmem κ hκ.2 a ha 0))
  have he : (fun q ↦ modeKernel N Λ i (q + (0, 0, (k : ℝ) * (2 * Real.pi)))) =ᶠ[𝓝 (κ, a, ψ)]
      modeKernel N Λ i := by
    filter_upwards [hopen] with q hq
    have h₁ := (periodic_modeKernel hN₁ hΛ i hq).int_mul k q.2.2
    rcases q with ⟨s, b, y⟩
    simpa only [Prod.mk_add_mk, add_zero] using h₁
  have h₂ := (he.iteratedFDeriv ℝ m).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at h₂
  have hsum : (κ, a, ψ) + (0, 0, (k : ℝ) * (2 * Real.pi)) = (κ, a, φ) := by
    simp only [Prod.mk_add_mk, add_zero, ψ, zsmul_eq_mul, sub_add_cancel]
  rw [hsum] at h₂
  rw [h₂]
  exact (hC m (κ, a, ψ) ⟨hκ, ha, hψ⟩).trans (le_max_right _ _)

/-- The primitives of the outgoing waves and their first two derivatives in the height, in the chart position
and in the phase are bounded for `-1 ≤ κ ≤ 1 + δ`, with a constant which depends only on `N`, `Λ` and the
bounds `B` of the derivatives of the envelope. The envelope is smooth with values in `[0, 1]`. -/
theorem exists_outerPhaseExpandOutgoing_two (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (B : ℕ → ℝ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → (∀ j x, ‖iteratedFDeriv ℝ j lam x‖ ≤ B j) →
        ∀ i : AngularIndex N, ∀ κ ∈ Icc (-1 : ℝ) (1 + δ), ∀ (y : ℝ × ℝ) (z : ℝ),
          |outgoingAngularPrimitive N Λ lam i (κ, y, z)| ≤ K ∧
            OuterPhaseExpandTwo K (outgoingAngularPrimitive N Λ lam i) (κ, y, z) := by
  obtain ⟨δ, hδ, hker⟩ := exists_modeKernel_bound (Λ := Λ) hN hΛ
  choose C hC hbound using hker
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ 2457600).trans hN
  let t (i : AngularIndex N) := outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
  have ht (i : AngularIndex N) : ContDiff ℝ ∞ (t i) := contDiff_translation hN₁ hΛ i
  choose T hT using fun (i : AngularIndex N) (m : ℕ) ↦
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1 + δ)).exists_bound_of_continuousOn
      ((ht i).continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
  let b₀ := |B 1| + |B 2|
  let τ (i : AngularIndex N) := |T i 1| + |T i 2|
  -- The constants of the foot of the ray, of the envelope value and of the primitive.
  let S (i : AngularIndex N) := 1 + τ i * (1 + 1) ^ 2
  let G (i : AngularIndex N) := 1 + (b₀ * (1 + S i) ^ 2 + 1)
  let K (i : AngularIndex N) := C i 0 + (C i 1 + C i 2) * (1 + G i) ^ 2
  have hb₀ : 0 ≤ b₀ := by positivity
  have hτ (i) : 0 ≤ τ i := by positivity
  have hS (i) : 0 ≤ S i := by have := hτ i; positivity
  have hG (i) : 0 ≤ G i := by have := hS i; positivity
  have hK (i) : 0 ≤ K i := by
    have := hC i 0
    have := hC i 1
    have := hC i 2
    have := hG i
    positivity
  refine ⟨δ, hδ, ∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, ?_⟩
  intro lam hlam hr hB i κ hκ y z
  have hKi : K i ≤ ∑ i, K i := Finset.single_le_sum (f := K) (fun j _ ↦ hK j) (Finset.mem_univ i)
  let P := ℝ × (ℝ × ℝ) × ℝ
  let p : P := (κ, y, z)
  let L₁ : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let L₂ : P →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let L₃ : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : P →L[ℝ] E)
      (hL : ∀ v, ‖L v‖ ≤ ‖v‖) : OuterPhaseExpandTwo 1 (fun q ↦ L q) p :=
    (OuterPhaseExpandTwo.affine zero_le_one (fun v ↦ (hL v).trans_eq (one_mul _).symm) 0 p).congr
      (Filter.Eventually.of_forall fun q ↦ (add_zero (L q)).symm)
  have s₁ := lin L₁ fun v ↦ norm_fst_le v
  have s₂ := lin L₂ fun v ↦ (norm_fst_le v.2).trans (norm_snd_le v)
  have s₃ := lin L₃ fun v ↦ (norm_snd_le v.2).trans (norm_snd_le v)
  have tt : OuterPhaseExpandTwo (τ i) (t i) κ :=
    .of_iterated (hτ i) ((ht i).contDiffAt.of_le (by simp))
      ((hT i 1 κ hκ).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
      ((hT i 2 κ hκ).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  have foot : OuterPhaseExpandTwo (S i) (fun q : P ↦ q.2.1 - t i q.1) p := by
    have h₁ := OuterPhaseExpandTwo.comp (F := fun q : P ↦ q.1) (p := p) tt s₁
    have h₂ : OuterPhaseExpandTwo (τ i * (1 + 1) ^ 2) (fun q : P ↦ -t i q.1) p := by
      refine ⟨h₁.nonneg, h₁.regular.neg, fun v ↦ ?_, fun v w ↦ ?_⟩
      · rw [fderiv_fun_neg, neg_apply, norm_neg]
        exact h₁.first v
      · have h₄ : fderiv ℝ (fun q : P ↦ -t i q.1) = fun q ↦ -fderiv ℝ (fun q : P ↦ t i q.1) q :=
          funext fun q ↦ fderiv_fun_neg
        rw [h₄, fderiv_fun_neg, neg_apply, neg_apply, norm_neg]
        exact h₁.second v w
    exact (s₂.add h₂).congr (Filter.Eventually.of_forall fun q ↦ sub_eq_add_neg _ _)
  have env : OuterPhaseExpandTwo b₀ lam (y - t i κ) :=
    .of_iterated hb₀ (hlam.contDiffAt.of_le (by simp))
      ((hB 1 _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
      ((hB 2 _).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  have val : OuterPhaseExpandTwo (b₀ * (1 + S i) ^ 2) (fun q : P ↦ lam (q.2.1 - t i q.1)) p :=
    OuterPhaseExpandTwo.comp (F := fun q : P ↦ q.2.1 - t i q.1) (p := p) env foot
  have map : OuterPhaseExpandTwo (G i) (fun q : P ↦ (q.1, lam (q.2.1 - t i q.1), q.2.2)) p :=
    s₁.prodMk (val.prodMk s₃)
  obtain ⟨kreg, kb⟩ := hbound i κ hκ (lam (y - t i κ)) (hr _) z
  have ker : OuterPhaseExpandTwo (C i 1 + C i 2) (modeKernel N Λ i) (κ, lam (y - t i κ), z) :=
    .of_iterated (add_nonneg (hC i 1) (hC i 2)) (kreg.of_le (by simp))
      ((kb 1).trans (le_add_of_nonneg_right (hC i 2))) ((kb 2).trans (le_add_of_nonneg_left (hC i 1)))
  have hform (q : P) : outgoingAngularPrimitive N Λ lam i q =
      modeKernel N Λ i (q.1, lam (q.2.1 - t i q.1), q.2.2) :=
    outgoingAngularPrimitive_eq_kernel_slice i lam q.1 q.2.1 q.2.2
  have hsq : 0 ≤ (C i 1 + C i 2) * (1 + G i) ^ 2 :=
    mul_nonneg (add_nonneg (hC i 1) (hC i 2)) (sq_nonneg _)
  refine ⟨?_, ((OuterPhaseExpandTwo.comp
    (F := fun q : P ↦ (q.1, lam (q.2.1 - t i q.1), q.2.2)) (p := p) ker map).congr
      (Filter.Eventually.of_forall hform)).mono ((le_add_of_nonneg_left (hC i 0)).trans hKi)⟩
  have h₀ := kb 0
  rw [norm_iteratedFDeriv_zero] at h₀
  rw [hform (κ, y, z)]
  exact h₀.trans ((le_add_of_nonneg_right hsq).trans hKi)

end NLW
