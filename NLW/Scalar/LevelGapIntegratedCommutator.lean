module

public import NLW.Scalar.LevelGapSignedSpacetime
public import NLW.Scalar.LevelGapPhysicalPrincipalRows

import NLW.Scalar.LevelGapScheduledAssembly

import all NLW.Scalar.LevelGapPhysicalPrincipalRows
import NLW.Scalar.LevelGapFreeInsertion
import NLW.Scalar.LevelGapUniformSymbol
import NLW.Scalar.LevelGapScheduledAction
import all NLW.Scalar.LevelGapTruncation
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.Tactic.Ring

/-! # Integrated estimates for the physical level commutator

The principal term is measured on the Hill square of the scaled displacement
and covariant velocity. The four errors in its Fourier reconstruction can be
paid by integrated costs, without a pointwise-in-time bound on their sum.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- The single weighted physical commutator with a properly supported spatial kernel. -/
@[expose] def weightedPhysicalGapLevel (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (B : Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ)
    (K width A : ℕ → ℝ) (F : ℝ → ℝ) (w : ST → ℝ) (i : ℕ) : ST → ℝ :=
  let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
    (levelTransitionHi K width)
  let P := physicalLevelOperator B g V b
  let Q := fun v ↦ v - physicalLevelKernelTest (kernels i) v
  physicalLevelWeightedTest F (fun z ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
    (P (Q w) z - Q (P w) z))

private theorem weightedPhysicalGapLevel_test
    {r R c δ a₀ h b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A : ℕ → ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hr : 0 < r) (hh : 0 < h) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R))
    (i : ℕ) (hK : 0 < K i) (hwid : 0 < width i) :
    let f := weightedPhysicalGapLevel r (sourceScheduleScale h δ) g B V b K width A F w i
    ContDiff ℝ ∞ f ∧ HasCompactSupport f := by
  intro f
  obtain ⟨_, _, hws⟩ := exists_level_gap_window_of_compact_test w
  let H := sourceScheduleScale h δ
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hbounds := levelTransition_bounds hK hwid
  have hlo : 0 ≤ levelTransitionLo K width i := (half_pos hK).le.trans hbounds.1.le
  have hhi := hbounds.2.1.trans hbounds.2.2.1
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi
  have hkr := levelMidpointLowKernel_eq_zero_of_lt_dist hr H g
    (levelTransitionLo K width i) (levelTransitionHi K width i)
  have ht := physical_level_gap_commutator_test (b := b) hr.le isCompact_Icc hk hkr
    hB hg hV w.property.1 w.property.2.1 hws _
    (hF.neg.exp.mul (contDiff_levelRamp (A i) (Real.sqrt (A i))))
  let P := physicalLevelOperator B g V b
  let Q := fun v ↦ v - physicalLevelKernelTest
    (levelMidpointLowKernel r H g (levelTransitionLo K width i) (levelTransitionHi K width i)) v
  have he : f = fun z : ST ↦ (Real.exp (-F z.1) * levelRamp (A i) (Real.sqrt (A i)) z.1) *
      (P (Q w) z - Q (P w) z) := funext fun _ ↦ (mul_assoc _ _ _).symm
  rw [he]
  exact ⟨ht.1, ht.2.1⟩

private theorem compact_gap_slice_norm {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (a : ℝ) :
    MemLp (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ∧
    lpNorm (fun ξ ↦ weightedLevelTestFourier f (a, ξ)) 2 volume =
      lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume := by
  let p := weightedPhysicalTestSlice (fun z : ST ↦ (f z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) a
  have hp : (p : Space → ℂ) = fun x ↦ (f (a, x) : ℂ) :=
    funext (weightedPhysicalTestSlice_apply _ _ a)
  have hpl := p.memLp 2 (by norm_num) volume
  exact ⟨hp ▸ hpl, by simpa only [hp, weightedLevelTestFourier] using
      (memLp_fourier_and_lpNorm_eq p.integrable hpl).2⟩

/-- Section 9.2, Lemma 9.4: integrate the principal Hill-square and the four Fourier remainder
squares separately. The reconstruction is an operator identity, not a slice norm estimate.
-/
theorem integral_weighted_gap_sq_le_of_fourier_rows
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {μ : Measure ℝ} (hμ : μ ≤ volume)
    (H F θ : ℝ → ℝ) (s : ℝ → GapL²) (M : ℝ)
    (err : ℝ → Fin 4 → ℝ) :
    let sq := fun a ↦ θ a ^ 2 * Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) *
      (H a)⁻¹ * ‖s a‖ ^ 2
    Integrable sq μ → (∀ k, Integrable (fun a ↦ err a k) μ) →
    (∀ᵐ a ∂μ, H a ∈ Ioc (0 : ℝ) 1 ∧ θ a ∈ Icc (0 : ℝ) 1 ∧
      ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
        ‖P₁‖ ≤ M ∧ ‖P₂‖ ≤ M ∧ (∀ k, ‖rem k‖ ^ 2 ≤ err a k) ∧
        (fun ξ ↦ weightedLevelTestFourier f (a, ξ)) =ᵐ[volume]
          ((θ a * Real.exp (-F a)) • (P₁ (T (s a).fst) - P₂ (T (s a).snd)) +
            ∑ k, rem k : L²)) →
    let L := fun a ↦ lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ^ 2
    Integrable L μ ∧ (∫ a, L a ∂μ) ≤
      (4 * M ^ 2) * (∫ a, sq a ∂μ) + 8 * ∑ k, ∫ a, err a k ∂μ := by
  intro sq hsq hrem hrec L
  have hm : MemLp (fun z : ST ↦ (f z : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure Space)) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.continuous_ofReal.comp hf.continuous).memLp_of_hasCompactSupport
      (hfc.comp_left Complex.ofReal_zero)
  have hL : Integrable L μ := (integrable_lpNorm_two_sq_and_integral_eq hm).1.mono_measure hμ
  let e := fun a ↦ ∑ k : Fin 4, err a k
  have he : Integrable e μ := integrable_finsetSum _ fun k _ ↦ hrem k
  refine ⟨hL, ?_⟩
  rw [← integral_finsetSum _ (fun k _ ↦ hrem k), ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hsq.const_mul _) (he.const_mul _)]
  refine integral_mono_ae hL ((hsq.const_mul _).add (he.const_mul _)) ?_
  filter_upwards [hrec] with a ha
  obtain ⟨hH, hθ, P₁, P₂, rem, h₁, h₂, herr, hrow⟩ := ha
  dsimp only [L]
  rw [← (compact_gap_slice_norm hf hfc a).2]
  simpa only [mul_one] using (scheduled_proper_gap_slice_sq_le hH.1 hH.2 hθ
    P₁ P₂ h₁ h₂ (s a) rem _ hrow (D := err a) (ρ := 1)
    (fun k ↦ (herr k).trans_eq (mul_one _).symm)).2

/-- The identity square factor uses the angular cutoff belonging to the
same physical transition (both the center and the width are converted). -/
theorem levelGapRadialCutoff_eq_one_on_physical_transition
    {K width : ℕ → ℝ} {i : ℕ} (hw : 0 < width i) {s : ℝ}
    (hs : s ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i)) :
    levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)
      ((2 * Real.pi) * s) = 1 := by
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have he (U : ℕ → ℝ) : (fun k ↦ (2 * Real.pi) * U k / (2 * Real.pi)) = U :=
    funext fun k ↦ mul_div_cancel_left₀ _ hp.ne'
  apply levelGapRadialCutoff_eq_one_on_levelTransition
    (n := fun k ↦ (2 * Real.pi) * K k) (w := fun k ↦ (2 * Real.pi) * width k) (mul_pos hp hw)
  simpa only [he K, he width] using hs

/-- The cutoff block in the physical principal-row theorem is the scalar
Weyl insertion on each of its two Schwartz inputs. -/
theorem fourier_physical_gap_hill_insertion_rows
    (K width : ℕ → ℝ) (i : ℕ) (V₀ : ℝ → ℝ) (P : ℝ → Mat) (H θ : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (a : ℝ) (y₀ : Space)
    (C : Blocks) (p₁ p₂ : 𝓢(ST, ℂ)) :
    let χ := levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)
    let profile := levelGapPhysicalProfile V₀ P χ 1 (fun z ↦ levelScheduleMetric g z.1 z.2) H θ a
    let W := levelGapPhysicalMatrixKernel profile y₀
    let cutoff := fun y ξ ↦ (χ (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ)
    let z : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a)
    let v : Fin 2 → 𝓢(Space, ℂ) := ![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)]
    (∀ j k u, C j k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ j k) u) →
    ∀ k, (T (physicalGapRow (levelGapWeylBlock C z) k) : L²) =ᵐ[volume]
      weylFourierOp (volume + Measure.dirac (0 : Space))
        (levelGapShiftAmplitude cutoff (cutoff y₀)) (v k) := by
  intro χ profile W cutoff z v hC k
  let n := fun j ↦ (2 * Real.pi) * K j
  let w := fun j ↦ (2 * Real.pi) * width j
  have he := fourier_scheduled_gap_identity_square_rows n w id i V₀ P H θ g a y₀
    (fun _ ↦ 1) measurable_const (fun _ ↦ one_pos) C z v
    (fourier_physical_gap_slice_rows p₁ p₂ a) hC k
  have hc := funext fun y ↦ funext (levelGapCommonCutoff_eq_radial n w id i V₀ P H θ g a y)
  rw [hc] at he
  change _ =ᵐ[volume] weylFourierOp (volume + Measure.dirac (0 : Space))
    (fun x ξ ↦ levelGapShiftAmplitude cutoff (cutoff y₀) x ξ) (v k)
  simpa only [ENNReal.ofReal_one, withDensity_const, one_smul, Complex.ofReal_one, div_one,
    cutoff, χ, n, w, id_eq] using he

/-- Section 9.2, Lemma 9.4, on the physical displacement and covariant velocity slices. The bound
uses the Hill identity-square block, not the arbitrary five error rows of the energy estimate. The
exact Fourier reconstruction is a hypothesis. It comes from the principal insertion and the
projected, separated, lower-order and proper-kernel errors. -/
theorem integral_weighted_physical_gap_sq_le_of_fourier_rows
    {r R c δ a₀ h b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A : ℕ → ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hr : 0 < r) (hh : 0 < h) (hg : ∀ l k, ContDiff ℝ ∞ (g l k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ l, ∑ k, g l k z * ξ l * ξ k)
    (hB : ∀ l, ContDiff ℝ ∞ (B l)) (hV : ContDiff ℝ ∞ V)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R))
    (i : ℕ) (hK : 0 < K i) (hwid : 0 < width i)
    {μ : Measure ℝ} (hμ : μ ≤ volume) (p₁ p₂ : 𝓢(ST, ℂ)) (C : ℝ → Blocks)
    (M : ℝ) (err : ℝ → Fin 4 → ℝ) :
    let H := sourceScheduleScale h δ
    let θ := levelRamp (A i) (Real.sqrt (A i))
    let f := weightedPhysicalGapLevel r H g B V b K width A F w i
    let s := fun a ↦ levelGapWeylBlock (C a) (WithLp.toLp 2
      (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a))
    let sq := fun a ↦ θ a ^ 2 * Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖s a‖ ^ 2
    Integrable sq μ → (∀ k, Integrable (fun a ↦ err a k) μ) →
    (∀ᵐ a ∂μ, H a ∈ Ioc (0 : ℝ) 1 ∧
      ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
        ‖P₁‖ ≤ M ∧ ‖P₂‖ ≤ M ∧ (∀ k, ‖rem k‖ ^ 2 ≤ err a k) ∧
        (fun ξ ↦ weightedLevelTestFourier f (a, ξ)) =ᵐ[volume]
          ((θ a * Real.exp (-F a)) • (P₁ (T (s a).fst) - P₂ (T (s a).snd)) +
            ∑ k, rem k : L²)) →
    let L := fun a ↦ lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ^ 2
    Integrable L μ ∧ (∫ a, L a ∂μ) ≤
      (4 * M ^ 2) * (∫ a, sq a ∂μ) + 8 * ∑ k, ∫ a, err a k ∂μ := by
  intro H θ f s sq hsq hrem hrec L
  obtain ⟨hfs, hfc⟩ := weightedPhysicalGapLevel_test (δ := δ) (b := b) (A := A)
    hF hr hh hg hc hell hB hV w i hK hwid
  apply integral_weighted_gap_sq_le_of_fourier_rows hfs hfc hμ H F θ s M err hsq hrem
  filter_upwards [hrec] with a ha
  exact ⟨ha.1, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ha.2⟩

/-- The covariant velocity used by the physical principal rows is the
velocity in the Fourier commutator expansion, including half divergence. -/
theorem scalarTransport_slice_eq_physical_gap_velocity
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hB : ∀ l, ContDiff ℝ ∞ (B l)) (hw : ContDiff ℝ ∞ w) (a : ℝ) (y : Space) :
    scalarTransport (fun l ↦ B l ∘ levelPhysicalCoordinates) (w ∘ levelPhysicalCoordinates)
      (scalarSliceMap a y) = (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w) (a, y) := by
  rw [scalarTransport_apply (fun l ↦ ((hB l).comp levelPhysicalCoordinates.contDiff).differentiable
    (by simp) _) ((hw.comp levelPhysicalCoordinates.contDiff).differentiable (by simp) _)]
  have he : levelPhysicalCoordinates (scalarSliceMap a y) = (a, y) := by
    change levelPhysicalCoordinates (levelPhysicalCoordinates.symm (a, y)) = _
    exact levelPhysicalCoordinates.apply_symm_apply _
  have ht : fderiv ℝ (w ∘ levelPhysicalCoordinates) (scalarSliceMap a y) (1, 0) =
      physicalLevelTimeDerivative w (a, y) :=
    (congrFun (gapDerivative_comp_time hw) (scalarSliceMap a y)).trans
      (congrArg (physicalLevelTimeDerivative w) he)
  have hs' (f : ST → ℝ) (hf : ContDiff ℝ ∞ f) (l : Fin 3) :
      fderiv ℝ (f ∘ levelPhysicalCoordinates) (scalarSliceMap a y) (scalarSpatialDirection l) =
        fderiv ℝ f (a, y) (0, levelGapSpatialDirection l) := by
    have hh := congrFun (gapDerivative_comp_space hf l) (scalarSliceMap a y)
    exact hh.trans (congrArg (fun x ↦ fderiv ℝ f x (0, levelGapSpatialDirection l)) he)
  simp only [ht, hs' w hw, fun l ↦ hs' (B l) (hB l) l, Function.comp_apply, he, Pi.add_apply,
    physicalLevelSpatialTransport, physicalLevelTransportCorrection, physicalLevelSpatialDerivative,
    smul_eq_mul, add_zero, add_assoc]

private theorem lpNorm_sq_sub_le_two_sum {u v : Space → ℂ} (hu : MemLp u 2 volume) :
    lpNorm (u - v) 2 volume ^ 2 ≤ 2 * (lpNorm u 2 volume ^ 2 + lpNorm v 2 volume ^ 2) := by
  refine (pow_le_pow_left₀ lpNorm_nonneg (lpNorm_sub_le hu (g := v) (by norm_num)) 2).trans ?_
  nlinarith only [sq_nonneg (lpNorm u 2 volume - lpNorm v 2 volume)]

/-- Step 2 of the proof of Proposition 9.1: combine the *integrated* bounds for the actual two
neighboring commutators. The annular and remainder budgets may be supplied independently; no
slice-wise domination is used. -/
theorem lpNorm_sq_scheduled_gap_commutator_le_of_integrated_levels
    {r R c δ a₀ h Cw b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ)
    (Bud κ E : ℕ → ℝ) (hBud : ∀ n, 0 ≤ Bud n) (hκ : ∀ i, 0 ≤ κ i) (hE : ∀ n, 0 ≤ E n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let P := physicalLevelOperator B g V b
    let F := smoothLevel (100 * δ) (δ / 32) A t j
    let f := weightedPhysicalGapLevel r H g B V b K width A F w
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (P w) z
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    let S := {a | max j 1 ≤ N a}
    let μ := ((volume : Measure ℝ).restrict (Ioi a₀)).restrict S
    (∀ i, i + 1 = j ∨ i = j →
      (∫ a, lpNorm (fun x : Space ↦ (f i (a, x) : ℂ)) 2 volume ^ 2 ∂μ) ≤
        κ i * (∫ a, Bud (N a - 1) * density a ∂μ) + ∫ a, E (N a - 1) * density a ∂μ) →
    let G := (if j = 0 then 0 else f (j - 1)) - f j
    let GapCost n := 4 * (∑ i ∈ Finset.range (n + 2), κ i) * Bud n + 4 * E n
    (∀ n, 0 ≤ GapCost n) ∧
      lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a, GapCost (N a - 1) * density a ∂μ := by
  intro H N kernels P F f q Wplus Wminus X Y density S μ hlev G GapCost
  have hG₀ (n : ℕ) : 0 ≤ GapCost n :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hκ i)) (hBud n))
      (mul_nonneg (by norm_num) (hE n))
  refine ⟨hG₀, ?_⟩
  let left := if j = 0 then (0 : ST → ℝ) else f (j - 1)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) :=
    weightedPhysicalGapLevel_test (δ := δ) (b := b) (A := A) (contDiff_smoothLevel _ _ _ _ _)
      hr hh hg hc hell hB hV w i (hK i) (hwid i)
  have hl : ContDiff ℝ ∞ left ∧ HasCompactSupport left := by
    by_cases hj : j = 0
    · simp only [left, ite_eq_left hj]
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · simpa only [left, ite_eq_right hj] using hf (j - 1)
  have hμ : μ ≤ volume := (Measure.restrict_le_self).trans Measure.restrict_le_self
  have hInt {v : ST → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
      Integrable (fun a ↦ lpNorm (fun x : Space ↦ (v (a, x) : ℂ)) 2 volume ^ 2) μ := by
    have hm : MemLp (fun z : ST ↦ (v z : ℂ)) 2
        ((volume : Measure ℝ).prod (volume : Measure Space)) := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.continuous_ofReal.comp hv.continuous).memLp_of_hasCompactSupport
        (hvc.comp_left Complex.ofReal_zero)
    exact (integrable_lpNorm_two_sq_and_integral_eq hm).1.mono_measure hμ
  obtain ⟨hdi, heq⟩ := physical_level_gap_neighbor_fourier_sq_eq_active_tail
    (b := b) (t := t) (δ := δ) (K := K) (width := width)
    hr hh hg hc hell hK hwid hB hV hs hmono hA w j
  let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
  let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 * (P (Q i w) z - Q i (P w) z)
  have hsplit : physicalLevelWeightedTest F ((if j = 0 then 0 else gap (j - 1)) - gap j) = G := by
    funext z
    by_cases hj : j = 0
    · simp only [G, f, gap, Q, P, kernels, weightedPhysicalGapLevel, hj, ite_true,
        physicalLevelWeightedTest, Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.neg_apply, mul_neg]
    · simp only [G, f, gap, Q, P, kernels, weightedPhysicalGapLevel, hj, ite_false,
        physicalLevelWeightedTest, Pi.sub_apply, mul_sub]
  let f₀ := physicalLevelWeightedTest F ((if j = 0 then 0 else gap (j - 1)) - gap j)
  change Integrable (fun a ↦ lpNorm (fun x : Space ↦ (f₀ (a, x) : ℂ)) 2 volume ^ 2) μ at hdi
  change lpNorm (weightedLevelTestFourier f₀) 2 (sourceTailMeasure a₀) ^ 2 =
    ∫ a, lpNorm (fun x : Space ↦ (f₀ (a, x) : ℂ)) 2 volume ^ 2 ∂μ at heq
  rw [show f₀ = G from hsplit] at hdi heq
  rw [heq]
  have hρ (a : ℝ) : 0 ≤ density a := mul_nonneg
    (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi (D : ℕ → ℝ) : Integrable (fun a ↦ D (N a - 1) * density a) μ :=
    (integrable_scheduled_gap_source_density (K := K) (γ := 100 * δ) (C := Cw) (b := b)
      hs ht (fun i ↦ (hA i).le) hh hh₁ hδ ha₀ hB hg hV w kernels (fun n ↦ D (n - 1))).restrict.congr
        (.of_forall fun _ ↦ mul_assoc _ _ _)
  let U := ∫ a, Bud (N a - 1) * density a ∂μ
  let W := ∫ a, E (N a - 1) * density a ∂μ
  have hleft : (∫ a, lpNorm (fun x : Space ↦ (left (a, x) : ℂ)) 2 volume ^ 2 ∂μ) ≤
      (if j = 0 then 0 else κ (j - 1)) * U + W := by
    by_cases hj : j = 0
    · simpa only [left, ite_eq_left hj, Pi.zero_apply, Complex.ofReal_zero, lpNorm_fun_zero,
        zero_pow (by decide : 2 ≠ 0), integral_zero, zero_mul, zero_add] using
          (integral_nonneg fun a ↦ mul_nonneg (hE (N a - 1)) (hρ a) : 0 ≤ W)
    · simpa only [left, ite_eq_right hj] using hlev (j - 1) (Or.inl (by omega))
  have hright := hlev j (Or.inr rfl)
  let α := (if j = 0 then 0 else κ (j - 1)) + κ j
  calc
    _ ≤ ∫ a, 2 * (lpNorm (fun x : Space ↦ (left (a, x) : ℂ)) 2 volume ^ 2 +
          lpNorm (fun x : Space ↦ (f j (a, x) : ℂ)) 2 volume ^ 2) ∂μ := by
      refine integral_mono hdi (((hInt hl.1 hl.2).add (hInt (hf j).1 (hf j).2)).const_mul _) ?_
      intro a
      have hd : (fun x : Space ↦ (G (a, x) : ℂ)) =
          (fun x : Space ↦ (left (a, x) : ℂ)) - (fun x : Space ↦ (f j (a, x) : ℂ)) := by
        funext x
        change ((left (a, x) - f j (a, x) : ℝ) : ℂ) = _
        rw [Complex.ofReal_sub]
        rfl
      dsimp only
      rw [hd]
      exact lpNorm_sq_sub_le_two_sum (compact_gap_slice_norm hl.1 hl.2 a).1
    _ ≤ (2 * α) * U + 4 * W := by
      rw [integral_const_mul, integral_add (hInt hl.1 hl.2) (hInt (hf j).1 (hf j).2)]
      exact (mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by norm_num)).trans_eq (by
        dsimp only [α]; ring)
    _ = ∫ a, (2 * α) * (Bud (N a - 1) * density a) + 4 * (E (N a - 1) * density a) ∂μ := by
      rw [integral_add ((hi Bud).const_mul _) ((hi E).const_mul _), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := by
      refine integral_mono_ae (((hi Bud).const_mul _).add ((hi E).const_mul _)) (hi GapCost) ?_
      have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_level_gap_count hs)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).restrict (Ioi a₀)) hS] with a ha
      have hb := neighbor_level_constants_le_prefix hκ (show max j 1 ≤ N a from ha)
      have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
        (mul_nonneg (hBud (N a - 1)) (hρ a))
      refine (add_le_add hb' (le_refl (4 * (E (N a - 1) * density a)))).trans_eq ?_
      dsimp only [GapCost]
      ring

/-- Section 9.2, Lemma 9.4 and its sum over the two neighbors. This is the integrated rows
interface: the annular estimate is on the same physical slice pair and Weyl block as the Fourier
reconstruction. The remainder budget bounds the sum of four *time integrals*. -/
theorem lpNorm_sq_scheduled_gap_commutator_le_of_integrated_rows
    {r R c δ a₀ h Cw b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ)
    (p₁ p₂ : 𝓢(ST, ℂ)) (C : ℕ → ℝ → Blocks)
    (V₀ : ℝ → ℝ) (Smat : ℕ → ℝ → Mat) (y₀ : Space)
    (M Bud E : ℕ → ℝ) (hM : ∀ i, 0 ≤ M i) (hBud : ∀ n, 0 ≤ Bud n) (hE : ∀ n, 0 ≤ E n)
    (err : ℕ → ℝ → Fin 4 → ℝ) (herr₀ : ∀ i a k, 0 ≤ err i a k) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let P := physicalLevelOperator B g V b
    let F := smoothLevel (100 * δ) (δ / 32) A t j
    let f := weightedPhysicalGapLevel r H g B V b K width A F w
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (P w) z
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    let μ := ((volume : Measure ℝ).restrict (Ioi a₀)).restrict {a | max j 1 ≤ N a}
    let θ := fun i ↦ levelRamp (A i) (Real.sqrt (A i))
    let s := fun i a ↦ levelGapWeylBlock (C i a) (WithLp.toLp 2
      (spacetimeSchwartzSliceL2 p₁ a, spacetimeSchwartzSliceL2 p₂ a))
    let sq := fun i a ↦ θ i a ^ 2 * Real.exp (-F a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖s i a‖ ^ 2
    let χ := fun i ↦ levelGapRadialCutoff ((2 * Real.pi) * K i) ((2 * Real.pi) * width i)
    let cut := fun i a y ξ ↦ (χ i (levelGapAngularRadius (levelScheduleMetric g a y) (H a) ξ) : ℂ)
    let Z₁ := fun z : ST ↦ (H z.1)⁻¹ * (w : ST → ℝ) z
    let Z₂ := fun z : ST ↦ scalarTransport (fun l ↦ B l ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap z.1 z.2)
    let v := fun a ↦ (![fun ξ ↦ weightedLevelTestFourier (fun z ↦ (H a)⁻¹ * (w : ST → ℝ) z) (a, ξ),
      fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w + physicalLevelSpatialTransport B w)
        (a, ξ)] : Fin 2 → Space → ℂ)
    (∀ a y, p₁ (a, y) = (Z₁ (a, y) : ℂ)) →
    (∀ a y, p₂ (a, y) = (Z₂ (a, y) : ℂ)) →
    (∀ i a l k u,
      let W := levelGapPhysicalMatrixKernel
        (levelGapPhysicalProfile V₀ (Smat i) (χ i) 1 (fun z ↦ levelScheduleMetric g z.1 z.2)
          H (levelGapFastPhase h δ) a) y₀
      C i a l k u =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ l k) u) →
    (∀ i, i + 1 = j ∨ i = j → Integrable (sq i) μ ∧
      (∫ a, sq i a ∂μ) ≤ ∫ a, Bud (N a - 1) * density a ∂μ) →
    (∀ i, i + 1 = j ∨ i = j → (∀ k, Integrable (fun a ↦ err i a k) μ) ∧
      8 * (∑ k, ∫ a, err i a k ∂μ) ≤ ∫ a, E (N a - 1) * density a ∂μ) →
    (∀ i, i + 1 = j ∨ i = j → ∀ᵐ a ∂μ, i < N a →
      ∀ η : Fin 2 → L²,
        (∀ k, (η k : Space → ℂ) =ᵐ[volume] weylFourierOp (volume + Measure.dirac (0 : Space))
          (levelGapShiftAmplitude (cut i a) (cut i a y₀)) (v a k)) →
        ∃ (P₁ P₂ : L² →L[ℂ] L²) (rem : Fin 4 → L²),
          ‖P₁‖ ≤ M i ∧ ‖P₂‖ ≤ M i ∧ (∀ k, ‖rem k‖ ^ 2 ≤ err i a k) ∧
          (fun ξ ↦ weightedLevelTestFourier (f i) (a, ξ)) =ᵐ[volume]
            ((θ i a * Real.exp (-F a)) • (P₁ (η 0) - P₂ (η 1)) + ∑ k, rem k : L²)) →
    let G := (if j = 0 then 0 else f (j - 1)) - f j
    let GapCost n := 4 * (∑ i ∈ Finset.range (n + 2), 4 * M i ^ 2) * Bud n + 4 * E n
    (∀ n, 0 ≤ GapCost n) ∧ lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a₀) ^ 2 ≤
      ∫ a, GapCost (N a - 1) * density a ∂μ := by
  intro H N kernels P F f q Wplus Wminus X Y density μ θ s sq χ cut Z₁ Z₂ v hp₁ hp₂
    hC hann hrem hrec G GapCost
  apply lpNorm_sq_scheduled_gap_commutator_le_of_integrated_levels (b := b) (Cw := Cw)
    hr hh hh₁ hδ ha₀ hg hc hell hK hwid hB hV hs hmono hA ht w j Bud
    (fun i ↦ 4 * M i ^ 2) E hBud (fun i ↦ mul_nonneg (by norm_num) (sq_nonneg (M i))) hE
  intro i hi
  have hμ : μ ≤ volume := Measure.restrict_le_self.trans Measure.restrict_le_self
  have hslice := integral_weighted_physical_gap_sq_le_of_fourier_rows (δ := δ) (b := b) (A := A)
    (F := F) (contDiff_smoothLevel _ _ _ _ _) hr hh hg hc hell hB hV w i (hK i) (hwid i)
    hμ p₁ p₂ (C i) (M i) (err i) (hann i hi).1 (hrem i hi).1
  refine (hslice ?_).2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hann i hi).2 (mul_nonneg (by norm_num) (sq_nonneg (M i))))
    (hrem i hi).2)
  have ha : ∀ᵐ a ∂μ, a ∈ Ioi a₀ := ae_restrict_of_ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)
  filter_upwards [ha, hrec i hi] with a ha hrow
  have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ : H a ≤ 1 := (mul_le_of_le_one_right hh.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ)
      (ha₀.trans (le_of_lt (show a₀ < a from ha)))))).trans hh₁.le
  refine ⟨⟨hHp, hH₁⟩, ?_⟩
  by_cases hact : i < N a
  swap
  · have hiout : i ∉ sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hs a := by
      rw [sourceActiveLevels_eq_range hs hmono, Finset.mem_range]
      exact hact
    have hbefore : a ≤ A i - Real.sqrt (A i) :=
      le_of_not_gt fun hl ↦ hiout (mem_sourceActiveLevels.mpr hl.le)
    have hθ : θ i a = 0 := levelRamp_eq_zero (Real.sqrt_pos.mpr (hA i)) hbefore
    refine ⟨0, 0, 0, by simpa only [norm_zero] using hM i,
      by simpa only [norm_zero] using hM i, ?_, ?_⟩
    · intro k
      simpa only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0)] using herr₀ i a k
    · have hf₀ (x : Space) : f i (a, x) = 0 := by
        simp only [f, weightedPhysicalGapLevel, physicalLevelWeightedTest, ← show θ i a =
          levelRamp (A i) (Real.sqrt (A i)) a from rfl, hθ, zero_mul, mul_zero]
      have hslice₀ : (fun x : Space ↦ (f i (a, x) : ℂ)) = 0 := by
        funext x
        rw [hf₀, Complex.ofReal_zero, Pi.zero_apply]
      have hfour : (fun ξ ↦ weightedLevelTestFourier (f i) (a, ξ)) = (0 : Space → ℂ) := by
        funext ξ
        change 𝓕 (fun x : Space ↦ (f i (a, x) : ℂ)) ξ = 0
        rw [hslice₀]
        simp only [Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
      rw [hfour]
      have he : (θ i a * Real.exp (-F a)) •
          ((0 : L² →L[ℂ] L²) (T (s i a).fst) - (0 : L² →L[ℂ] L²) (T (s i a).snd)) +
            (∑ k : Fin 4, (0 : Fin 4 → L²) k) = (0 : L²) := by simp
      rw [he]
      exact (Lp.coeFn_zero ℂ 2 (volume : Measure Space)).symm
  have hv (p : 𝓢(ST, ℂ)) (Z : ST → ℝ) (hp : ∀ y, p (a, y) = (Z (a, y) : ℂ)) :
      ⇑(𝓕 (physicalGapSchwartzSlice p a) : 𝓢(Space, ℂ)) =
        fun ξ ↦ weightedLevelTestFourier Z (a, ξ) := by
    rw [SchwartzMap.fourier_coe, funext fun y ↦ (physicalGapSchwartzSlice_apply p a y).trans (hp y)]
    rfl
  have hv' (k : Fin 2) :
      ⇑((![𝓕 (physicalGapSchwartzSlice p₁ a), 𝓕 (physicalGapSchwartzSlice p₂ a)] :
        Fin 2 → 𝓢(Space, ℂ)) k) = v a k := by
    fin_cases k
    · exact hv p₁ Z₁ (hp₁ a)
    · exact hv p₂ _ fun y ↦ (hp₂ a y).trans (congrArg Complex.ofReal
        (scalarTransport_slice_eq_physical_gap_velocity hB w.property.1 a y))
  refine hrow hact (fun k ↦ T (physicalGapRow (s i a) k)) fun k ↦ ?_
  rw [← hv' k]
  exact fourier_physical_gap_hill_insertion_rows K width i V₀ (Smat i) H (levelGapFastPhase h δ)
    g a y₀ (C i a) p₁ p₂ (hC i a) k

/-- Active-level moment budgets can be used as integrable envelopes for
pointwise Weyl witnesses. The witnesses themselves need no time measurability. -/
theorem integrable_scheduled_gap_remainder_envelopes
    {μ : Measure ℝ} {N : ℝ → ℕ} (hN : Measurable N) {ρ : ℝ → ℝ}
    (hρ : ∀ a, 0 ≤ ρ a) (hI : ∀ L : ℕ → ℝ, Integrable (fun a ↦ L (N a) * ρ a) μ)
    (D : Fin 4 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n) (i : ℕ) :
    let err := fun a k ↦ if i < N a then D k i (N a) * ρ a else 0
    let E := fun n ↦ 8 * ∑ l ∈ Finset.range (n + 1), ∑ k, D k l (n + 1)
    (∀ n, 0 ≤ E n) ∧ (∀ k, Integrable (fun a ↦ err a k) μ) ∧
      8 * (∑ k, ∫ a, err a k ∂μ) ≤ ∫ a, E (N a - 1) * ρ a ∂μ := by
  intro err E
  have hE (n : ℕ) : 0 ≤ E n :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _)
  have hi (k : Fin 4) : Integrable (fun a ↦ err a k) μ := by
    have hm : MeasurableSet {a | i < N a} := measurableSet_lt measurable_const hN
    refine ((hI (D k i)).indicator hm).congr (.of_forall fun a ↦ ?_)
    by_cases ha : i < N a
    · rw [indicator_of_mem (show a ∈ {a | i < N a} from ha)]
      exact (ite_eq_left ha).symm
    · rw [indicator_of_notMem (show a ∉ {a | i < N a} from ha)]
      exact (ite_eq_right ha).symm
  refine ⟨hE, hi, ?_⟩
  rw [← integral_finsetSum _ (fun k _ ↦ hi k), ← integral_const_mul]
  refine integral_mono ((integrable_finsetSum _ fun k _ ↦ hi k).const_mul _)
    (hI (fun n ↦ E (n - 1))) fun a ↦ ?_
  dsimp only
  by_cases ha : i < N a
  · have hn : N a - 1 + 1 = N a := Nat.sub_add_cancel ((Nat.zero_le i).trans_lt ha)
    have hb : (∑ k, D k i (N a)) ≤ ∑ l ∈ Finset.range (N a), ∑ k, D k l (N a) :=
      Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _) (Finset.mem_range.mpr ha)
    simp only [err, ite_eq_left ha, ← Finset.sum_mul, E, hn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (hρ a)) (by norm_num)
  · simpa only [err, ite_eq_right ha, Finset.sum_const_zero, mul_zero] using
      mul_nonneg (hE (N a - 1)) (hρ a)

/-- The separated portion of a cutoff commutator with a quadratic
factor gains the active-count power from fifth and high shift moments.
This is the separated part only; it does not assert an insertion on the
interior annulus. -/
theorem memLp_level_gap_separated_commutator_of_stage_moments
    {H ρ R : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hR : 0 ≤ R)
    {G : Set Space} (hG : MeasurableSet G) {q f : Space → Space → ℂ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    {A B : Space → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z)
    (hq : ∀ z y, ‖q z y‖ ≤ A z) (hs : ∀ z y, q z y ≠ 0 → H * ‖y‖ ≤ R)
    (hf : ∀ z y, ‖f z y‖ ≤ B z * (1 + H * ‖y‖) ^ 2)
    (hflat : ∀ x ∉ G, ∃ c : ℂ,
      ∀ z y, ‖y - x‖ ≤ ρ / H → q z y = if z = 0 then c else 0)
    {u : Space → ℂ} (hum : Measurable u) (hu : MemLp u 2 volume) (n : ℕ) {DA DB : ℝ} :
    let σ := (volume : Measure Space) + Measure.dirac 0
    let A₅ := fun z ↦ A z * (1 + ‖z‖) ^ 5
    let B₅ := fun z ↦ B z * (1 + ‖z‖) ^ 5
    let Ahi := fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)
    let Bhi := fun z ↦ B z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)
    Integrable A₅ σ → Integrable B₅ σ → Integrable Ahi σ → Integrable Bhi σ →
    (∫ z, Ahi z ∂σ) ≤ DA * H⁻¹ ^ (2 * n + 25 + 5) →
    (∫ z, Bhi z ∂σ) ≤ DB * H⁻¹ ^ (2 * n + 25 + 5) →
    let s := fun p : Space × Space ↦ p.1 + p.2
    let v := levelMidpointShiftIntegral (σ.prod σ) s
      (fun p ↦ {y | y - (1 / 2 : ℝ) • s p ∉ G ∨
        y + (1 / 2 : ℝ) • s p ∉ G}.indicator (weylPairCommutatorAmplitude q f p)) u
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤
      (2 * (1 + R) ^ 2) * ((ρ / 3)⁻¹ ^ (2 * (2 * n + 25))) *
        (DA * (∫ z, B₅ z ∂σ) + (∫ z, A₅ z ∂σ) * DB) * H ^ (2 * n + 20) * lpNorm u 2 volume := by
  intro σ A₅ B₅ Ahi Bhi hAi hBi hAhi hBhi hDA hDB s v
  obtain ⟨hv, hb⟩ := memLp_level_gap_separated_commutator (μ := σ) (ν := σ)
    hH hH₁ hρ hR hG hqm hfm hAm hBm hA hB hq hs hf hflat hum hu hAi hBi
  have hρ' : 0 < ρ / 3 := div_pos hρ (by norm_num)
  have ha := level_gap_shift_active_count_fifth_moment_tail hA hH hρ' n hAi hAhi hDA
  have hb' := level_gap_shift_active_count_fifth_moment_tail hB hH hρ' n hBi hBhi hDB
  have ha₀ : 0 ≤ ∫ z, A₅ z ∂σ := integral_nonneg fun z ↦ mul_nonneg (hA z) (by positivity)
  have hb₀ : 0 ≤ ∫ z, B₅ z ∂σ := integral_nonneg fun z ↦ mul_nonneg (hB z) (by positivity)
  refine ⟨hv, hb.trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right ha hb₀) (mul_le_mul_of_nonneg_left hb' ha₀))
    (by positivity : 0 ≤ 2 * (1 + R) ^ 2)) lpNorm_nonneg).trans_eq ?_
  ring

end NLW
