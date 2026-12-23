module

public import NLW.Acoustic.BaseFamilyOuterGlobalPhase
public import NLW.Angular.LayerSphericalOutgoingPrimitive
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums of outgoing modes over the packet charts

Section 4.1, after (4.6): functions of the outgoing phases are defined on the sphere by summing over
the charts, with the angles translated by `M^t y / ε` as in (3.17). The angles of the lifted section
have period one, so the chart angle is `2 π θ + (Λ / (10 N)) y / ε`. The radius is capped, which
gives functions on the whole lifted section.

The packet data, and with them the radius `J`, are fixed. Smoothness, unit periods and the
derivative of the sum are proved. The bounds of (4.6), which are uniform in `J`, are not proved
here.
-/

public section

noncomputable section

open Set
open scoped ContDiff Topology BigOperators

namespace NLW

local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × (ℝ × ℝ) × ℝ

/-- The projection of a packet chart as a continuous linear map of the unit
sphere's ambient space. -/
def outerGlobalProjection (p : UnitSphere) (J : ℝ) : Space →L[ℝ] ℝ × ℝ :=
  J • (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).comp
      (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap).prod
    ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).comp
      (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap))

theorem outerGlobalProjection_apply (p : UnitSphere) (J : ℝ) (x : Space) :
    outerGlobalProjection p J x = frameProjection p (J • x) := by
  refine Prod.ext ?_ ?_ <;> simp [outerGlobalProjection, frameProjection]

/-- The linear form of an integer label. -/
def outerGlobalLabel (m : ℤ × ℤ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (m.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (m.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem outerGlobalLabel_apply (m : ℤ × ℤ) (θ : ℝ × ℝ) :
    outerGlobalLabel m θ = (m.1 : ℝ) * θ.1 + (m.2 : ℝ) * θ.2 := by
  simp [outerGlobalLabel]

/-- Chart functions which are smooth and `2 π`-periodic in the phase for all
radii below `1 + 3 η`. -/
@[expose] def OuterGlobalRegular (η : ℝ) (f : Chart → ℝ) : Prop :=
  (∀ κ < 1 + 3 * η, ∀ y φ, ContDiffAt ℝ ∞ f (κ, y, φ)) ∧
    ∀ κ < 1 + 3 * η, ∀ y, Function.Periodic (fun φ => f (κ, y, φ)) (2 * Real.pi)

/-- The length `η` of the extension is admissible if, for every smooth envelope with
values in `[0, 1]` and every mode, all points with radius below `1 + 3 η` lie in the
region of the outgoing primitive. -/
@[expose] def OuterGlobalCapAdmissible (N Λ : ℕ) (η : ℝ) : Prop :=
  ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
    ∀ i : AngularIndex N, ∀ κ < 1 + 3 * η, ∀ y φ,
      (κ, y, φ) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)

/-- For `N ≥ 2457600` and `Λ > 0` there is an admissible length `η > 0` of the extension beyond the
transition. It depends on `N` and `Λ` and is the same for all envelopes (Section 4.1, the sentence
after (4.6)). -/
theorem exists_outerGlobalCapAdmissible {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ η > (0 : ℝ), OuterGlobalCapAdmissible N Λ η := by
  obtain ⟨δ, hδ, h⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  exact ⟨δ / 3, by positivity, fun lam hlam hr i κ hκ y φ =>
    h lam hlam hr i κ (by linarith only [hκ]) y φ⟩

section Data

variable {N Λ : ℕ} {η : ℝ}

theorem OuterGlobalCapAdmissible.discriminant_pos (h : OuterGlobalCapAdmissible N Λ η)
    (i : AngularIndex N) {κ : ℝ} (hκ : κ < 1 + 3 * η) :
    0 < outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) κ :=
  (interior_subset (h (fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
    i κ hκ 0 0)).1

theorem outerGlobal_frequencies_pos (hN : 1 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) :
    0 < angularTemporal N i ∧ 0 < planarNormSq (angularWaveVector N Λ i) := by
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have hs := (div_pos (pow_pos (Nat.cast_pos.mpr hΛ : (0 : ℝ) < Λ) 2)
    (by norm_num : (0 : ℝ) < 32)).trans_le (angular_radial_bounds hN (Λ : ℝ) i).1
  exact ⟨hn, (div_pos_iff_of_pos_right (mul_pos (by norm_num) hn)).mp hs⟩

theorem OuterGlobalCapAdmissible.contDiffAt_root (h : OuterGlobalCapAdmissible N Λ η)
    (hN : 1 ≤ N) (i : AngularIndex N) {κ : ℝ} (hκ : κ < 1 + 3 * η) :
    ContDiffAt ℝ ∞ (outgoingAngularRoot N Λ i) κ :=
  contDiffAt_outgoing_root (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
    (h.discriminant_pos i hκ)

/-- The radial part of the phase at the capped radius. -/
def outerGlobalRadialPhase (N Λ : ℕ) (η : ℝ) (hη : 0 < η) (i : AngularIndex N) (κ : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..outerGlobalCap η hη κ, outgoingAngularRoot N Λ i t

theorem hasDerivAt_outerGlobalRadialPhase (hη : 0 < η) (i : AngularIndex N) (κ : ℝ) :
    HasDerivAt (outerGlobalRadialPhase N Λ η hη i)
      (outgoingAngularRoot N Λ i (outerGlobalCap η hη κ) * deriv (outerGlobalCap η hη) κ) κ := by
  have h := hasDerivAt_outgoingAngularPhase N Λ 1 (outerGlobalCap η hη κ) i 0
  have h' : HasDerivAt (fun u => ∫ t in (1 : ℝ)..u, outgoingAngularRoot N Λ i t)
      (outgoingAngularRoot N Λ i (outerGlobalCap η hη κ)) (outerGlobalCap η hη κ) := by
    have := h.const_sub (angularPhase (angularLabel N i) (angularOffset N i) 0)
    simpa only [outgoingAngularPhase, div_one, sub_sub_cancel, neg_neg] using this
  exact h'.comp κ (((contDiff_outerGlobalCap hη).differentiable (by simp) κ).hasDerivAt)

theorem outerGlobalCap_lt (hη : 0 < η) (κ : ℝ) : outerGlobalCap η hη κ < 1 + 3 * η :=
  (outerGlobalCap_mem_Icc hη κ).2.trans_lt (by linarith only [hη])

theorem contDiff_outerGlobalRadialPhase (hη : 0 < η) (h : OuterGlobalCapAdmissible N Λ η)
    (hN : 1 ≤ N) (i : AngularIndex N) :
    ContDiff ℝ ∞ (outerGlobalRadialPhase N Λ η hη i) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun κ => (hasDerivAt_outerGlobalRadialPhase hη i κ).differentiableAt, ?_⟩
  rw [show deriv (outerGlobalRadialPhase N Λ η hη i) = fun κ =>
      outgoingAngularRoot N Λ i (outerGlobalCap η hη κ) * deriv (outerGlobalCap η hη) κ from
    funext fun κ => (hasDerivAt_outerGlobalRadialPhase hη i κ).deriv]
  refine ContDiff.mul ?_ (contDiff_infty_iff_deriv.mp (contDiff_outerGlobalCap hη)).2
  exact contDiff_iff_contDiffAt.mpr fun κ =>
    (h.contDiffAt_root hN i (outerGlobalCap_lt hη κ)).comp κ
      (contDiff_outerGlobalCap hη).contDiffAt

/-- For fixed `N`, `Λ` and an admissible `η`, one constant bounds the derivatives of
the radial phases of all modes at all radii. -/
theorem exists_bound_deriv_outerGlobalRadialPhase (hη : 0 < η)
    (h : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N) :
    ∃ K ≥ (0 : ℝ), ∀ (i : AngularIndex N) (κ : ℝ),
      ‖deriv (outerGlobalRadialPhase N Λ η hη i) κ‖ ≤ K := by
  choose B hB using fun i : AngularIndex N =>
    (isCompact_Icc (a := -(1 / 2) - 2 * η) (b := 1 + 2 * η)).exists_bound_of_continuousOn
      (f := outgoingAngularRoot N Λ i) (fun κ hκ =>
        (h.contDiffAt_root hN i (hκ.2.trans_lt (by linarith only [hη]))).continuousAt.continuousWithinAt)
  refine ⟨∑ i, max 0 (B i), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun i κ => ?_⟩
  rw [(hasDerivAt_outerGlobalRadialPhase hη i κ).deriv, norm_mul]
  have h1 := hB i _ (outerGlobalCap_mem_Icc hη κ)
  have h2 := deriv_outerGlobalCap_mem_Icc hη κ
  have h3 : ‖deriv (outerGlobalCap η hη) κ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h2.1]; exact h2.2
  calc
    _ ≤ B i * 1 := mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ ≤ max 0 (B i) := by rw [mul_one]; exact le_max_right _ _
    _ ≤ _ := Finset.single_le_sum (f := fun i => max 0 (B i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)

end Data

section Sum

variable {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)

/-- A chart function times the chord cutoff of the chart. -/
@[expose] def outerGlobalChartMode (k : Fin P.count) (f : Chart → ℝ) (z : ℝ × Space × ℝ) : ℝ :=
  radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) *
    f (z.1, outerGlobalProjection (P.centers k) J z.2.1, z.2.2)

/-- The phase of a mode in a chart, with the translation of the angles. -/
@[expose] def outerGlobalModePoint (ε η : ℝ) (hη : 0 < η) (k : Fin P.count) (i : AngularIndex N) :
    Phys → ℝ × Space × ℝ :=
  outerGlobalPhasePoint ε (outerGlobalCap η hη) (outerGlobalRadialPhase N Λ η hη i)
    ((2 * Real.pi) • outerGlobalLabel (angularLabel N i))
    (((Λ : ℝ) / (10 * (N : ℝ))) •
      (outerGlobalLabel (angularLabel N i)).comp (outerGlobalProjection (P.centers k) J))
    (angularOffset N i)

/-- The mode point carries the outgoing phase at the translated chart angle. -/
theorem outerGlobalModePoint_eq (ε : ℝ) {η : ℝ} (hη : 0 < η) (k : Fin P.count)
    (i : AngularIndex N) (x : Phys) :
    outerGlobalModePoint P ε η hη k i x = (outerGlobalCap η hη x.1, x.2.2,
      outgoingAngularPhase N Λ ε i (outerGlobalCap η hη x.1)
        ((2 * Real.pi) • x.2.1 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) •
          frameProjection (P.centers k) (J • x.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (2 * Real.pi) * outerGlobalLabel (angularLabel N i) x.2.1 +
      ε⁻¹ * (((Λ : ℝ) / (10 * (N : ℝ))) * outerGlobalLabel (angularLabel N i)
        (outerGlobalProjection (P.centers k) J x.2.2) - outerGlobalRadialPhase N Λ η hη i x.1) +
      angularOffset N i = _
  simp only [outgoingAngularPhase, angularPhase,
    ← outerGlobalProjection_apply, outerGlobalRadialPhase, outerGlobalLabel_apply, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  ring

/-- The sum of chart functions of the outgoing phases over modes and charts. -/
@[expose] def outerGlobalModeSum (ε η : ℝ) (hη : 0 < η)
    (f : Fin P.count → AngularIndex N → Chart → ℝ) (x : Phys) : ℝ :=
  ∑ k, ∑ i, outerGlobalChartMode P k (f k i) (outerGlobalModePoint P ε η hη k i x)

variable {η : ℝ}

theorem contDiffAt_outerGlobalChartMode (k : Fin P.count) {f : Chart → ℝ}
    (hf : OuterGlobalRegular η f) {κ : ℝ} (hκ : κ < 1 + 3 * η) (x : Space) (φ : ℝ) :
    ContDiffAt ℝ ∞ (outerGlobalChartMode P k f) (κ, x, φ) := by
  unfold outerGlobalChartMode
  refine ContDiffAt.mul ?_ ?_
  · exact ((contDiff_radialCutoff P.taper_pos P.taper_lt).comp
      (contDiff_snd.fst.sub contDiff_const)).contDiffAt
  · have hg : ContDiff ℝ ∞ (fun z : ℝ × Space × ℝ =>
        (z.1, outerGlobalProjection (P.centers k) J z.2.1, z.2.2)) :=
      contDiff_fst.prodMk (((outerGlobalProjection (P.centers k) J).contDiff.comp
        contDiff_snd.fst).prodMk contDiff_snd.snd)
    exact (hf.1 κ hκ _ φ).comp (κ, x, φ) hg.contDiffAt

variable (hη : 0 < η) (hadm : OuterGlobalCapAdmissible N Λ η) (hN : 1 ≤ N)
  {f : Fin P.count → AngularIndex N → Chart → ℝ} (hf : ∀ k i, OuterGlobalRegular η (f k i))

include hadm hN in
theorem contDiff_outerGlobalModePoint (ε : ℝ) (k : Fin P.count) (i : AngularIndex N) :
    ContDiff ℝ ∞ (outerGlobalModePoint P ε η hη k i) :=
  contDiff_outerGlobalPhasePoint (contDiff_outerGlobalCap hη)
    (contDiff_outerGlobalRadialPhase hη hadm hN i)

include hf in
theorem contDiffAt_outerGlobalChartMode_point (ε : ℝ) (k : Fin P.count) (i : AngularIndex N)
    (x : Phys) : ContDiffAt ℝ ∞ (outerGlobalChartMode P k (f k i))
      (outerGlobalModePoint P ε η hη k i x) :=
  contDiffAt_outerGlobalChartMode P k (hf k i) (outerGlobalCap_lt hη x.1) _ _

include hadm hN hf in
/-- The sum over charts and modes is smooth on the whole lifted section. -/
theorem contDiff_outerGlobalModeSum (ε : ℝ) : ContDiff ℝ ∞ (outerGlobalModeSum P ε η hη f) := by
  unfold outerGlobalModeSum
  refine ContDiff.sum fun k _ => ContDiff.sum fun i _ => ?_
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (contDiffAt_outerGlobalChartMode_point P hη hf ε k i x).comp x
      (contDiff_outerGlobalModePoint P hη hadm hN ε k i).contDiffAt

include hadm hN hf in
/-- The derivative of the sum is the sum of the derivatives of the modes. -/
theorem fderiv_outerGlobalModeSum (ε : ℝ) (x v : Phys) :
    fderiv ℝ (outerGlobalModeSum P ε η hη f) x v = ∑ k, ∑ i,
      fderiv ℝ (fun z => outerGlobalChartMode P k (f k i) (outerGlobalModePoint P ε η hη k i z))
        x v := by
  have hd (k : Fin P.count) (i : AngularIndex N) : DifferentiableAt ℝ
      (fun z => outerGlobalChartMode P k (f k i) (outerGlobalModePoint P ε η hη k i z)) x :=
    ((contDiffAt_outerGlobalChartMode_point P hη hf ε k i x).comp x
      (contDiff_outerGlobalModePoint P hη hadm hN ε k i).contDiffAt).differentiableAt (by simp)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd k i).hasFDerivAt
  change fderiv ℝ (fun x => ∑ k, ∑ i, _) x v = _
  rw [h.fderiv]
  change ContinuousLinearMap.apply ℝ ℝ v (∑ k, ∑ i, _) = _
  simp only [map_sum]
  rfl

include hf in
/-- The sum inherits the unit periods of the lifted angles. -/
theorem acousticPhysicalPeriodic_outerGlobalModeSum (ε : ℝ) :
    AcousticPhysicalPeriodic (outerGlobalModeSum P ε η hη f) := by
  intro j x
  unfold outerGlobalModeSum
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ : ∃ m : ℤ, outerGlobalModePoint P ε η hη k i (x + acousticPhysicalAnglePeriod j) =
      outerGlobalModePoint P ε η hη k i x + (0, 0, (m : ℝ) * (2 * Real.pi)) := by
    have e0 : acousticPhysicalAnglePeriod 0 = ((0, (1, 0), 0) : Phys) := rfl
    have e1 : acousticPhysicalAnglePeriod 1 = ((0, (0, 1), 0) : Phys) := rfl
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine ⟨(angularLabel N i).1, ?_⟩
      simp only [outerGlobalModePoint_eq, e0, outgoingAngularPhase, angularPhase]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp
      ring
    · refine ⟨(angularLabel N i).2, ?_⟩
      simp only [outerGlobalModePoint_eq, e1, outgoingAngularPhase, angularPhase]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp
      ring
  rw [hm]
  set z := outerGlobalModePoint P ε η hη k i x with hz
  have hz1 : z.1 < 1 + 3 * η := outerGlobalCap_lt hη x.1
  have h := ((hf k i).2 z.1 hz1 (outerGlobalProjection (P.centers k) J z.2.1)).int_mul m z.2.2
  simp only [outerGlobalChartMode, Prod.fst_add, Prod.snd_add, add_zero]
  exact congrArg _ h

end Sum

end NLW
