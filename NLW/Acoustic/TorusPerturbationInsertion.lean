module

public import NLW.Acoustic.TransverseTubeResidual
public import NLW.Statement
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inserting actual-time acoustic coefficient changes into the time torus -/

public section

open Filter Function Set
open scoped ContDiff NNReal Topology

namespace NLW

local notation "Angle" => AddCircle (2 * Real.pi)
local notation "Torus" => (Angle × Angle)

private def rectangle (T r : ℝ) : Set (ℝ × ℝ) := {z | |z.1| < 2 * T ∧ |z.2| < r}

private theorem isOpen_rectangle (T r : ℝ) : IsOpen (rectangle T r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

private noncomputable def tubeInverse (v e : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (planarDet v e)⁻¹ • torusTubeLift (e.2, -v.2) (-e.1, v.1)

private theorem tube_inverse_left {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) (z : ℝ × ℝ) :
    tubeInverse v e (torusTubeLift v e z) = z := by
  change (planarDet v e)⁻¹ •
    torusTubeLift (e.2, -v.2) (-e.1, v.1) (torusTubeLift v e z) = z
  simp only [torus_tube_lift_apply]
  apply Prod.ext
  · change (planarDet v e)⁻¹ * ((z.1 * v.1 + z.2 * e.1) * e.2 +
      (z.1 * v.2 + z.2 * e.2) * -e.1) = z.1
    rw [show (z.1 * v.1 + z.2 * e.1) * e.2 + (z.1 * v.2 + z.2 * e.2) * -e.1 =
      planarDet v e * z.1 by unfold planarDet; ring, ← mul_assoc, inv_mul_cancel₀ he, one_mul]
  · change (planarDet v e)⁻¹ * ((z.1 * v.1 + z.2 * e.1) * -v.2 +
      (z.1 * v.2 + z.2 * e.2) * v.1) = z.2
    rw [show (z.1 * v.1 + z.2 * e.1) * -v.2 + (z.1 * v.2 + z.2 * e.2) * v.1 =
      planarDet v e * z.2 by unfold planarDet; ring, ← mul_assoc, inv_mul_cancel₀ he, one_mul]

private theorem tube_inverse_right {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) (z : ℝ × ℝ) :
    torusTubeLift v e (tubeInverse v e z) = z := by
  change torusTubeLift v e ((planarDet v e)⁻¹ •
    torusTubeLift (e.2, -v.2) (-e.1, v.1) z) = z
  rw [map_smul]
  simp only [torus_tube_lift_apply]
  apply Prod.ext
  · change (planarDet v e)⁻¹ * ((z.1 * e.2 + z.2 * -e.1) * v.1 +
      (z.1 * -v.2 + z.2 * v.1) * e.1) = z.1
    rw [show (z.1 * e.2 + z.2 * -e.1) * v.1 + (z.1 * -v.2 + z.2 * v.1) * e.1 =
      planarDet v e * z.1 by unfold planarDet; ring, ← mul_assoc, inv_mul_cancel₀ he, one_mul]
  · change (planarDet v e)⁻¹ * ((z.1 * e.2 + z.2 * -e.1) * v.2 +
      (z.1 * -v.2 + z.2 * v.1) * e.2) = z.2
    rw [show (z.1 * e.2 + z.2 * -e.1) * v.2 + (z.1 * -v.2 + z.2 * v.1) * e.2 =
      planarDet v e * z.2 by unfold planarDet; ring, ← mul_assoc, inv_mul_cancel₀ he, one_mul]

private theorem continuous_torus_tube (v e : ℝ × ℝ) : Continuous (torusTube v e) :=
  (QuotientAddGroup.continuous_mk.comp (continuous_fst.comp (torusTubeLift v e).continuous)).prodMk
    (QuotientAddGroup.continuous_mk.comp (continuous_snd.comp (torusTubeLift v e).continuous))

private theorem isOpenMap_torus_tube {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) :
    IsOpenMap (torusTube v e) := by
  have h := (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (2 * Real.pi))).prodMap
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (2 * Real.pi)))
  apply h.comp
  intro U hU
  have hpre : torusTubeLift v e '' U = tubeInverse v e ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_preimage, tube_inverse_left he] using hw
    · intro hz
      exact ⟨tubeInverse v e z, hz, tube_inverse_right he z⟩
  rw [hpre]
  exact hU.preimage (tubeInverse v e).continuous

private theorem torus_tube_add (v e z w : ℝ × ℝ) :
    torusTube v e (z + w) = torusTube v e z + torusTube v e w := by
  unfold torusTube
  rw [map_add]
  rfl

private noncomputable def tubeExtend {X : Type*} (v e : ℝ × ℝ) (U : Set (ℝ × ℝ))
    (g : (ℝ × ℝ) × X → ℝ) (θ : Torus) (x : X) : ℝ := by
  classical
  exact if h : θ ∈ torusTube v e '' U then g (Classical.choose h, x) else 0

private theorem tube_extend_apply {X : Type*} {v e : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hi : InjOn (torusTube v e) U) (g : (ℝ × ℝ) × X → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ U) (x : X) :
    tubeExtend v e U g (torusTube v e z) x = g (z, x) := by
  have h : torusTube v e z ∈ torusTube v e '' U := mem_image_of_mem _ hz
  have hchoose := Classical.choose_spec h
  rw [tubeExtend, dite_eq_left h, hi hchoose.1 hz hchoose.2]

private theorem tube_extend_zero {X : Type*} {v e : ℝ × ℝ} {U K : Set (ℝ × ℝ)}
    {g : (ℝ × ℝ) × X → ℝ} (hg : ∀ z ∉ K, ∀ x, g (z, x) = 0)
    {θ : Torus} (hθ : θ ∉ torusTube v e '' K) (x : X) :
    tubeExtend v e U g θ x = 0 := by
  by_cases h : θ ∈ torusTube v e '' U
  · rw [tubeExtend, dite_eq_left h]
    exact hg _ (fun hz ↦ hθ ⟨_, hz, (Classical.choose_spec h).2⟩) _
  · rw [tubeExtend, dite_eq_right h]


private theorem tube_extend_eventually_chart {X Y : Type*} [TopologicalSpace Y]
    {v e z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hi : InjOn (torusTube v e) U) (hz : z ∈ U) {y : Y} {φ : Y → ℝ × ℝ}
    (hφ : ContinuousAt φ y) (hy : φ y = 0) (g : (ℝ × ℝ) × X → ℝ) (s : Y → X) :
    (fun w ↦ tubeExtend v e U g (torusTube v e z + torusTube v e (φ w)) (s w)) =ᶠ[𝓝 y]
      fun w ↦ g (z + φ w, s w) := by
  have hz' : z + φ y ∈ U := by simpa only [hy, add_zero] using hz
  have hmem : ∀ᶠ w in 𝓝 y, z + φ w ∈ U :=
    (continuousAt_const.add hφ).eventually (ho.mem_nhds hz')
  filter_upwards [hmem] with w hw
  rw [← torus_tube_add, tube_extend_apply hi g hw]

private theorem tube_extend_eventually_zero {X Y : Type*} [TopologicalSpace Y]
    {v e : ℝ × ℝ} {U K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {g : (ℝ × ℝ) × X → ℝ} (hg : ∀ z ∉ K, ∀ x, g (z, x) = 0)
    {θ : Torus} (hθ : θ ∉ torusTube v e '' K) {y : Y} {φ : Y → ℝ × ℝ}
    (hφ : ContinuousAt φ y) (hy : φ y = 0) (s : Y → X) :
    (fun w ↦ tubeExtend v e U g (θ + torusTube v e (φ w)) (s w)) =ᶠ[𝓝 y] 0 := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hzero : torusTube v e 0 = 0 := by simp [torusTube]
  have hclosed := (hK.image (continuous_torus_tube v e)).isClosed
  have hy' : θ + torusTube v e (φ y) ∈ (torusTube v e '' K)ᶜ := by
    simpa only [hy, hzero, add_zero, mem_compl_iff] using hθ
  have hmem : ∀ᶠ w in 𝓝 y, θ + torusTube v e (φ w) ∈ (torusTube v e '' K)ᶜ :=
    (continuousAt_const.add ((continuous_torus_tube v e).continuousAt.comp hφ)).eventually
      (hclosed.isOpen_compl.mem_nhds hy')
  filter_upwards [hmem] with w hw
  exact tube_extend_zero hg hw (s w)

section Cutoffs

private noncomputable def insertionBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

/-- Time cutoff at scale T, with value one on the central time segment. -/
noncomputable def torusInsertionLongitudinal (T a : ℝ) : ℝ :=
  insertionBump (T⁻¹ * a)

/-- Transverse cutoff at scale r, with value one on the central half-width. -/
noncomputable def torusInsertionTransverse (r η : ℝ) : ℝ :=
  insertionBump ((2 / r) * η)

private theorem insertion_bump_one {x : ℝ} (hx : |x| ≤ 1) : insertionBump x = 1 :=
  insertionBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq,
    insertionBump] using hx)

private theorem insertion_bump_zero {x : ℝ} (hx : 3 / 2 ≤ |x|) : insertionBump x = 0 := by
  apply notMem_support.mp
  rw [insertionBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
  exact not_lt_of_ge hx

private theorem cutoffs_one {T r a η : ℝ} (hT : 0 < T) (hr : 0 < r)
    (ha : |a| ≤ T) (hη : |η| ≤ r / 2) :
    torusInsertionLongitudinal T a = 1 ∧ torusInsertionTransverse r η = 1 := by
  constructor
  · unfold torusInsertionLongitudinal
    apply insertion_bump_one
    rw [abs_mul, abs_of_pos (inv_pos.mpr hT), ← div_eq_inv_mul]
    exact (div_le_iff₀ hT).mpr (by simpa using ha)
  · unfold torusInsertionTransverse
    apply insertion_bump_one
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / r), div_mul_eq_mul_div]
    exact (div_le_iff₀ hr).mpr (by linarith)

private noncomputable def cutoffRectangle (T r : ℝ) : Set (ℝ × ℝ) :=
  Metric.closedBall (0 : ℝ) (3 * T / 2) ×ˢ Metric.closedBall (0 : ℝ) (3 * r / 4)

private theorem cutoff_rectangle_subset {T r : ℝ} (hT : 0 < T) (hr : 0 < r) :
    cutoffRectangle T r ⊆ rectangle T r := by
  rintro ⟨a, η⟩ ⟨ha, hη⟩
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ha hη
  exact ⟨by linarith, by linarith⟩

private theorem localized_zero {X : Type*} (d : ℝ × X → ℝ) {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r) {z : ℝ × ℝ} (hz : z ∉ cutoffRectangle T r) (x : X) :
    torusInsertionTransverse r z.2 * (torusInsertionLongitudinal T z.1 * d (z.1, x)) = 0 := by
  by_cases h : |z.1| ≤ 3 * T / 2
  · have hη : 3 * r / 4 < |z.2| := by
      apply lt_of_not_ge
      intro h'
      exact hz ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using h,
        by simpa [Metric.mem_closedBall, Real.dist_eq] using h'⟩
    have hw : torusInsertionTransverse r z.2 = 0 := by
      unfold torusInsertionTransverse
      apply insertion_bump_zero
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / r), div_mul_eq_mul_div,
        le_div_iff₀ hr]
      linarith
    rw [hw, zero_mul]
  · have hw : torusInsertionLongitudinal T z.1 = 0 := by
      unfold torusInsertionLongitudinal
      apply insertion_bump_zero
      rw [abs_mul, abs_of_pos (inv_pos.mpr hT), ← div_eq_inv_mul, le_div_iff₀ hT]
      linarith [lt_of_not_ge h]
    rw [hw, zero_mul, mul_zero]

end Cutoffs


section Insertion

variable {X : Type*}

/-- Insert a real-line coefficient change in the angular tube, leaving the physical
space argument untouched. The field is extended by zero outside the angular image. -/
noncomputable def torusCoefficientInsertion (v e : ℝ × ℝ) (T r : ℝ)
    (d : ℝ × X → ℝ) (θ : Torus) (x : X) : ℝ :=
  tubeExtend v e (rectangle T r)
    (fun (z : (ℝ × ℝ) × X) ↦
      torusInsertionTransverse r z.1.2 * (torusInsertionLongitudinal T z.1.1 * d (z.1.1, z.2))) θ x

/-- In tube coordinates the inserted field is precisely the product of the
real-line change and the two cutoffs. -/
theorem torus_coefficient_insertion_apply {v e : ℝ × ℝ} {T r a η : ℝ}
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (ha : |a| < 2 * T) (hη : |η| < r) (d : ℝ × X → ℝ) (x : X) :
    torusCoefficientInsertion v e T r d (torusTube v e (a, η)) x =
      torusInsertionTransverse r η * (torusInsertionLongitudinal T a * d (a, x)) :=
  tube_extend_apply hi _ ⟨ha, hη⟩ x

/-- The inserted change agrees with the physical change throughout the closed core. -/
theorem torus_coefficient_insertion_eq_on_core {v e : ℝ × ℝ} {T r a η : ℝ}
    (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (ha : |a| ≤ T) (hη : |η| ≤ r / 2) (d : ℝ × X → ℝ) (x : X) :
    torusCoefficientInsertion v e T r d (torusTube v e (a, η)) x = d (a, x) := by
  obtain ⟨h₁, h₂⟩ := cutoffs_one hT hr ha hη
  rw [torus_coefficient_insertion_apply hi (by linarith : |a| < 2 * T)
    (by linarith : |η| < r), h₁, h₂, one_mul, one_mul]

/-- The zero extension vanishes off the image of the smaller closed rectangle. -/
theorem torus_coefficient_insertion_eq_zero {v e : ℝ × ℝ} {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r) (d : ℝ × X → ℝ) {θ : Torus}
    (hθ : θ ∉ torusTube v e '' (Metric.closedBall (0 : ℝ) (3 * T / 2) ×ˢ
      Metric.closedBall (0 : ℝ) (3 * r / 4))) (x : X) :
    torusCoefficientInsertion v e T r d θ x = 0 :=
  tube_extend_zero (fun _ hz x ↦ localized_zero d hT hr hz x) hθ x

/-- Insertion preserves every spatial zero of the original change that is
common to all times. -/
theorem torus_coefficient_insertion_eq_zero_of_spatial_zero {v e : ℝ × ℝ} {T r : ℝ}
    {d : ℝ × X → ℝ} {x : X} (hx : ∀ a : ℝ, d (a, x) = 0) (θ : Torus) :
    torusCoefficientInsertion v e T r d θ x = 0 := by
  unfold torusCoefficientInsertion tubeExtend
  split
  · simp only [hx, mul_zero]
  · rfl

/-- Adding the inserted change to any original pulled-back coefficient leaves
its central-minus-transverse difference exactly unchanged on the core. -/
theorem torus_coefficient_insertion_sub_eq {v e : ℝ × ℝ} {T r a η : ℝ}
    (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (ha : |a| ≤ T) (hη : |η| ≤ r / 2)
    (c₀ : (ℝ × X) × ℝ → ℝ) (d : ℝ × X → ℝ) (x : X) :
    (c₀ ((a, x), 0) + torusCoefficientInsertion v e T r d (torusTube v e (a, 0)) x) -
      (c₀ ((a, x), η) + torusCoefficientInsertion v e T r d (torusTube v e (a, η)) x) =
      c₀ ((a, x), 0) - c₀ ((a, x), η) := by
  rw [torus_coefficient_insertion_eq_on_core hT hr hi ha (by simpa using (half_pos hr).le)
    d x, torus_coefficient_insertion_eq_on_core hT hr hi ha hη d x]
  ring

/-- On the open tube the first longitudinal derivative of the cut-off change is
the derivative of the periodic change along the angular time translation. -/
theorem deriv_torus_coefficient_insertion_translate {v e : ℝ × ℝ} {T r a η : ℝ}
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (ha : |a| < 2 * T) (hη : |η| < r) (d : ℝ × X → ℝ) (x : X) :
    deriv (fun b ↦ torusInsertionTransverse r η * (torusInsertionLongitudinal T b * d (b, x))) a =
      deriv (fun t : ℝ ↦ torusCoefficientInsertion v e T r d
        (torusTube v e (a, η) + ((↑(t * v.1) : Angle), (↑(t * v.2) : Angle))) x) 0 := by
  rw [← deriv_torus_tube_eq_deriv_translate (fun θ ↦ torusCoefficientInsertion v e T r d θ x)]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ha] with b hb
  exact (torus_coefficient_insertion_apply hi hb hη d x).symm

private theorem insertion_eventually_chart {Y : Type*} [TopologicalSpace Y]
    {v e z : ℝ × ℝ} {T r : ℝ}
    (hi : InjOn (torusTube v e) (rectangle T r)) (hz : z ∈ rectangle T r)
    {y : Y} {φ : Y → ℝ × ℝ} (hφ : ContinuousAt φ y) (hy : φ y = 0)
    (d : ℝ × X → ℝ) (s : Y → X) :
    (fun w ↦ torusCoefficientInsertion v e T r d
      (torusTube v e z + torusTube v e (φ w)) (s w)) =ᶠ[𝓝 y]
    fun w ↦ torusInsertionTransverse r (z.2 + (φ w).2) *
      (torusInsertionLongitudinal T (z.1 + (φ w).1) * d (z.1 + (φ w).1, s w)) :=
  tube_extend_eventually_chart (isOpen_rectangle _ _) hi hz hφ hy _ s

private theorem insertion_eventually_zero {Y : Type*} [TopologicalSpace Y]
    {v e : ℝ × ℝ} {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {θ : Torus} (hθ : θ ∉ torusTube v e '' cutoffRectangle T r)
    {y : Y} {φ : Y → ℝ × ℝ} (hφ : ContinuousAt φ y) (hy : φ y = 0)
    (d : ℝ × X → ℝ) (s : Y → X) :
    (fun w ↦ torusCoefficientInsertion v e T r d (θ + torusTube v e (φ w)) (s w)) =ᶠ[𝓝 y] 0 :=
  tube_extend_eventually_zero ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (fun _ hz x ↦ localized_zero d hT hr hz x) hθ hφ hy s

end Insertion


section Jets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem contDiff_longitudinal (T : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (torusInsertionLongitudinal T) :=
  show ContDiff ℝ n ((insertionBump : ℝ → ℝ) ∘ _) from
    insertionBump.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_transverse (r : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (torusInsertionTransverse r) :=
  show ContDiff ℝ n ((insertionBump : ℝ → ℝ) ∘ _) from
    insertionBump.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The insertion is as smooth as the actual coefficient on the Euclidean cover
in longitudinal, transverse and spatial variables, including across the tube boundary. -/
theorem contDiff_torus_coefficient_insertion_cover {v e : ℝ × ℝ} {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {n : ℕ∞} {d : ℝ × X → ℝ} (hd : ContDiff ℝ n d) :
    ContDiff ℝ n (fun p : (ℝ × ℝ) × X ↦
      torusCoefficientInsertion v e T r d (torusTube v e p.1) p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let φ : (ℝ × ℝ) × X → ℝ × ℝ := fun w ↦ w.1 - p.1
  have hφ : ContDiff ℝ n φ := contDiff_fst.sub contDiff_const
  have hφc : ContinuousAt φ p := hφ.continuous.continuousAt
  have hp : φ p = 0 := sub_self _
  have hshift (w : (ℝ × ℝ) × X) :
      torusTube v e p.1 + torusTube v e (φ w) = torusTube v e w.1 := by
    rw [← torus_tube_add]
    exact congrArg (torusTube v e) (by dsimp [φ]; abel)
  by_cases hm : torusTube v e p.1 ∈ torusTube v e '' cutoffRectangle T r
  · obtain ⟨z, hz, hzp⟩ := hm
    have hlocal := insertion_eventually_chart hi (cutoff_rectangle_subset hT hr hz)
      hφc hp d Prod.snd
    simp_rw [hzp, hshift] at hlocal
    have h₁ : ContDiff ℝ n (fun w ↦ z.1 + (φ w).1) :=
      contDiff_const.add (contDiff_fst.comp hφ)
    have h₂ : ContDiff ℝ n (fun w ↦ z.2 + (φ w).2) :=
      contDiff_const.add (contDiff_snd.comp hφ)
    exact (((contDiff_transverse r).comp h₂).mul
      (((contDiff_longitudinal T).comp h₁).mul
        (hd.comp (h₁.prodMk contDiff_snd)))).contDiffAt.congr_of_eventuallyEq hlocal
  · have hlocal := insertion_eventually_zero hT hr hm hφc hp d Prod.snd
    simp_rw [hshift] at hlocal
    exact contDiffAt_const.congr_of_eventuallyEq hlocal

/-- The complete spatial and longitudinal jet agrees with the localized
physical jet at every point of the open injective rectangle. -/
theorem iteratedFDeriv_torus_coefficient_insertion_pullback
    {v e : ℝ × ℝ} {T r a η : ℝ}
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (ha : |a| < 2 * T) (hη : |η| < r) (d : ℝ × X → ℝ) (x : X) (i : ℕ) :
    iteratedFDeriv ℝ i (fun p : ℝ × X ↦
      torusCoefficientInsertion v e T r d (torusTube v e (p.1, η)) p.2) (a, x) =
    iteratedFDeriv ℝ i (fun p : ℝ × X ↦
      torusInsertionTransverse r η * (torusInsertionLongitudinal T p.1 * d p)) (a, x) := by
  have hloc : (fun p : ℝ × X ↦
      torusCoefficientInsertion v e T r d (torusTube v e (p.1, η)) p.2) =ᶠ[𝓝 (a, x)]
      fun p ↦ torusInsertionTransverse r η * (torusInsertionLongitudinal T p.1 * d p) := by
    have ht : ∀ᶠ p : ℝ × X in 𝓝 (a, x), |p.1| < 2 * T :=
      (isOpen_lt continuous_fst.abs continuous_const).mem_nhds ha
    filter_upwards [ht] with p hp
    exact torus_coefficient_insertion_apply hi hp hη d p.2
  exact (hloc.iteratedFDeriv ℝ i).eq_of_nhds

private theorem exists_insertion_bump_jet_bound :
    ∃ D : ℕ → ℝ, (∀ i, 0 ≤ D i) ∧ ∀ i a,
      ‖iteratedFDeriv ℝ i (insertionBump : ℝ → ℝ) a‖ ≤ D i := by
  have h (i : ℕ) := insertionBump.hasCompactSupport.exists_bound_of_continuousOn
    ((insertionBump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose D hD using h
  refine ⟨fun i ↦ max 0 (D i), fun i ↦ le_max_left _ _, ?_⟩
  intro i a
  by_cases ha : a ∈ tsupport (insertionBump : ℝ → ℝ)
  · exact (hD i a ha).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport
      (fun hz ↦ ha (tsupport_iteratedFDeriv_subset i hz)), norm_zero]
    exact le_max_left _ _

private theorem norm_longitudinal_jet_le {D : ℕ → ℝ}
    (hD : ∀ i a, ‖iteratedFDeriv ℝ i (insertionBump : ℝ → ℝ) a‖ ≤ D i)
    {T : ℝ} (hT : 1 ≤ T) (i : ℕ) (p : ℝ × X) :
    ‖iteratedFDeriv ℝ i (fun w : ℝ × X ↦ torusInsertionLongitudinal T w.1) p‖ ≤ D i := by
  let L : (ℝ × X) →L[ℝ] ℝ := T⁻¹ • ContinuousLinearMap.fst ℝ ℝ X
  have hnorm : ‖L‖ ≤ 1 := by
    rw [show ‖L‖ = ‖T⁻¹‖ * ‖ContinuousLinearMap.fst ℝ ℝ X‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hT))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hT)).trans
      (ContinuousLinearMap.norm_fst_le _ _ _)
  change ‖iteratedFDeriv ℝ i ((insertionBump : ℝ → ℝ) ∘ L) p‖ ≤ D i
  rw [L.iteratedFDeriv_comp_right (insertionBump.contDiff (n := (i : ℕ))) p le_rfl]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hnorm)).trans (hD i _)

private theorem norm_localized_longitudinal_jet_le {D : ℕ → ℝ}
    (hD : ∀ i a, ‖iteratedFDeriv ℝ i (insertionBump : ℝ → ℝ) a‖ ≤ D i)
    {T r B : ℝ} (hT : 1 ≤ T) {k : ℕ} {d : ℝ × X → ℝ}
    (hd : ContDiff ℝ (k : ℕ) d) {S : Set X}
    (hb : ∀ i ≤ k, ∀ p : ℝ × X, p.2 ∈ S → ‖iteratedFDeriv ℝ i d p‖ ≤ B)
    {i : ℕ} (hi : i ≤ k) (p : ℝ × X) (hp : p.2 ∈ S) (η : ℝ) :
    ‖iteratedFDeriv ℝ i (fun w : ℝ × X ↦ torusInsertionTransverse r η *
      (torusInsertionLongitudinal T w.1 * d w)) p‖ ≤
      (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * D j) * B := by
  have hs : ContDiff ℝ (k : ℕ) (fun w : ℝ × X ↦ torusInsertionLongitudinal T w.1 * d w) :=
    ((contDiff_longitudinal T).comp contDiff_fst).mul hd
  have ht : ‖torusInsertionTransverse r η‖ ≤ 1 := by
    unfold torusInsertionTransverse
    rw [Real.norm_eq_abs, abs_of_nonneg (insertionBump.nonneg' _)]
    exact insertionBump.le_one
  rw [show (fun w : ℝ × X ↦ torusInsertionTransverse r η *
      (torusInsertionLongitudinal T w.1 * d w)) =
    (fun w : ℝ × X ↦ torusInsertionTransverse r η •
      (torusInsertionLongitudinal T w.1 * d w)) from rfl,
    iteratedFDeriv_const_smul_apply' (a := torusInsertionTransverse r η) (x := p)
      ((hs.of_le (Nat.cast_le.mpr hi)).contDiffAt), norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
  refine (norm_iteratedFDeriv_mul_le ((contDiff_longitudinal T).comp contDiff_fst) hd p
    (Nat.cast_le.mpr hi)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_longitudinal_jet_le hD hT j p) (Nat.cast_nonneg _))
      (hb (i - j) ((Nat.sub_le _ _).trans hi) p hp) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hD j 0)))


/-- The joint jet in longitudinal time and physical space transports every mixed
derivative of total order at most k. Its bound is uniform over all segment
lengths at least one and all positive widths with an injective tube. -/
theorem exists_torus_coefficient_insertion_jet_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v e : ℝ × ℝ} {T r B : ℝ}, 1 ≤ T → 0 < r → 0 ≤ B →
      InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ∀ {d : ℝ × X → ℝ} {S : Set X}, ContDiff ℝ (k : ℕ) d →
      (∀ i ≤ k, ∀ p : ℝ × X, p.2 ∈ S → ‖iteratedFDeriv ℝ i d p‖ ≤ B) →
      ∀ i ≤ k, ∀ θ : Torus, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ i (fun w : ℝ × X ↦
          torusCoefficientInsertion v e T r d (θ + torusTube v e (w.1, 0)) w.2) (0, x)‖ ≤ C * B := by
  obtain ⟨D, hD₀, hD⟩ := exists_insertion_bump_jet_bound
  let A : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * D j
  have hA (i : ℕ) : 0 ≤ A i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hD₀ j)
  let C := ∑ i ∈ Finset.range (k + 1), A i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hA i
  refine ⟨C, hC, ?_⟩
  intro v e T r B hT hr hB hi d S hd hb i hik θ x hx
  have hTp := zero_lt_one.trans_le hT
  have hφ : ContinuousAt (fun w : ℝ × X ↦ (w.1, (0 : ℝ))) (0, x) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  by_cases hm : θ ∈ torusTube v e '' cutoffRectangle T r
  · obtain ⟨z, hz, rfl⟩ := hm
    have hl := insertion_eventually_chart hi (cutoff_rectangle_subset hTp hr hz) hφ rfl d Prod.snd
    rw [(hl.iteratedFDeriv ℝ i).eq_of_nhds]
    let f : ℝ × X → ℝ := fun w ↦ torusInsertionTransverse r z.2 *
      (torusInsertionLongitudinal T w.1 * d w)
    have hf : (fun w : ℝ × X ↦ torusInsertionTransverse r (z.2 + (w.1, (0 : ℝ)).2) *
        (torusInsertionLongitudinal T (z.1 + (w.1, (0 : ℝ)).1) * d (z.1 + (w.1, (0 : ℝ)).1, w.2))) =
        (fun w ↦ f ((z.1, (0 : X)) + w)) := by
      funext w
      have hw : (z.1, (0 : X)) + w = (z.1 + w.1, w.2) := Prod.ext rfl (zero_add _)
      rw [hw]
      simp only [f, add_zero]
    rw [hf]
    rw [iteratedFDeriv_comp_add_left]
    refine (norm_localized_longitudinal_jet_le hD hT hd hb hik _ (show ((z.1, (0 : X)) + (0, x)).2 ∈ S by
      simpa only [Prod.snd_add, zero_add] using hx) z.2).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))) hB
  · have hl := insertion_eventually_zero hTp hr hm hφ rfl d Prod.snd
    rw [(hl.iteratedFDeriv ℝ i).eq_of_nhds]
    simp [mul_nonneg hC hB]

/-- Through order m + 4, evaluation on any word of unit longitudinal and
physical spatial directions has a single uniform bound. The estimate also
allows unit directions with both components nonzero. -/
theorem exists_torus_coefficient_insertion_mixed_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v e : ℝ × ℝ} {T r B : ℝ}, 1 ≤ T → 0 < r → 0 ≤ B →
      InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ∀ {d : ℝ × X → ℝ} {S : Set X}, ContDiff ℝ (m + 4 : ℕ) d →
      (∀ i ≤ m + 4, ∀ p : ℝ × X, p.2 ∈ S → ‖iteratedFDeriv ℝ i d p‖ ≤ B) →
      ∀ i ≤ m + 4, ∀ θ : Torus, ∀ x ∈ S, ∀ w : Fin i → ℝ × X,
        (∀ j, ‖w j‖ ≤ 1) →
        ‖iteratedFDeriv ℝ i (fun p : ℝ × X ↦
          torusCoefficientInsertion v e T r d (θ + torusTube v e (p.1, 0)) p.2) (0, x) w‖ ≤
          C * B := by
  obtain ⟨C, hC, hjet⟩ := exists_torus_coefficient_insertion_jet_bound (X := X) (m + 4)
  refine ⟨C, hC, ?_⟩
  intro v e T r B hT hr hB hi d S hd hb i hi' θ x hx w hw
  have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (hjet hT hr hB hi hd hb i hi' θ x hx) hw
  simpa only [Finset.prod_const_one, mul_one] using h

end Jets


/-- Uniform in the base angle and the physical space variable, the transverse
Lipschitz constant is bounded by a fixed multiple of the coefficient size
divided by the width. -/
theorem exists_torus_coefficient_insertion_transverse_lipschitz {X : Type*} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v e : ℝ × ℝ} {T r B : ℝ}, 0 < T → 0 < r → 0 ≤ B →
      InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r} →
      ∀ (d : ℝ × X → ℝ) (θ : Torus) (x : X), (∀ a, ‖d (a, x)‖ ≤ B) →
      ∀ s t : ℝ,
        ‖torusCoefficientInsertion v e T r d (θ + torusTube v e (0, s)) x -
          torusCoefficientInsertion v e T r d (θ + torusTube v e (0, t)) x‖ ≤
          (C * B / r) * ‖s - t‖ := by
  obtain ⟨D, hD₀, hD⟩ := exists_insertion_bump_jet_bound
  refine ⟨2 * D 1, mul_nonneg zero_le_two (hD₀ 1), ?_⟩
  intro v e T r B hT hr hB hi d θ x hb s t
  let L : ℝ≥0 := ⟨2 * D 1 * B / r, div_nonneg (mul_nonneg
    (mul_nonneg zero_le_two (hD₀ 1)) hB) hr.le⟩
  let f : ℝ → ℝ := fun u ↦ torusCoefficientInsertion v e T r d (θ + torusTube v e (0, u)) x
  have hlocal (u : ℝ) : ∃ f' : ℝ, HasDerivAt f f' u ∧ ‖f'‖₊ ≤ L := by
    let θ' := θ + torusTube v e (0, u)
    let φ : ℝ → ℝ × ℝ := fun w ↦ (0, w - u)
    have hφ : ContinuousAt φ u :=
      (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousAt
    have hu : φ u = 0 := Prod.ext rfl (sub_self u)
    have hshift (w : ℝ) : θ' + torusTube v e (φ w) = θ + torusTube v e (0, w) := by
      rw [show θ' = θ + torusTube v e (0, u) from rfl, add_assoc, ← torus_tube_add]
      congr 1
      exact congrArg (torusTube v e) (Prod.ext (zero_add (0 : ℝ)) (by dsimp [φ]; ring))
    by_cases hmem : θ' ∈ torusTube v e '' cutoffRectangle T r
    · obtain ⟨z, hz, hzθ⟩ := hmem
      have hl := insertion_eventually_chart hi (cutoff_rectangle_subset hT hr hz)
        hφ hu d (fun _ ↦ x)
      simp_rw [hzθ, hshift] at hl
      let c := torusInsertionLongitudinal T z.1 * d (z.1, x)
      have hl' : f =ᶠ[𝓝 u] fun w ↦ torusInsertionTransverse r (z.2 + (w - u)) * c := by
        simpa only [f, φ, c, add_zero] using hl
      have hd : HasDerivAt (fun w ↦ (2 / r) * (z.2 + (w - u))) (2 / r) u := by
        simpa only [id_eq, mul_one] using
          ((((hasDerivAt_id u).sub_const u).const_add z.2).const_mul (2 / r))
      have hdB := (insertionBump.contDiff (n := 1)).differentiable (by norm_num)
        ((2 / r) * (z.2 + (u - u)))
      have hder := ((hdB.hasDerivAt.comp u hd).mul_const c).congr_of_eventuallyEq hl'
      refine ⟨_, hder, ?_⟩
      have hnorm : ‖deriv (insertionBump : ℝ → ℝ) ((2 / r) * (z.2 + (u - u)))‖ ≤ D 1 := by
        simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] using
          hD 1 ((2 / r) * (z.2 + (u - u)))
      have hc : ‖c‖ ≤ B := by
        change ‖torusInsertionLongitudinal T z.1 * d (z.1, x)‖ ≤ B
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb _)
        unfold torusInsertionLongitudinal
        rw [Real.norm_eq_abs, abs_of_nonneg (insertionBump.nonneg' _)]
        exact insertionBump.le_one
      change ‖(deriv (insertionBump : ℝ → ℝ) _ * (2 / r)) * c‖ ≤ (L : ℝ)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (div_nonneg zero_le_two hr.le)]
      calc
        _ ≤ D 1 * (2 / r) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnorm (div_nonneg zero_le_two hr.le)) hc
            (norm_nonneg _) (mul_nonneg (hD₀ 1) (div_nonneg zero_le_two hr.le))
        _ = (L : ℝ) := by
          change D 1 * (2 / r) * B = 2 * D 1 * B / r
          ring
    · have hl := insertion_eventually_zero hT hr hmem hφ hu d (fun _ ↦ x)
      simp_rw [hshift] at hl
      exact ⟨0, (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hl, by simp⟩
  have hLip : LipschitzWith L f := lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hlocal u).choose_spec.1.differentiableAt) (fun u ↦ by
      obtain ⟨f', hf', hbound⟩ := hlocal u
      rwa [hf'.deriv])
  have h := hLip.dist_le_mul s t
  simp only [Real.dist_eq, ← Real.norm_eq_abs] at h
  exact h

/-- Every angular time segment in the physical time direction has a positive
radius whose smaller positive widths can all be used for the insertion. -/
theorem exists_angular_torus_coefficient_insertion_radius {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) {e : ℝ × ℝ}
    (horth : planarDot (angularTime N) e = 0) (hunit : planarNormSq e = 1) (T : ℝ) :
    ∃ r₀ > (0 : ℝ), ∀ r : ℝ, r ≤ r₀ →
      InjOn (torusTube (ε⁻¹ • angularTime N) e) {z | |z.1| < 2 * T ∧ |z.2| < r} := by
  obtain ⟨r₀, hr₀, hi⟩ := exists_angular_time_torus_tube_injOn (T := T) hN hε horth hunit
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr x hx y hy hxy
  exact hi (show |x.1| < 2 * T ∧ |x.2| < r₀ from ⟨hx.1, hx.2.trans_le hr⟩)
    (show |y.1| < 2 * T ∧ |y.2| < r₀ from ⟨hy.1, hy.2.trans_le hr⟩) hxy


/-- Smoothness in the standard Cartesian angular lift, where the angles have
period twice pi. The nonzero determinant converts from the tube-coordinate cover. -/
theorem contDiff_torus_coefficient_insertion_lift {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {n : ℕ∞} {d : ℝ × X → ℝ} (hd : ContDiff ℝ n d) :
    ContDiff ℝ n (fun p : (ℝ × ℝ) × X ↦
      torusCoefficientInsertion v e T r d ((p.1.1 : Angle), (p.1.2 : Angle)) p.2) := by
  have hmap : ContDiff ℝ n (fun p : (ℝ × ℝ) × X ↦ (tubeInverse v e p.1, p.2)) :=
    ((tubeInverse v e).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h := (contDiff_torus_coefficient_insertion_cover hT hr hi hd).comp hmap
  have ht (z : ℝ × ℝ) : torusTube v e (tubeInverse v e z) = ((z.1 : Angle), (z.2 : Angle)) := by
    unfold torusTube
    rw [tube_inverse_right he]
  have hh : (fun p : (ℝ × ℝ) × X ↦
      torusCoefficientInsertion v e T r d (torusTube v e p.1) p.2) ∘
        (fun p : (ℝ × ℝ) × X ↦ (tubeInverse v e p.1, p.2)) =
      (fun p : (ℝ × ℝ) × X ↦
        torusCoefficientInsertion v e T r d ((p.1.1 : Angle), (p.1.2 : Angle)) p.2) := by
    funext p
    change torusCoefficientInsertion v e T r d (torusTube v e (tubeInverse v e p.1)) p.2 = _
    rw [ht]
  rwa [hh] at h

/-- The angular field is continuous on the torus times physical space. -/
theorem continuous_torus_coefficient_insertion {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v e : ℝ × ℝ} (he : planarDet v e ≠ 0) {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {d : ℝ × X → ℝ} (hd : ContDiff ℝ 0 d) :
    Continuous (fun p : Torus × X ↦ torusCoefficientInsertion v e T r d p.1 p.2) := by
  have hcoeff : Surjective ((↑) : ℝ → Angle) := QuotientAddGroup.mk_surjective
  have hsurj : Surjective (torusTube v e) := by
    rintro ⟨θ, ψ⟩
    obtain ⟨a, rfl⟩ := hcoeff θ
    obtain ⟨b, rfl⟩ := hcoeff ψ
    exact ⟨tubeInverse v e (a, b), by unfold torusTube; rw [tube_inverse_right he]⟩
  have hq : IsOpenQuotientMap (torusTube v e) :=
    ⟨hsurj, continuous_torus_tube _ _, isOpenMap_torus_tube he⟩
  exact (hq.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
    (contDiff_torus_coefficient_insertion_cover hT hr hi hd).continuous

/-- The coefficient family used by weak tube restriction, obtained by adding the
pulled-back insertion to the original tube coefficients. -/
noncomputable def acousticTubeCoefficientWithInsertion {X Q : Type*}
    (v e : ℝ × ℝ) (T r : ℝ) (c₀ : Q → (ℝ × X) × ℝ → ℝ)
    (d : Q → ℝ × X → ℝ) (q : Q) (z : (ℝ × X) × ℝ) : ℝ :=
  c₀ q z + torusCoefficientInsertion v e T r (d q) (torusTube v e (z.1.1, z.2)) z.1.2

/-- Inserting a continuous real-line change preserves measurability of the
physical coefficient family on the tube. -/
theorem measurable_acoustic_tube_coefficient_with_insertion {Q : Type*}
    {v e : ℝ × ℝ} {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    {c₀ : Q → (ℝ × Space) × ℝ → ℝ} {d : Q → ℝ × Space → ℝ} (q : Q)
    (hc : Measurable (c₀ q)) (hd : Continuous (d q)) :
    Measurable (acousticTubeCoefficientWithInsertion v e T r c₀ d q) := by
  have hcont := (contDiff_torus_coefficient_insertion_cover hT hr hi
    (contDiff_zero.mpr hd : ContDiff ℝ (0 : ℕ∞) (d q))).continuous
  have hp : Continuous (fun z : (ℝ × Space) × ℝ ↦ ((z.1.1, z.2), z.1.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  exact hc.add (hcont.comp hp).measurable

/-- At the center the tube coefficient is the real-line coefficient when the
inserted change is its difference from the original central value. -/
theorem acoustic_tube_coefficient_with_insertion_at_center {X Q : Type*}
    {v e : ℝ × ℝ} {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (c₀ : Q → (ℝ × X) × ℝ → ℝ) (actual : Q → ℝ × X → ℝ)
    (q : Q) (z : ℝ × X) (hz : |z.1| ≤ T) :
    acousticTubeCoefficientWithInsertion v e T r c₀
      (fun q p ↦ actual q p - c₀ q (p, 0)) q (z, 0) = actual q z := by
  unfold acousticTubeCoefficientWithInsertion
  rw [torus_coefficient_insertion_eq_on_core hT hr hi hz (by simpa using (half_pos hr).le)]
  ring

/-- The exact almost-everywhere coefficient cancellation used in
the continuous weak tube restriction theorem. -/
theorem ae_acoustic_tube_coefficient_with_insertion_sub_eq
    {v e : ℝ × ℝ} {T r R₀ : ℝ} {y₀ : Space} (hT : 0 < T) (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * T ∧ |z.2| < r})
    (c₀ : TubeJetIndex (Fin 4) → (ℝ × Space) × ℝ → ℝ)
    (d : TubeJetIndex (Fin 4) → ℝ × Space → ℝ) (q : TubeJetIndex (Fin 4)) :
    ∀ᵐ z ∂(MeasureTheory.volume.restrict
      (Metric.ball (0 : ℝ) T ×ˢ Metric.ball y₀ R₀)).prod
      ((ENNReal.ofReal |planarDet v e| • (MeasureTheory.volume : MeasureTheory.Measure ℝ)).restrict
        {η | |η| < r}),
      |z.2| < r / 2 →
        acousticTubeCoefficientWithInsertion v e T r c₀ d q (z.1, 0) -
          acousticTubeCoefficientWithInsertion v e T r c₀ d q z =
            c₀ q (z.1, 0) - c₀ q z := by
  let S := Metric.ball (0 : ℝ) T ×ˢ Metric.ball y₀ R₀
  have hbase : ∀ᵐ x ∂MeasureTheory.volume.restrict S, x ∈ S :=
    MeasureTheory.ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hbase] with z hz
  intro hη
  have ha : |z.1.1| ≤ T := by
    have hh := hz.1
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact hh.le
  exact torus_coefficient_insertion_sub_eq hT hr hi ha hη.le (c₀ q) (d q) z.1.2

end NLW
