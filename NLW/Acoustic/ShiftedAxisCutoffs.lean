module

public import NLW.Acoustic.ShiftedAxisInduction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic

import all NLW.Acoustic.ShiftedAxisElliptic
import all NLW.Acoustic.ShiftedAxisInduction

/-! # Nested spatial cutoffs for the shifted axis

Each successive cutoff is supported in the interior of the preceding
plateau. The scalar commutator can therefore read the preceding localized
gradient, while the flux commutator can read the preceding localized field.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section Geometry

/-- The decreasing radii used for the alternating supports and plateaus. -/
noncomputable def nestedAxisRadius (r₀ r₁ : ℝ) (j : ℕ) : ℝ :=
  r₁ + (r₀ - r₁) / ((j : ℝ) + 2)

theorem nestedAxisRadius_strictAnti {r₀ r₁ : ℝ} (h : r₁ < r₀) :
    StrictAnti (nestedAxisRadius r₀ r₁) := by
  intro i j hij
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  unfold nestedAxisRadius
  exact add_lt_add_right
    (div_lt_div_of_pos_left (sub_pos.mpr h) (by positivity)
      (add_lt_add_left hij' 2)) r₁

theorem lt_nestedAxisRadius {r₀ r₁ : ℝ} (h : r₁ < r₀) (j : ℕ) :
    r₁ < nestedAxisRadius r₀ r₁ j := by
  unfold nestedAxisRadius
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr h) (by positivity))

theorem nestedAxisRadius_lt {r₀ r₁ : ℝ} (h : r₁ < r₀) (j : ℕ) :
    nestedAxisRadius r₀ r₁ j < r₀ := by
  have hd : (1 : ℝ) < (j : ℝ) + 2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hdiv := div_lt_div_of_pos_left (sub_pos.mpr h) zero_lt_one hd
  rw [div_one] at hdiv
  unfold nestedAxisRadius
  exact (add_lt_add_right hdiv r₁).trans_eq (by ring)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
variable (r₀ r₁ : ℝ) (h₁ : 0 < r₁) (h : r₁ < r₀)

/-- The bump at level `k`, centered at the spatial origin. -/
noncomputable def nestedAxisBump (k : ℕ) : ContDiffBump (0 : Y) where
  rIn := nestedAxisRadius r₀ r₁ (2 * k + 1)
  rOut := nestedAxisRadius r₀ r₁ (2 * k)
  rIn_pos := h₁.trans (lt_nestedAxisRadius h _)
  rIn_lt_rOut := nestedAxisRadius_strictAnti h (by omega)

/-- The scalar spatial cutoff. -/
noncomputable def nestedAxisCutoff (k : ℕ) : Y → ℝ :=
  ⇑(nestedAxisBump (Y := Y) r₀ r₁ h₁ h k)

/-- The gradient in the spatial variables of the cutoff. -/
noncomputable def nestedAxisCutoffGrad (k : ℕ) : Y → Y :=
  gradient (nestedAxisCutoff r₀ r₁ h₁ h k)

local notation "χ" => nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h
local notation "dχ" => nestedAxisCutoffGrad (Y := Y) r₀ r₁ h₁ h

theorem contDiff_nestedAxisCutoff (k : ℕ) : ContDiff ℝ ∞ (χ k) :=
  (nestedAxisBump (Y := Y) r₀ r₁ h₁ h k).contDiff

theorem contDiff_nestedAxisCutoffGrad (k : ℕ) : ContDiff ℝ ∞ (dχ k) := by
  change ContDiff ℝ ∞
    ((InnerProductSpace.toDual ℝ Y).symm ∘ fderiv ℝ (χ k))
  exact (InnerProductSpace.toDual ℝ Y).symm.contDiff.comp
    ((contDiff_nestedAxisCutoff r₀ r₁ h₁ h k).fderiv_right (by simp))

theorem tsupport_nestedAxisCutoff (k : ℕ) :
    tsupport (χ k) = Metric.closedBall 0 (nestedAxisRadius r₀ r₁ (2 * k)) :=
  (nestedAxisBump (Y := Y) r₀ r₁ h₁ h k).tsupport_eq

theorem tsupport_nestedAxisCutoff_subset (k : ℕ) :
    tsupport (χ k) ⊆ Metric.ball 0 r₀ := by
  rw [tsupport_nestedAxisCutoff]
  exact Metric.closedBall_subset_ball (nestedAxisRadius_lt h _)

theorem nestedAxisCutoff_eq_one (k : ℕ) {y : Y}
    (hy : y ∈ Metric.closedBall (0 : Y) r₁) : χ k y = 1 :=
  (nestedAxisBump (Y := Y) r₀ r₁ h₁ h k).one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (lt_nestedAxisRadius h _).le hy)

theorem hasCompactSupport_nestedAxisCutoff (k : ℕ) : HasCompactSupport (χ k) :=
  (nestedAxisBump (Y := Y) r₀ r₁ h₁ h k).hasCompactSupport

theorem nestedAxisCutoffGrad_eq_zero (k : ℕ) {y : Y} (hy : y ∉ tsupport (χ k)) :
    dχ k y = 0 := by
  unfold nestedAxisCutoffGrad gradient
  rw [fderiv_of_notMem_tsupport ℝ hy, map_zero]

theorem hasCompactSupport_nestedAxisCutoffGrad (k : ℕ) : HasCompactSupport (dχ k) := by
  apply (hasCompactSupport_nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h k).mono'
  intro y hy
  by_contra hn
  exact hy (nestedAxisCutoffGrad_eq_zero r₀ r₁ h₁ h k hn)

/-- On the support of the next cutoff the current cutoff is locally one. -/
theorem nestedAxisCutoff_eq_one_and_grad_eq_zero (k : ℕ) {y : Y}
    (hy : y ∈ tsupport (χ (k + 1))) : χ k y = 1 ∧ dχ k y = 0 := by
  let b := nestedAxisBump (Y := Y) r₀ r₁ h₁ h k
  have hball : y ∈ Metric.ball (0 : Y) b.rIn := by
    rw [tsupport_nestedAxisCutoff] at hy
    exact Metric.closedBall_subset_ball
      (nestedAxisRadius_strictAnti h (show 2 * k + 1 < 2 * (k + 1) by omega)) hy
  have he : χ k =ᶠ[𝓝 y] (1 : Y → ℝ) := b.eventuallyEq_one_of_mem_ball hball
  refine ⟨he.eq_of_nhds, ?_⟩
  unfold nestedAxisCutoffGrad gradient
  rw [he.fderiv_eq]
  change (InnerProductSpace.toDual ℝ Y).symm
    (fderiv ℝ (fun _ : Y ↦ (1 : ℝ)) y) = 0
  rw [fderiv_const_apply, map_zero]

/-- Global spatial derivative bounds at each level and each finite order. -/
theorem exists_bound_nestedAxisCutoff_derivatives (k m : ℕ) :
    ∃ C ≥ 0, ∀ j ≤ m, ∀ y : Y,
      ‖iteratedFDeriv ℝ j (χ k) y‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (dχ k) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ :=
    (hasCompactSupport_nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h k).exists_bound_iteratedFDeriv
      (contDiff_nestedAxisCutoff r₀ r₁ h₁ h k) m
  obtain ⟨D, _, hd⟩ :=
    (hasCompactSupport_nestedAxisCutoffGrad (Y := Y) r₀ r₁ h₁ h k).exists_bound_iteratedFDeriv
      (contDiff_nestedAxisCutoffGrad r₀ r₁ h₁ h k) m
  exact ⟨max C D, hC.trans (le_max_left _ _), fun j hj y ↦
    ⟨(hb j hj y).trans (le_max_left _ _), (hd j hj y).trans (le_max_right _ _)⟩⟩

/-- The scalar and flux commutators can use the preceding cutoff pair. -/
theorem nestedAxisCutoff_source_identities (k : ℕ) (y : Y) (a : Y →L[ℝ] Y)
    (u : ℝ) (g : Y) :
    ⟪dχ (k + 1) y, a (χ k y • g + u • dχ k y)⟫_ℝ =
        ⟪dχ (k + 1) y, a g⟫_ℝ ∧
      (χ k y * u) • dχ (k + 1) y = u • dχ (k + 1) y := by
  by_cases hy : y ∈ tsupport (χ (k + 1))
  · obtain ⟨hc, hg⟩ := nestedAxisCutoff_eq_one_and_grad_eq_zero r₀ r₁ h₁ h k hy
    simp only [hc, hg, one_smul, smul_zero, add_zero, one_mul, and_self]
  · rw [nestedAxisCutoffGrad_eq_zero r₀ r₁ h₁ h (k + 1) hy]
    simp only [inner_zero_left, smul_zero, and_self]

end Geometry

section WeakGraph

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (X : ι → AcousticTranslationFlow H) (P : ι → G →L[ℝ] H)

local notation "W" => axisWeakGradientGraph X P

/-- The weak product rule when the scalar multiplier has the indicated
derivative under conjugation by translations. -/
noncomputable def axisWeakGradientCutoff
    (m : H →L[ℝ] H) (n : G →L[ℝ] G) (b : H →L[ℝ] G)
    (hn : ∀ i g, P i (n g) = m (P i g))
    (hm : ∀ i, HasDerivAt (fun t : ℝ ↦ shiftedAxisConjugate X X i t m) ((P i).comp b) 0) :
    W →ₗ[ℝ] W := by
  let J := (LinearMap.fst ℝ H G).comp (axisWeakGradientGraph X P).subtype
  let D := (LinearMap.snd ℝ H G).comp (axisWeakGradientGraph X P).subtype
  refine ((m.toLinearMap.comp J).prod (n.toLinearMap.comp D + b.toLinearMap.comp J)).codRestrict
    (axisWeakGradientGraph X P) ?_
  intro u i φ ψ hφ
  change ⟪φ, P i (n u.val.2 + b u.val.1)⟫_ℝ = -⟪ψ, m u.val.1⟫_ℝ
  have hu : HasDerivAt (fun t : ℝ ↦ (X i).act t u.val.1) (P i u.val.2) 0 := by
    simpa only [(X i).act_zero] using hasDerivAt_axisWeakGradientGraph X P u i 0
  have hd : HasDerivAt (fun t : ℝ ↦ (X i).act t (m u.val.1))
      (P i (b u.val.1) + m (P i u.val.2)) 0 := by
    simpa only [shiftedAxisConjugate_apply_act, shiftedAxisConjugate_zero,
      (X i).act_zero, ContinuousLinearMap.comp_apply] using (hm i).clm_apply hu
  have hpair := HasDerivAt.inner ℝ hφ hd
  have he : (fun t : ℝ ↦ ⟪(X i).act t φ, (X i).act t (m u.val.1)⟫_ℝ) =
      fun _ ↦ ⟪φ, m u.val.1⟫_ℝ :=
    funext fun t ↦ ((X i).act t).inner_map_map _ _
  rw [he] at hpair
  simp only [(X i).act_zero] at hpair
  have hz := hpair.unique (hasDerivAt_const (0 : ℝ) ⟪φ, m u.val.1⟫_ℝ)
  rw [map_add, hn, add_comm (m (P i u.val.2)) (P i (b u.val.1))]
  linarith only [hz]

/-- The cutoff weak equation on the full-space graph (Section 5.5). Apply the product rule to the
field and to the test. -/
theorem axis_cutoff_weakEquation_of_conjugate
    (m : H →L[ℝ] H) (n : G →L[ℝ] G) (b : H →L[ℝ] G) (b' : G →L[ℝ] H)
    (hcomp : ∀ i g, P i (n g) = m (P i g))
    (hder : ∀ i, HasDerivAt (fun t : ℝ ↦ shiftedAxisConjugate X X i t m) ((P i).comp b) 0)
    (hm : ∀ x y, ⟪x, m y⟫_ℝ = ⟪m x, y⟫_ℝ)
    (hn : ∀ x y, ⟪x, n y⟫_ℝ = ⟪n x, y⟫_ℝ)
    (hb : ∀ x y, ⟪x, b y⟫_ℝ = ⟪b' x, y⟫_ℝ)
    (A A' : G →L[ℝ] G) (hA : ∀ g, A' (n g) = n (A g))
    (u : W) (f : H) (q : G)
    (heq : ∀ v : W, ⟪A u.val.2, v.val.2⟫_ℝ = ⟪f, v.val.1⟫_ℝ + ⟪q, v.val.2⟫_ℝ) :
    ∀ v : W, ⟪A' (axisWeakGradientCutoff X P m n b hcomp hder u).val.2, v.val.2⟫_ℝ =
      ⟪m f + b' (q - A u.val.2), v.val.1⟫_ℝ +
        ⟪n q + A' (b u.val.1), v.val.2⟫_ℝ := by
  let J := (LinearMap.fst ℝ H G).comp (axisWeakGradientGraph X P).subtype
  let D := (LinearMap.snd ℝ H G).comp (axisWeakGradientGraph X P).subtype
  let c := axisWeakGradientCutoff X P m n b hcomp hder
  exact axis_cutoff_weakEquation J D J D c c m.toLinearMap n.toLinearMap
    b.toLinearMap b'.toLinearMap A.toLinearMap A'.toLinearMap hm hn hb
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hA u f q heq

/-- The scalar commutator uses `k` derivatives of the preceding gradient, and the flux commutator
uses `k + 1` derivatives of the preceding field (Section 5.5). -/
theorem shiftedAxisOrbitRegular_cutoff_sources
    (T : ι → AcousticTranslationFlow G)
    (hP : ∀ i j t g, P i ((T j).act t g) = (X j).act t (P i g))
    (k : ℕ) (u : W) (f : H) (q : G) (L : G →L[ℝ] H) (M : H →L[ℝ] G)
    (hu : ShiftedAxisOrbitRegular T k u.val.2)
    (hf : ShiftedAxisOrbitRegular X k f) (hq : ShiftedAxisOrbitRegular T (k + 1) q)
    (hL : AxisOrbitRegular (shiftedAxisConjugate T X) k L)
    (hM : AxisOrbitRegular (shiftedAxisConjugate X T) (k + 1) M) :
    ShiftedAxisOrbitRegular X k (f - L u.val.2) ∧
      ShiftedAxisOrbitRegular T (k + 1) (q + M u.val.1) :=
  ⟨shiftedAxis_orbit_sub X hf (shiftedAxis_orbit_apply T X hL hu),
    shiftedAxis_orbit_add T hq (shiftedAxis_orbit_apply X T hM
      (axisOrbitRegular_scalar_succ_of_weakGradientGraph X T P hP u hu))⟩

end WeakGraph

section Multiplication

variable {Z E F : Type*} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem axisCutoff_memLp (a : Z → E →L[ℝ] F) (ha : AEStronglyMeasurable a μ)
    {C : ℝ} (hb : ∀ z, ‖a z‖ ≤ C) (u : Lp E 2 μ) :
    MemLp (fun z ↦ a z (u z)) 2 μ :=
  ((Lp.memLp u).norm.const_mul C).mono'
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
      (ha.prodMk (Lp.aestronglyMeasurable u)))
    (Eventually.of_forall fun z ↦ ((a z).le_opNorm (u z)).trans
      (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)))

/-- Multiplication by a bounded operator-valued coefficient on real `L²`. -/
noncomputable def axisCutoffLpMul (a : Z → E →L[ℝ] F) (ha : AEStronglyMeasurable a μ)
    {C : ℝ} (hb : ∀ z, ‖a z‖ ≤ C) : Lp E 2 μ →L[ℝ] Lp F 2 μ := by
  let v := fun u : Lp E 2 μ ↦ (axisCutoff_memLp a ha hb u).toLp _
  have hv (u : Lp E 2 μ) : v u =ᵐ[μ] fun z ↦ a z (u z) :=
    (axisCutoff_memLp a ha hb u).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := v
      map_add' := fun u w ↦ by
        change v (u + w) = v u + v w
        apply Lp.ext
        filter_upwards [hv (u + w), hv u, hv w, Lp.coeFn_add u w, Lp.coeFn_add (v u) (v w)]
          with z huv hu hw h₁ h₂
        simp only [huv, h₂, Pi.add_apply, hu, hw, h₁, map_add]
      map_smul' := fun c u ↦ by
        change v (c • u) = c • v u
        apply Lp.ext
        filter_upwards [hv (c • u), hv u, Lp.coeFn_smul c u, Lp.coeFn_smul c (v u)]
          with z hcu hu h₁ h₂
        simp only [hcu, h₂, Pi.smul_apply, hu, h₁, map_smul] }
  refine L.mkContinuous C fun u ↦ ?_
  change ‖v u‖ ≤ C * ‖u‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv u] with z hz
  rw [hz]
  exact ((a z).le_opNorm (u z)).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))

theorem axisCutoffLpMul_ae (a : Z → E →L[ℝ] F) (ha : AEStronglyMeasurable a μ)
    {C : ℝ} (hb : ∀ z, ‖a z‖ ≤ C) (u : Lp E 2 μ) :
    axisCutoffLpMul a ha hb u =ᵐ[μ] fun z ↦ a z (u z) :=
  (axisCutoff_memLp a ha hb u).coeFn_toLp

variable {Y V : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem exists_axisCutoffLpMul_comp (y : Z → Y) (hy : Measurable y)
    (a : Y → V) (ha : Continuous a) (hk : HasCompactSupport a)
    (L : V →L[ℝ] (E →L[ℝ] F)) :
    ∃ M : Lp E 2 μ →L[ℝ] Lp F 2 μ, ∀ u, M u =ᵐ[μ] fun z ↦ L (a (y z)) (u z) := by
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hk
  let c : Z → E →L[ℝ] F := fun z ↦ L (a (y z))
  have hc : AEStronglyMeasurable c μ :=
    (((L.continuous.comp ha).stronglyMeasurable).comp_measurable hy).aestronglyMeasurable
  have hb (z : Z) : ‖c z‖ ≤ ‖L‖ * C :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  exact ⟨axisCutoffLpMul c hc hb, axisCutoffLpMul_ae c hc hb⟩

end Multiplication

section LocalizedSources

variable {Z Y : Type*} [MeasurableSpace Z] {μ : Measure Z}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable (y : Z → Y) (r₀ r₁ : ℝ) (h₁ : 0 < r₁) (h : r₁ < r₀)

local notation "χ" => nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h
local notation "dχ" => nestedAxisCutoffGrad (Y := Y) r₀ r₁ h₁ h
local notation "H" => Lp ℝ 2 μ
local notation "G" => Lp Y 2 μ

/-- The four multipliers in the cutoff weak form of Section 5.5, acting on the scalar and flux `L²`
spaces. -/
theorem exists_nestedAxisCutoff_multipliers [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (hy : Measurable y) (k : ℕ) :
    ∃ (m : H →L[ℝ] H) (n : G →L[ℝ] G) (b : H →L[ℝ] G) (b' : G →L[ℝ] H),
      (∀ u, m u =ᵐ[μ] fun z ↦ χ k (y z) * u z) ∧
      (∀ g, n g =ᵐ[μ] fun z ↦ χ k (y z) • g z) ∧
      (∀ u, b u =ᵐ[μ] fun z ↦ u z • dχ k (y z)) ∧
      (∀ g, b' g =ᵐ[μ] fun z ↦ ⟪dχ k (y z), g z⟫_ℝ) := by
  have hc := contDiff_nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h k
  have hkc := hasCompactSupport_nestedAxisCutoff (Y := Y) r₀ r₁ h₁ h k
  have hd := contDiff_nestedAxisCutoffGrad (Y := Y) r₀ r₁ h₁ h k
  have hkd := hasCompactSupport_nestedAxisCutoffGrad (Y := Y) r₀ r₁ h₁ h k
  obtain ⟨m, hm⟩ := exists_axisCutoffLpMul_comp (μ := μ) y hy (χ k) hc.continuous hkc
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ))
  obtain ⟨n, hn⟩ := exists_axisCutoffLpMul_comp (μ := μ) y hy (χ k) hc.continuous hkc
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Y →L[ℝ] Y))
  obtain ⟨b, hb⟩ := exists_axisCutoffLpMul_comp (μ := μ) y hy (dχ k) hd.continuous hkd
    (ContinuousLinearMap.toSpanSingletonLIE ℝ Y).toLinearIsometry.toContinuousLinearMap
  obtain ⟨b', hb'⟩ := exists_axisCutoffLpMul_comp (μ := μ) y hy (dχ k) hd.continuous hkd
    (InnerProductSpace.toDual ℝ Y).toLinearIsometry.toContinuousLinearMap
  exact ⟨m, n, b, b', hm, hn, hb, hb'⟩

/-- The pairing identities for the spatial cutoff and its gradient. -/
theorem nestedAxisCutoff_multiplier_pairings (k : ℕ)
    (m : H →L[ℝ] H) (n : G →L[ℝ] G) (b : H →L[ℝ] G) (b' : G →L[ℝ] H)
    (hm : ∀ u, m u =ᵐ[μ] fun z ↦ χ k (y z) * u z)
    (hn : ∀ g, n g =ᵐ[μ] fun z ↦ χ k (y z) • g z)
    (hb : ∀ u, b u =ᵐ[μ] fun z ↦ u z • dχ k (y z))
    (hb' : ∀ g, b' g =ᵐ[μ] fun z ↦ ⟪dχ k (y z), g z⟫_ℝ) :
    (∀ x u, ⟪x, m u⟫_ℝ = ⟪m x, u⟫_ℝ) ∧
      (∀ g w, ⟪g, n w⟫_ℝ = ⟪n g, w⟫_ℝ) ∧
      (∀ g u, ⟪g, b u⟫_ℝ = ⟪b' g, u⟫_ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm u, hm x] with z hu hx
    rw [hu, hx, Real.inner_apply, Real.inner_apply]
    ring
  · intro g w
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hn w, hn g] with z hw hg
    rw [hw, hg, real_inner_smul_right, real_inner_smul_left]
  · intro g u
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb u, hb' g] with z hu hg
    rw [hu, hg, real_inner_smul_right, Real.inner_apply,
      real_inner_comm (dχ k (y z)) (g z), mul_comm]

/-- The preceding scalar and gradient pair gives the same commutators in `L²` (Section 5.5). -/
theorem nestedAxisCutoff_source_identities_ae (k : ℕ)
    (A : G →L[ℝ] G) (a : Z → Y →L[ℝ] Y)
    (hA : ∀ g, A g =ᵐ[μ] fun z ↦ a z (g z))
    (b : H →L[ℝ] G) (b' : G →L[ℝ] H)
    (hb : ∀ u, b u =ᵐ[μ] fun z ↦ u z • dχ (k + 1) (y z))
    (hb' : ∀ g, b' g =ᵐ[μ] fun z ↦ ⟪dχ (k + 1) (y z), g z⟫_ℝ)
    (u u₀ : H) (g g₀ : G)
    (hu : u₀ =ᵐ[μ] fun z ↦ χ k (y z) * u z)
    (hg : g₀ =ᵐ[μ] fun z ↦ χ k (y z) • g z + u z • dχ k (y z)) :
    b' (A g₀) = b' (A g) ∧ b u₀ = b u := by
  constructor
  · apply Lp.ext
    filter_upwards [hb' (A g₀), hb' (A g), hA g₀, hA g, hg] with z h₀ h₁' h₂ h₃ h₄
    rw [h₀, h₁', h₂, h₃, h₄]
    exact (nestedAxisCutoff_source_identities r₀ r₁ h₁ h k (y z) (a z) (u z) (g z)).1
  · apply Lp.ext
    filter_upwards [hb u₀, hb u, hu] with z h₀ h₁' h₂
    rw [h₀, h₁', h₂]
    exact (nestedAxisCutoff_source_identities r₀ r₁ h₁ h k (y z) (a z) (u z) (g z)).2

/-- The spatial cutoff step of Section 5.5 for prescribed loads. The scalar and flux commutators use
the preceding localized pair. -/
theorem shiftedAxisOrbitRegular_of_spatialCutoff_step
    {ι : Type*} (X : ι → AcousticTranslationFlow H) (T : ι → AcousticTranslationFlow G)
    (P : ι → G →L[ℝ] H)
    (hX : ∀ i j s t u, (X i).act s ((X j).act t u) = (X j).act t ((X i).act s u))
    (hP : ∀ i j t g, P i ((T j).act t g) = (X j).act t (P i g))
    {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) (hPC : ∀ i, ‖P i‖ ≤ C)
    (A A' : G →L[ℝ] G) (a : Z → Y →L[ℝ] Y)
    (ha : ∀ g, A g =ᵐ[μ] fun z ↦ a z (g z))
    (hell : ∀ g, lam * ‖g‖ ^ 2 ≤ ⟪A' g, g⟫_ℝ)
    (k : ℕ) (hA' : AxisOrbitRegular (axisConjugate T) (k + 1) A')
    (m : H →L[ℝ] H) (n : G →L[ℝ] G) (b : H →L[ℝ] G) (b' : G →L[ℝ] H)
    (hm : ∀ u, m u =ᵐ[μ] fun z ↦ χ (k + 1) (y z) * u z)
    (hn : ∀ g, n g =ᵐ[μ] fun z ↦ χ (k + 1) (y z) • g z)
    (hb : ∀ u, b u =ᵐ[μ] fun z ↦ u z • dχ (k + 1) (y z))
    (hb' : ∀ g, b' g =ᵐ[μ] fun z ↦ ⟪dχ (k + 1) (y z), g z⟫_ℝ)
    (hcomp : ∀ i g, P i (n g) = m (P i g))
    (hder : ∀ i, HasDerivAt (fun t : ℝ ↦ shiftedAxisConjugate X X i t m) ((P i).comp b) 0)
    (hmatch : ∀ g, A' (n g) = n (A g))
    (u u₀ : axisWeakGradientGraph X P) (f : H) (q : G)
    (heq : ∀ v : axisWeakGradientGraph X P,
      ⟪A u.val.2, v.val.2⟫_ℝ = ⟪f, v.val.1⟫_ℝ + ⟪q, v.val.2⟫_ℝ)
    (hu₀ : u₀.val.1 =ᵐ[μ] fun z ↦ χ k (y z) * u.val.1 z)
    (hg₀ : u₀.val.2 =ᵐ[μ] fun z ↦ χ k (y z) • u.val.2 z + u.val.1 z • dχ k (y z))
    (hprev : ShiftedAxisOrbitRegular T k u₀.val.2)
    (hf : ShiftedAxisOrbitRegular X k (m f + b' q))
    (hq : ShiftedAxisOrbitRegular T (k + 1) (n q))
    (hL : AxisOrbitRegular (shiftedAxisConjugate T X) k (b'.comp A))
    (hM : AxisOrbitRegular (shiftedAxisConjugate X T) (k + 1) (A'.comp b)) :
    let u₁ := axisWeakGradientCutoff X P m n b hcomp hder u
    ShiftedAxisOrbitRegular T (k + 1) u₁.val.2 ∧
      ShiftedAxisOrbitRegular X (k + 2) u₁.val.1 := by
  obtain ⟨hs, hv⟩ := nestedAxisCutoff_source_identities_ae y r₀ r₁ h₁ h k
    A a ha b b' hb hb' u.val.1 u₀.val.1 u.val.2 u₀.val.2 hu₀ hg₀
  obtain ⟨hf₀, hq₀⟩ := shiftedAxisOrbitRegular_cutoff_sources X P T hP k u₀
    (m f + b' q) (n q) (b'.comp A) (A'.comp b) hprev hf hq hL hM
  have hf₁ : ShiftedAxisOrbitRegular X k (m f + b' (q - A u.val.2)) := by
    rw [map_sub, ← add_sub_assoc, ← hs]
    exact hf₀
  have hq₁ : ShiftedAxisOrbitRegular T (k + 1) (n q + A' (b u.val.1)) := by
    rw [← hv]
    exact hq₀
  obtain ⟨hm', hn', hb''⟩ :=
    nestedAxisCutoff_multiplier_pairings y r₀ r₁ h₁ h (k + 1) m n b b' hm hn hb hb'
  let u₁ := axisWeakGradientCutoff X P m n b hcomp hder u
  have hg₁ : ShiftedAxisOrbitRegular T (k + 1) u₁.val.2 :=
    axisOrbitRegular_of_weakGradientGraph_pred X T P hX hP hlam hC hPC A' hell
      (k + 1) hA' u₁ (m f + b' (q - A u.val.2)) (n q + A' (b u.val.1))
      hf₁ hq₁
      (axis_cutoff_weakEquation_of_conjugate X P m n b b' hcomp hder hm' hn' hb''
        A A' hmatch u f q heq)
  exact ⟨hg₁, axisOrbitRegular_scalar_succ_of_weakGradientGraph X T P hP u₁ hg₁⟩

end LocalizedSources

end NLW
