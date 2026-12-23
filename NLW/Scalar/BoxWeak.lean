module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Ring

/-! # Weak coordinate derivatives on spacetime boxes

The test identities use ordinary product Lebesgue volume on four coordinates.
Compact support of the tests permits integration over the whole coordinate space.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ContDiff Topology

/-- The classical partial derivative in the direction of coordinate `i`. -/
@[expose] noncomputable def boxPartial (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) :
    (Fin 4 → ℝ) → ℝ := fun x ↦ fderiv ℝ f x (Pi.single i 1)

/-- The weak partial derivative of a locally integrable real function on `Ω`.
Tests are smooth on the ambient space and have compact topological support inside `Ω`. -/
@[expose] def HasWeakPartialOn (Ω : Set (Fin 4 → ℝ)) (i : Fin 4)
    (u v : (Fin 4 → ℝ) → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn v Ω volume ∧
    ∀ φ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, u x * boxPartial i φ x) = -∫ x, v x * φ x

variable {Ω U : Set (Fin 4 → ℝ)} {i : Fin 4}
variable {u v u' v' a φ : (Fin 4 → ℝ) → ℝ}

/-- Differentiation in a coordinate direction preserves the support inclusion. -/
theorem tsupport_boxPartial_subset (i : Fin 4) (φ : (Fin 4 → ℝ) → ℝ) :
    tsupport (boxPartial i φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ (Pi.single i 1)

/-- A coordinate derivative of a compactly supported function has compact support. -/
theorem hasCompactSupport_boxPartial (hφ : HasCompactSupport φ) (i : Fin 4) :
    HasCompactSupport (boxPartial i φ) :=
  hφ.fderiv_apply ℝ (Pi.single i 1)

/-- The coordinate derivative of a smooth function is continuous. -/
theorem continuous_boxPartial (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    Continuous (boxPartial i φ) :=
  (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem boxPartial_mul (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ)
    (x : Fin 4 → ℝ) :
    boxPartial i (a * φ) x = a x * boxPartial i φ x + boxPartial i a x * φ x := by
  unfold boxPartial
  rw [fderiv_mul (ha.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  change a x * fderiv ℝ φ x (Pi.single i 1) + φ x * fderiv ℝ a x (Pi.single i 1) = _
  rw [mul_comm (φ x)]

private theorem integrable_test_mul (hu : LocallyIntegrableOn u Ω volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x ↦ u x * φ x) volume := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right u φ).trans (subset_tsupport φ))).mp
  change Integrable (u * φ) (volume.restrict (tsupport φ))
  rw [mul_comm]
  exact (hu.integrableOn_compact_subset hs hc).mul_of_top_right
    (hφ.memLp_top_of_hasCompactSupport hc _)

private theorem locallyIntegrableOn_mul_continuous
    (hu : LocallyIntegrableOn u Ω volume) (ha : Continuous a) :
    LocallyIntegrableOn (fun x ↦ a x * u x) Ω volume := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := hu x hx
  let t := {y | ‖a y‖ < ‖a x‖ + 1}
  have ht : IsOpen t := isOpen_lt ha.norm continuous_const
  have hxt : x ∈ t := lt_add_of_pos_right _ zero_lt_one
  have hm : MemLp a ⊤ (volume.restrict t) :=
    memLp_top_of_bound ha.aestronglyMeasurable (‖a x‖ + 1)
      (ae_restrict_of_forall_mem ht.measurableSet fun _ hy ↦ le_of_lt hy)
  refine ⟨s ∩ t, Filter.inter_mem hs (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)), ?_⟩
  change Integrable (a * u) (volume.restrict (s ∩ t))
  rw [mul_comm]
  exact (hi.mono_set inter_subset_left).mul_of_top_left
    (hm.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))

private theorem test_integral_eq_restrict (hs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * φ x) = ∫ x, u x * φ x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)))

namespace HasWeakPartialOn

/-- The input of a weak partial relation is locally integrable. -/
theorem locallyIntegrableOn (h : HasWeakPartialOn Ω i u v) :
    LocallyIntegrableOn u Ω volume := h.1

/-- The weak partial derivative is locally integrable. -/
theorem locallyIntegrableOn_partial (h : HasWeakPartialOn Ω i u v) :
    LocallyIntegrableOn v Ω volume := h.2.1

/-- The integration by parts identity on any compact smooth test supported in the domain. -/
theorem test (h : HasWeakPartialOn Ω i u v) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x, u x * boxPartial i φ x) = -∫ x, v x * φ x :=
  h.2.2 φ hφ hc hs

/-- A weak derivative restricts to a smaller domain. -/
theorem mono (h : HasWeakPartialOn Ω i u v) (hU : U ⊆ Ω) :
    HasWeakPartialOn U i u v :=
  ⟨h.1.mono_set hU, h.2.1.mono_set hU, fun _ hd hc hs ↦ h.test hd hc (hs.trans hU)⟩

/-- Weak partial differentiation commutes with addition. -/
theorem add (h : HasWeakPartialOn Ω i u v) (h' : HasWeakPartialOn Ω i u' v') :
    HasWeakPartialOn Ω i (u + u') (v + v') := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  intro φ hd hc hs
  have hdc := continuous_boxPartial hd i
  have hcs := hasCompactSupport_boxPartial hc i
  have hds := (tsupport_boxPartial_subset i φ).trans hs
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (integrable_test_mul h.1 hdc hcs hds) (integrable_test_mul h'.1 hdc hcs hds),
    integral_add (integrable_test_mul h.2.1 hd.continuous hc hs)
      (integrable_test_mul h'.2.1 hd.continuous hc hs), h.test hd hc hs, h'.test hd hc hs, neg_add]

/-- Weak partial differentiation commutes with real scalar multiplication. -/
theorem smul (h : HasWeakPartialOn Ω i u v) (c : ℝ) :
    HasWeakPartialOn Ω i (c • u) (c • v) := by
  refine ⟨h.1.smul c, h.2.1.smul c, ?_⟩
  intro φ hd hc hs
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.test hd hc hs, mul_neg]

/-- The weak partial derivative of zero is zero. -/
theorem zero (Ω : Set (Fin 4 → ℝ)) (i : Fin 4) :
    HasWeakPartialOn Ω i 0 0 := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ _ _ _ ↦ ?_⟩
  simp

/-- Weak partial differentiation commutes with finite sums. -/
theorem finset_sum {α : Type*} (s : Finset α) {f g : α → (Fin 4 → ℝ) → ℝ}
    (h : ∀ j ∈ s, HasWeakPartialOn Ω i (f j) (g j)) :
    HasWeakPartialOn Ω i (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero Ω i
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- Changing either representative on a set of volume zero in the domain preserves the relation. -/
theorem congr (h : HasWeakPartialOn Ω i u v)
    (hu : u =ᵐ[volume.restrict Ω] u') (hv : v =ᵐ[volume.restrict Ω] v') :
    HasWeakPartialOn Ω i u' v' := by
  refine ⟨h.1.congr hu, h.2.1.congr hv, ?_⟩
  intro φ hd hc hs
  have hds := (tsupport_boxPartial_subset i φ).trans hs
  rw [← test_integral_eq_restrict (u := u') hds, ← test_integral_eq_restrict (u := v') hs]
  have he₁ : (fun x ↦ u x * boxPartial i φ x) =ᵐ[volume.restrict Ω]
      (fun x ↦ u' x * boxPartial i φ x) :=
    hu.mono fun x hx ↦ congrArg (· * boxPartial i φ x) hx
  have he₂ : (fun x ↦ v x * φ x) =ᵐ[volume.restrict Ω] (fun x ↦ v' x * φ x) :=
    hv.mono fun x hx ↦ congrArg (· * φ x) hx
  rw [← integral_congr_ae he₁, ← integral_congr_ae he₂,
    test_integral_eq_restrict hds, test_integral_eq_restrict hs]
  exact h.test hd hc hs

private theorem test_mul_smooth (h : HasWeakPartialOn Ω i u v) (ha : ContDiff ℝ ∞ a)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport a ∩ tsupport φ ⊆ Ω) :
    (∫ x, (a x * u x) * boxPartial i φ x) =
      -∫ x, (a x * v x + boxPartial i a x * u x) * φ x := by
  have ht : tsupport (a * φ) ⊆ Ω :=
    (subset_inter tsupport_mul_subset_left tsupport_mul_subset_right).trans hs
  have ht₁ : tsupport (fun x ↦ a x * boxPartial i φ x) ⊆ Ω :=
    (subset_inter tsupport_mul_subset_left
      (tsupport_mul_subset_right.trans (tsupport_boxPartial_subset i φ))).trans hs
  have ht₂ : tsupport (fun x ↦ boxPartial i a x * φ x) ⊆ Ω :=
    (subset_inter (tsupport_mul_subset_left.trans (tsupport_boxPartial_subset i a))
      tsupport_mul_subset_right).trans hs
  have h₁ := integrable_test_mul h.1 (ha.continuous.mul (continuous_boxPartial hd i))
    ((hasCompactSupport_boxPartial hc i).of_isClosed_subset (isClosed_tsupport _)
      tsupport_mul_subset_right) ht₁
  have h₂ := integrable_test_mul h.1 ((continuous_boxPartial ha i).mul hd.continuous)
    (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) ht₂
  have h₃ := integrable_test_mul h.2.1 (ha.mul hd).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) ht
  simp only [Pi.mul_apply] at h₁ h₂
  have hid :
      (∫ x, u x * (a x * boxPartial i φ x)) + (∫ x, u x * (boxPartial i a x * φ x)) =
        -∫ x, v x * (a x * φ x) := by
    rw [← integral_add h₁ h₂]
    simp only [← mul_add, ← boxPartial_mul ha hd]
    exact h.test (φ := a * φ) (ha.mul hd)
      (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right) ht
  calc
    _ = (∫ x, u x * (a x * boxPartial i φ x)) := by
      congr 1
      funext x
      ring
    _ = -((∫ x, v x * (a x * φ x)) + ∫ x, u x * (boxPartial i a x * φ x)) := by
      rw [neg_add, ← sub_eq_add_neg]
      exact eq_sub_iff_add_eq.mpr hid
    _ = _ := by
      rw [← integral_add h₃ h₂]
      congr 2
      funext x
      ring

/-- Multiplication by a smooth coefficient satisfies the weak Leibniz rule. -/
theorem mul_smooth (h : HasWeakPartialOn Ω i u v) (ha : ContDiff ℝ ∞ a) :
    HasWeakPartialOn Ω i (fun x ↦ a x * u x)
      (fun x ↦ a x * v x + boxPartial i a x * u x) := by
  refine ⟨locallyIntegrableOn_mul_continuous h.1 ha.continuous,
    (locallyIntegrableOn_mul_continuous h.2.1 ha.continuous).add
      (locallyIntegrableOn_mul_continuous h.1 (continuous_boxPartial ha i)), ?_⟩
  exact fun _ hd hc hs ↦ h.test_mul_smooth ha hd hc (inter_subset_right.trans hs)

/-- A compact smooth cutoff supported inside the domain gives a global weak partial identity.
The extended function and derivative are given by the displayed products, which vanish outside
the original domain. -/
theorem cutoff (h : HasWeakPartialOn Ω i u v) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ Ω) :
    HasWeakPartialOn univ i (fun x ↦ a x * u x)
      (fun x ↦ a x * v x + boxPartial i a x * u x) := by
  have h₁ := integrable_test_mul h.1 ha.continuous hc hs
  have h₂ := integrable_test_mul h.2.1 ha.continuous hc hs
  have h₃ := integrable_test_mul h.1 (continuous_boxPartial ha i)
    (hasCompactSupport_boxPartial hc i) ((tsupport_boxPartial_subset i a).trans hs)
  refine ⟨?_, ?_, fun _ hd ht _ ↦ h.test_mul_smooth ha hd ht (inter_subset_left.trans hs)⟩
  · simpa only [mul_comm] using h₁.locallyIntegrable.locallyIntegrableOn univ
  · have hsum : Integrable (fun x ↦ v x * a x + u x * boxPartial i a x) volume :=
      h₂.add h₃
    simpa only [mul_comm] using hsum.locallyIntegrable.locallyIntegrableOn univ

/-- Two weak partial derivatives of the same function agree almost everywhere on an open domain. -/
theorem unique (h : HasWeakPartialOn Ω i u v) (h' : HasWeakPartialOn Ω i u v')
    (hΩ : IsOpen Ω) : v =ᵐ[volume.restrict Ω] v' := by
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.sub h'.2.1)
    (fun φ hd hc hs ↦ by
      have hpair := (h.test hd hc hs).symm.trans (h'.test hd hc hs)
      simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
      rw [integral_sub
        (by simpa only [mul_comm] using integrable_test_mul h.2.1 hd.continuous hc hs)
        (by simpa only [mul_comm] using integrable_test_mul h'.2.1 hd.continuous hc hs)]
      simp only [mul_comm (φ _)]
      exact sub_eq_zero.mpr (neg_inj.mp hpair))
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 hz] with x hx
  exact sub_eq_zero.mp hx

end HasWeakPartialOn

/-- On an open domain, the weak partial relation is equivalent to the global weak
identities for all compact smooth cutoffs, provided the two original functions are
locally integrable on the domain. -/
theorem hasWeakPartialOn_iff_cutoff (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω volume) (hv : LocallyIntegrableOn v Ω volume) :
    HasWeakPartialOn Ω i u v ↔
      ∀ a : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ Ω →
        HasWeakPartialOn univ i (fun x ↦ a x * u x)
          (fun x ↦ a x * v x + boxPartial i a x * u x) := by
  constructor
  · exact fun h _ hd hc hs ↦ h.cutoff hd hc hs
  · intro h
    refine ⟨hu, hv, ?_⟩
    intro φ hd hc hs
    obtain ⟨V, hV, hφV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hc hΩ hs
    obtain ⟨W, hW, hVW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hVc hΩ hVΩ
    obtain ⟨a, ha, -, hsa, hOne⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hW isClosed_closure hVW
    have hsupp : tsupport a = closure W := congrArg closure hsa
    have ha_one (x : Fin 4 → ℝ) (hx : x ∈ V) : a x = 1 :=
      (hOne x).mp (subset_closure hx)
    have hpartial (x : Fin 4 → ℝ) (hx : x ∈ V) : boxPartial i a x = 0 := by
      have he : a =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
        Filter.Eventually.mono (hV.mem_nhds hx) fun y hy ↦ ha_one y hy
      simp only [boxPartial, he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
      rfl
    have hac : HasCompactSupport a := show IsCompact (tsupport a) from hsupp ▸ hWc
    have hglobal := (h a ha hac (hsupp ▸ hWΩ)).test hd hc (subset_univ _)
    have h₁ : (∫ x, (a x * u x) * boxPartial i φ x) = ∫ x, u x * boxPartial i φ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ V
      · rw [ha_one x hx, one_mul]
      · have hz := image_eq_zero_of_notMem_tsupport
          (fun hmem ↦ hx (hφV (tsupport_boxPartial_subset i φ hmem)))
        rw [hz, mul_zero, mul_zero]
    have h₂ : (∫ x, (a x * v x + boxPartial i a x * u x) * φ x) = ∫ x, v x * φ x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ V
      · rw [ha_one x hx, hpartial x hx, one_mul, zero_mul, add_zero]
      · have hz := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx (hφV hmem))
        rw [hz, mul_zero, mul_zero]
    exact h₁.symm.trans (hglobal.trans (congrArg Neg.neg h₂))

end NLW
