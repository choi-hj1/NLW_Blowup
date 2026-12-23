module

public import NLW.Acoustic.OutgoingTwoLevelBootstrap
public import NLW.Acoustic.FinitePhysicalSlabAgreement
import all NLW.Acoustic.FinitePhysicalDiskEnergy

/-! # Global and localized cap norms for outward continuation

Comparison between the global `L²` word sums used by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget` and the localized
weighted cap energies bounded by `finiteAcousticDisk_commuted_weighted_energy`.

Given a finite cover of the unit sphere by caps on which nonnegative
localization weights (bounded above by `1`) are each at least `c > 0`, the sum
of the weights is everywhere at least `c`. Integrating against any nonnegative
continuous energy density bounds the global integral by `c⁻¹` times the sum of
the localized weighted integrals, and bounds each localized integral by the
global one. Specializations cover smooth moving disk cutoffs, mass-matrix
densities, the buffered cover from `outgoing_comparison_buffered_cover`, and the
square-root word sums over `graphWordsThrough Letter (m - 1)`.
-/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "WordL2" => L2Array (Fin 6) outerTransverseMeasure

private theorem cap_integrable {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  have : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_finiteAcousticDiskDensity (A : C(X, Mat)) (u : C(X, Vec)) :
    Continuous (fun x ↦ finiteAcousticDiskDensity (A x) (u x)) := by
  unfold finiteAcousticDiskDensity
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

private theorem continuous_sum_sq (u : C(X, Vec)) :
    Continuous (fun x ↦ ∑ j : Fin 6, u x j ^ 2) := by
  fun_prop

private theorem sqrt_sum_le_sum_sqrt {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    √(∑ a ∈ s, f a) ≤ ∑ a ∈ s, √(f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hrhs : 0 ≤ √(f a) + ∑ b ∈ s, √(f b) :=
      add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun b _ ↦ Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs, ?_⟩
    have hsq : ∑ b ∈ s, f b ≤ (∑ b ∈ s, √(f b)) ^ 2 := (Real.sqrt_le_iff.mp (ih hfs)).2
    have hprod : 0 ≤ 2 * √(f a) * ∑ b ∈ s, √(f b) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun b _ ↦ Real.sqrt_nonneg _)
    rw [add_sq]
    calc
      f a + ∑ b ∈ s, f b ≤ (√(f a)) ^ 2 + (∑ b ∈ s, √(f b)) ^ 2 := by
        rw [Real.sq_sqrt hfa]
        exact add_le_add le_rfl hsq
      _ ≤ (√(f a)) ^ 2 + 2 * √(f a) * ∑ b ∈ s, √(f b) + (∑ b ∈ s, √(f b)) ^ 2 := by
        linarith only [hprod]

/-- If a finite collection of balls covers the unit sphere and each nonnegative
localization weight is at least `c` on its ball, then the sum of the weights is
at least `c` everywhere on the transverse section. -/
theorem sum_weight_ge_of_cap_cover {ι : Type*} [Fintype ι] {c : ℝ}
    (pole : ι → UnitSphere) (r : ι → ℝ) (hcover : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) (r i))
    {w : ι → X → ℝ} (hw0 : ∀ i x, 0 ≤ w i x)
    (hwc : ∀ i x, x.2 ∈ ball (pole i) (r i) → c ≤ w i x) :
    ∀ x : X, c ≤ ∑ i, w i x := by
  intro x
  obtain ⟨i, hi⟩ := hcover x.2
  exact (hwc i x hi).trans (Finset.single_le_sum (fun j _ ↦ hw0 j x) (Finset.mem_univ i))

/-- Applying `outgoing_comparison_buffered_cover` yields a uniform positive lower
bound on the sum of localization weights attached to the buffered caps. -/
theorem sum_weight_ge_of_outgoing_comparison_buffered_cover
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {ε J K Rstart b d c : ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hK : 0 ≤ K) (hRstart : 1 ≤ Rstart) (hb : b ≤ 3 / 2)
    (hd : 0 ≤ d) (hsmall : ε ≤ ((d + 4 * K + 1) ^ (256 : ℕ))⁻¹)
    (pole : ι₁ ⊕ ι₂ → UnitSphere)
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i)
      (Sum.elim (fun _ ↦ ε ^ (-(1 : ℝ) / 256) + d) (fun _ ↦ 1 / 4) i / J))
    {w : ι₁ ⊕ ι₂ → X → ℝ} (hw0 : ∀ i x, 0 ≤ w i x)
    (hwc : ∀ i x, x.2 ∈ ball (pole i)
      ((Sum.elim (fun _ ↦ 2 * ε ^ (-(1 : ℝ) / 256)) (fun _ ↦ 4 * K + 2) i - 4 * K) / J) →
        c ≤ w i x) :
    ∀ x : X, c ≤ ∑ i, w i x := by
  obtain ⟨_, hcover⟩ := outgoing_comparison_buffered_cover hε hJ hK hRstart hb hd hsmall pole hnet
  exact sum_weight_ge_of_cap_cover pole _ hcover hw0 hwc

/-- Lemma B.4(ii), continuation of the solution: for localization weights bounded above by `1` whose
sum is everywhere at least `c > 0`, the global integral of a nonnegative continuous density is at
most `c⁻¹` times the sum of its localized weighted integrals, and each localized integral is at most
the global one. -/
theorem global_integral_le_inv_mul_sum_localized {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : 0 < c) {w : ι → X → ℝ} (hw : ∀ i, Continuous (w i))
    (hw1 : ∀ i x, w i x ≤ 1)
    (hcov : ∀ x, c ≤ ∑ i, w i x) {e : X → ℝ} (he : Continuous e)
    (he0 : ∀ x, 0 ≤ e x) :
    (∫ x, e x ∂μ) ≤ c⁻¹ * (∑ i, ∫ x, w i x * e x ∂μ) ∧
      ∀ i, (∫ x, w i x * e x ∂μ) ≤ ∫ x, e x ∂μ := by
  have hwe (i : ι) : Integrable (fun x ↦ w i x * e x) μ := cap_integrable ((hw i).mul he)
  have hei : Integrable e μ := cap_integrable he
  constructor
  · rw [← integral_finsetSum Finset.univ (fun i _ ↦ hwe i), ← integral_const_mul]
    apply integral_mono hei ((integrable_finsetSum Finset.univ (fun i _ ↦ hwe i)).const_mul c⁻¹)
    intro x
    change e x ≤ c⁻¹ * ∑ i, w i x * e x
    rw [← Finset.sum_mul]
    calc
      e x = c⁻¹ * (c * e x) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ((∑ i, w i x) * e x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcov x) (he0 x))
          (inv_nonneg.mpr hc.le)
  · intro i
    apply integral_mono (hwe i) hei
    intro x
    exact mul_le_of_le_one_left (he0 x) (hw1 i x)

/-- Comparison for the smooth moving-cutoff weighted integrals appearing in
`finiteAcousticDisk_commuted_weighted_energy`. -/
theorem global_integral_le_inv_mul_sum_cutoff_weighted {ι : Type*} [Fintype ι]
    {c t : ℝ} (hc : 0 < c) (n : ℕ) (H : ι → ℝ → ℝ) (height : ι → X → ℝ)
    (hh : ∀ i, Continuous (height i))
    {ρ : ι → X → ℝ} (hρ : ∀ i, Continuous (ρ i))
    (hρ0 : ∀ i x, 0 ≤ ρ i x) (hρ1 : ∀ i x, ρ i x ≤ 1)
    (hcov : ∀ x, c ≤ ∑ i, finiteAcousticDiskCutoff n (H i) (height i) t x * ρ i x)
    {e : X → ℝ} (he : Continuous e) (he0 : ∀ x, 0 ≤ e x) :
    (∫ x, e x ∂μ) ≤
        c⁻¹ * (∑ i, ∫ x, finiteAcousticDiskCutoff n (H i) (height i) t x * (ρ i x * e x) ∂μ) ∧
      ∀ i, (∫ x, finiteAcousticDiskCutoff n (H i) (height i) t x * (ρ i x * e x) ∂μ) ≤
        ∫ x, e x ∂μ := by
  have hχc (i : ι) : Continuous (finiteAcousticDiskCutoff n (H i) (height i) t) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul ((hh i).sub continuous_const))
  have h := global_integral_le_inv_mul_sum_localized hc
    (w := fun i x ↦ finiteAcousticDiskCutoff n (H i) (height i) t x * ρ i x)
    (fun i ↦ (hχc i).mul (hρ i))
    (fun i x ↦ (mul_le_of_le_one_left (hρ0 i x) (Real.smoothTransition.le_one _)).trans (hρ1 i x))
    hcov he he0
  simpa only [mul_assoc] using h

/-- Comparison between the global Euclidean `L²` integral and the localized
weighted mass-matrix energies when the mass matrix is uniformly coercive and
bounded on the transverse section. -/
theorem global_euclidean_le_inv_mul_sum_disk_weighted {ι : Type*} [Fintype ι]
    {c cM CM : ℝ} (hc : 0 < c) (hcM : 0 < cM)
    {w : ι → X → ℝ} (hw : ∀ i, Continuous (w i))
    (hw1 : ∀ i x, w i x ≤ 1)
    (hcov : ∀ x, c ≤ ∑ i, w i x)
    (A : C(X, Mat)) (u : C(X, Vec))
    (hlo : ∀ x, cM * (∑ j : Fin 6, u x j ^ 2) ≤ finiteAcousticDiskDensity (A x) (u x))
    (hhi : ∀ x, finiteAcousticDiskDensity (A x) (u x) ≤ CM * (∑ j : Fin 6, u x j ^ 2)) :
    (∫ x, ∑ j : Fin 6, u x j ^ 2 ∂μ) ≤
        (c * cM)⁻¹ * (∑ i, ∫ x, w i x * finiteAcousticDiskDensity (A x) (u x) ∂μ) ∧
      ∀ i, (∫ x, w i x * finiteAcousticDiskDensity (A x) (u x) ∂μ) ≤
        CM * (∫ x, ∑ j : Fin 6, u x j ^ 2 ∂μ) := by
  have heu : Continuous (fun x ↦ ∑ j : Fin 6, u x j ^ 2) := continuous_sum_sq u
  have hde : Continuous (fun x ↦ finiteAcousticDiskDensity (A x) (u x)) :=
    continuous_finiteAcousticDiskDensity A u
  have hde0 (x : X) : 0 ≤ finiteAcousticDiskDensity (A x) (u x) :=
    (mul_nonneg hcM.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).trans (hlo x)
  obtain ⟨hglob, hloc⟩ := global_integral_le_inv_mul_sum_localized hc hw hw1 hcov hde hde0
  constructor
  · have hmass : (∫ x, ∑ j : Fin 6, u x j ^ 2 ∂μ) ≤
        cM⁻¹ * (∫ x, finiteAcousticDiskDensity (A x) (u x) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_mono (cap_integrable heu) ((cap_integrable hde).const_mul cM⁻¹)
      intro x
      change ∑ j : Fin 6, u x j ^ 2 ≤ cM⁻¹ * finiteAcousticDiskDensity (A x) (u x)
      calc
        ∑ j : Fin 6, u x j ^ 2 = cM⁻¹ * (cM * ∑ j : Fin 6, u x j ^ 2) := by field_simp [hcM.ne']
        _ ≤ cM⁻¹ * finiteAcousticDiskDensity (A x) (u x) :=
          mul_le_mul_of_nonneg_left (hlo x) (inv_nonneg.mpr hcM.le)
    calc
      (∫ x, ∑ j : Fin 6, u x j ^ 2 ∂μ)
          ≤ cM⁻¹ * (c⁻¹ * ∑ i, ∫ x, w i x * finiteAcousticDiskDensity (A x) (u x) ∂μ) :=
        hmass.trans (mul_le_mul_of_nonneg_left hglob (inv_nonneg.mpr hcM.le))
      _ = (c * cM)⁻¹ * ∑ i, ∫ x, w i x * finiteAcousticDiskDensity (A x) (u x) ∂μ := by
        field_simp [hc.ne', hcM.ne']
  · intro i
    have hupper : (∫ x, finiteAcousticDiskDensity (A x) (u x) ∂μ) ≤
        CM * (∫ x, ∑ j : Fin 6, u x j ^ 2 ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono (cap_integrable hde) ((cap_integrable heu).const_mul CM) hhi
    exact (hloc i).trans hupper

/-- Lemma B.4(ii), continuation of the solution
(`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`): comparison between the global `L²`
word sum over `graphWordsThrough Letter (m - 1)` and the localized weighted cap word sums. Gives
both the squared bounds (global `≤ c⁻¹` times sum over caps, each cap `≤` global) and the
square-root bound in the shape required by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`. -/
theorem global_word_sum_sq_compare_localized {ι : Type*} [Fintype ι] {m : ℕ} {c : ℝ}
    (hc : 0 < c) {w : ι → X → ℝ} (hw : ∀ i, Continuous (w i))
    (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i x, w i x ≤ 1)
    (hcov : ∀ x, c ≤ ∑ i, w i x)
    (d : List Letter → WordL2) (e : List Letter → X → ℝ)
    (he : ∀ v ∈ graphWordsThrough Letter (m - 1), Continuous (e v))
    (he0 : ∀ v ∈ graphWordsThrough Letter (m - 1), ∀ x, 0 ≤ e v x)
    (hnorm : ∀ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 = ∫ x, e v x ∂μ) :
    (∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
        c⁻¹ * (∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ∧
      (∀ i, (∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ≤
        ∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ∧
      √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
        √(c⁻¹) * (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) := by
  classical
  have hpoint (v : List Letter) (hv : v ∈ graphWordsThrough Letter (m - 1)) :=
    global_integral_le_inv_mul_sum_localized hc hw hw1 hcov (he v hv) (he0 v hv)
  have hsq : (∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
      c⁻¹ * (∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) := by
    calc
      (∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2)
          = ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, e v x ∂μ :=
        Finset.sum_congr rfl (fun v hv ↦ hnorm v hv)
      _ ≤ ∑ v ∈ graphWordsThrough Letter (m - 1), c⁻¹ * (∑ i, ∫ x, w i x * e v x ∂μ) :=
        Finset.sum_le_sum (fun v hv ↦ (hpoint v hv).1)
      _ = c⁻¹ * (∑ v ∈ graphWordsThrough Letter (m - 1), ∑ i, ∫ x, w i x * e v x ∂μ) := by
        rw [Finset.mul_sum]
      _ = c⁻¹ * (∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) := by
        rw [Finset.sum_comm]
  have hloc (i : ι) : (∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ≤
      ∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 := by
    calc
      (∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)
          ≤ ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, e v x ∂μ :=
        Finset.sum_le_sum (fun v hv ↦ (hpoint v hv).2 i)
      _ = ∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 :=
        Finset.sum_congr rfl (fun v hv ↦ (hnorm v hv).symm)
  have hcap0 (i : ι) : 0 ≤ ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ :=
    Finset.sum_nonneg (fun v hv ↦ integral_nonneg (fun x ↦ mul_nonneg (hw0 i x) (he0 v hv x)))
  have hroot : √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
      √(c⁻¹) * (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) := by
    calc
      √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2)
          ≤ √(c⁻¹ * (∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) :=
        Real.sqrt_le_sqrt hsq
      _ = √(c⁻¹) * √(∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) :=
        Real.sqrt_mul (inv_nonneg.mpr hc.le) _
      _ ≤ √(c⁻¹) * (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (sqrt_sum_le_sum_sqrt Finset.univ _ (fun i _ ↦ hcap0 i)) (Real.sqrt_nonneg _)
  exact ⟨hsq, hloc, hroot⟩

/-- Lemma B.4(ii), continuation of the solution: combines `outgoing_comparison_buffered_cover` with
`global_word_sum_sq_compare_localized` to bound the global word-norm sum required by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget` directly from localized cap word sums
on the buffered cover of Section 6.3. -/
theorem global_word_sum_sq_compare_outgoing_buffered_cover
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {m : ℕ} {ε J K Rstart b dR c : ℝ}
    (hε : 0 < ε) (hJ : 0 < J) (hK : 0 ≤ K) (hRstart : 1 ≤ Rstart) (hb : b ≤ 3 / 2)
    (hdR : 0 ≤ dR) (hsmall : ε ≤ ((dR + 4 * K + 1) ^ (256 : ℕ))⁻¹) (hc : 0 < c)
    (pole : ι₁ ⊕ ι₂ → UnitSphere)
    (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i)
      (Sum.elim (fun _ ↦ ε ^ (-(1 : ℝ) / 256) + dR) (fun _ ↦ 1 / 4) i / J))
    {w : ι₁ ⊕ ι₂ → X → ℝ} (hw : ∀ i, Continuous (w i))
    (hw0 : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i x, w i x ≤ 1)
    (hwc : ∀ i x, x.2 ∈ ball (pole i)
      ((Sum.elim (fun _ ↦ 2 * ε ^ (-(1 : ℝ) / 256)) (fun _ ↦ 4 * K + 2) i - 4 * K) / J) →
        c ≤ w i x)
    (d : List Letter → WordL2) (e : List Letter → X → ℝ)
    (he : ∀ v ∈ graphWordsThrough Letter (m - 1), Continuous (e v))
    (he0 : ∀ v ∈ graphWordsThrough Letter (m - 1), ∀ x, 0 ≤ e v x)
    (hnorm : ∀ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2 = ∫ x, e v x ∂μ) :
    (∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
        c⁻¹ * (∑ i, ∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ∧
      (∀ i, (∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ) ≤
        ∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ∧
      √(∑ v ∈ graphWordsThrough Letter (m - 1), ‖d v‖ ^ 2) ≤
        √(c⁻¹) * (∑ i, √(∑ v ∈ graphWordsThrough Letter (m - 1), ∫ x, w i x * e v x ∂μ)) := by
  have hcov := sum_weight_ge_of_outgoing_comparison_buffered_cover
    hε hJ hK hRstart hb hdR hsmall pole hnet hw0 hwc
  exact global_word_sum_sq_compare_localized hc hw hw0 hw1 hcov d e he he0 hnorm

end NLW
