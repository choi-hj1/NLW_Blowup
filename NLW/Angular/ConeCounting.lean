module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Counting quadratic forms with disjoint high frequencies -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace NLW

/-- Individual low parts bounded in norm by the input and high parts bounded in total
squared norm give a cone-counting estimate for at most `4 * N` quadratic forms. -/
theorem norm_sum_inner_family_low_add_high_le {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (s : Finset ι) (N : ℕ) (hcard : s.card ≤ 4 * N)
    (W : ι → E →L[𝕜] E) (U : E) (V H : ι → E) (M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ i ∈ s, ‖W i‖ ≤ M)
    (hV : ∀ i ∈ s, ‖V i‖ ≤ ‖U‖) (hH : ∑ i ∈ s, ‖H i‖ ^ 2 ≤ ‖U‖ ^ 2)
    (e : ι → ℝ) (he : ∀ i ∈ s, ‖⟪W i (V i), V i⟫_𝕜‖ ≤ e i * ‖U‖ ^ 2) :
    ‖∑ i ∈ s, ⟪W i (V i + H i), V i + H i⟫_𝕜‖ ≤
      ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M + ∑ i ∈ s, e i) * ‖U‖ ^ 2 := by
  have hpair (i : ι) (hi : i ∈ s) (x y : E) :
      ‖⟪W i x, y⟫_𝕜‖ ≤ M * ‖x‖ * ‖y‖ :=
    (norm_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_right
        (((W i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hW i hi) (norm_nonneg _)))
        (norm_nonneg _)
  have hcount : (s.card : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hcard
  have hsqrt : 0 ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_nonneg _
  have hsum : ∑ i ∈ s, ‖H i‖ ≤ Real.sqrt (4 * (N : ℝ)) * ‖U‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hsqrt (norm_nonneg _))
    calc
      (∑ i ∈ s, ‖H i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖H i‖ ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖H i‖)
      _ ≤ (4 * (N : ℝ)) * ‖U‖ ^ 2 :=
        mul_le_mul hcount hH (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (Real.sqrt (4 * (N : ℝ)) * ‖U‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hterm (i : ι) (hi : i ∈ s) :
      ‖⟪W i (V i + H i), V i + H i⟫_𝕜‖ ≤
        e i * ‖U‖ ^ 2 + (2 * M * ‖U‖ * ‖H i‖ + M * ‖H i‖ ^ 2) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    calc
      _ ≤ ‖⟪W i (V i), V i⟫_𝕜‖ + ‖⟪W i (V i), H i⟫_𝕜‖ +
            (‖⟪W i (H i), V i⟫_𝕜‖ + ‖⟪W i (H i), H i⟫_𝕜‖) :=
        (norm_add_le _ _).trans <|
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ (e i * ‖U‖ ^ 2 + M * ‖V i‖ * ‖H i‖) +
            (M * ‖H i‖ * ‖V i‖ + M * ‖H i‖ * ‖H i‖) :=
        add_le_add (add_le_add (he i hi) (hpair i hi (V i) (H i)))
          (add_le_add (hpair i hi (H i) (V i)) (hpair i hi (H i) (H i)))
      _ = e i * ‖U‖ ^ 2 + (2 * M * ‖H i‖ * ‖V i‖ + M * ‖H i‖ ^ 2) := by ring
      _ ≤ e i * ‖U‖ ^ 2 + (2 * M * ‖H i‖ * ‖U‖ + M * ‖H i‖ ^ 2) :=
        add_le_add le_rfl
          (add_le_add (mul_le_mul_of_nonneg_left (hV i hi)
            (mul_nonneg (mul_nonneg zero_le_two hM) (norm_nonneg (H i)))) le_rfl)
      _ = _ := by rw [mul_right_comm (2 * M)]
  calc
    _ ≤ ∑ i ∈ s, ‖⟪W i (V i + H i), V i + H i⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (e i * ‖U‖ ^ 2 + (2 * M * ‖U‖ * ‖H i‖ + M * ‖H i‖ ^ 2)) :=
      Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, e i) * ‖U‖ ^ 2 + ((2 * M * ‖U‖) * ∑ i ∈ s, ‖H i‖ +
          M * ∑ i ∈ s, ‖H i‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]
    _ ≤ (∑ i ∈ s, e i) * ‖U‖ ^ 2 + ((2 * M * ‖U‖) * (Real.sqrt (4 * (N : ℝ)) * ‖U‖) +
          M * ‖U‖ ^ 2) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hH hM))
    _ = _ := by ring

/-- Cone counting when all quadratic forms share a single low part. -/
theorem norm_sum_inner_low_add_high_le {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (s : Finset ι) (N : ℕ) (hcard : s.card ≤ 4 * N)
    (W : ι → E →L[𝕜] E) (U V : E) (H : ι → E) (M : ℝ) (hM : 0 ≤ M)
    (hW : ∀ i ∈ s, ‖W i‖ ≤ M)
    (hV : ‖V‖ ≤ ‖U‖) (hH : ∑ i ∈ s, ‖H i‖ ^ 2 ≤ ‖U‖ ^ 2)
    (e : ι → ℝ) (he : ∀ i ∈ s, ‖⟪W i V, V⟫_𝕜‖ ≤ e i * ‖U‖ ^ 2) :
    ‖∑ i ∈ s, ⟪W i (V + H i), V + H i⟫_𝕜‖ ≤
      ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M + ∑ i ∈ s, e i) * ‖U‖ ^ 2 :=
  norm_sum_inner_family_low_add_high_le s N hcard W U (fun _ => V) H M hM hW
    (fun _ _ => hV) hH e he

/-- Restricting a real cutoff to a set preserves its pointwise bound. -/
theorem abs_indicator_le_one {α : Type*} {B : Set α} {j : α → ℝ}
    (hb : ∀ x, |j x| ≤ 1) (x : α) : |B.indicator j x| ≤ 1 := by
  by_cases hx : x ∈ B
  · simpa only [Set.indicator_of_mem hx] using hb x
  · simp [Set.indicator_of_notMem hx]

section Cutoffs

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem memLp_cutoff (j : α → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (u : Lp F 2 μ) : MemLp (fun x => (j x : ℂ) • u x) 2 μ :=
  (Lp.memLp u).of_le ((Complex.continuous_ofReal.measurable.comp hj).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable u)) <| Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- Pointwise multiplication by a measurable real cutoff of absolute value at most one on
complex-valued or complex Hilbert-space-valued (L^2). -/
noncomputable def l2Cutoff (j : α → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (u : Lp F 2 μ) : Lp F 2 μ :=
  (memLp_cutoff j hj hb u).toLp _

/-- The (L^2) cutoff is represented almost everywhere by the pointwise product. -/
theorem l2Cutoff_coeFn (j : α → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (u : Lp F 2 μ) : l2Cutoff j hj hb u =ᵐ[μ] fun x => (j x : ℂ) • u x :=
  (memLp_cutoff j hj hb u).coeFn_toLp

/-- Multiplication by a cutoff of absolute value at most one is an (L^2) contraction. -/
theorem norm_l2Cutoff_le (j : α → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (u : Lp F 2 μ) : ‖l2Cutoff j hj hb u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [l2Cutoff_coeFn j hj hb u] with x hx
  rw [hx, norm_smul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

/-- A real cutoff can be moved across the (L^2) inner product. -/
theorem inner_l2Cutoff_left (j : α → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (u v : Lp F 2 μ) :
    ⟪l2Cutoff j hj hb u, v⟫_ℂ = ⟪u, l2Cutoff j hj hb v⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l2Cutoff_coeFn j hj hb u, l2Cutoff_coeFn j hj hb v] with x hu hv
  rw [hu, hv, ← RCLike.ofReal_eq_complex_ofReal, inner_smul_real_left, inner_smul_real_right]

private theorem l2_norm_sq_eq_integral (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Outside a common measurable low-frequency set, pointwise cutoffs with disjoint supports
have total squared (L^2) norm bounded by the squared norm of the original input. -/
theorem sum_norm_sq_l2Cutoff_compl_le {ι : Type*} (s : Finset ι) {B : Set α}
    (hB : MeasurableSet B) (J : ι → α → ℝ)
    (hJ : ∀ i, Measurable (J i)) (hb : ∀ i x, |J i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i => Function.support (J i) ∩ Bᶜ))
    (u : Lp F 2 μ) :
    (∑ i ∈ s, ‖l2Cutoff (Bᶜ.indicator (J i)) ((hJ i).indicator hB.compl)
      (abs_indicator_le_one (hb i)) u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  classical
  let H := fun i => l2Cutoff (Bᶜ.indicator (J i)) ((hJ i).indicator hB.compl)
    (abs_indicator_le_one (hb i)) u
  change ∑ i ∈ s, ‖H i‖ ^ 2 ≤ ‖u‖ ^ 2
  simp_rw [l2_norm_sq_eq_integral]
  have hint (v : Lp F 2 μ) : Integrable (fun x => ‖v x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  rw [← integral_finsetSum s (fun i _ => hint (H i))]
  apply integral_mono_ae (integrable_finsetSum s (fun i _ => hint (H i))) (hint u)
  have hrep : ∀ᵐ x ∂μ, ∀ i ∈ s, H i x = ((Bᶜ.indicator (J i) x : ℝ) : ℂ) • u x :=
    s.eventually_all.2 fun i _ => l2Cutoff_coeFn _ _ _ _
  filter_upwards [hrep] with x hx
  change ∑ i ∈ s, ‖H i x‖ ^ 2 ≤ ‖u x‖ ^ 2
  by_cases hone : ∃ i ∈ s, Bᶜ.indicator (J i) x ≠ 0
  · obtain ⟨i, hi, hix⟩ := hone
    have hxB : x ∈ Bᶜ := by
      by_contra h
      exact hix (Set.indicator_of_notMem h _)
    have hix' : x ∈ Function.support (J i) ∩ Bᶜ :=
      ⟨Function.mem_support.mpr (by simpa only [Set.indicator_of_mem hxB] using hix), hxB⟩
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [hx i hi, norm_smul, Complex.norm_real]
      exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).2 <|
        mul_le_of_le_one_left (norm_nonneg _) (abs_indicator_le_one (B := Bᶜ) (hb i) x)
    · intro j hj hji
      have hjx : J j x = 0 := by
        by_contra h
        exact Set.disjoint_left.mp (hdisj.disjoint_of_ne hj hi hji) ⟨h, hxB⟩ hix'
      simp only [hx j hj, Set.indicator_of_mem hxB, hjx, Complex.ofReal_zero, zero_smul,
        norm_zero, zero_pow two_ne_zero]
  · have hzero (i : ι) (hi : i ∈ s) : ‖H i x‖ ^ 2 = 0 := by
      have hi0 : Bᶜ.indicator (J i) x = 0 := by
        by_contra h
        exact hone ⟨i, hi, h⟩
      simp only [hx i hi, hi0, Complex.ofReal_zero, zero_smul, norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero hzero]
    exact sq_nonneg _

end Cutoffs

section Fourier

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Fourier multiplier with real symbol `j` of absolute value at most one, defined
on (L^2) by the Fourier isometry and pointwise multiplication. -/
noncomputable def l2FourierCutoff (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U : Lp (α := X) F 2) : Lp (α := X) F 2 :=
  (Lp.fourierTransformₗᵢ X F).symm (l2Cutoff j hj hb (Lp.fourierTransformₗᵢ X F U))

/-- On the Fourier side a cutoff acts almost everywhere by multiplication by its symbol. -/
theorem fourierTransform_l2FourierCutoff_ae (j : X → ℝ) (hj : Measurable j)
    (hb : ∀ x, |j x| ≤ 1) (U : Lp (α := X) F 2) :
    (Lp.fourierTransformₗᵢ X F (l2FourierCutoff j hj hb U) : X → F) =ᵐ[volume]
      fun x => (j x : ℂ) • Lp.fourierTransformₗᵢ X F U x := by
  rw [l2FourierCutoff, LinearIsometryEquiv.apply_symm_apply]
  exact l2Cutoff_coeFn _ _ _ _

/-- A Fourier cutoff with symbol bounded by one in absolute value is contractive. -/
theorem norm_l2FourierCutoff_le (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U : Lp (α := X) F 2) : ‖l2FourierCutoff j hj hb U‖ ≤ ‖U‖ := by
  simpa only [l2FourierCutoff, LinearIsometryEquiv.norm_map] using
    norm_l2Cutoff_le j hj hb (Lp.fourierTransformₗᵢ X F U)

/-- A Fourier cutoff is additive in its input. -/
theorem l2FourierCutoff_add (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U V : Lp F 2 (volume : Measure X)) :
    l2FourierCutoff j hj hb (U + V) =
      l2FourierCutoff j hj hb U + l2FourierCutoff j hj hb V := by
  let T := Lp.fourierTransformₗᵢ X F
  apply T.injective
  rw [T.map_add]
  apply Lp.ext
  filter_upwards [fourierTransform_l2FourierCutoff_ae j hj hb (U + V),
    fourierTransform_l2FourierCutoff_ae j hj hb U, fourierTransform_l2FourierCutoff_ae j hj hb V,
    Lp.coeFn_add (T (l2FourierCutoff j hj hb U)) (T (l2FourierCutoff j hj hb V)),
    Lp.coeFn_add (T U) (T V)] with x huv hu hv hsum hinput
  rw [huv, T.map_add, hsum]
  change (j x : ℂ) • (T U + T V) x =
    T (l2FourierCutoff j hj hb U) x + T (l2FourierCutoff j hj hb V) x
  rw [hu, hv, hinput]
  exact smul_add _ _ _

/-- A real Fourier cutoff can be moved across the (L^2) inner product. -/
theorem inner_l2FourierCutoff_left (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U V : Lp (α := X) F 2) :
    ⟪l2FourierCutoff j hj hb U, V⟫_ℂ = ⟪U, l2FourierCutoff j hj hb V⟫_ℂ := by
  rw [← (Lp.fourierTransformₗᵢ X F).inner_map_map (l2FourierCutoff j hj hb U) V,
    ← (Lp.fourierTransformₗᵢ X F).inner_map_map U (l2FourierCutoff j hj hb V)]
  simp only [l2FourierCutoff, LinearIsometryEquiv.apply_symm_apply, inner_l2Cutoff_left]

/-- The sharp low-frequency projection for a measurable frequency set. -/
noncomputable def l2FourierProjection (B : Set X) (hB : MeasurableSet B)
    (U : Lp (α := X) F 2) : Lp (α := X) F 2 :=
  l2FourierCutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
    (abs_indicator_le_one fun _ => abs_one.le) U

/-- A sharp frequency projection is contractive. -/
theorem norm_l2FourierProjection_le (B : Set X) (hB : MeasurableSet B)
    (U : Lp (α := X) F 2) : ‖l2FourierProjection B hB U‖ ≤ ‖U‖ :=
  norm_l2FourierCutoff_le _ _ _ U

/-- On the Fourier side the sharp projection acts by the indicator of its frequency set. -/
theorem fourierTransform_l2FourierProjection_ae (B : Set X) (hB : MeasurableSet B)
    (U : Lp (α := X) F 2) :
    (Lp.fourierTransformₗᵢ X F (l2FourierProjection B hB U) : X → F) =ᵐ[volume]
      fun x => ((B.indicator (fun _ => 1) x : ℝ) : ℂ) • Lp.fourierTransformₗᵢ X F U x :=
  fourierTransform_l2FourierCutoff_ae _ _ _ U

/-- A Fourier cutoff of a projected input is fixed by the same sharp projection. -/
theorem l2FourierProjection_cutoff_projection {B : Set X} (hB : MeasurableSet B)
    (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1) (U : Lp (α := X) F 2) :
    l2FourierProjection B hB (l2FourierCutoff j hj hb (l2FourierProjection B hB U)) =
      l2FourierCutoff j hj hb (l2FourierProjection B hB U) := by
  apply (Lp.fourierTransformₗᵢ X F).injective
  apply Lp.ext
  filter_upwards [fourierTransform_l2FourierProjection_ae B hB
    (l2FourierCutoff j hj hb (l2FourierProjection B hB U)),
    fourierTransform_l2FourierCutoff_ae j hj hb (l2FourierProjection B hB U),
    fourierTransform_l2FourierProjection_ae B hB U] with x hproj hcut hlow
  rw [hproj]
  by_cases hx : x ∈ B
  · simp only [Set.indicator_of_mem hx, Complex.ofReal_one, one_smul]
  · simp only [hcut, hlow, Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_smul, smul_zero]

/-- A cutoff applied after removing the sharp projection acts by its symbol restricted to
the complement of the projection set. -/
theorem l2FourierCutoff_sub_projection {B : Set X} (hB : MeasurableSet B)
    (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U : Lp F 2 (volume : Measure X)) :
    l2FourierCutoff j hj hb (U - l2FourierProjection B hB U) =
      l2FourierCutoff (Bᶜ.indicator j) (hj.indicator hB.compl) (abs_indicator_le_one hb) U := by
  let T := Lp.fourierTransformₗᵢ X F
  apply T.injective
  apply Lp.ext
  filter_upwards [fourierTransform_l2FourierCutoff_ae j hj hb (U - l2FourierProjection B hB U),
    fourierTransform_l2FourierCutoff_ae (Bᶜ.indicator j) (hj.indicator hB.compl)
      (abs_indicator_le_one hb) U,
    fourierTransform_l2FourierProjection_ae B hB U,
    Lp.coeFn_sub (T U) (T (l2FourierProjection B hB U))] with x hcut hcompl hproj hsub
  rw [hcut, hcompl, T.map_sub, hsub]
  change (j x : ℂ) • (T U x - T (l2FourierProjection B hB U) x) =
    ((Bᶜ.indicator j x : ℝ) : ℂ) • T U x
  dsimp only [T]
  rw [hproj]
  by_cases hx : x ∈ B
  · have hxc : x ∉ Bᶜ := fun h => h hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hxc, Complex.ofReal_one,
      Complex.ofReal_zero, one_smul, sub_self, smul_zero, zero_smul]
  · have hxc : x ∈ Bᶜ := hx
    simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem hxc, Complex.ofReal_zero,
      zero_smul, sub_zero]

/-- The two parts of a cutoff input are obtained by applying the cutoff to the projected input
and to the complementary input. -/
theorem l2FourierCutoff_eq_low_add_high {B : Set X} (hB : MeasurableSet B)
    (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1)
    (U : Lp F 2 (volume : Measure X)) :
    l2FourierCutoff j hj hb U =
      l2FourierCutoff j hj hb (l2FourierProjection B hB U) +
      l2FourierCutoff j hj hb (U - l2FourierProjection B hB U) := by
  rw [← l2FourierCutoff_add, add_comm (l2FourierProjection B hB U), sub_add_cancel]

/-- A cutoff equal to one on the common frequency set splits into the common sharp projection
and its own Fourier cutoff on the complement. -/
theorem l2FourierCutoff_eq_projection_add_compl {B : Set X} (hB : MeasurableSet B)
    (j : X → ℝ) (hj : Measurable j) (hb : ∀ x, |j x| ≤ 1) (hone : ∀ x ∈ B, j x = 1)
    (U : Lp (α := X) F 2) :
    l2FourierCutoff j hj hb U = l2FourierProjection B hB U +
      l2FourierCutoff (Bᶜ.indicator j) (hj.indicator hB.compl) (abs_indicator_le_one hb) U := by
  apply (Lp.fourierTransformₗᵢ X F).injective
  simp only [map_add, l2FourierProjection, l2FourierCutoff, LinearIsometryEquiv.apply_symm_apply]
  let u := Lp.fourierTransformₗᵢ X F U
  let low := l2Cutoff (B.indicator fun _ => 1) (measurable_const.indicator hB)
    (abs_indicator_le_one fun _ => abs_one.le) u
  let high := l2Cutoff (Bᶜ.indicator j) (hj.indicator hB.compl) (abs_indicator_le_one hb) u
  change l2Cutoff j hj hb u = low + high
  apply Lp.ext
  have hlo : low =ᵐ[volume] fun x => ((B.indicator (fun _ => 1) x : ℝ) : ℂ) • u x :=
    l2Cutoff_coeFn _ _ _ _
  have hhi : high =ᵐ[volume] fun x => ((Bᶜ.indicator j x : ℝ) : ℂ) • u x :=
    l2Cutoff_coeFn _ _ _ _
  filter_upwards [l2Cutoff_coeFn j hj hb u, Lp.coeFn_add low high, hlo, hhi] with x hx hadd hl hh
  rw [hx, hadd]
  change (j x : ℂ) • u x = low x + high x
  rw [hl, hh]
  by_cases hxB : x ∈ B
  · have hxBc : x ∉ Bᶜ := fun h => h hxB
    simp only [hone x hxB, Set.indicator_of_mem hxB, Set.indicator_of_notMem hxBc,
      Complex.ofReal_zero, zero_smul, add_zero]
  · have hxBc : x ∈ Bᶜ := hxB
    simp only [Set.indicator_of_notMem hxB, Set.indicator_of_mem hxBc,
      Complex.ofReal_zero, zero_smul, zero_add]

/-- The squared norms of the high-frequency Fourier multipliers `Jᵢ(1 - Π)` sum to at most
the squared norm of the input. The measurable set `B` specifies the sharp projection `Π`. -/
theorem sum_norm_sq_l2FourierCutoff_compl_le {ι : Type*} (s : Finset ι) {B : Set X}
    (hB : MeasurableSet B) (J : ι → X → ℝ)
    (hJ : ∀ i, Measurable (J i)) (hb : ∀ i x, |J i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i => Function.support (J i) ∩ Bᶜ))
    (U : Lp (α := X) F 2) :
    (∑ i ∈ s, ‖l2FourierCutoff (Bᶜ.indicator (J i)) ((hJ i).indicator hB.compl)
      (abs_indicator_le_one (hb i)) U‖ ^ 2) ≤ ‖U‖ ^ 2 := by
  simpa only [l2FourierCutoff, LinearIsometryEquiv.norm_map] using
    sum_norm_sq_l2Cutoff_compl_le s hB J hJ hb hdisj (Lp.fourierTransformₗᵢ X F U)

/-- Cone counting for sandwiched Fourier cutoffs. The low input of the `i`th form is
`Jᵢ Π U`, which is fixed by the sharp projection `Π` onto `B`. The high input is
`Jᵢ (1 - Π) U`, and the cutoff symbols have disjoint supports outside `B`. -/
theorem norm_sum_inner_l2FourierCutoff_le {ι : Type*} (s : Finset ι) (N : ℕ)
    (hcard : s.card ≤ 4 * N) {B : Set X} (hB : MeasurableSet B)
    (J : ι → X → ℝ) (hJ : ∀ i, Measurable (J i)) (hb : ∀ i x, |J i x| ≤ 1)
    (hdisj : (↑s : Set ι).PairwiseDisjoint (fun i => Function.support (J i) ∩ Bᶜ))
    (W : ι → (Lp (α := X) F 2) →L[ℂ] (Lp (α := X) F 2))
    (U : Lp (α := X) F 2) (M : ℝ) (hM : 0 ≤ M) (hW : ∀ i ∈ s, ‖W i‖ ≤ M)
    (e : ι → ℝ) (he_nonneg : ∀ i ∈ s, 0 ≤ e i)
    (he : ∀ i ∈ s, ∀ V : Lp (α := X) F 2, l2FourierProjection B hB V = V →
      ‖⟪W i V, V⟫_ℂ‖ ≤ e i * ‖V‖ ^ 2) :
    ‖∑ i ∈ s, ⟪l2FourierCutoff (J i) (hJ i) (hb i) (W i (l2FourierCutoff (J i) (hJ i) (hb i) U)),
      U⟫_ℂ‖ ≤ ((1 + 2 * Real.sqrt (4 * (N : ℝ))) * M + ∑ i ∈ s, e i) * ‖U‖ ^ 2 := by
  let V := fun i => l2FourierCutoff (J i) (hJ i) (hb i) (l2FourierProjection B hB U)
  let H := fun i => l2FourierCutoff (J i) (hJ i) (hb i) (U - l2FourierProjection B hB U)
  have hsum :
      (∑ i ∈ s, ⟪l2FourierCutoff (J i) (hJ i) (hb i) (W i (l2FourierCutoff (J i) (hJ i) (hb i) U)),
        U⟫_ℂ) = ∑ i ∈ s, ⟪W i (V i + H i), V i + H i⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_l2FourierCutoff_left, l2FourierCutoff_eq_low_add_high hB]
  have hV (i : ι) : ‖V i‖ ≤ ‖U‖ :=
    (norm_l2FourierCutoff_le (J i) (hJ i) (hb i) _).trans
      (norm_l2FourierProjection_le B hB U)
  have hH : ∑ i ∈ s, ‖H i‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    dsimp only [H]
    simp_rw [l2FourierCutoff_sub_projection hB]
    exact sum_norm_sq_l2FourierCutoff_compl_le s hB J hJ hb hdisj U
  rw [hsum]
  refine norm_sum_inner_family_low_add_high_le s N hcard W U V H M hM hW
    (fun i _ => hV i) hH e ?_
  intro i hi
  exact (he i hi (V i) (l2FourierProjection_cutoff_projection hB (J i) (hJ i) (hb i) U)).trans
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hV i)) (he_nonneg i hi))

end Fourier

end NLW
