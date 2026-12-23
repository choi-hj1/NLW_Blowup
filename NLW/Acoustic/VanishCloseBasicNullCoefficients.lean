module

public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.LogBandPhysicalDrift

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform coefficients of the adjoint operator

Appendix B.4: the coefficients of `D` and `M` have uniformly bounded derivatives and are constant
outside a fixed compact set. Such families form an algebra closed under differentiation, and the
spatial Fourier transforms of their slices have a uniform decay. So all the coefficients of the
expanded operator `𝓛_c^*` have uniform moments.

* `basicNullUniform`: families with uniform derivatives up to order `N` which vanish off `K`.
* `basicNullUniform.exists_fourier_decay`: the uniform decay of the spatial Fourier transforms.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "CT" => ScalarCoordinates 3

/-- A family of smooth functions which vanish at positions outside `K` and have uniformly bounded derivatives
up to order `N`. -/
@[expose] def basicNullUniform {ι : Type*} (K : Set Space) (N : ℕ) (f : ι → CT → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ i t, ∀ y ∉ K, f i (scalarSliceMap t y) = 0) ∧
    ∃ L, ∀ i, ∀ r ≤ N, ∀ x, ‖iteratedFDeriv ℝ r (f i) x‖ ≤ L

namespace basicNullUniform

variable {ι : Type*} {K : Set Space} {N : ℕ} {f g : ι → CT → ℝ}

theorem mono (hf : basicNullUniform K N f) {M : ℕ} (hM : M ≤ N) : basicNullUniform K M f := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  exact ⟨h₁, h₂, L, fun i r hr x ↦ hL i r (hr.trans hM) x⟩

theorem add (hf : basicNullUniform K N f) (hg : basicNullUniform K N g) :
    basicNullUniform K N fun i x ↦ f i x + g i x := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  obtain ⟨k₁, k₂, M, hM⟩ := hg
  refine ⟨fun i ↦ (h₁ i).add (k₁ i), fun i t y hy ↦ by
    simp only [h₂ i t y hy, k₂ i t y hy, add_zero], L + M,
    fun i r hr x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ r (f i + g i) x‖ ≤ L + M
  rw [iteratedFDeriv_add_apply
    ((h₁ i).contDiffAt.of_le (by exact_mod_cast le_top)) ((k₁ i).contDiffAt.of_le (by exact_mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hL i r hr x) (hM i r hr x))

theorem const_mul (hf : basicNullUniform K N f) (c : ℝ) : basicNullUniform K N fun i x ↦ c * f i x := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  refine ⟨fun i ↦ contDiff_const.mul (h₁ i), fun i t y hy ↦ by
    simp only [h₂ i t y hy, mul_zero], |c| * L,
    fun i r hr x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ r (c • f i) x‖ ≤ |c| * L
  rw [iteratedFDeriv_const_smul_apply
    ((h₁ i).contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hL i r hr x) (abs_nonneg c)

theorem zero : basicNullUniform K N fun (_ : ι) (_ : CT) ↦ (0 : ℝ) := by
  refine ⟨fun _ ↦ contDiff_const, fun _ _ _ _ ↦ rfl, 0, fun _ r _ x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ r (fun _ : CT ↦ (0 : ℝ)) x‖ ≤ 0
  rw [iteratedFDeriv_fun_zero]
  simp

theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → CT → ℝ} (hF : ∀ k, basicNullUniform K N (F k)) :
    basicNullUniform K N fun i x ↦ ∑ k ∈ s, F k i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hF a).add ih

theorem mul (hf : basicNullUniform K N f) (hg : basicNullUniform K N g) :
    basicNullUniform K N fun i x ↦ f i x * g i x := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  obtain ⟨k₁, k₂, M, hM⟩ := hg
  refine ⟨fun i ↦ (h₁ i).mul (k₁ i), fun i t y hy ↦ by
    simp only [h₂ i t y hy, zero_mul], 2 ^ N * (|L| * |M|),
    fun i r hr x ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le (h₁ i) (k₁ i) x (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (|L| * |M|) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ((hL i j (hj'.trans hr) x).trans (le_abs_self L))
          ((hM i (r - j) ((Nat.sub_le _ _).trans hr) x).trans (le_abs_self M)) (norm_nonneg _)
          (abs_nonneg L)) (Nat.cast_nonneg _)
    _ = 2 ^ r * (|L| * |M|) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr) (by positivity)

/-- A derivative in a fixed direction costs one order. -/
theorem fderiv_apply (hK : IsClosed K) (hf : basicNullUniform K (N + 1) f) (v : CT) :
    basicNullUniform K N fun i x ↦ fderiv ℝ (f i) x v := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  refine ⟨fun i ↦ ((h₁ i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun i t y hy ↦ ?_,
    ‖v‖ * L, fun i r hr x ↦ ?_⟩
  · have hs : {x : CT | (WithLp.toLp 2 x.2 : Space) ∉ K} ∈ nhds (scalarSliceMap t y) := by
      refine IsOpen.mem_nhds (hK.isOpen_compl.preimage ?_) hy
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_snd
    have he : f i =ᶠ[nhds (scalarSliceMap t y)] fun _ ↦ 0 := by
      filter_upwards [hs] with x hx
      exact h₂ i x.1 (WithLp.toLp 2 x.2) hx
    change fderiv ℝ (f i) (scalarSliceMap t y) v = 0
    rw [he.fderiv_eq]
    simp
  · have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ (f i)) (c := v) (x := x) (N := ∞)
      (((h₁ i).fderiv_right (m := ∞) (by simp)).contDiffAt) (n := r) (by exact_mod_cast le_top)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    rw [norm_iteratedFDeriv_fderiv]
    exact hL i (r + 1) (Nat.succ_le_succ hr) x

/-- The affine map of a slice does not increase derivatives. -/
theorem norm_iteratedFDeriv_slice_le {a : CT → ℝ} (ha : ContDiff ℝ ∞ a) {L : ℝ}
    (hL : ∀ r ≤ N, ∀ x, ‖iteratedFDeriv ℝ r a x‖ ≤ L) (t : ℝ) {r : ℕ} (hr : r ≤ N) (y : Space) :
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ ((a (scalarSliceMap t x) : ℝ) : ℂ)) y‖ ≤ L := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  let A : Space →L[ℝ] CT := (0 : Space →L[ℝ] ℝ).prod e
  have hA : ‖A‖ ≤ 1 := by
    refine A.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    change max ‖(0 : ℝ)‖ ‖WithLp.ofLp x‖ ≤ ‖x‖
    rw [norm_zero, max_eq_right (norm_nonneg _), pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i ↦ PiLp.norm_apply_le x i
  have he : (fun x : Space ↦ ((a (scalarSliceMap t x) : ℝ) : ℂ)) =
      Complex.ofRealLI ∘ fun x ↦ a ((t, 0) + A x) := by
    funext x
    change ((a (t, WithLp.ofLp x) : ℝ) : ℂ) = ((a ((t, 0) + (0, WithLp.ofLp x)) : ℝ) : ℂ)
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hs : ContDiff ℝ ∞ fun x : CT ↦ a ((t, 0) + x) := ha.comp (contDiff_const.add contDiff_id)
  have hsA : ContDiff ℝ ∞ fun x : Space ↦ a ((t, 0) + A x) := hs.comp A.contDiff
  rw [he, LinearIsometry.norm_iteratedFDeriv_comp_left _ hsA.contDiffAt (by exact_mod_cast le_top),
    show (fun x ↦ a ((t, 0) + A x)) = (fun x : CT ↦ a ((t, 0) + x)) ∘ A from rfl]
  rw [A.iteratedFDeriv_comp_right hs y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans (hL r hr _)

/-- The Fourier transforms of the slices decay uniformly. -/
theorem exists_fourier_decay (hK : IsCompact K) (hf : basicNullUniform K 12 f) :
    ∃ C ≥ (0 : ℝ), ∀ i t ξ, ‖𝓕 (fun y : Space ↦ ((f i (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
      C * japaneseBracket ξ ^ (-12 : ℤ) := by
  obtain ⟨h₁, h₂, L, hL⟩ := hf
  obtain ⟨C, hC, hb⟩ := exists_logBand_spatial_fourier_decay hK
  refine ⟨C * |L|, by positivity, fun i t ξ ↦ hb (abs_nonneg L) ?_ ?_ (fun n hn x ↦ ?_) ξ⟩
  · exact (Complex.ofRealCLM.contDiff.comp ((h₁ i).comp (carrier_slice_smooth t))).of_le
      (by simp)
  · refine closure_minimal (fun y hy ↦ ?_) hK.isClosed
    by_contra h
    exact hy (by simp only [h₂ i t y h, Complex.ofReal_zero])
  · exact (norm_iteratedFDeriv_slice_le (h₁ i) (hL i) t hn x).trans (le_abs_self L)

end basicNullUniform

end NLW
