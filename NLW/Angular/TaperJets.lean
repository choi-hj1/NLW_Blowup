module

public import NLW.Angular.SourcePatching

import NLW.Angular.EnvelopeWords
import NLW.Angular.ScaledBump
import NLW.Angular.SourceTime
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-! # Uniform jets of chart tapers

The actual radial cutoff with inner and outer chord radii `3 * D / J` and
`4 * D / J` is a translated dilation of a single compactly supported profile.
-/

public section

open scoped BigOperators ContDiff

namespace NLW

/-- At fixed ratio four to three, rescaling the argument recovers the cutoff
with inner radius three and outer radius four. -/
theorem radialCutoff_three_four_apply {J D : ℝ} (hJ : 0 < J) (hD : 0 < D)
    (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (x : Space) :
    radialCutoff hr hrR x =
      radialCutoff (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4) ((J / D) • x) := by
  have hcancel : D ≠ 0 := hD.ne'
  have hratio : (4 * D / J) / (3 * D / J) = (4 : ℝ) / 3 := by
    rw [div_div_div_cancel_right₀ hJ.ne', mul_comm (4 : ℝ) D, mul_comm (3 : ℝ) D,
      mul_div_mul_left _ _ hcancel]
  have harg : (3 * D / J)⁻¹ * ‖x‖ = (3 : ℝ)⁻¹ * ‖(J / D) • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hJ.le hD.le)]
    field_simp
  simp only [radialCutoff, ContDiffBump.apply, sub_zero, smul_eq_mul]
  rw [hratio, harg]

/-- Through order `N`, a single constant controls the translated radial cutoff
after extracting the factor `(J / D)^n` at each order `n ≤ N`. -/
theorem exists_bound_iteratedFDeriv_radialCutoff_three_four (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J D : ℝ}, 0 < J → 0 < D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J)
        (p : Space) (n : ℕ), n ≤ N → ∀ x : Space,
        ‖iteratedFDeriv ℝ n (fun y => radialCutoff hr hrR (y - p)) x‖ ≤ C * (J / D) ^ n := by
  let f : Space → ℝ := radialCutoff (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) < 4)
  have hf : ContDiff ℝ ∞ f := contDiff_radialCutoff _ _
  have hcompact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 4)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun hx' => hx (radialCutoff_eq_zero _ _ hx')
  obtain ⟨C, hC, hb⟩ := hcompact.exists_bound_iteratedFDeriv hf N
  refine ⟨C, hC, ?_⟩
  intro J D hJ hD hr hrR p n hn x
  have heq : (fun y => radialCutoff hr hrR (y - p)) =
      fun y => f ((J / D) • (y - p)) :=
    funext fun y => radialCutoff_three_four_apply hJ hD hr hrR (y - p)
  rw [heq, iteratedFDeriv_comp_const_smul_sub hf, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (div_nonneg hJ.le hD.le) _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb n hn _) (pow_nonneg (div_nonneg hJ.le hD.le) _)

/-- A chart taper of jointly smooth data is jointly smooth. -/
theorem contDiff_chartTaperedSource_of_contDiff (q : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {g : ℝ → Space → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry (chartTaperedSource q hr hrR g)) :=
  ((contDiff_radialCutoff hr hrR).comp (contDiff_snd.sub contDiff_const)).mul hg

/-- Multiplication by the fixed-ratio chart taper preserves a common bound on
the spatial jets in physical coordinates. The factor `W` can be a time
weight, evaluated at the time of the slice. The input bounds are pointwise. -/
theorem exists_bound_iteratedFDeriv_chartTaperedSource (N : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {J D : ℝ}, 1 ≤ J → 1 ≤ D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (q : UnitSphere)
        {g : ℝ → Space → ℝ} {t : ℝ}, ContDiff ℝ ∞ (g t) →
      ∀ {x : Space} {W : ℝ}, 0 ≤ W →
        (∀ k ≤ N, ‖iteratedFDeriv ℝ k (g t) x‖ ≤ W * J ^ k) →
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n (chartTaperedSource q hr hrR g t) x‖ ≤
        C n * W * J ^ n := by
  obtain ⟨A, hA, hcut⟩ := exists_bound_iteratedFDeriv_radialCutoff_three_four N
  refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A,
    fun n => Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) hA, ?_⟩
  intro J D hJ hD hr hrR q g t hg x W hW hb n hn
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hscale : J / D ≤ J := div_le_self hJ₀.le hD
  have hcut' : ContDiff ℝ ∞ (fun y => radialCutoff hr hrR (y - (q : Space))) :=
    (contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)
  unfold chartTaperedSource
  apply (norm_iteratedFDeriv_mul_le hcut' hg x (n := n) (by simp)).trans
  rw [mul_assoc, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hcuti : ‖iteratedFDeriv ℝ i (fun y => radialCutoff hr hrR (y - (q : Space))) x‖ ≤
      A * J ^ i :=
    (hcut hJ₀ hD₀ hr hrR q i (hin.trans hn) x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hJ₀.le hD₀.le) hscale _) hA)
  calc
    _ ≤ ((n.choose i : ℝ) * (A * J ^ i)) * (W * J ^ (n - i)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hcuti (Nat.cast_nonneg _))
        (hb (n - i) ((Nat.sub_le _ _).trans hn))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA (pow_nonneg hJ₀.le _)))
    _ = ((n.choose i : ℝ) * A) * (W * J ^ n) := by
      rw [show J ^ n = J ^ i * J ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hin]]
      ac_rfl

/-- A uniform bound for all sphere words through length `N` on a tapered
slice. The constant depends only on `N`, and any positive time weight in
the spatial jet bounds passes through as a factor. -/
theorem exists_bound_scaledSphereWord_chartTaperedSource (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D : ℝ}, 1 ≤ J → 1 ≤ D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (q : UnitSphere)
        {g : ℝ → Space → ℝ} {t : ℝ}, ContDiff ℝ ∞ (g t) →
      ∀ {W : ℝ}, 0 < W →
        (∀ k ≤ N, ∀ y : UnitSphere, ‖iteratedFDeriv ℝ k (g t) (y : Space)‖ ≤ W * J ^ k) →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ N → ∀ y : UnitSphere,
        |scaledSphereWord J w (fun z => chartTaperedSource q hr hrR g t (z : Space)) y| ≤ C * W := by
  obtain ⟨B, _, hproduct⟩ := exists_bound_iteratedFDeriv_chartTaperedSource N
  obtain ⟨C, hC, hword⟩ := exists_bound_scaledSphereWord_of_iteratedFDeriv B N
  refine ⟨C, hC, ?_⟩
  intro J D hJ hD hr hrR q g t hg W hW hb w hw y
  let F := chartTaperedSource q hr hrR g t
  have hF : ContDiff ℝ ∞ F :=
    ((contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)).mul hg
  have hnormalized (k : ℕ) (hk : k ≤ N) (z : UnitSphere) :
      ‖iteratedFDeriv ℝ k (fun x => W⁻¹ * F x) (z : Space)‖ ≤ B k * J ^ k := by
    have hjet := hproduct hJ hD hr hrR q hg hW.le (fun k hk => hb k hk z) k hk
    change ‖iteratedFDeriv ℝ k (fun x => W⁻¹ • F x) (z : Space)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (contDiff_infty.mp hF k).contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hW.le)]
    calc
      _ ≤ W⁻¹ * (B k * W * J ^ k) := mul_le_mul_of_nonneg_left hjet (inv_nonneg.mpr hW.le)
      _ = (W⁻¹ * W) * (B k * J ^ k) := by ac_rfl
      _ = B k * J ^ k := by rw [inv_mul_cancel₀ hW.ne', one_mul]
  have hscaled := hword (d := 1) hJ le_rfl (contDiff_const.mul hF)
    (by simpa only [one_div, inv_inv] using hnormalized) w hw y
  rw [scaledSphereWord_const_mul, abs_mul, abs_of_pos (inv_pos.mpr hW)] at hscaled
  simpa only [mul_comm W C] using (inv_mul_le_iff₀ hW).mp hscaled

/-- Time derivatives commute with the chart taper, which depends only on space. -/
theorem iteratedDeriv_chartTaperedSource (q : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (g : ℝ → Space → ℝ) (m : ℕ) (t : ℝ) (x : Space) :
    iteratedDeriv m (fun s => chartTaperedSource q hr hrR g s x) t =
      chartTaperedSource q hr hrR (fun s z => iteratedDeriv m (fun u => g u z) s) t x :=
  iteratedDeriv_const_mul_field _ (fun s => g s x)

/-- Time differentiation of an intrinsic sphere word can be evaluated on the
ambient time derivative of a jointly smooth source. -/
theorem iteratedDeriv_scaledSphereWord_restrict {F : ℝ → Space → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) (t : ℝ) (y : UnitSphere) :
    iteratedDeriv m (fun s => scaledSphereWord J w (fun z => F s (z : Space)) y) t =
      scaledSphereWord J w (fun z => iteratedDeriv m (fun s => F s (z : Space)) t) y := by
  have hslice (s : ℝ) : ContDiff ℝ ∞ (F s) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hrestrict : (fun s => scaledSphereWord J w (fun z => F s (z : Space)) y) =
      fun s => scaledAngularWord J w (F s) (y : Space) :=
    funext fun s => congrFun (scaledSphereWord_restrict J w (hslice s)) y
  let G : ℝ → Space → ℝ := fun s z => iteratedDeriv m (fun u => F u z) s
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := contDiff_uncurry_iteratedDeriv_time hF m
  have hGslice : ContDiff ℝ ∞ (G t) := hG.comp (contDiff_const.prodMk contDiff_id)
  rw [hrestrict, iteratedDeriv_scaledAngularWord (f := F) hF J w m t (y : Space)]
  exact (congrFun (scaledSphereWord_restrict J w hGslice) y).symm

/-- The sphere-word estimate applies to every time derivative with the same
constant for a given spatial order. Any positive slice weight on the mixed
jets of the data survives on the corresponding derivative of the word. -/
theorem exists_bound_iteratedDeriv_scaledSphereWord_chartTaperedSource (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D : ℝ}, 1 ≤ J → 1 ≤ D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (q : UnitSphere)
        {g : ℝ → Space → ℝ}, ContDiff ℝ ∞ (Function.uncurry g) →
      ∀ (m : ℕ) (t : ℝ) {W : ℝ}, 0 < W →
        (∀ k ≤ N, ∀ y : UnitSphere,
          ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv m (fun s => g s z) t) (y : Space)‖ ≤
            W * J ^ k) →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ N → ∀ y : UnitSphere,
        |iteratedDeriv m
          (fun s => scaledSphereWord J w (fun z => chartTaperedSource q hr hrR g s (z : Space)) y)
          t| ≤ C * W := by
  obtain ⟨C, hC, hword⟩ := exists_bound_scaledSphereWord_chartTaperedSource N
  refine ⟨C, hC, ?_⟩
  intro J D hJ hD hr hrR q g hg m t W hW hb w hw y
  let G := fun s z => iteratedDeriv m (fun u => g u z) s
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := contDiff_uncurry_iteratedDeriv_time hg m
  have hGslice : ContDiff ℝ ∞ (G t) := hG.comp (contDiff_const.prodMk contDiff_id)
  have hF := contDiff_chartTaperedSource_of_contDiff q hr hrR hg
  have htime : (fun z : UnitSphere =>
      iteratedDeriv m (fun s => chartTaperedSource q hr hrR g s (z : Space)) t) =
      fun z : UnitSphere => chartTaperedSource q hr hrR G t (z : Space) :=
    funext fun z => iteratedDeriv_chartTaperedSource q hr hrR g m t (z : Space)
  rw [iteratedDeriv_scaledSphereWord_restrict hF J w m t y, htime]
  exact hword hJ hD hr hrR q (g := G) (t := t) hGslice hW hb w hw y

/-- Uniform polynomial decay of the physical spatial jets of the raw data
gives intrinsic source decay for its chart taper. For a word of length `N`,
the output constant is the input jet bound times a factor depending only on
`N`, independent of the chart center and both scale parameters. -/
theorem hasScaledSphereSourceDecay_chartTaperedSource {J D a c : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (ha : 0 ≤ a) (hc : 0 < c)
    (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (q : UnitSphere)
    {g : ℝ → Space → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hb : ∀ N j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ t ≥ a, ∀ k ≤ N, ∀ y : UnitSphere,
      ‖iteratedFDeriv ℝ k (g t) (y : Space)‖ ≤ (M * ((1 + t / c) ^ j)⁻¹) * J ^ k) :
    HasScaledSphereSourceDecay J a c (chartTaperedSource q hr hrR g) := by
  intro w j
  obtain ⟨M, hM, hjet⟩ := hb w.length j
  obtain ⟨C, hC, hword⟩ := exists_bound_scaledSphereWord_chartTaperedSource w.length
  refine ⟨C * M, mul_nonneg hC hM.le, fun t ht y => ?_⟩
  have hpos : 0 < 1 + t / c :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha.trans ht) hc.le)
  have hslice : ContDiff ℝ ∞ (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
  rw [mul_assoc]
  exact hword hJ hD hr hrR q hslice (mul_pos hM (inv_pos.mpr (pow_pos hpos _)))
    (hjet t ht) w le_rfl y

end NLW

end
