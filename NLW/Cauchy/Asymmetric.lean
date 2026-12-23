module

public import NLW.Cauchy.FreeWave
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import NLW.Cauchy.ForcedWave
import NLW.Cauchy.Forward
import NLW.Cauchy.IntegralForm
import NLW.Physical.ConeCutoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Classical forward solutions on asymmetric time slabs -/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace NLW

private theorem exists_smooth_localization_in_time {U : Set ℝ} {l r : ℝ}
    (hU : IsOpen U) (hsub : Icc l r ⊆ U) {V : ℝ → Space → ℝ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (U ×ˢ univ)) :
    ∃ F : ℝ → Space → ℝ, ContDiff ℝ ∞ (uncurry F) ∧
      ∀ t ∈ Icc l r, ∀ x, F t x = V t x := by
  obtain ⟨χ, hχ, hsupp, hone⟩ := exists_smooth_cutoff_near_compact isCompact_Icc hU hsub
  refine ⟨fun t x ↦ χ t * V t x, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr ?_
    intro z
    by_cases hz : z.1 ∈ U
    · have hlocal := hV.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ z.2⟩)
      exact ((hχ.comp contDiff_fst).contDiffAt).mul hlocal
    · have hnear : (tsupport χ)ᶜ ∈ 𝓝 z.1 :=
        (isClosed_tsupport χ).isOpen_compl.mem_nhds fun hz' ↦ hz (hsupp hz')
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt hnear] with y hy
      change χ y.1 * V y.1 y.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · intro t ht x
    have hχt : χ t = 1 := mem_of_mem_nhds (hone t ht)
    simp only [hχt, one_mul]

/-- The ordinary Cauchy data and wave equation give a forward solution
when the field is smooth on any open time neighborhood of its forward interval. -/
theorem isForwardSolution_of_contDiffOn_open {p : ℕ} {u₀ u₁ : Space → ℝ}
    {a : ℝ} {U : Set ℝ} {w : ℝ → Space → ℝ}
    (ha : 0 < a) (hU : IsOpen U) (hsub : Ico 0 a ⊆ U)
    (hw : ContDiffOn ℝ ∞ (uncurry w) (U ×ˢ univ))
    (hdata : ∀ x, w 0 x = u₀ x ∧ deriv (w · x) 0 = u₁ x)
    (heq : ∀ t ∈ Ico 0 a, ∀ x,
      deriv (deriv (w · x)) t - Laplacian.laplacian (w t) x + w t x ^ p = 0) :
    IsForwardSolution p u₀ u₁ a w := by
  have hslice (x : Space) : ContDiffOn ℝ ∞ (w · x) U :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have hunique := uniqueDiffOn_Ico (0 : ℝ) a
  refine ⟨ha, hw.mono (fun _ hz ↦ ⟨hsub hz.1, hz.2⟩), ?_, ?_⟩
  · intro x
    have hzero : 0 ∈ Ico (0 : ℝ) a := ⟨le_rfl, ha⟩
    have hd : DifferentiableAt ℝ (w · x) 0 :=
      ((hslice x).differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsub hzero))
    exact ⟨(hdata x).1, (hd.derivWithin (hunique 0 hzero)).trans (hdata x).2⟩
  · intro t ht x
    change derivWithin (derivWithin (w · x) (Ico 0 a)) (Ico 0 a) t -
      Laplacian.laplacian (w t) x + w t x ^ p = 0
    rw [derivWithin_derivWithin_eq_deriv_deriv_of_contDiffOn hunique hU hsub
      ((hslice x).of_le (by simp)) ht]
    exact heq t ht x

/-- A smooth field satisfying the rescaled Duhamel identity on an asymmetric
open time slab is a classical forward solution up to the full right endpoint. -/
theorem isForwardSolution_of_rescaled_duhamel_asymmetric {p : ℕ} {d a : ℝ}
    (hd : 0 < d) (ha : 0 < a) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    {u : (ℝ × Space) →ᵇ ℝ}
    (hu : ContDiffOn ℝ ∞ (u : ℝ × Space → ℝ) (Ioo (-d) a ×ˢ univ))
    (hmild : ∀ t ∈ Ioo (-d) a, ∀ x,
      u (t, x) = freeWave u₀ u₁ t x - t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) :
    IsForwardSolution p u₀ u₁ a (fun t x ↦ u (t, x)) := by
  let U : Set ℝ := Ioo (-d) a
  have hU : IsOpen U := isOpen_Ioo
  have hsub : Ico 0 a ⊆ U := fun _ ht ↦ ⟨(neg_lt_zero.mpr hd).trans_le ht.1, ht.2⟩
  let v := freeWave u₀ u₁
  obtain ⟨hv, hvwave, hvdata⟩ := freeWave_smooth_wave_data hu₀ hu₁
  have hvt (x : Space) : ContDiff ℝ ∞ (v · x) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  have hut (x : Space) : ContDiffOn ℝ ∞ (fun t ↦ u (t, x)) U :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have hlocal (t : ℝ) (ht : t ∈ Ico 0 a) : ∃ F : ℝ → Space → ℝ, ∃ J : Set ℝ,
      ContDiff ℝ ∞ (uncurry F) ∧ IsOpen J ∧ t ∈ J ∧ J ⊆ U ∧
      (∀ x, F t x = u (t, x) ^ p) ∧
      ∀ r ∈ J, ∀ x, forcedWave F r x = v r x - u (r, x) := by
    let l := -d / 2
    let r := (t + a) / 2
    have hlU : -d < l := by dsimp only [l]; linarith only [hd]
    have hl0 : l < 0 := by dsimp only [l]; linarith only [hd]
    have hrU : r < a := by dsimp only [r]; linarith only [ht.2]
    have htr : t < r := by dsimp only [r]; linarith only [ht.2]
    have hr0 : 0 ≤ r := ht.1.trans htr.le
    have hKU : Icc l r ⊆ U := fun _ hs ↦ ⟨hlU.trans_le hs.1, hs.2.trans_lt hrU⟩
    obtain ⟨F, hF, hFmatch⟩ := exists_smooth_localization_in_time
      (V := fun s x ↦ u (s, x) ^ p) hU hKU (hu.pow p)
    have htJ : t ∈ Ioo l r := ⟨hl0.trans_le ht.1, htr⟩
    refine ⟨F, Ioo l r, hF, isOpen_Ioo, htJ, Ioo_subset_Icc_self.trans hKU,
      hFmatch t (Ioo_subset_Icc_self htJ), ?_⟩
    intro τ hτ x
    have hsample (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (y : Space) :
        F (s * τ) y = u (s * τ, y) ^ p := by
      have hlo : l ≤ s * l := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hs.2 hl0.le
      have hhi : s * r ≤ r := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 hr0
      exact hFmatch (s * τ) ⟨hlo.trans (mul_le_mul_of_nonneg_left hτ.1.le hs.1.le),
        (mul_le_mul_of_nonneg_left hτ.2.le hs.1.le).trans hhi⟩ y
    have hforce : forcedWave F τ x = τ ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * τ, x + ((1 - s) * τ) • (η : Space)) ^ p ∂sphereProb := by
      rw [forcedWave, integral_kirchhoff_eq_rescaled hF.continuous]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun η ↦ hsample s hs _)
    have hm := hmild τ (hKU (Ioo_subset_Icc_self hτ)) x
    rw [← hforce] at hm
    exact eq_sub_of_add_eq (by linarith only [hm])
  have hfirst {F : ℝ → Space → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJU : J ⊆ U)
      (hmatch : ∀ r ∈ J, ∀ x, forcedWave F r x = v r x - u (r, x))
      {t : ℝ} (ht : t ∈ J) (x : Space) :
      deriv (forcedWave F · x) =ᶠ[𝓝 t]
        fun s ↦ deriv (v · x) s - deriv (fun r ↦ u (r, x)) s := by
    have heq : (forcedWave F · x) =ᶠ[𝓝 t] fun s ↦ v s x - u (s, x) :=
      mem_of_superset (hJ.mem_nhds ht) (fun s hs ↦ hmatch s hs x)
    filter_upwards [heq.deriv, hJ.mem_nhds ht] with s hs hsJ
    have huAt := (hut x).contDiffAt (hU.mem_nhds (hJU hsJ))
    exact hs.trans (deriv_fun_sub ((hvt x).differentiable (by simp) s)
      (huAt.differentiableAt (by simp)))
  refine isForwardSolution_of_contDiffOn_open (w := fun t x ↦ u (t, x)) ha hU hsub hu ?_ ?_
  · intro x
    obtain ⟨F, J, hF, hJ, htJ, hJU, _, hmatch⟩ := hlocal 0 ⟨le_rfl, ha⟩
    have hpos := hmatch 0 htJ x
    have hvel := mem_of_mem_nhds (hfirst hJ hJU hmatch htJ x)
    have hvdata' : v 0 x = u₀ x ∧ deriv (v · x) 0 = u₁ x := hvdata x
    change deriv (forcedWave F · x) 0 = deriv (v · x) 0 - deriv (fun r ↦ u (r, x)) 0 at hvel
    rw [forcedWave_zero, hvdata'.1] at hpos
    rw [(hasDerivAt_forcedWave_zero hF x).deriv, hvdata'.2] at hvel
    exact ⟨by linarith only [hpos], by linarith only [hvel]⟩
  · intro t ht x
    obtain ⟨F, J, hF, hJ, htJ, hJU, hFvalue, hmatch⟩ := hlocal t ht
    have huAt := (hut x).contDiffAt (hU.mem_nhds (hsub ht))
    have hacc := (hfirst hJ hJU hmatch htJ x).deriv_eq
    rw [deriv_fun_sub (((hvt x).deriv' (n := ∞)).differentiable (by simp) t)
      ((huAt.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero)] at hacc
    have hvx : ContDiffAt ℝ 2 (v t) x := by
      have hs : ContDiff ℝ ∞ (v t) := hv.comp (contDiff_const.prodMk contDiff_id)
      exact hs.contDiffAt.of_le (by simp)
    have hux : ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x := by
      have hpt : (t, x) ∈ U ×ˢ (univ : Set Space) := ⟨hsub ht, mem_univ x⟩
      have hAt := hu.contDiffAt ((hU.prod isOpen_univ).mem_nhds hpt)
      have hs : ContDiffAt ℝ ∞ (fun y ↦ u (t, y)) x :=
        hAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
      exact hs.of_le (by simp)
    have heq : forcedWave F t = v t - (fun y ↦ u (t, y)) :=
      funext (hmatch t htJ)
    have hlap : Laplacian.laplacian (forcedWave F t) x =
        Laplacian.laplacian (v t) x - Laplacian.laplacian (fun y ↦ u (t, y)) x :=
      heq ▸ hvx.laplacian_sub hux
    have hforced := forcedWave_wave_eq hF t x
    rw [hacc, hlap, hFvalue x] at hforced
    linarith only [hforced, hvwave t x]

end NLW
