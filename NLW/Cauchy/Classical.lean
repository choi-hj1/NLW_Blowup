module

public import NLW.Cauchy.FreeWave
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import NLW.Cauchy.ForcedWave
import NLW.Cauchy.Forward
import NLW.Cauchy.IntegralForm
import NLW.Cauchy.TimeCutoff

/-! # From the rescaled Duhamel equation to a classical solution -/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace NLW

/-- A smooth profile satisfying the rescaled Duhamel equation on a two-sided
time slab gives a forward solution on the interval of half its radius. -/
theorem isForwardSolution_of_rescaled_duhamel {p : ℕ} {b : ℝ} (hb : 0 < b)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    {u : (ℝ × Space) →ᵇ ℝ}
    (hu : ContDiffOn ℝ ∞ (u : ℝ × Space → ℝ) (Ioo (-b) b ×ˢ univ))
    (hmild : ∀ t, |t| < b → ∀ x,
      u (t, x) = freeWave u₀ u₁ t x - t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) :
    IsForwardSolution p u₀ u₁ (b / 2) (fun t x => u (t, x)) := by
  have hb₂ : 0 < b / 2 := half_pos hb
  have hb₂b : b / 2 < b := half_lt_self hb
  let J : Set ℝ := Ioo (-(b / 2)) (b / 2)
  have hJ : IsOpen J := isOpen_Ioo
  have hJsub : J ⊆ Ioo (-b) b := fun _ ht =>
    abs_lt.mp ((abs_lt.mpr ht).trans hb₂b)
  have huJ : ContDiffOn ℝ ∞ (u : ℝ × Space → ℝ) (J ×ˢ univ) :=
    hu.mono (fun _ hz => ⟨hJsub hz.1, hz.2⟩)
  obtain ⟨F, hF, hFmatch, _⟩ := exists_contDiff_time_cutoff (V := fun t x => u (t, x) ^ p)
    hb (hu.pow p)
  let v := freeWave u₀ u₁
  obtain ⟨hv, hvwave, hvdata⟩ := freeWave_smooth_wave_data hu₀ hu₁
  have hmatch (t : ℝ) (ht : t ∈ J) (x : Space) :
      forcedWave F t x = v t x - u (t, x) := by
    have hsample (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (y : Space) :
        F (s * t) y = u (s * t, y) ^ p := by
      refine hFmatch (s * t) ?_ y
      rw [abs_mul, abs_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (abs_nonneg t) hs.2).trans (abs_lt.mpr ht).le
    have hforce : forcedWave F t x = t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
      rw [forcedWave, integral_kirchhoff_eq_rescaled hF.continuous]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun η => hsample s hs _)
    have hm := hmild t ((abs_lt.mpr ht).trans hb₂b) x
    rw [← hforce] at hm
    exact eq_sub_of_add_eq (by linarith only [hm])
  have hvt (x : Space) : ContDiff ℝ ∞ (v · x) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  have hut (x : Space) : ContDiffOn ℝ ∞ (fun s => u (s, x)) J := by
    refine huJ.comp (contDiff_id.prodMk contDiff_const).contDiffOn ?_
    exact fun _ hs => ⟨hs, mem_univ x⟩
  have hfirst {t : ℝ} (ht : t ∈ J) (x : Space) :
      deriv (forcedWave F · x) =ᶠ[𝓝 t]
        fun s => deriv (v · x) s - deriv (fun r => u (r, x)) s := by
    have heq : (forcedWave F · x) =ᶠ[𝓝 t] fun s => v s x - u (s, x) :=
      mem_of_superset (hJ.mem_nhds ht) (fun s hs => hmatch s hs x)
    filter_upwards [heq.deriv, hJ.mem_nhds ht] with s hs hsJ
    have huAt := (hut x).contDiffAt (hJ.mem_nhds hsJ)
    exact hs.trans (deriv_fun_sub ((hvt x).differentiable (by simp) s)
      (huAt.differentiableAt (by simp)))
  refine isForwardSolution_of_contDiffOn (w := fun t x => u (t, x)) hb₂ huJ ?_ ?_
  · intro x
    have hzero : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hb₂, hb₂⟩
    have hpos := hmatch 0 hzero x
    have hvel := mem_of_mem_nhds (hfirst hzero x)
    have hvdata' : v 0 x = u₀ x ∧ deriv (v · x) 0 = u₁ x := hvdata x
    change deriv (forcedWave F · x) 0 = deriv (v · x) 0 - deriv (fun r => u (r, x)) 0 at hvel
    rw [forcedWave_zero, hvdata'.1] at hpos
    rw [(hasDerivAt_forcedWave_zero hF x).deriv, hvdata'.2] at hvel
    exact ⟨by linarith only [hpos], by linarith only [hvel]⟩
  · intro t ht x
    have htJ : t ∈ J := ⟨(neg_lt_zero.mpr hb₂).trans_le ht.1, ht.2⟩
    have huAt := (hut x).contDiffAt (hJ.mem_nhds htJ)
    have hacc := (hfirst htJ x).deriv_eq
    rw [deriv_fun_sub (((hvt x).deriv' (n := ∞)).differentiable (by simp) t)
      ((huAt.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero)] at hacc
    have hvx : ContDiffAt ℝ 2 (v t) x := by
      have hs : ContDiff ℝ ∞ (v t) := hv.comp (contDiff_const.prodMk contDiff_id)
      exact hs.contDiffAt.of_le (by simp)
    have hux : ContDiffAt ℝ 2 (fun y => u (t, y)) x := by
      have hpt : (t, x) ∈ J ×ˢ (univ : Set Space) := ⟨htJ, mem_univ x⟩
      have hAt := huJ.contDiffAt ((hJ.prod isOpen_univ).mem_nhds hpt)
      have hs : ContDiffAt ℝ ∞ (fun y => u (t, y)) x :=
        hAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
      exact hs.of_le (by simp)
    have heq : forcedWave F t = v t - (fun y => u (t, y)) :=
      funext (hmatch t htJ)
    have hlap : Laplacian.laplacian (forcedWave F t) x =
        Laplacian.laplacian (v t) x - Laplacian.laplacian (fun y => u (t, y)) x :=
      heq ▸ hvx.laplacian_sub hux
    have hforced := forcedWave_wave_eq hF t x
    rw [hacc, hlap, hFmatch t (abs_lt.mpr htJ).le x] at hforced
    linarith only [hforced, hvwave t x]

end NLW
