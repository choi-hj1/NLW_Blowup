module

public import NLW.Acoustic.VanishCloseFixedRowsRepresentation
public import NLW.Acoustic.VanishCloseFixedRowsUniform
public import NLW.Acoustic.VanishCloseFixedRowsSmoothing
public import NLW.Acoustic.VanishCloseFixedRowsSlices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth approximation of the limiting metric

Appendix B.4, (B.19), and the convergence of the actual metric to the limiting torus metric. The
limiting metric is the identity off a ball and has eight continuous derivatives. It is approximated
by a smooth metric with the same ellipticity up to a factor two. The Fourier coefficients of the
difference between the actual metric on a time slice and the smooth metric are controlled by the
position derivatives of the difference.

* `exists_fixedRows_jet_bound`: uniform bounds of the position derivatives.
* `exists_fixedRowsSmoothMetric`: the smooth metric.
* `fixedRowsSlicePotential_sub_amp`: the actual metric against the smooth metric.
* `abs_fixedRowsRatio_sub_le`, `abs_fixedRowsFactor_sub_le`: the ratios.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3

/-- Position derivatives of a function with bounded support in the position are bounded, uniformly
over the torus of phases. -/
theorem exists_fixedRows_jet_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {f : WeylPhaseAmbient × Space → F} (hf : ContDiff ℝ k f) {r : ℝ}
    (hs : ∀ p y, r ≤ ‖y‖ → f (p, y) = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ weylPhaseTorus, ∀ n ≤ k, ∀ y,
      ‖iteratedFDeriv ℝ n (fun x ↦ f (p, x)) y‖ ≤ L := by
  have h (n : ℕ) : ∃ L : ℝ, n ≤ k → ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) r,
      ‖iteratedFDeriv ℝ n f (p, y)‖ ≤ L := by
    by_cases hn : n ≤ k
    · have hc : Continuous fun x ↦ iteratedFDeriv ℝ n f x :=
        hf.continuous_iteratedFDeriv (by exact_mod_cast hn)
      obtain ⟨L, hL⟩ := (isCompact_weylPhaseTorus.prod
        (isCompact_closedBall (0 : Space) r)).exists_bound_of_continuousOn hc.continuousOn
      exact ⟨L, fun _ p hp y hy ↦ hL (p, y) ⟨hp, hy⟩⟩
    · exact ⟨0, fun h ↦ absurd h hn⟩
  choose L hL using h
  refine ⟨∑ n ∈ Finset.range (k + 1), |L n|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun p hp n hn y ↦ ?_⟩
  have hle : |L n| ≤ ∑ n ∈ Finset.range (k + 1), |L n| :=
    Finset.single_le_sum (f := fun n ↦ |L n|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  by_cases hy : ‖y‖ ≤ r
  · exact (norm_iteratedFDeriv_fixedRows_slice_le (hf.of_le (by exact_mod_cast hn)) p y).trans
      ((hL n hn p hp y (mem_closedBall_zero_iff.mpr hy)).trans ((le_abs_self _).trans hle))
  · have he : (fun x ↦ f (p, x)) =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy))
        fun x hx ↦ hs p x (le_of_lt hx)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).eq_of_nhds, iteratedFDeriv_fun_zero,
      norm_zero]
    exact (abs_nonneg _).trans hle

/-- A metric with eight derivatives, equal to the identity off a ball and elliptic on the torus of
phases, is approximated by smooth metrics together with its position derivatives. -/
theorem exists_fixedRowsSmoothMetric {κ : ℝ} {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hb : ContDiff ℝ 8 b) {r : ℝ} (hbr : ∀ p y, r ≤ ‖y‖ → b (p, y) = ContinuousLinearMap.id ℝ Space)
    (hbκ : ∀ p ∈ weylPhaseTorus, ∀ y v, κ * ‖v‖ ^ 2 ≤ ⟪b (p, y) v, v⟫_ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεκ : ε ≤ κ / 2) :
    ∃ (b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (C : ℝ), FixedRowsSmoothMetric κ C b' ∧
      (∀ p y, r + 1 ≤ ‖y‖ → b' (p, y) = ContinuousLinearMap.id ℝ Space) ∧
      ∀ p ∈ weylPhaseTorus, ∀ y, ∀ n ≤ 8,
        ‖iteratedFDeriv ℝ n (fun x ↦ b' (p, x) - b (p, x)) y‖ ≤ ε := by
  let I := ContinuousLinearMap.id ℝ Space
  have hg : ContDiff ℝ (8 : ℕ) fun x ↦ b x - I := hb.sub contDiff_const
  obtain ⟨f, hf, hfs, hfg⟩ := exists_fixedRows_smoothing (F := Space →L[ℝ] Space) (k := 8) hg
    (r := r) (fun p y hy ↦ by rw [hbr p y hy, sub_self]) hε
  have h₈ : ContDiff ℝ (8 : ℕ) f := contDiff_infty.mp hf 8
  obtain ⟨L, hL₀, hL⟩ := exists_fixedRows_jet_bound (k := 8) h₈ hfs
  obtain ⟨C, hC, hamp⟩ := exists_fixedRows_matrix_amp (r + 1)
  have hsub (p : WeylPhaseAmbient) : (fun x ↦ f (p, x) + I - b (p, x)) =
      fun x ↦ f (p, x) - (b (p, x) - I) := funext fun x ↦ by abel
  have hent (p : WeylPhaseAmbient) (i j : Fin 3) : (fun y ↦ (fixedRowsEntry (f (p, y) + I) i j : ℂ)) =
      fun y ↦ ((f (p, y) (EuclideanSpace.single j 1) i : ℝ) : ℂ) := funext fun y ↦ by
    rw [fixedRowsEntry_eq, add_sub_cancel_right]
  refine ⟨fun x ↦ f x + I, C * L, ⟨hf.add contDiff_const, fun p hp y v ↦ ?_, fun p i j ↦ ?_,
    fun p hp i j ↦ ?_⟩, fun p y hy ↦ ?_, fun p hp y n hn ↦ ?_⟩
  · have h₀ := hfg p hp y 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h₀
    have h₁ : |⟪(f (p, y) - (b (p, y) - I)) v, v⟫_ℝ| ≤ ε * ‖v‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (((f (p, y) - (b (p, y) - I)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))) (norm_nonneg _)
    have h₂ : ⟪(f (p, y) + I) v, v⟫_ℝ =
        ⟪(f (p, y) - (b (p, y) - I)) v, v⟫_ℝ + ⟪b (p, y) v, v⟫_ℝ := by
      rw [← inner_add_left, ← add_apply]
      congr 2
      abel
    rw [h₂]
    have h₃ := hbκ p hp y v
    have h₄ := mul_le_mul_of_nonneg_right hεκ (sq_nonneg ‖v‖)
    linarith [neg_le_of_abs_le h₁]
  · rw [hent]
    refine hasCompactSupport_fixedRows (r := r + 1) fun y hy ↦ ?_
    rw [hfs p y hy]
    simp
  · have h := hamp (fun y ↦ f (p, y)) L (h₈.comp
      (contDiff_const.prodMk contDiff_id)) (hfs p) (hL p hp) i j
    have e : (fun (z _ : Space) ↦ fixedRowsPotential (fun x ↦ f x + I) p i j z) = fun z _ ↦
        𝓕 (fun y ↦ ((f (p, y) (EuclideanSpace.single j 1) i : ℝ) : ℂ)) z :=
      funext fun z ↦ funext fun _ ↦ congrArg (fun g : Space → ℂ ↦ 𝓕 g z) (hent p i j)
    rw [e]
    exact h
  · dsimp only
    rw [hfs p y hy, zero_add]
  · dsimp only
    rw [hsub]
    exact hfg p hp y n hn

/-- The Fourier coefficients of the actual metric on a time slice minus those of the smooth metric,
from the position derivatives of the difference. -/
theorem fixedRowsSlicePotential_sub_amp (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {g : Fin 3 → Fin 3 → CT → ℝ} {t : ℝ} {G A : Space → Space →L[ℝ] Space} {L : ℝ},
      (∀ i j y, g i j (scalarSliceMap t y) = G y (EuclideanSpace.single j 1) i) →
      ContDiff ℝ 8 G → ContDiff ℝ 8 A → (∀ y, r ≤ ‖y‖ → G y = ContinuousLinearMap.id ℝ Space) →
      (∀ y, r ≤ ‖y‖ → A y = ContinuousLinearMap.id ℝ Space) →
      (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n (fun y ↦ G y - A y) y‖ ≤ L) →
      ∀ i j, FixedRowsAmp (C * L) fun z _ ↦ fixedRowsSlicePotential g t i j z -
        𝓕 (fun y ↦ (fixedRowsEntry (A y) i j : ℂ)) z := by
  obtain ⟨C, hC, h⟩ := exists_fixedRows_matrix_amp r
  refine ⟨C, hC, fun {g t G A L} hg hG hA hGr hAr hL i j ↦ ?_⟩
  have hint {W : Space → Space →L[ℝ] Space} (hW : ContDiff ℝ 8 W)
      (hWr : ∀ y, r ≤ ‖y‖ → W y = ContinuousLinearMap.id ℝ Space) :
      Integrable fun y ↦ (fixedRowsEntry (W y) i j : ℂ) := by
    refine (Complex.continuous_ofReal.comp
      (contDiff_fixedRowsEntry hW i j).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fixedRows (r := r) fun y hy ↦ ?_)
    change (fixedRowsEntry (W y) i j : ℂ) = 0
    rw [fixedRowsEntry_eq, hWr y hy, sub_self]
    simp
  have hs : (fun y ↦ ((g i j (scalarSliceMap t y) - if i = j then 1 else 0 : ℝ) : ℂ)) =
      fun y ↦ (fixedRowsEntry (G y) i j : ℂ) := funext fun y ↦ by rw [hg, fixedRowsEntry]
  have e : (fun (z _ : Space) ↦ fixedRowsSlicePotential g t i j z -
      𝓕 (fun y ↦ (fixedRowsEntry (A y) i j : ℂ)) z) = fun z _ ↦
        𝓕 (fun y ↦ (((G y - A y) (EuclideanSpace.single j 1) i : ℝ) : ℂ)) z := by
    funext z _
    have e₁ : fixedRowsSlicePotential g t i j z = 𝓕 (fun y ↦ (fixedRowsEntry (G y) i j : ℂ)) z :=
      congrArg (fun f : Space → ℂ ↦ 𝓕 f z) hs
    rw [e₁, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
      ((Real.fourierIntegral_convergent_iff z).2 (hint hG hGr))
      ((Real.fourierIntegral_convergent_iff z).2 (hint hA hAr))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← smul_sub, fixedRowsEntry, fixedRowsEntry, sub_apply, PiLp.sub_apply]
    congr 1
    push_cast
    ring
  rw [e]
  exact h (fun y ↦ G y - A y) L (hG.sub hA) (fun y hy ↦ by rw [hGr y hy, hAr y hy, sub_self]) hL i j

section Ratios

variable {κ : ℝ}

/-- On the closed unit ball of directions the quadratic form with the correction is elliptic. -/
theorem le_vanishCloseQuad_of_le (hκ₁ : κ ≤ 1) {A : Space →L[ℝ] Space} {d : Space} (hd : ‖d‖ ≤ 1)
    (hA : κ * ‖d‖ ^ 2 ≤ ⟪A d, d⟫_ℝ) : κ ≤ vanishCloseQuad A d := by
  have h : ‖d‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  rw [vanishCloseQuad]
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ₁) (sub_nonneg.mpr h)]

theorem abs_sqrt_sub_sqrt_fixedRows (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : κ ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / κ := by
  have h₁ : κ ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by nlinarith)
  have h₂ : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have h₃ : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    have := Real.mul_self_sqrt hx
    have := Real.mul_self_sqrt (hκ.le.trans hy)
    linarith
  rw [le_div_iff₀ hκ, h₃, abs_mul]
  exact mul_le_mul_of_nonneg_left ((h₁.trans (le_add_of_nonneg_left h₂)).trans (le_abs_self _))
    (abs_nonneg _)

variable {b b' B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {ε : ℝ} {x : WeylTestAmbient}

/-- The ratio of the smooth metric is close to that of the limiting metric. -/
theorem abs_fixedRowsRatio_sub_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hd : ‖x.2.2.1‖ ≤ 1)
    (hb : κ * ‖x.2.2.1‖ ^ 2 ≤ ⟪b (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ)
    (hb' : κ / 2 * ‖x.2.2.1‖ ^ 2 ≤ ⟪b' (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ)
    (hbb : ‖b' (x.1, x.2.1) - b (x.1, x.2.1)‖ ≤ ε) :
    |fixedRowsRatio κ b' x - Real.sqrt (vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1)| ≤ ε / κ := by
  have h₁ := le_vanishCloseQuad_of_le hκ₁ hd hb
  have h₂ := le_vanishCloseQuad_of_le (by linarith : κ / 2 ≤ 1) hd hb'
  rw [fixedRowsRatio, fixedRowsFloor_eq hκ h₂]
  refine (abs_sqrt_sub_sqrt_fixedRows hκ hκ₁ (by linarith) h₁).trans
    (div_le_div_of_nonneg_right ?_ hκ.le)
  have e : vanishCloseQuad (b' (x.1, x.2.1)) x.2.2.1 - vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1 =
      ⟪(b' (x.1, x.2.1) - b (x.1, x.2.1)) x.2.2.1, x.2.2.1⟫_ℝ := by
    rw [vanishCloseQuad, vanishCloseQuad, sub_apply, inner_sub_left]
    ring
  rw [e]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hbb
  calc
    _ ≤ ‖(b' (x.1, x.2.1) - b (x.1, x.2.1)) x.2.2.1‖ * ‖x.2.2.1‖ := abs_real_inner_le_norm _ _
    _ ≤ (ε * 1) * 1 := mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hbb hd (norm_nonneg _) hε)) hd (norm_nonneg _) (by linarith)
    _ = ε := by ring

/-- The frequency factor of the smooth metric is close to that of the limiting metric. -/
theorem abs_fixedRowsFactor_sub_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hd : ‖x.2.2.1‖ ≤ 1)
    (hB : κ * ‖x.2.2.1‖ ^ 2 ≤ ⟪x.2.2.1, B (x.1, x.2.1) x.2.2.1⟫_ℝ)
    (hb : κ * ‖x.2.2.1‖ ^ 2 ≤ ⟪b (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ)
    (hb' : κ / 2 * ‖x.2.2.1‖ ^ 2 ≤ ⟪b' (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ)
    (hbb : ‖b' (x.1, x.2.1) - b (x.1, x.2.1)‖ ≤ ε) :
    |fixedRowsFactor κ B b' x - 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1) /
        Real.sqrt (vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1))| ≤ 2 * Real.pi * (ε / κ) / κ := by
  have h₀ : κ ≤ vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1 :=
    le_vanishCloseQuad_of_le hκ₁ hd (by rwa [real_inner_comm])
  have h₁ : fixedRowsRatio κ B x = Real.sqrt (vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1) := by
    rw [fixedRowsRatio, fixedRowsFloor_eq hκ (by linarith)]
  have h₂ : κ ≤ Real.sqrt (vanishCloseQuad (B (x.1, x.2.1)) x.2.2.1) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h₃ := abs_fixedRowsRatio_sub_le hκ hκ₁ hd hb hb' hbb
  rw [fixedRowsFactor, h₁, mul_div_assoc, ← mul_sub, ← sub_div, abs_mul, abs_div,
    abs_of_pos Real.two_pi_pos, abs_of_pos (hκ.trans_le h₂), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  exact div_le_div₀ ((abs_nonneg _).trans h₃) h₃ hκ h₂

end Ratios

end NLW
