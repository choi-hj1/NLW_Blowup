module

public import NLW.Oscillator.NeutralInverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounds for the neutral angle inverse

The fundamental pair is `v = P'` and `s = α P + θ v`.
For a fixed oscillator the three successive operators are the zero-data
particular solution, the monodromy correction, and the subtraction of the
projection onto the translation mode. The period is a parameter, with
`T = 2 * Real.pi` for the angle equation.
-/

public section

open Set MeasureTheory
open scoped ContDiff Interval

namespace NLW

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Variation of constants with zero initial data. The convention for the
constant Wronskian is (W=v s'-v's). -/
@[expose] noncomputable def neutralParticular (v s : ℝ → ℝ) (W : ℝ)
    (F : ℝ → G) (θ : ℝ) : G :=
  (s θ / W) • (∫ t in 0..θ, v t • F t) - (v θ / W) • (∫ t in 0..θ, s t • F t)

/-- The second mode acquires (T v) after one period. For orthogonal forcing
this coefficient cancels the endpoint discrepancy of the particular solution. -/
@[expose] noncomputable def neutralMonodromyCorrected
    (v s : ℝ → ℝ) (W T : ℝ) (F : ℝ → G) (θ : ℝ) : G :=
  neutralParticular v s W F θ + (s θ / (T * W)) • (∫ t in 0..T, s t • F t)

/-- Subtract the integral projection onto (v) after the monodromy correction.
The factor (1/T) in the angle mean cancels in the quotient. -/
@[expose] noncomputable def neutralNormalized
    (v s : ℝ → ℝ) (W T : ℝ) (F : ℝ → G) (θ : ℝ) : G :=
  neutralMonodromyCorrected v s W T F θ -
    (v θ / (∫ t in 0..T, v t ^ 2)) •
      (∫ t in 0..T, v t • neutralMonodromyCorrected v s W T F t)

/-- Integrating a jointly (C^n) integrand from zero to the angle preserves
joint (C^n) regularity in the parameter and the angle. -/
theorem contDiff_neutral_intervalIntegral {n : ℕ∞} {F : E → ℝ → G}
    (hF : ContDiff ℝ n (Function.uncurry F)) :
    ContDiff ℝ n (fun z : E × ℝ => ∫ t in 0..z.2, F z.1 t) := by
  have h : ContDiff ℝ n (Function.uncurry
      (fun (z : E × ℝ) (r : ℝ) => F z.1 (z.2 * r))) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
  have hi := h.parametric_integral (μ := volume) (s₀ := Ioc (0 : ℝ) 1)
    (k := Icc 0 1) isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  convert contDiff_snd.smul hi using 1
  ext z
  change (∫ t in 0..z.2, F z.1 t) = z.2 • (∫ t in Ioc 0 1, F z.1 (z.2 * t))
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F z.1) z.2).symm

/-- A jointly (C^n) forcing has a jointly (C^n) zero-data particular solution. -/
theorem contDiff_neutralParticular {n : ℕ∞} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ n v) (hs : ContDiff ℝ n s)
    (hF : ContDiff ℝ n (Function.uncurry F)) (W : ℝ) :
    ContDiff ℝ n (fun z : E × ℝ => neutralParticular v s W (F z.1) z.2) := by
  exact (((hs.comp contDiff_snd).div_const W).smul
    (contDiff_neutral_intervalIntegral (F := fun x t => v t • F x t) ((hv.comp contDiff_snd).smul hF))).sub
      (((hv.comp contDiff_snd).div_const W).smul
        (contDiff_neutral_intervalIntegral (F := fun x t => s t • F x t) ((hs.comp contDiff_snd).smul hF)))

private theorem contDiff_fixed_angleIntegral {n : ℕ∞} {F : E → ℝ → G}
    (hF : ContDiff ℝ n (Function.uncurry F)) (T : ℝ) :
    ContDiff ℝ n (fun z : E × ℝ => ∫ t in 0..T, F z.1 t) :=
  (contDiff_neutral_intervalIntegral hF).comp (contDiff_fst.prodMk contDiff_const)

/-- The monodromy correction preserves joint (C^n) regularity. -/
theorem contDiff_neutralMonodromyCorrected {n : ℕ∞} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ n v) (hs : ContDiff ℝ n s)
    (hF : ContDiff ℝ n (Function.uncurry F)) (W T : ℝ) :
    ContDiff ℝ n (fun z : E × ℝ => neutralMonodromyCorrected v s W T (F z.1) z.2) :=
  (contDiff_neutralParticular hv hs hF W).add
    (((hs.comp contDiff_snd).div_const (T * W)).smul
      (contDiff_fixed_angleIntegral (F := fun x t => s t • F x t) ((hs.comp contDiff_snd).smul hF) T))

/-- The integral normalization preserves joint (C^n) regularity. -/
theorem contDiff_neutralNormalized {n : ℕ∞} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ n v) (hs : ContDiff ℝ n s)
    (hF : ContDiff ℝ n (Function.uncurry F)) (W T : ℝ) :
    ContDiff ℝ n (fun z : E × ℝ => neutralNormalized v s W T (F z.1) z.2) := by
  have h := contDiff_neutralMonodromyCorrected hv hs hF W T
  exact h.sub (((hv.comp contDiff_snd).div_const _).smul
    (contDiff_fixed_angleIntegral
      (F := fun x t => v t • neutralMonodromyCorrected v s W T (F x) t) ((hv.comp contDiff_snd).smul h) T))

private theorem norm_weighted_angleIntegral_le {v : ℝ → ℝ} {F : ℝ → G} {T θ M B : ℝ}
    (hθ : θ ∈ Icc 0 T) (hM : 0 ≤ M)
    (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (hF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ B) :
    ‖∫ t in 0..θ, v t • F t‖ ≤ M * B * θ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := θ) (f := fun t => v t • F t) (C := M * B) ?_
  · simpa only [sub_zero, abs_of_nonneg hθ.1] using h
  · intro t ht
    rw [uIoc_of_le hθ.1] at ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.trans hθ.2⟩
    exact (norm_smul_le _ _).trans (mul_le_mul (hv t ht') (hF t ht') (norm_nonneg _) hM)

/-- Supremum estimate for the particular solution, valid for vector-valued forcing. -/
theorem norm_neutralParticular_le {v s : ℝ → ℝ} {F : ℝ → G} {W T θ M B : ℝ}
    (hθ : θ ∈ Icc 0 T) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (hs : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ B) :
    ‖neutralParticular v s W F θ‖ ≤ (2 * T * M ^ 2 / |W|) * B := by
  have hquot (a : ℝ) (ha : ‖a‖ ≤ M) : ‖a / W‖ ≤ M / |W| := by
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right ha (abs_nonneg _)
  have hprod (a : ℝ) (ha : ‖a‖ ≤ M) (w : ℝ → ℝ)
      (hw : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ M) :
      ‖(a / W) • (∫ t in 0..θ, w t • F t)‖ ≤ M / |W| * (M * B * T) := by
    apply (norm_smul_le _ _).trans
    exact mul_le_mul (hquot a ha)
      ((norm_weighted_angleIntegral_le hθ hM hw hF).trans
        (mul_le_mul_of_nonneg_left hθ.2 (mul_nonneg hM hB)))
      (norm_nonneg _) (div_nonneg hM (abs_nonneg _))
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ M / |W| * (M * B * T) + M / |W| * (M * B * T) :=
      add_le_add (hprod _ (hs θ hθ) _ hv) (hprod _ (hv θ hθ) _ hs)
    _ = _ := by ring

/-- Supremum estimate after correcting the monodromy. -/
theorem norm_neutralMonodromyCorrected_le {v s : ℝ → ℝ} {F : ℝ → G} {W T θ M B : ℝ}
    (hT : 0 < T) (hθ : θ ∈ Icc 0 T) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (hs : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ B) :
    ‖neutralMonodromyCorrected v s W T F θ‖ ≤ ((2 * T + 1) * M ^ 2 / |W|) * B := by
  have hquot : ‖s θ / (T * W)‖ ≤ M / (T * |W|) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hT]
    exact div_le_div_of_nonneg_right (hs θ hθ) (mul_nonneg hT.le (abs_nonneg _))
  have hint := norm_weighted_angleIntegral_le (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    hM hs hF
  have hprod := (norm_smul_le (s θ / (T * W)) (∫ t in 0..T, s t • F t)).trans
    (mul_le_mul hquot hint (norm_nonneg _) (div_nonneg hM (mul_nonneg hT.le (abs_nonneg _))))
  apply (norm_add_le _ _).trans
  calc
    _ ≤ (2 * T * M ^ 2 / |W|) * B + M / (T * |W|) * (M * B * T) :=
      add_le_add (norm_neutralParticular_le hθ hM hB hv hs hF) hprod
    _ = _ := by
      by_cases hW : W = 0
      · simp [hW]
      · field_simp [hT.ne', abs_ne_zero.mpr hW]

/-- Supremum estimate for the normalized inverse. The constant depends only on
the period, a bound for the fundamental pair, the Wronskian, and the translation mass. -/
theorem norm_neutralNormalized_le {v s : ℝ → ℝ} {F : ℝ → G} {W T θ M B : ℝ}
    (hT : 0 < T) (hθ : θ ∈ Icc 0 T) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (hs : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ B) :
    ‖neutralNormalized v s W T F θ‖ ≤
      (((2 * T + 1) * M ^ 2 / |W|) * (1 + T * M ^ 2 / |∫ t in 0..T, v t ^ 2|)) * B := by
  let A := (2 * T + 1) * M ^ 2 / |W|
  let q := ∫ t in 0..T, v t ^ 2
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖neutralMonodromyCorrected v s W T F t‖ ≤ A * B :=
    norm_neutralMonodromyCorrected_le hT ht hM hB hv hs hF
  have hquot : ‖v θ / q‖ ≤ M / |q| := by
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right (hv θ hθ) (abs_nonneg _)
  have hint := norm_weighted_angleIntegral_le (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    hM hv hU
  have hprod := (norm_smul_le (v θ / q)
    (∫ t in 0..T, v t • neutralMonodromyCorrected v s W T F t)).trans
    (mul_le_mul hquot hint (norm_nonneg _) (div_nonneg hM (abs_nonneg _)))
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ A * B + M / |q| * (M * (A * B) * T) := add_le_add (hU θ hθ) hprod
    _ = A * (1 + T * M ^ 2 / |q|) * B := by ring

private theorem iteratedFDeriv_angle_section {k : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ k (Function.uncurry F)) (x : E) (t : ℝ) :
    iteratedFDeriv ℝ k (fun y => F y t) x =
      (iteratedFDeriv ℝ k (Function.uncurry F) (x, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E ℝ) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let H := fun z : E × ℝ => Function.uncurry F (z + (0, t))
  have hH : ContDiff ℝ k H := hF.comp (contDiff_id.add contDiff_const)
  have he : (fun y => F y t) = H ∘ L := by
    funext y
    simp [H, L]
  rw [he, L.iteratedFDeriv_comp_right hH x le_rfl]
  have ha := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := Function.uncurry F) k (0, t) (L x)
  simpa [H, L] using congrArg
    (fun D : (E × ℝ) [×k]→L[ℝ] G => D.compContinuousLinearMap (fun _ => L)) ha

/-- All parameter derivatives commute with the angle integral over a fixed oriented interval. -/
theorem iteratedFDeriv_neutral_intervalIntegral {k : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ k (Function.uncurry F)) (x : E) (b : ℝ) :
    iteratedFDeriv ℝ k (fun y => ∫ t in 0..b, F y t) x =
      ∫ t in 0..b, iteratedFDeriv ℝ k (fun y => F y t) x := by
  let p := ftaylorSeries ℝ (Function.uncurry F)
  have hc (i : ℕ) (hi : i ≤ k) : Continuous (fun z => ‖p z i‖) :=
    (hF.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm
  let K := uIcc (0 : ℝ) b
  let g (i : Fin (k + 1)) (z : E × ℝ) := ‖p z i‖
  have hg (i : Fin (k + 1)) : Continuous (g i) :=
    hc i (Nat.lt_succ_iff.mp i.isLt)
  let S (z : E × ℝ) := ∑ i : Fin (k + 1), g i z
  have hS : Continuous S := continuous_finsetSum _ fun i _ => hg i
  obtain ⟨B, hB⟩ := (isCompact_singleton (x := x) |>.prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := b))).exists_bound_of_continuousOn hS.continuousOn
  let N := {z | S z < B + 1}
  have hN : IsOpen N := isOpen_lt hS continuous_const
  have hsub : ({x} : Set E) ×ˢ K ⊆ N := by
    intro z hz
    exact (le_trans (le_abs_self _) (hB z hz)).trans_lt (lt_add_one _)
  obtain ⟨u, w, hu, _, hxu, hKw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hN hsub
  have hx : x ∈ u := hxu (mem_singleton x)
  have hfin : volume (Ι 0 b) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hh := hasFTaylorSeriesUpToOn_setIntegral_of_le_const (μ := volume) (p := p)
    (C := fun _ => B + 1) hu (t := Ι 0 b) (isCompact_uIcc.isSeparable.mono uIoc_subset_uIcc)
    measurableSet_uIoc hfin
    ((hasFTaylorSeriesUpToOn_univ_iff.mpr hF.ftaylorSeries).mono (subset_univ _))
    (fun y hy t ht i hi => by
      have hi' : i < k + 1 := Nat.lt_succ_of_le (by exact_mod_cast hi)
      exact (Finset.single_le_sum (f := fun j : Fin (k + 1) => g j (y, t))
        (fun j _ => norm_nonneg _) (Finset.mem_univ ⟨i, hi'⟩)).trans
        (huw ⟨hy, hKw (uIoc_subset_uIcc ht)⟩).le)
  have he := hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) le_rfl hu.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen k hu hx] at he
  have hInt := hF.parametric_integral (μ := volume) isCompact_uIcc uIoc_subset_uIcc hfin
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [iteratedFDeriv_const_smul_apply' hInt.contDiffAt]
  simp_rw [iteratedFDeriv_angle_section hF x]
  exact congrArg (fun D : E [×k]→L[ℝ] G => (if 0 ≤ b then (1 : ℝ) else -1) • D) he.symm

private theorem contDiff_angle_section {k : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ k (Function.uncurry F)) (t : ℝ) :
    ContDiff ℝ k (fun y => F y t) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_weighted_angleIntegral {k : ℕ} {F : E → ℝ → G} {v : ℝ → ℝ}
    (hv : ContDiff ℝ k v) (hF : ContDiff ℝ k (Function.uncurry F)) (b : ℝ) :
    ContDiff ℝ k (fun y => ∫ t in 0..b, v t • F y t) := by
  exact (contDiff_neutral_intervalIntegral (n := (k : ℕ∞))
    (F := fun y t => v t • F y t) ((hv.comp contDiff_snd).smul hF)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem iteratedFDeriv_weighted_angleIntegral {k : ℕ} {F : E → ℝ → G}
    {v : ℝ → ℝ} (hv : ContDiff ℝ k v) (hF : ContDiff ℝ k (Function.uncurry F))
    (x : E) (b : ℝ) :
    iteratedFDeriv ℝ k (fun y => ∫ t in 0..b, v t • F y t) x =
      ∫ t in 0..b, v t • iteratedFDeriv ℝ k (fun y => F y t) x := by
  rw [iteratedFDeriv_neutral_intervalIntegral
    (F := fun y t => v t • F y t) ((hv.comp contDiff_snd).smul hF) x b]
  simp_rw [iteratedFDeriv_const_smul_apply' (contDiff_angle_section hF _).contDiffAt]

/-- The zero-data formula acts on each parameter jet by the same operator. -/
theorem iteratedFDeriv_neutralParticular {k : ℕ} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ k v) (hs : ContDiff ℝ k s) (hF : ContDiff ℝ k (Function.uncurry F))
    (W θ : ℝ) (x : E) :
    iteratedFDeriv ℝ k (fun y => neutralParticular v s W (F y) θ) x =
      neutralParticular v s W (fun t => iteratedFDeriv ℝ k (fun y => F y t) x) θ := by
  have ha := contDiff_weighted_angleIntegral hv hF θ
  have hb := contDiff_weighted_angleIntegral hs hF θ
  unfold neutralParticular
  rw [fun_iteratedFDeriv_sub (ha.const_smul _) (hb.const_smul _)]
  dsimp only
  rw [iteratedFDeriv_const_smul_apply' ha.contDiffAt, iteratedFDeriv_const_smul_apply' hb.contDiffAt,
    iteratedFDeriv_weighted_angleIntegral hv hF x θ,
    iteratedFDeriv_weighted_angleIntegral hs hF x θ]

/-- The monodromy correction commutes with parameter differentiation to finite order. -/
theorem iteratedFDeriv_neutralMonodromyCorrected {k : ℕ} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ k v) (hs : ContDiff ℝ k s) (hF : ContDiff ℝ k (Function.uncurry F))
    (W T θ : ℝ) (x : E) :
    iteratedFDeriv ℝ k (fun y => neutralMonodromyCorrected v s W T (F y) θ) x =
      neutralMonodromyCorrected v s W T (fun t => iteratedFDeriv ℝ k (fun y => F y t) x) θ := by
  have ha : ContDiff ℝ k (fun y => neutralParticular v s W (F y) θ) :=
    (contDiff_neutralParticular (n := (k : ℕ∞)) hv hs hF W).comp
      (contDiff_id.prodMk contDiff_const)
  have hb := contDiff_weighted_angleIntegral hs hF T
  unfold neutralMonodromyCorrected
  rw [fun_iteratedFDeriv_add ha (hb.const_smul _)]
  dsimp only
  rw [iteratedFDeriv_neutralParticular hv hs hF W θ,
    iteratedFDeriv_const_smul_apply' hb.contDiffAt, iteratedFDeriv_weighted_angleIntegral hs hF x T]

/-- Integral normalization commutes with parameter differentiation to finite order. -/
theorem iteratedFDeriv_neutralNormalized {k : ℕ} {v s : ℝ → ℝ} {F : E → ℝ → G}
    (hv : ContDiff ℝ k v) (hs : ContDiff ℝ k s) (hF : ContDiff ℝ k (Function.uncurry F))
    (W T θ : ℝ) (x : E) :
    iteratedFDeriv ℝ k (fun y => neutralNormalized v s W T (F y) θ) x =
      neutralNormalized v s W T (fun t => iteratedFDeriv ℝ k (fun y => F y t) x) θ := by
  let U := fun y => neutralMonodromyCorrected v s W T (F y)
  have hU : ContDiff ℝ k (Function.uncurry U) :=
    contDiff_neutralMonodromyCorrected (n := (k : ℕ∞)) hv hs hF W T
  have ha := contDiff_angle_section hU θ
  have hb := contDiff_weighted_angleIntegral hv hU T
  unfold neutralNormalized
  change iteratedFDeriv ℝ k (fun y => U y θ -
    (v θ / (∫ t in 0..T, v t ^ 2)) • (∫ t in 0..T, v t • U y t)) x = _
  rw [fun_iteratedFDeriv_sub ha (hb.const_smul _)]
  dsimp only
  rw [iteratedFDeriv_const_smul_apply' hb.contDiffAt, iteratedFDeriv_weighted_angleIntegral hv hU x T]
  rw [show iteratedFDeriv ℝ k (fun y => U y θ) x = _ from
    iteratedFDeriv_neutralMonodromyCorrected hv hs hF W T θ x]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show iteratedFDeriv ℝ k (fun y => U y t) x = _ from
    iteratedFDeriv_neutralMonodromyCorrected hv hs hF W T t x]

/-- The normalized operator bounds every finite parameter jet by the supremum
of the same jet of the forcing over the angle interval. The operator constant
is independent of the parameter, the forcing, and the jet order. -/
theorem norm_iteratedFDeriv_neutralNormalized_le {k : ℕ} {v s : ℝ → ℝ}
    {F : E → ℝ → G} {W T θ M B : ℝ} {x : E}
    (hT : 0 < T) (hθ : θ ∈ Icc 0 T) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ContDiff ℝ k v) (hs : ContDiff ℝ k s) (hF : ContDiff ℝ k (Function.uncurry F))
    (hvM : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (hsM : ∀ t ∈ Icc 0 T, ‖s t‖ ≤ M)
    (hFB : ∀ t ∈ Icc 0 T, ‖iteratedFDeriv ℝ k (fun y => F y t) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y => neutralNormalized v s W T (F y) θ) x‖ ≤
      (((2 * T + 1) * M ^ 2 / |W|) * (1 + T * M ^ 2 / |∫ t in 0..T, v t ^ 2|)) * B := by
  rw [iteratedFDeriv_neutralNormalized hv hs hF W T θ x]
  exact norm_neutralNormalized_le hT hθ hM hB hvM hsM hFB

/-- The scaling mode has the same differentiability order as its profiles. -/
theorem contDiff_oscillatorScalingMode {n : ℕ∞} {p : ℕ} {P v : ℝ → ℝ}
    (hP : ContDiff ℝ n P) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (oscillatorScalingMode p P v) :=
  (contDiff_const.mul hP).add (contDiff_id.mul hv)

/-- The corrected vector-valued formula specializes to the oscillator's scalar formula. -/
theorem neutralMonodromyCorrected_eq_oscillatorNeutralPeriodicPart
    (p : ℕ) (P v F : ℝ → ℝ) (T θ : ℝ) :
    neutralMonodromyCorrected v (oscillatorScalingMode p P v)
      (oscillatorNeutralWronskian p P v) T F θ = oscillatorNeutralPeriodicPart p P v F T θ := by
  simp only [neutralMonodromyCorrected, neutralParticular,
    oscillatorNeutralPeriodicPart, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The mean-normalized vector-valued formula specializes to the scalar periodic inverse. -/
theorem neutralNormalized_eq_oscillatorNeutralInverse
    (p : ℕ) (P v F : ℝ → ℝ) (T θ : ℝ) :
    neutralNormalized v (oscillatorScalingMode p P v)
      (oscillatorNeutralWronskian p P v) T F θ = oscillatorNeutralInverse p P v F T θ := by
  simp only [neutralNormalized, neutralMonodromyCorrected_eq_oscillatorNeutralPeriodicPart,
    oscillatorNeutralInverse, smul_eq_mul, mul_comm (v _), div_mul_eq_mul_div]

/-- Joint smooth dependence of the periodic angle inverse on the forcing parameters and angle. -/
theorem contDiff_uncurry_oscillatorNeutralInverse {n : ℕ∞} {p : ℕ} {P v : ℝ → ℝ}
    {F : E → ℝ → ℝ} (hP : ContDiff ℝ n P) (hv : ContDiff ℝ n v)
    (hF : ContDiff ℝ n (Function.uncurry F)) (T : ℝ) :
    ContDiff ℝ n (fun z : E × ℝ => oscillatorNeutralInverse p P v (F z.1) T z.2) := by
  simpa only [neutralNormalized_eq_oscillatorNeutralInverse] using
    contDiff_neutralNormalized hv (contDiff_oscillatorScalingMode (p := p) hP hv) hF
      (oscillatorNeutralWronskian p P v) T

/-- Uniform jet bound for the scalar periodic inverse on `[0, 2 * Real.pi]`.
The estimate applies at each parameter and uses the forcing jet at that parameter. -/
theorem norm_iteratedFDeriv_oscillatorNeutralInverse_le {k p : ℕ} {P v : ℝ → ℝ}
    {F : E → ℝ → ℝ} {θ M B : ℝ} {x : E}
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hP : ContDiff ℝ k P) (hv : ContDiff ℝ k v) (hF : ContDiff ℝ k (Function.uncurry F))
    (hvM : ∀ t ∈ Icc 0 (2 * Real.pi), ‖v t‖ ≤ M)
    (hsM : ∀ t ∈ Icc 0 (2 * Real.pi), ‖oscillatorScalingMode p P v t‖ ≤ M)
    (hFB : ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedFDeriv ℝ k (fun y => F y t) x‖ ≤ B) :
    let T := 2 * Real.pi
    ‖iteratedFDeriv ℝ k (fun y => oscillatorNeutralInverse p P v (F y) T θ) x‖ ≤
      (((2 * T + 1) * M ^ 2 / |oscillatorNeutralWronskian p P v|) *
        (1 + T * M ^ 2 / |∫ t in 0..T, v t ^ 2|)) * B := by
  simpa only [neutralNormalized_eq_oscillatorNeutralInverse] using
    norm_iteratedFDeriv_neutralNormalized_le (W := oscillatorNeutralWronskian p P v)
      (mul_pos (show (0 : ℝ) < 2 from two_pos) Real.pi_pos) hθ hM hB hv
      (contDiff_oscillatorScalingMode (p := p) hP hv) hF hvM hsM hFB


private def angleJetBound (m : ℕ) (T : ℝ) (f : ℝ → G) (B : ℝ) : Prop :=
  ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j f t‖ ≤ B

private theorem angleJetBound_smul {m : ℕ} {T A B : ℝ} {a : ℝ → ℝ} {f : ℝ → G}
    (ha : ContDiff ℝ m a) (hf : ContDiff ℝ m f)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (haA : angleJetBound m T a A)
    (hfB : angleJetBound m T f B) :
    angleJetBound m T (fun t => a t • f t) (2 ^ m * A * B) := by
  intro j hj t ht
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (norm_iteratedFDeriv_smul_le ha hf t (by exact_mod_cast hj)).trans
  simp_rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (haA i (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj) t ht)
          (hfB (j - i) ((Nat.sub_le j i).trans hj) t ht) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * (A * B) := by
      rw [← Finset.sum_mul]
      exact congrArg (fun r : ℝ => r * (A * B)) (by exact_mod_cast Nat.sum_range_choose j)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

private theorem angleJetBound_primitive {m : ℕ} {T B : ℝ} {f : ℝ → G}
    [CompleteSpace G] (hf : Continuous f) (hB : 0 ≤ B) (hfB : angleJetBound m T f B) :
    angleJetBound m T (fun t => ∫ r in 0..t, f r) ((T + 1) * B) := by
  intro j hj t ht
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := 0) (b := t) (C := B) (fun r hr => by
        rw [uIoc_of_le ht.1] at hr
        simpa only [iteratedDeriv_zero] using hfB 0 (Nat.zero_le _) r ⟨hr.1.le, hr.2.trans ht.2⟩)
    rw [sub_zero, abs_of_nonneg ht.1] at h
    exact h.trans (by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right (ht.2.trans (le_add_of_nonneg_right zero_le_one)) hB)
  | succ j =>
    rw [iteratedDeriv_succ', show deriv (fun t => ∫ r in 0..t, f r) = f from
      funext fun r => (intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable 0 r) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf.continuousAt).deriv]
    apply (hfB j ((Nat.le_succ j).trans hj) t ht).trans
    exact le_mul_of_one_le_left hB (le_add_of_nonneg_left (ht.1.trans ht.2))

private theorem contDiff_anglePrimitive {m : ℕ} {f : ℝ → G} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (fun t => ∫ r in 0..t, f r) :=
  (contDiff_neutral_intervalIntegral (n := (m : ℕ∞))
    (E := ℝ) (F := fun _ r => f r) (hf.comp contDiff_snd)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

private theorem angleJetBound_div_const {m : ℕ} {T A c : ℝ} {v : ℝ → ℝ}
    (h : angleJetBound m T v A) : angleJetBound m T (fun t => v t / c) (A / |c|) := by
  intro j hj t ht
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_const_mul_field, norm_mul, norm_inv, Real.norm_eq_abs c]
  exact mul_le_mul_of_nonneg_left (h j hj t ht) (inv_nonneg.mpr (abs_nonneg c))

private theorem angleJetBound_smul_const {m : ℕ} {T A B : ℝ} {v : ℝ → ℝ} {z : G}
    (hv : ContDiff ℝ m v) (h : angleJetBound m T v A) (hA : 0 ≤ A) (hz : ‖z‖ ≤ B) :
    angleJetBound m T (fun t => v t • z) (A * B) := by
  intro j hj t ht
  rw [iteratedDeriv_smul_const (hv.of_le (by exact_mod_cast hj)).contDiffAt z]
  exact (norm_smul_le _ _).trans (mul_le_mul (h j hj t ht) hz (norm_nonneg _) hA)

private theorem angleJetBound_sub {m : ℕ} {T A B : ℝ} {f g : ℝ → G}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (hA : angleJetBound m T f A) (hB : angleJetBound m T g B) :
    angleJetBound m T (fun t => f t - g t) (A + B) := by
  intro j hj t ht
  change ‖iteratedDeriv j (f - g) t‖ ≤ A + B
  rw [iteratedDeriv_sub (hf.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.of_le (by exact_mod_cast hj)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hA j hj t ht) (hB j hj t ht))

private theorem angleJetBound_add {m : ℕ} {T A B : ℝ} {f g : ℝ → G}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (hA : angleJetBound m T f A) (hB : angleJetBound m T g B) :
    angleJetBound m T (fun t => f t + g t) (A + B) := by
  intro j hj t ht
  change ‖iteratedDeriv j (f + g) t‖ ≤ A + B
  rw [iteratedDeriv_add (hf.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.of_le (by exact_mod_cast hj)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hA j hj t ht) (hB j hj t ht))

/-- The normalized inverse is bounded in every finite angle differentiability
norm. Its constant is independent of the forcing. This estimate works for
multilinear-map-valued forcing, including a fixed order of parameter jet. -/
theorem exists_norm_iteratedDeriv_neutralNormalized_le [CompleteSpace G]
    {m : ℕ} {v s : ℝ → ℝ} {W T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hv : ContDiff ℝ m v) (hs : ContDiff ℝ m s)
    (hvM : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j v t‖ ≤ M)
    (hsM : ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j s t‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (F : ℝ → G) (B : ℝ), 0 ≤ B → ContDiff ℝ m F →
      (∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j F t‖ ≤ B) →
        ∀ j ≤ m, ∀ t ∈ Icc 0 T, ‖iteratedDeriv j (neutralNormalized v s W T F) t‖ ≤ C * B := by
  let A := 2 ^ m * (M / |W|) * ((T + 1) * (2 ^ m * M))
  let D := A + A + M / |T * W| * (M * T)
  let q := ∫ t in 0..T, v t ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + M / |q| * (M * D * T), by positivity, ?_⟩
  intro F B hB hF hFB
  have hv0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖v t‖ ≤ M := by
    simpa only [iteratedDeriv_zero] using hvM 0 (Nat.zero_le _) t ht
  have hs0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖s t‖ ≤ M := by
    simpa only [iteratedDeriv_zero] using hsM 0 (Nat.zero_le _) t ht
  have hF0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖F t‖ ≤ B := by
    simpa only [iteratedDeriv_zero] using hFB 0 (Nat.zero_le _) t ht
  have hpart (a b : ℝ → ℝ) (ha : ContDiff ℝ m a) (hb : ContDiff ℝ m b)
      (haM : angleJetBound m T a M) (hbM : angleJetBound m T b M) :
      angleJetBound m T (fun t => (a t / W) • (∫ r in 0..t, b r • F r)) (A * B) := by
    have h := angleJetBound_smul (ha.div_const W) (contDiff_anglePrimitive (hb.smul hF))
      (div_nonneg hM (abs_nonneg _))
      (show 0 ≤ (T + 1) * (2 ^ m * M * B) by positivity)
      (angleJetBound_div_const (c := W) haM)
      (angleJetBound_primitive (hb.smul hF).continuous (by positivity)
        (angleJetBound_smul hb hF hM hB hbM hFB))
    convert h using 1
    dsimp [A]
    ring
  have hc₁ := (hs.div_const W).smul (contDiff_anglePrimitive (hv.smul hF))
  have hc₂ := (hv.div_const W).smul (contDiff_anglePrimitive (hs.smul hF))
  have hV := angleJetBound_sub hc₁ hc₂ (hpart s v hs hv hsM hvM) (hpart v s hv hs hvM hsM)
  have hmono := norm_weighted_angleIntegral_le (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    hM hs0 hF0
  have hc₃ := (hs.div_const (T * W)).smul contDiff_const
    (g := fun _ : ℝ => ∫ t in 0..T, s t • F t)
  have hU : ContDiff ℝ m (neutralMonodromyCorrected v s W T F) :=
    (hc₁.sub hc₂).add hc₃
  have hUB : angleJetBound m T (neutralMonodromyCorrected v s W T F) (D * B) := by
    have h := angleJetBound_add (hc₁.sub hc₂) hc₃ hV
      (angleJetBound_smul_const (hs.div_const (T * W))
        (angleJetBound_div_const (c := T * W) hsM) (div_nonneg hM (abs_nonneg _)) hmono)
    rw [show D * B = A * B + A * B + M / |T * W| * (M * B * T) by dsimp [D]; ring]
    exact h
  have hU0 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖neutralMonodromyCorrected v s W T F t‖ ≤ D * B := by
    simpa only [iteratedDeriv_zero] using hUB 0 (Nat.zero_le _) t ht
  have hproj := norm_weighted_angleIntegral_le (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩)
    hM hv0 hU0
  have h := angleJetBound_sub hU
    ((hv.div_const q).smul (contDiff_const (c := ∫ t in 0..T, v t • neutralMonodromyCorrected v s W T F t)))
    hUB (angleJetBound_smul_const (hv.div_const q)
      (angleJetBound_div_const (c := q) hvM) (div_nonneg hM (abs_nonneg _)) hproj)
  change angleJetBound m T (neutralNormalized v s W T F) ((D + M / |q| * (M * D * T)) * B)
  rw [show (D + M / |q| * (M * D * T)) * B = D * B + M / |q| * (M * (D * B) * T) by ring]
  exact h


/-- A finite parameter jet of a jointly differentiable forcing is itself a
differentiable function of the angle, with the corresponding order budget. -/
theorem contDiff_iteratedFDeriv_angle_section {m k : ℕ} {F : E → ℝ → G}
    (hF : ContDiff ℝ (↑(m + k) : ℕ∞ω) (Function.uncurry F)) (x : E) :
    ContDiff ℝ m (fun t => iteratedFDeriv ℝ k (fun y => F y t) x) := by
  have hFk : ContDiff ℝ k (Function.uncurry F) :=
    hF.of_le (by exact_mod_cast Nat.le_add_left k m)
  have hj : ContDiff ℝ m (iteratedFDeriv ℝ k (Function.uncurry F)) :=
    hF.iteratedFDeriv_right (by exact_mod_cast Nat.le_refl (m + k))
  simp_rw [iteratedFDeriv_angle_section hFk x]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (F := G) (fun _ : Fin k => ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp
      (hj.comp ((contDiff_const (c := x)).prodMk contDiff_id))

/-- The scalar periodic inverse is bounded on mixed angle and parameter jets
over the full closed angle period. The same constant works at every parameter
and for all orders of angle differentiation up to `m`. -/
theorem exists_norm_iteratedDeriv_iteratedFDeriv_oscillatorNeutralInverse_le
    {m k p : ℕ} {P v : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hP : ContDiff ℝ (max m k : ℕ) P) (hv : ContDiff ℝ (max m k : ℕ) v)
    (hvM : ∀ j ≤ m, ∀ t ∈ Icc 0 (2 * Real.pi), ‖iteratedDeriv j v t‖ ≤ M)
    (hsM : ∀ j ≤ m, ∀ t ∈ Icc 0 (2 * Real.pi),
      ‖iteratedDeriv j (oscillatorScalingMode p P v) t‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (F : E → ℝ → ℝ) (x : E) (B : ℝ), 0 ≤ B →
      ContDiff ℝ (↑(m + k) : ℕ∞ω) (Function.uncurry F) →
      (∀ j ≤ m, ∀ t ∈ Icc 0 (2 * Real.pi),
        ‖iteratedDeriv j (fun θ => iteratedFDeriv ℝ k (fun y => F y θ) x) t‖ ≤ B) →
      ∀ j ≤ m, ∀ t ∈ Icc 0 (2 * Real.pi),
        ‖iteratedDeriv j (fun θ => iteratedFDeriv ℝ k
          (fun y => oscillatorNeutralInverse p P v (F y) (2 * Real.pi) θ) x) t‖ ≤ C * B := by
  have hv_m : ContDiff ℝ m v := hv.of_le (by exact_mod_cast le_max_left m k)
  have hP_m : ContDiff ℝ m P := hP.of_le (by exact_mod_cast le_max_left m k)
  have hv_k : ContDiff ℝ k v := hv.of_le (by exact_mod_cast le_max_right m k)
  have hP_k : ContDiff ℝ k P := hP.of_le (by exact_mod_cast le_max_right m k)
  let T := 2 * Real.pi
  let W := oscillatorNeutralWronskian p P v
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedDeriv_neutralNormalized_le
    (G := E [×k]→L[ℝ] ℝ) (W := W) hT hM hv_m (contDiff_oscillatorScalingMode hP_m hv_m) hvM hsM
  refine ⟨C, hC, ?_⟩
  intro F x B hB hF hFB j hj t ht
  let J := fun θ => iteratedFDeriv ℝ k (fun y => F y θ) x
  have hFk : ContDiff ℝ k (Function.uncurry F) :=
    hF.of_le (by exact_mod_cast Nat.le_add_left k m)
  have hEq : (fun θ => iteratedFDeriv ℝ k
      (fun y => oscillatorNeutralInverse p P v (F y) T θ) x) =
      neutralNormalized v (oscillatorScalingMode p P v) W T J := by
    funext θ
    simp_rw [← neutralNormalized_eq_oscillatorNeutralInverse]
    exact iteratedFDeriv_neutralNormalized hv_k (contDiff_oscillatorScalingMode hP_k hv_k)
      hFk W T θ x
  change ‖iteratedDeriv j (fun θ => iteratedFDeriv ℝ k
    (fun y => oscillatorNeutralInverse p P v (F y) T θ) x) t‖ ≤ C * B
  rw [hEq]
  exact h J B hB (contDiff_iteratedFDeriv_angle_section hF x) hFB j hj t ht

end NLW
