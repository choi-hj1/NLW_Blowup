module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Angular.InverseWords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import NLW.Angular.IncidentPowers
import NLW.Angular.NormalExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial taper of the inward graph

The correction is taken in the physical radial variable, after inserting the
fast radial phase. Graph jets are within the half-space starting at the actual
initial radius. The other variables can include both the phase and a sphere
chart, or the physical time and ambient angular variables.
-/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW

noncomputable section

/-- The radial cutoff at unit scale, with transition on `[1/4, 1/2]`. -/
@[expose] def inwardRadialCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t)

/-- The unit radial cutoff is smooth. -/
theorem contDiff_inwardRadialCutoff : ContDiff ℝ ∞ inwardRadialCutoff :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id) :
      ContDiff ℝ ∞ (fun t : ℝ ↦ 2 - 4 * t))

/-- At the inner end of the transition the cutoff preserves the correction. -/
theorem inwardRadialCutoff_eq_one {t : ℝ} (ht : t ≤ 1 / 4) :
    inwardRadialCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- At the outer end of the transition the cutoff removes the correction. -/
theorem inwardRadialCutoff_eq_zero {t : ℝ} (ht : 1 / 2 ≤ t) :
    inwardRadialCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev radialSlab (a : ℝ) : Set (ℝ × E) := Ici a ×ˢ univ

private theorem uniqueDiffOn_radialSlab (a : ℝ) :
    UniqueDiffOn ℝ (radialSlab (E := E) a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

/-- The inward potential with the radial background and the tapered correction. -/
@[expose] def inwardTaperedGraph (K : ℝ) (Gb : ℝ → ℝ) (U : ℝ × E → ℝ)
    (z : ℝ × E) : ℝ := Gb z.1 + inwardRadialCutoff (z.1 / K) * U z

/-- Twice the physical radial derivative, with the other variables fixed.
The within derivative also records the velocity at the starting radius. -/
@[expose] def inwardGraphRadial (a : ℝ) (G : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  2 * fderivWithin ℝ G (Ici a ×ˢ univ) z (1, 0)

/-- The taper preserves joint smoothness up to the start of the inward slab. -/
theorem contDiffOn_inwardTaperedGraph {a K : ℝ} {Gb : ℝ → ℝ} {U : ℝ × E → ℝ}
    (hb : ContDiffOn ℝ ∞ Gb (Ici a)) (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ)) :
    ContDiffOn ℝ ∞ (inwardTaperedGraph K Gb U) (Ici a ×ˢ univ) :=
  (hb.comp contDiff_fst.contDiffOn (show MapsTo Prod.fst (radialSlab (E := E) a) (Ici a)
    from fun _ hz ↦ hz.1)).add
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).contDiffOn.mul hU)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The tapered graph is exactly radial on the outer part of the slab. -/
theorem inwardTaperedGraph_eq_radial {K : ℝ} (hK : 0 < K)
    (Gb : ℝ → ℝ) (U : ℝ × E → ℝ) (z : ℝ × E) (hz : K / 2 ≤ z.1) :
    inwardTaperedGraph K Gb U z = Gb z.1 := by
  rw [inwardTaperedGraph, inwardRadialCutoff_eq_zero ((le_div_iff₀ hK).2 (by linarith)),
    zero_mul, add_zero]

/-- The radial velocity is computed from the actual one-variable radial slice. -/
theorem inwardGraphRadial_eq_derivWithin {a : ℝ} {G : ℝ × E → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) {t : ℝ} (ht : a ≤ t) (y : E) :
    inwardGraphRadial a G (t, y) = 2 * derivWithin (fun s ↦ G (s, y)) (Ici a) t := by
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, y)) (1, 0) (Ici a) t :=
    ((hasDerivAt_id' t).hasDerivWithinAt).prodMk (hasDerivWithinAt_const t (Ici a) y)
  have hF := (hG.differentiableOn (by simp) (t, y) ⟨ht, mem_univ y⟩).hasFDerivWithinAt
  have hm : MapsTo (fun s ↦ (s, y)) (Ici a) (radialSlab a) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hd := hF.comp_hasDerivWithinAt t hline hm
  exact congrArg (2 * ·) (hd.derivWithin (uniqueDiffOn_Ici a t ht)).symm

/-- Differentiation includes the derivative of the radial cutoff itself. -/
theorem inwardGraphRadial_tapered {a K : ℝ} {Gb : ℝ → ℝ} {U : ℝ × E → ℝ}
    (hb : ContDiffOn ℝ ∞ Gb (Ici a)) (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ))
    {t : ℝ} (ht : a ≤ t) (y : E) :
    inwardGraphRadial a (inwardTaperedGraph K Gb U) (t, y) =
      2 * derivWithin Gb (Ici a) t +
      inwardRadialCutoff (t / K) * inwardGraphRadial a U (t, y) +
      2 * (deriv inwardRadialCutoff (t / K) / K) * U (t, y) := by
  rw [inwardGraphRadial_eq_derivWithin (contDiffOn_inwardTaperedGraph hb hU) ht,
    inwardGraphRadial_eq_derivWithin hU ht]
  have hu := uniqueDiffOn_Ici a t ht
  have hb' := hb.differentiableOn (by simp) t ht
  have hUs : ContDiffOn ℝ ∞ (fun s ↦ U (s, y)) (Ici a) :=
    hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (show MapsTo (fun s ↦ (s, y)) (Ici a) (radialSlab a) from fun _ hs ↦ ⟨hs, mem_univ y⟩)
  have hU' := hUs.differentiableOn (by simp) t ht
  have hc := ((contDiff_inwardRadialCutoff.differentiable (by simp) (t / K)).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const K)).hasDerivWithinAt (s := Ici a)
  change 2 * derivWithin (fun s ↦ Gb s + inwardRadialCutoff (s / K) * U (s, y))
    (Ici a) t = _
  have hd := (hb'.hasDerivWithinAt.add (hc.mul hU'.hasDerivWithinAt)).derivWithin hu
  change derivWithin (fun s ↦ Gb s + inwardRadialCutoff (s / K) * U (s, y)) (Ici a) t = _ at hd
  rw [hd]
  simp only [Function.comp_apply, div_eq_mul_inv]
  ring

/-- Inserting the axial phase `x = (κ - 1) / ε` before differentiation adds
`ε⁻¹ ∂ₓ` to the slow radial derivative. Both derivatives of the profile
are evaluated at the same composed point, with the other variables fixed. -/
theorem inwardGraphRadial_comp_axial {a ε : ℝ} {F : ℝ × ℝ × E → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ)) {t : ℝ} (ht : a ≤ t) (y : E) :
    let p := (t, (t - 1) / ε, y)
    inwardGraphRadial a (fun z : ℝ × E ↦ F (z.1, (z.1 - 1) / ε, z.2)) (t, y) =
      2 * fderivWithin ℝ F (Ici a ×ˢ univ) p (1, 0, 0) +
        (2 / ε) * fderivWithin ℝ F (Ici a ×ˢ univ) p (0, 1, 0) := by
  let p := (t, (t - 1) / ε, y)
  let H := fun z : ℝ × E ↦ (z.1, (z.1 - 1) / ε, z.2)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_fst.prodMk (((contDiff_fst.sub contDiff_const).div_const ε).prodMk contDiff_snd)
  have hm : MapsTo H (radialSlab a) (radialSlab a) := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hG : ContDiffOn ℝ ∞ (F ∘ H) (radialSlab a) := hF.comp hH.contDiffOn hm
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, (s - 1) / ε, y))
      (1, 1 / ε, 0) (Ici a) t := by
    exact (hasDerivAt_id' t).hasDerivWithinAt.prodMk
      ((((hasDerivAt_id' t).sub_const 1).div_const ε).hasDerivWithinAt.prodMk
        (hasDerivWithinAt_const t (Ici a) y))
  have hm' : MapsTo (fun s : ℝ ↦ (s, (s - 1) / ε, y)) (Ici a) (radialSlab a) :=
    fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hD := (hF.differentiableOn (by simp) p ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hd := (hD.comp_hasDerivWithinAt t hline hm').derivWithin (uniqueDiffOn_Ici a t ht)
  change inwardGraphRadial a (F ∘ H) (t, y) = _
  rw [inwardGraphRadial_eq_derivWithin hG ht]
  change 2 * derivWithin (F ∘ fun s : ℝ ↦ (s, (s - 1) / ε, y)) (Ici a) t = _
  rw [hd]
  have hv : ((1, 1 / ε, 0) : ℝ × ℝ × E) =
      (1, 0, 0) + (1 / ε) • ((0, 1, 0) : ℝ × ℝ × E) := by
    ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul]
  dsimp only [p]
  ring

private theorem exists_bound_cutoff_difference (N : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ n ≤ N, ∀ t : ℝ,
      |iteratedDeriv n (fun s ↦ inwardRadialCutoff s - 1) t| ≤ B := by
  let f := fun s ↦ inwardRadialCutoff s - 1
  have hf : ContDiff ℝ ∞ f := contDiff_inwardRadialCutoff.sub contDiff_const
  have hb (n : ℕ) : ∃ B, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2), ‖iteratedDeriv n f t‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv n (by simp)).continuousOn
  choose B hB using hb
  let C := ∑ i ∈ Finset.range (N + 1), max 1 (B i)
  have hs (n : ℕ) (hn : n ≤ N) : max 1 (B n) ≤ C :=
    Finset.single_le_sum (fun i _ ↦ zero_le_one.trans (le_max_left 1 (B i)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  refine ⟨C, zero_le_one.trans ((le_max_left _ _).trans (hs 0 (Nat.zero_le _))), ?_⟩
  intro n hn t
  change |iteratedDeriv n f t| ≤ C
  by_cases ht : t < 1 / 4
  · have he : EqOn f (fun _ ↦ 0) (Iio (1 / 4)) :=
      fun s hs ↦ sub_eq_zero.mpr (inwardRadialCutoff_eq_one (le_of_lt hs))
    rw [he.iteratedDeriv_of_isOpen isOpen_Iio n ht, iteratedDeriv_fun_const_zero, abs_zero]
    exact zero_le_one.trans ((le_max_left _ _).trans (hs n hn))
  · by_cases ht' : t ≤ 1 / 2
    · exact (hB n t ⟨le_of_not_gt ht, ht'⟩).trans ((le_max_right _ _).trans (hs n hn))
    · have he : EqOn f (fun _ ↦ -1) (Ioi (1 / 2)) := fun s hs ↦ by
        dsimp [f]
        rw [inwardRadialCutoff_eq_zero (le_of_lt hs), zero_sub]
      rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n (lt_of_not_ge ht'), iteratedDeriv_const]
      split_ifs <;> simp only [abs_neg, abs_one, abs_zero]
      · exact (le_max_left _ _).trans (hs n hn)
      · exact zero_le_one.trans ((le_max_left _ _).trans (hs n hn))

private theorem exists_bound_joint_cutoff_difference (N : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ {a K : ℝ}, 1 ≤ K → ∀ z : ℝ × E, a ≤ z.1 →
      ∀ n ≤ N,
        ‖iteratedFDerivWithin ℝ n (fun p : ℝ × E ↦ inwardRadialCutoff (p.1 / K) - 1)
          (radialSlab a) z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_bound_cutoff_difference N
  refine ⟨B, hB, ?_⟩
  intro a K hK z hz n hn
  let f := fun s ↦ inwardRadialCutoff s - 1
  let g : ℝ → ℝ := fun s ↦ f (K⁻¹ * s)
  let L := ContinuousLinearMap.fst ℝ ℝ E
  have hf : ContDiff ℝ ∞ f := contDiff_inwardRadialCutoff.sub contDiff_const
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.mul contDiff_id)
  have hL : L ⁻¹' Ici a = radialSlab a := by
    ext p
    change (a ≤ p.1) ↔ a ≤ p.1 ∧ p.2 ∈ univ
    simp only [mem_univ, and_true]
  have hfun : (fun p : ℝ × E ↦ inwardRadialCutoff (p.1 / K) - 1) = g ∘ L := by
    funext p
    change inwardRadialCutoff (p.1 / K) - 1 = inwardRadialCutoff (K⁻¹ * p.1) - 1
    rw [div_eq_mul_inv, mul_comm p.1]
  rw [hfun, ← hL, L.iteratedFDerivWithin_comp_right hg.contDiffOn (uniqueDiffOn_Ici a)
    (hL.symm ▸ uniqueDiffOn_radialSlab a) (show L z ∈ Ici a from hz) (by simp),
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici a)
      (hg.contDiffAt.of_le (by simp)) (show L z ∈ Ici a from hz)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℝ E))).trans
  change ‖iteratedDeriv n (fun s ↦ f (K⁻¹ * s)) (L z)‖ ≤ B
  rw [iteratedDeriv_comp_const_mul (hf.of_le (by simp)) K⁻¹, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hK)) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
    (inv_nonneg.mpr (zero_le_one.trans hK)) (inv_le_one_of_one_le₀ hK))).trans (hb n hn _)

/-- The potential error satisfies a mixed Leibniz bound. Only correction jets
on the side of the slab where the taper can change the graph are needed. -/
theorem exists_bound_inwardTaperedGraph_error (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a K W : ℝ} {U : ℝ × E → ℝ}, 1 ≤ K → 0 ≤ W →
      ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) →
      ∀ (z : ℝ × E), a ≤ z.1 →
        (K / 4 ≤ z.1 → ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i U (Ici a ×ˢ univ) z‖ ≤ W) →
        ∀ n ≤ N, ‖iteratedFDerivWithin ℝ n
          (fun p ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p) (Ici a ×ˢ univ) z‖ ≤ C * W := by
  obtain ⟨B, hB, hb⟩ := exists_bound_joint_cutoff_difference (E := E) N
  refine ⟨2 ^ N * B, by positivity, ?_⟩
  intro a K W U hK hW hU z hz hjet n hn
  let f := fun p : ℝ × E ↦ inwardRadialCutoff (p.1 / K) - 1
  have hc : ContDiffOn ℝ ∞ f (radialSlab a) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn
  have hzs : z ∈ radialSlab a := ⟨hz, mem_univ _⟩
  change ‖iteratedFDerivWithin ℝ n (fun p ↦ f p * U p) (radialSlab a) z‖ ≤ _
  by_cases ht : K / 4 ≤ z.1
  · refine (norm_iteratedFDerivWithin_mul_le hc hU (uniqueDiffOn_radialSlab a) hzs
      (by simp)).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * W) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (hb hK z hz i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn))
          (hjet ht _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) hB) (Nat.cast_nonneg _)
      _ = 2 ^ n * (B * W) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
      _ ≤ (2 ^ N * B) * W := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hB hW)
  · have he : (fun p ↦ f p * U p) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      have ho : {p : ℝ × E | p.1 < K / 4} ∈ 𝓝 z :=
        (isOpen_Iio.preimage continuous_fst).mem_nhds (lt_of_not_ge ht)
      filter_upwards [ho] with p hp
      have hp' : p.1 / K ≤ 1 / 4 :=
        (div_le_iff₀ (zero_lt_one.trans_le hK)).mpr (by
          change p.1 < K / 4 at hp
          linarith)
      simp only [f, inwardRadialCutoff_eq_one hp', sub_self, zero_mul]
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds n]
    simpa only [iteratedFDerivWithin_fun_zero, norm_zero] using
      (show 0 ≤ 2 ^ N * B * W by positivity)

/-- Each mixed jet of the radial velocity is bounded by twice the next
potential jet. This uses the unit radial direction on the whole half-space. -/
theorem norm_iteratedFDerivWithin_inwardGraphRadial_le {a : ℝ} {G : ℝ × E → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) (n : ℕ) {z : ℝ × E} (hz : a ≤ z.1) :
    ‖iteratedFDerivWithin ℝ n (inwardGraphRadial a G) (Ici a ×ˢ univ) z‖ ≤
      2 * ‖iteratedFDerivWithin ℝ (n + 1) G (Ici a ×ˢ univ) z‖ := by
  let v : ℝ × E := (1, 0)
  let L : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.apply ℝ ℝ v
  have hL (f : (ℝ × E) →L[ℝ] ℝ) : L f = 2 * f v := by
    change (2 : ℝ) * (ContinuousLinearMap.apply ℝ ℝ v) f = 2 * f v
    rw [ContinuousLinearMap.apply_apply]
  have hnorm : ‖L‖ ≤ 2 := by
    have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    rw [hL, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (by simpa only [hv, mul_one] using f.le_opNorm v)
      (by norm_num)
  have hu := uniqueDiffOn_radialSlab (E := E) a
  have hs : z ∈ radialSlab a := ⟨hz, mem_univ _⟩
  have hD := hG.fderivWithin hu (m := ∞) (by simp)
  have he : inwardGraphRadial a G = L ∘ fderivWithin ℝ G (radialSlab a) :=
    funext fun p ↦ (hL _).symm
  rw [he]
  refine (L.norm_iteratedFDerivWithin_comp_left (hD z hs) hu hs (by simp)).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hu hs]
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

private theorem graphRadial_error_eqOn {a K : ℝ} {Gb : ℝ → ℝ} {U : ℝ × E → ℝ}
    (hb : ContDiffOn ℝ ∞ Gb (Ici a)) (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ)) :
    EqOn (fun z ↦ inwardGraphRadial a (inwardTaperedGraph K Gb U) z -
      inwardGraphRadial a (fun p ↦ Gb p.1 + U p) z)
      (inwardGraphRadial a (fun p ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p))
      (radialSlab a) := by
  have hG := contDiffOn_inwardTaperedGraph (K := K) hb hU
  have hG₀ : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Gb p.1 + U p) (radialSlab a) :=
    (hb.comp contDiff_fst.contDiffOn (show MapsTo Prod.fst (radialSlab (E := E) a) (Ici a)
      from fun _ hz ↦ hz.1)).add hU
  have he : (fun p : ℝ × E ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p) =
      inwardTaperedGraph K Gb U - (fun p ↦ Gb p.1 + U p) := by
    funext p
    change _ = Gb p.1 + inwardRadialCutoff (p.1 / K) * U p - (Gb p.1 + U p)
    ring
  intro z hz
  simp only [he, inwardGraphRadial]
  rw [fderivWithin_sub (uniqueDiffOn_radialSlab a z hz)
    (hG.differentiableOn (by simp) z hz) (hG₀.differentiableOn (by simp) z hz)]
  change 2 * (fderivWithin ℝ (inwardTaperedGraph K Gb U) (radialSlab a) z (1, 0)) -
    2 * fderivWithin ℝ (fun p ↦ Gb p.1 + U p) (radialSlab a) z (1, 0) =
    2 * (fderivWithin ℝ (inwardTaperedGraph K Gb U) (radialSlab a) z (1, 0) -
      fderivWithin ℝ (fun p ↦ Gb p.1 + U p) (radialSlab a) z (1, 0))
  ring

/-- On the physical slab the taper error in both the graph and its actual radial velocity is of
order `ε ^ A`, uniformly in the starting radius. The incoming correction can have any fixed
polynomial loss in `ε` and uses the slow decay weight from Section 3.5. The velocity costs one extra
jet. -/
theorem exists_bound_inwardTaperedGraph_mixed_errors (N : ℕ) (loss A : ℝ) :
    ∃ h : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {ε a W : ℝ} {Gb : ℝ → ℝ} {U : ℝ × E → ℝ},
        0 < ε → ε ≤ 1 → 0 ≤ W →
        ContDiffOn ℝ ∞ Gb (Ici a) → ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) →
        ∀ z : ℝ × E, a ≤ z.1 →
          (ε ^ (-1 / 32 : ℝ) / 4 ≤ z.1 → ∀ i ≤ N + 1,
            ‖iteratedFDerivWithin ℝ i U (Ici a ×ˢ univ) z‖ ≤
              W * ε ^ (-loss) / (1 + z.1 / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
          ∀ n ≤ N,
            let G := inwardTaperedGraph (ε ^ (-1 / 32 : ℝ)) Gb U
            let G₀ := fun p : ℝ × E ↦ Gb p.1 + U p
            ‖iteratedFDerivWithin ℝ n (G - G₀) (Ici a ×ˢ univ) z‖ ≤ C * W * ε ^ A ∧
            ‖iteratedFDerivWithin ℝ n (inwardGraphRadial a G - inwardGraphRadial a G₀)
              (Ici a ×ˢ univ) z‖ ≤ C * W * ε ^ A := by
  obtain ⟨h, hh⟩ := exists_nat_ge (64 * (A + loss))
  obtain ⟨B, hB, hb⟩ := exists_bound_inwardTaperedGraph_error (E := E) (N + 1)
  refine ⟨h, 2 * B * 4 ^ h, by positivity, ?_⟩
  intro ε a W Gb U hε hε₁ hW hGb hU z hz hjet n hn
  let K := ε ^ (-1 / 32 : ℝ)
  let F := fun p : ℝ × E ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hF : ContDiffOn ℝ ∞ F (radialSlab a) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn.mul hU
  have htail (ht : K / 4 ≤ z.1) (i : ℕ) (hi : i ≤ N + 1) :
      ‖iteratedFDerivWithin ℝ i U (Ici a ×ˢ univ) z‖ ≤ W * 4 ^ h * ε ^ A := by
    calc
      _ ≤ W * ε ^ (-loss) * (4 ^ h * ε ^ ((h : ℝ) / 64)) := by
        exact (hjet ht i hi).trans (by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (incident_slow_decay_le_of_taper hε h ht) (by positivity))
      _ = W * 4 ^ h * ε ^ ((h : ℝ) / 64 - loss) := by
        rw [show (h : ℝ) / 64 - loss = -loss + (h : ℝ) / 64 by ring, Real.rpow_add hε]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith)) (by positivity)
  have hbound (j : ℕ) (hj : j ≤ N + 1) :
      ‖iteratedFDerivWithin ℝ j F (Ici a ×ˢ univ) z‖ ≤ B * (W * 4 ^ h * ε ^ A) :=
    hb hK (by positivity) hU z hz htail j hj
  dsimp only
  constructor
  · have he : inwardTaperedGraph K Gb U - (fun p ↦ Gb p.1 + U p) = F := by
      funext p
      change Gb p.1 + inwardRadialCutoff (p.1 / K) * U p - (Gb p.1 + U p) = _
      dsimp only [F]
      ring
    rw [he]
    have hnonneg : 0 ≤ B * (W * 4 ^ h * ε ^ A) := by positivity
    calc
      _ ≤ B * (W * 4 ^ h * ε ^ A) := hbound n (hn.trans (Nat.le_succ _))
      _ ≤ 2 * (B * (W * 4 ^ h * ε ^ A)) := by linarith
      _ = _ := by ring
  · change ‖iteratedFDerivWithin ℝ n (fun p ↦ inwardGraphRadial a
      (inwardTaperedGraph K Gb U) p - inwardGraphRadial a (fun q ↦ Gb q.1 + U q) p)
      (radialSlab a) z‖ ≤ _
    rw [iteratedFDerivWithin_congr (graphRadial_error_eqOn (K := K) hGb hU)
      (show z ∈ radialSlab a from ⟨hz, mem_univ _⟩) n]
    calc
      _ ≤ 2 * ‖iteratedFDerivWithin ℝ (n + 1) F (Ici a ×ˢ univ) z‖ :=
        norm_iteratedFDerivWithin_inwardGraphRadial_le hF n hz
      _ ≤ 2 * (B * (W * 4 ^ h * ε ^ A)) :=
        mul_le_mul_of_nonneg_left (hbound _ (Nat.succ_le_succ hn)) (by norm_num)
      _ = _ := by ring

/-- An untapered finite correction has a small normalized radial velocity.
The budget is computed coefficient by coefficient at the evaluation point.
Each coefficient is differentiated after the radial phase has been inserted. -/
theorem abs_mul_inwardGraphRadial_sum_le {a ε : ℝ} {z : ℝ × E}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hz : a ≤ z.1) (hκ : 0 ≤ z.1)
    (hslab : z.1 ≤ 2 * ε ^ (-1 / 32 : ℝ))
    {s : Finset ℕ} {V : ℕ → ℝ × E → ℝ} {B : ℕ → ℝ}
    (hi : ∀ i ∈ s, 1 ≤ i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hV : ∀ i ∈ s, ContDiffOn ℝ ∞ (V i) (Ici a ×ˢ univ))
    (hjet : ∀ i ∈ s, |inwardGraphRadial a (V i) z| ≤
      B i * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (i - 1)) * (1 + z.1) ^ (i - 1)) :
    |z.1 * inwardGraphRadial a (fun p ↦ ∑ i ∈ s, ε ^ i * V i p) z| ≤
      (∑ i ∈ s, B i * 3 ^ i) * ε ^ (3 / 4 : ℝ) := by
  have hzs : z ∈ radialSlab a := ⟨hz, mem_univ _⟩
  have hu := uniqueDiffOn_radialSlab a z hzs
  have hd (i : ℕ) (his : i ∈ s) :=
    (hV i his).differentiableOn (by simp) z hzs
  have hsum : inwardGraphRadial a (fun p ↦ ∑ i ∈ s, ε ^ i * V i p) z =
      ∑ i ∈ s, ε ^ i * inwardGraphRadial a (V i) z := by
    unfold inwardGraphRadial
    rw [fderivWithin_fun_sum hu (fun i his ↦ (hd i his).const_mul (ε ^ i))]
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i his ↦ ?_
    rw [fderivWithin_const_mul hu (hd i his)]
    change 2 * (ε ^ i * fderivWithin ℝ (V i) (radialSlab a) z (1, 0)) =
      ε ^ i * (2 * fderivWithin ℝ (V i) (radialSlab a) z (1, 0))
    ring
  rw [hsum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i his ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg (pow_nonneg hε.le _),
    mul_left_comm z.1, ← mul_assoc]
  refine (incident_epsilon_velocity_term_le hε hε₁ hκ (hi i his) (hB i his)
    hslab (hjet i his)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε₁
    (by have hh : (1 : ℝ) ≤ i := by exact_mod_cast hi i his
        linarith)) (mul_nonneg (hB i his) (by positivity))

/-- A finite velocity budget and the taper tail give two-sided radial comparability on the paper
slab. The threshold is uniform in the actual starting radius, the graph, and its angular and phase
coordinate. -/
theorem exists_inwardTaperedGraph_radial_comparable (loss c C W : ℝ)
    (hc : 0 < c) (hW : 0 ≤ W) (s : Finset ℕ) (B : ℕ → ℝ)
    (hi : ∀ i ∈ s, 1 ≤ i) (hB : ∀ i ∈ s, 0 ≤ B i) :
    ∃ h : ℕ, ∃ δ > (0 : ℝ), ∀ {ε a : ℝ} {Gb : ℝ → ℝ} {V : ℕ → ℝ × E → ℝ},
      0 < ε → ε ≤ δ →
      ContDiffOn ℝ ∞ Gb (Ici a) →
      (∀ i ∈ s, ContDiffOn ℝ ∞ (V i) (Ici a ×ˢ univ)) →
      ∀ z : ℝ × E, a ≤ z.1 → 0 < z.1 → z.1 ≤ 2 * ε ^ (-1 / 32 : ℝ) →
        c / z.1 ≤ 2 * derivWithin Gb (Ici a) z.1 →
        2 * derivWithin Gb (Ici a) z.1 ≤ C / z.1 →
        (∀ i ∈ s, |inwardGraphRadial a (V i) z| ≤
          B i * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (i - 1)) * (1 + z.1) ^ (i - 1)) →
        let U := fun p : ℝ × E ↦ ∑ i ∈ s, ε ^ i * V i p
        (ε ^ (-1 / 32 : ℝ) / 4 ≤ z.1 → ∀ i ≤ 1,
          ‖iteratedFDerivWithin ℝ i U (Ici a ×ˢ univ) z‖ ≤
            W * ε ^ (-loss) / (1 + z.1 / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
        let R := inwardGraphRadial a (inwardTaperedGraph (ε ^ (-1 / 32 : ℝ)) Gb U) z
        (c / 2) / z.1 ≤ R ∧ R ≤ (C + c / 2) / z.1 := by
  obtain ⟨h, D, hD, herror⟩ := exists_bound_inwardTaperedGraph_mixed_errors (E := E) 0 loss 1
  let M := ∑ i ∈ s, B i * 3 ^ i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i his ↦ mul_nonneg (hB i his) (by positivity)
  let f := fun x : ℝ ↦ M * x ^ (3 / 4 : ℝ) + 2 * D * W * x ^ (31 / 32 : ℝ)
  have hf : ContinuousAt f 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const 0 (3 / 4) (Or.inr (by norm_num)))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 (31 / 32) (Or.inr (by norm_num))))
  have hf₀ : f 0 = 0 := by
    simp only [f, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (31 / 32 : ℝ) ≠ 0), mul_zero, add_zero]
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), f x < c / 2 :=
    hf.eventually_lt (g := fun _ ↦ c / 2) continuousAt_const (by rw [hf₀]; positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨h, min 1 (r / 2), lt_min zero_lt_one (by positivity), ?_⟩
  intro ε a Gb V hε hεδ hGb hV z hz hκ hslab hlow hhigh hcoeff U hjet R
  have hε₁ := hεδ.trans (min_le_left _ _)
  have hεr := hεδ.trans (min_le_right _ _)
  have hbudget : f ε < c / 2 :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; linarith)
  have hU : ContDiffOn ℝ ∞ U (radialSlab a) :=
    ContDiffOn.sum fun i his ↦ contDiffOn_const.mul (hV i his)
  let R₀ := inwardGraphRadial a (fun p ↦ Gb p.1 + U p) z
  let Rb := 2 * derivWithin Gb (Ici a) z.1
  have hUrad : R₀ = Rb + inwardGraphRadial a U z := by
    obtain ⟨t, y⟩ := z
    have hUs : ContDiffOn ℝ ∞ (fun u ↦ U (u, y)) (Ici a) :=
      hU.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (show MapsTo (fun u ↦ (u, y)) (Ici a) (radialSlab a) from fun _ hu ↦ ⟨hu, mem_univ y⟩)
    have hg : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Gb p.1 + U p) (radialSlab a) :=
      (hGb.comp contDiff_fst.contDiffOn (show MapsTo Prod.fst (radialSlab (E := E) a) (Ici a)
        from fun _ hu ↦ hu.1)).add hU
    dsimp only [R₀, Rb]
    rw [inwardGraphRadial_eq_derivWithin hg hz, inwardGraphRadial_eq_derivWithin hU hz]
    have hd := (((hGb.differentiableOn (by simp) t hz).hasDerivWithinAt).add
      ((hUs.differentiableOn (by simp) t hz).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Ici a t hz)
    change derivWithin (fun s ↦ Gb s + U (s, y)) (Ici a) t = _ at hd
    rw [hd]
    ring
  have htaper : |R - R₀| ≤ D * W * ε := by
    have he := (herror hε hε₁ hW hGb hU z hz hjet 0 le_rfl).2
    simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, Pi.sub_apply, Real.rpow_one]
      using he
  have hdiff : |z.1 * (R - Rb)| ≤ c / 2 := calc
    _ = |z.1 * (R - R₀) + z.1 * inwardGraphRadial a U z| := by rw [hUrad]; ring_nf
    _ ≤ |z.1 * (R - R₀)| + |z.1 * inwardGraphRadial a U z| := abs_add_le _ _
    _ ≤ (2 * ε ^ (-1 / 32 : ℝ)) * (D * W * ε) + M * ε ^ (3 / 4 : ℝ) := by
      rw [abs_mul, abs_of_pos hκ]
      exact add_le_add (mul_le_mul hslab htaper (abs_nonneg _) (by positivity))
        (abs_mul_inwardGraphRadial_sum_le hε hε₁ hz hκ.le hslab hi hB hV hcoeff)
    _ = f ε := by
      dsimp only [f]
      rw [show (31 / 32 : ℝ) = -1 / 32 + 1 by norm_num, Real.rpow_add hε, Real.rpow_one]
      ring
    _ ≤ c / 2 := hbudget.le
  rw [abs_le] at hdiff
  have hlo := (div_le_iff₀ hκ).mp hlow
  have hhi := (le_div_iff₀ hκ).mp hhigh
  change _ ≤ R ∧ R ≤ _
  exact ⟨(div_le_iff₀ hκ).2 (by linarith only [hlo, hdiff.1]),
    (le_div_iff₀ hκ).2 (by linarith only [hhi, hdiff.2])⟩

/-- The within radial velocity agrees with the operator in the scaled acoustic
graph equation whenever the physical graph is smooth across the evaluation
point. The identity holds at the chosen start as well. -/
theorem inwardGraphRadial_eq_phaseGraphRadial {a t b : ℝ} {y : Space}
    {G : ℝ × ℝ × Space → ℝ} (ht : a ≤ t)
    (hG : DifferentiableAt ℝ G (b, t, y))
    (hGs : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × Space) ↦ G (p.2.1, p.1, p.2.2))
      (Ici a ×ˢ univ)) :
    inwardGraphRadial a (fun p : ℝ × (ℝ × Space) ↦ G (p.2.1, p.1, p.2.2)) (t, b, y) =
      phaseGraphRadial G (b, t, y) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (b, s, y)) (0, 1, 0) t :=
    (hasDerivAt_const t b).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  rw [inwardGraphRadial_eq_derivWithin hGs ht, phaseGraphRadial]
  have h := (hG.hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt (s := Ici a)
  exact congrArg (2 * ·) (h.derivWithin (uniqueDiffOn_Ici a t ht))

/-- Every mixed potential jet agrees with the radial background on the closed
outer region, including the endpoint of the transition. -/
theorem iteratedFDerivWithin_inwardTaperedGraph_eq_radial {a K : ℝ}
    {Gb : ℝ → ℝ} {U : ℝ × E → ℝ} {z : ℝ × E}
    (hK : 0 < K) (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ)) (hz : a ≤ z.1) (houter : K / 2 ≤ z.1)
    (n : ℕ) :
    iteratedFDerivWithin ℝ n (inwardTaperedGraph K Gb U) (Ici a ×ˢ univ) z =
      iteratedFDerivWithin ℝ n (fun p ↦ Gb p.1) (Ici a ×ˢ univ) z := by
  let b := max a (K / 2)
  have hs : radialSlab (E := E) b ⊆ radialSlab a :=
    fun _ hp ↦ ⟨(le_max_left _ _).trans hp.1, mem_univ _⟩
  have hz' : z ∈ radialSlab b := ⟨max_le hz houter, mem_univ _⟩
  have hu := uniqueDiffOn_radialSlab (E := E) b
  have hu₀ := uniqueDiffOn_radialSlab (E := E) a
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Gb p.1) (radialSlab a) :=
    hGb.comp contDiff_fst.contDiffOn (fun _ (hp : _ ∈ radialSlab a) ↦ hp.1)
  rw [← iteratedFDerivWithin_subset hs hu hu₀
    ((contDiffOn_inwardTaperedGraph hGb hU).of_le (by simp)) hz',
    ← iteratedFDerivWithin_subset hs hu hu₀ (hc.of_le (by simp)) hz']
  exact iteratedFDerivWithin_congr
    (fun p (hp : p ∈ radialSlab b) ↦
      inwardTaperedGraph_eq_radial hK Gb U p ((le_max_right _ _).trans hp.1)) hz' n

/-- The tapered radial velocity is exactly the background velocity from
`K / 2` onward, including at `K / 2`. -/
theorem inwardGraphRadial_tapered_eq_radial {a K : ℝ} {Gb : ℝ → ℝ}
    {U : ℝ × E → ℝ} {t : ℝ} (hK : 0 < K) (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ)) (ht : a ≤ t) (houter : K / 2 ≤ t) (y : E) :
    inwardGraphRadial a (inwardTaperedGraph K Gb U) (t, y) =
      2 * derivWithin Gb (Ici a) t := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Gb p.1) (radialSlab a) :=
    hGb.comp contDiff_fst.contDiffOn (fun _ (hp : _ ∈ radialSlab a) ↦ hp.1)
  rw [← inwardGraphRadial_eq_derivWithin hc ht y]
  have h := iteratedFDerivWithin_inwardTaperedGraph_eq_radial hK hGb hU
    (z := (t, y)) ht houter 1
  have he := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × E) ℝ ↦
    L (fun _ ↦ (1, 0))) h
  simp only [iteratedFDerivWithin_one_apply
    (uniqueDiffOn_radialSlab a (t, y) ⟨ht, mem_univ y⟩)] at he
  exact congrArg (2 * ·) he

/-- The intrinsic mixed derivative of the taper error in radial velocity is twice the corresponding
potential error with one further radial derivative. The sphere word keeps its paper normalization by
`J`. Any fixed phase slice can be used as the ambient correction. -/
theorem iteratedDerivWithin_scaledSphereWord_inwardGraphRadial_error {a K J : ℝ}
    {U : ℝ × Space → ℝ} (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ))
    (w : List (Fin 3 × Fin 3)) (n : ℕ) {t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    iteratedDerivWithin n (fun s ↦ scaledSphereWord J w (fun x ↦
      inwardGraphRadial a (fun p ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p)
        (s, (x : Space))) y) (Ici a) t =
      2 * iteratedDerivWithin (n + 1) (fun s ↦ (inwardRadialCutoff (s / K) - 1) *
        scaledSphereWord J w (fun x ↦ U (s, (x : Space))) y) (Ici a) t := by
  let F := fun p : ℝ × Space ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p
  have hF : ContDiffOn ℝ ∞ F (radialSlab a) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn.mul hU
  have he : EqOn
      (fun s ↦ scaledSphereWord J w (fun x : UnitSphere ↦
        inwardGraphRadial a F (s, (x : Space))) y)
      (fun s ↦ 2 * derivWithin (fun r ↦
        scaledSphereWord J w (fun x : UnitSphere ↦ F (r, (x : Space))) y) (Ici a) s) (Ici a) := by
    intro s hs
    have hv : (fun x : UnitSphere ↦ inwardGraphRadial a F (s, (x : Space))) =
        fun x : UnitSphere ↦ 2 * derivWithin (fun r ↦ F (r, (x : Space))) (Ici a) s :=
      funext fun x ↦ inwardGraphRadial_eq_derivWithin hF hs (x : Space)
    change scaledSphereWord J w (fun x : UnitSphere ↦ inwardGraphRadial a F (s, (x : Space))) y =
      2 * derivWithin (fun r ↦ scaledSphereWord J w
        (fun x : UnitSphere ↦ F (r, (x : Space))) y) (Ici a) s
    rw [hv, scaledSphereWord_const_mul]
    simp only [← iteratedDerivWithin_one]
    rw [scaledSphereWord_iteratedDerivWithin_comm (J := J) hF (fun _ _ _ ↦ rfl) 1 w hs y]
  change iteratedDerivWithin n (fun s ↦ scaledSphereWord J w
    (fun x : UnitSphere ↦ inwardGraphRadial a F (s, (x : Space))) y) (Ici a) t = _
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_const_mul_field,
    ← iteratedDerivWithin_succ']
  have hw : (fun s ↦ scaledSphereWord J w (fun x : UnitSphere ↦ F (s, (x : Space))) y) =
      fun s ↦ (inwardRadialCutoff (s / K) - 1) *
        scaledSphereWord J w (fun x : UnitSphere ↦ U (s, (x : Space))) y :=
    funext fun s ↦ congrFun (scaledSphereWord_const_mul J w (inwardRadialCutoff (s / K) - 1)
      (fun x : UnitSphere ↦ U (s, (x : Space)))) y
  rw [hw]

private theorem norm_iteratedFDerivWithin_radial_lift {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici a)) (ht : a ≤ t) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × ℝ ↦ f p.1) (radialSlab a) (t, 0)‖ =
      |iteratedDerivWithin n f (Ici a) t| := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : L ⁻¹' Ici a = radialSlab a := by
    ext p
    change (a ≤ p.1) ↔ a ≤ p.1 ∧ p.2 ∈ univ
    simp only [mem_univ, and_true]
  change ‖iteratedFDerivWithin ℝ n (f ∘ L) (radialSlab a) (t, 0)‖ = _
  rw [← hL, L.iteratedFDerivWithin_comp_right hf (uniqueDiffOn_Ici a)
    (hL.symm ▸ uniqueDiffOn_radialSlab a) (show L (t, 0) ∈ Ici a from ht) (by simp)]
  let D := iteratedFDerivWithin ℝ n f (Ici a) t
  let P := D.compContinuousLinearMap (fun _ ↦ L)
  change ‖P‖ = _
  apply le_antisymm
  · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
  · let e : Fin n → ℝ × ℝ := fun _ ↦ (1, 0)
    have he : |P e| = |iteratedDerivWithin n f (Ici a) t| := rfl
    rw [← he, ← Real.norm_eq_abs]
    refine (P.le_opNorm e).trans_eq ?_
    simp [e, Prod.norm_def]

private theorem exists_ambient_scaledAngularWord {a : ℝ} {U : ℝ × Space → ℝ}
    (hU : ContDiffOn ℝ ∞ U (radialSlab a)) (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    ∃ V : ℝ × Space → ℝ, ContDiffOn ℝ ∞ V (radialSlab a) ∧
      ∀ t ≥ a, (fun x ↦ V (t, x)) = scaledAngularWord J w (fun x ↦ U (t, x)) := by
  induction w with
  | nil => exact ⟨U, hU, fun _ _ ↦ rfl⟩
  | cons ij w ih =>
    obtain ⟨V, hV, hEq⟩ := ih
    let v := fun x : Space ↦ x ij.1 • EuclideanSpace.basisFun (Fin 3) ℝ ij.2 -
      x ij.2 • EuclideanSpace.basisFun (Fin 3) ℝ ij.1
    have hcoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space ↦ x i) := by
      let proj : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
      have hp : ContDiff ℝ ∞ (fun x : Space ↦ proj x) := proj.contDiff
      simpa only [proj, PiLp.proj_apply] using hp
    have hv : ContDiff ℝ ∞ v :=
      ((hcoord ij.1).smul contDiff_const).sub ((hcoord ij.2).smul contDiff_const)
    let L : ℝ × Space → ℝ × Space := fun p ↦ (0, v p.2)
    have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk (hv.comp contDiff_snd)
    let T := fun p ↦ J⁻¹ * fderivWithin ℝ V (radialSlab a) p (L p)
    refine ⟨T, contDiffOn_const.mul
      ((hV.fderivWithin (uniqueDiffOn_radialSlab a) (m := ∞) (by simp)).clm_apply
        hL.contDiffOn), ?_⟩
    intro t ht
    funext x
    have hs : (t, x) ∈ radialSlab a := ⟨ht, mem_univ x⟩
    have hline := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
    have hm : MapsTo (fun y : Space ↦ (t, y)) univ (radialSlab a) := fun _ _ ↦ ⟨ht, mem_univ _⟩
    have hD := ((hV.differentiableOn (by simp) (t, x) hs).hasFDerivWithinAt.comp x
      hline.hasFDerivWithinAt hm).fderivWithin (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := x))
    rw [fderivWithin_univ] at hD
    have he := congrArg (fun A : Space →L[ℝ] ℝ ↦ A (v x)) hD
    change fderiv ℝ (fun y ↦ V (t, y)) x (v x) =
      fderivWithin ℝ V (radialSlab a) (t, x) (0, v x) at he
    rw [hEq t ht] at he
    exact congrArg (J⁻¹ * ·) he.symm

/-- Each intrinsic rotation word of a jointly smooth ambient profile has a
smooth radial trace up to the chosen starting radius. -/
theorem contDiffOn_inward_scaledSphereWord {a J : ℝ} {U : ℝ × Space → ℝ}
    (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ)) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    ContDiffOn ℝ ∞ (fun t ↦ scaledSphereWord J w (fun x ↦ U (t, (x : Space))) y) (Ici a) := by
  obtain ⟨V, hV, hEq⟩ := exists_ambient_scaledAngularWord hU J w
  have hm : MapsTo (fun t ↦ (t, (y : Space))) (Ici a) (radialSlab a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  refine (hV.comp (contDiff_id.prodMk contDiff_const).contDiffOn hm).congr ?_
  intro t ht
  have htU : ContDiff ℝ ∞ (fun x ↦ U (t, x)) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨ht, mem_univ x⟩)
  exact (congrFun (scaledSphereWord_restrict J w htU) y).trans (congrFun (hEq t ht) _).symm

/-- The bounds on intrinsic scaled sphere words give taper errors through
prescribed mixed radial and spherical orders. The input is the scalar radial
trace after the angular word is taken, so the estimate is uniform in the
chosen word, sphere point, radius, and any fixed phase parameters. -/
theorem exists_bound_inwardRadialCutoff_scaledSphereWord_errors (N : ℕ) (loss A : ℝ) :
    ∃ h : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {ε a J W : ℝ} {U : ℝ × Space → ℝ},
        0 < ε → ε ≤ 1 → 0 ≤ W → ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) →
        ∀ (w : List (Fin 3 × Fin 3)) (y : UnitSphere) {t : ℝ}, a ≤ t →
          let f := fun s ↦ scaledSphereWord J w (fun x ↦ U (s, (x : Space))) y
          (ε ^ (-1 / 32 : ℝ) / 4 ≤ t → ∀ i ≤ N + 1,
            |iteratedDerivWithin i f (Ici a) t| ≤
              W * ε ^ (-loss) / (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ h) →
          ∀ n ≤ N,
            let K := ε ^ (-1 / 32 : ℝ)
            let F := fun p : ℝ × Space ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p
            |iteratedDerivWithin n (fun s ↦ scaledSphereWord J w
              (fun x ↦ F (s, (x : Space))) y) (Ici a) t| ≤ C * W * ε ^ A ∧
            |iteratedDerivWithin n (fun s ↦ scaledSphereWord J w
              (fun x ↦ inwardGraphRadial a F (s, (x : Space))) y) (Ici a) t| ≤ C * W * ε ^ A := by
  obtain ⟨h, hh⟩ := exists_nat_ge (64 * (A + loss))
  obtain ⟨B, hB, hb⟩ := exists_bound_inwardTaperedGraph_error (E := ℝ) (N + 1)
  refine ⟨h, 2 * B * 4 ^ h, by positivity, ?_⟩
  intro ε a J W U hε hε₁ hW hU w y t ht f hjet n hn K F
  have hf : ContDiffOn ℝ ∞ f (Ici a) := contDiffOn_inward_scaledSphereWord hU w y
  let P := fun p : ℝ × ℝ ↦ f p.1
  let g := fun s ↦ (inwardRadialCutoff (s / K) - 1) * f s
  have hP : ContDiffOn ℝ ∞ P (radialSlab a) :=
    hf.comp contDiff_fst.contDiffOn (fun _ (hp : _ ∈ radialSlab a) ↦ hp.1)
  have hg : ContDiffOn ℝ ∞ g (Ici a) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_id.div_const K)).sub contDiff_const).contDiffOn.mul hf
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hJ (hs : K / 4 ≤ t) (i : ℕ) (hi : i ≤ N + 1) :
      ‖iteratedFDerivWithin ℝ i P (Ici a ×ˢ univ) (t, 0)‖ ≤
        W * 4 ^ h * ε ^ A := by
    change ‖iteratedFDerivWithin ℝ i (fun p : ℝ × ℝ ↦ f p.1) (radialSlab a) (t, 0)‖ ≤ _
    rw [norm_iteratedFDerivWithin_radial_lift hf ht]
    calc
      _ ≤ W * ε ^ (-loss) * (4 ^ h * ε ^ ((h : ℝ) / 64)) := by
        refine (hjet hs i hi).trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (incident_slow_decay_le_of_taper hε h hs) (by positivity)
      _ = W * 4 ^ h * ε ^ ((h : ℝ) / 64 - loss) := by
        rw [show (h : ℝ) / 64 - loss = -loss + (h : ℝ) / 64 by ring, Real.rpow_add hε]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith)) (by positivity)
  have hscalar (j : ℕ) (hj : j ≤ N + 1) :
      |iteratedDerivWithin j g (Ici a) t| ≤ B * (W * 4 ^ h * ε ^ A) := by
    have hu := hb hK (by positivity : 0 ≤ W * 4 ^ h * ε ^ A) hP (t, 0) ht hJ j hj
    exact (norm_iteratedFDerivWithin_radial_lift hg ht j).symm.le.trans hu
  have hword : (fun s ↦ scaledSphereWord J w (fun x : UnitSphere ↦ F (s, (x : Space))) y) = g :=
    funext fun s ↦ congrFun (scaledSphereWord_const_mul J w (inwardRadialCutoff (s / K) - 1)
      (fun x : UnitSphere ↦ U (s, (x : Space)))) y
  constructor
  · rw [hword]
    refine (hscalar n (hn.trans (Nat.le_succ _))).trans ?_
    calc
      B * (W * 4 ^ h * ε ^ A) ≤ 2 * (B * (W * 4 ^ h * ε ^ A)) := by
        have hnonneg : 0 ≤ B * (W * 4 ^ h * ε ^ A) := by positivity
        linarith
      _ = _ := by ring
  · rw [iteratedDerivWithin_scaledSphereWord_inwardGraphRadial_error hU w n ht y,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (hscalar (n + 1) (Nat.succ_le_succ hn))
      (by norm_num)).trans_eq (by ring)

end

end NLW
