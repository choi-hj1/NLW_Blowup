module

public import NLW.Angular.HeatRegularity
public import NLW.Angular.AdjustedEquation

import NLW.Angular.SphereSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint smooth ambient extensions of the homogeneous and adjusted heat solutions -/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem abs_trace_multiplier_le {μ b a t : ℝ}
    (hμ : 0 ≤ μ) (hb : 0 < b) (ht : a ≤ t) :
    |heatTraceMode μ b a 1 t| ≤ b / 4 := by
  by_cases hgap : b * μ ≤ 1
  · have hone := spectralCutoff_eq_one (x := b * μ) (by rwa [abs_of_nonneg (mul_nonneg hb.le hμ)])
    simp only [heatTraceMode, hone, sub_self, mul_zero, zero_div, zero_mul, abs_zero]
    positivity
  · have hμ' : 0 < μ := lt_of_le_of_ne hμ (fun he => hgap (by simp [← he]))
    have hcut := spectralCutoff_mem_Icc (b * μ)
    have hcut₀ : 0 ≤ 1 - spectralCutoff (b * μ) := sub_nonneg.mpr hcut.2
    have hcut₁ : 1 - spectralCutoff (b * μ) ≤ 1 := sub_le_self (1 : ℝ) hcut.1
    have he : Real.exp (-μ * (t - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (sub_nonneg.mpr ht))
    unfold heatTraceMode
    rw [mul_one, abs_div, abs_of_pos hμ', abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (Real.exp_pos _), abs_of_nonneg hcut₀]
    apply (div_le_iff₀ hμ').mpr
    calc
      _ ≤ (1 / 4 : ℝ) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hcut₁ hcut₀ (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (b * μ) := by
        rw [mul_one, mul_one]
        exact le_mul_of_one_le_right (by norm_num) (le_of_not_ge hgap)
      _ = _ := by ring

private theorem trace_mode_mul_datum (μ b a q t : ℝ) :
    heatTraceMode μ b a q t = heatTraceMode μ b a 1 t * q := by
  simp only [heatTraceMode, mul_one]

private theorem exists_traceDatum_majorant {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (l : ℕ) (y : UnitSphere), |heatSourceMode (fun _ => F) y l a| ≤ M l := by
  obtain ⟨C, _, hC⟩ := exists_bound_zonalIntegral_legendre_mul_pow hF 3
  have hs : Summable (fun l : ℕ => ((1 + (l : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    have hshift := h.comp_injective Nat.succ_injective
    change Summable (fun l : ℕ => ((l.succ : ℝ) ^ 2)⁻¹) at hshift
    simpa only [Nat.cast_succ, add_comm (1 : ℝ)] using hshift
  refine ⟨fun l => 2 * C * ((1 + (l : ℝ)) ^ 2)⁻¹, hs.mul_left _, ?_⟩
  intro l y
  rw [heatSourceMode, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (l : ℝ) + 1)]
  apply (mul_le_mul_of_nonneg_right (show 2 * (l : ℝ) + 1 ≤ 2 * (1 + l) by linarith)
    (abs_nonneg _)).trans
  dsimp only
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (|zonalIntegral (legendre l) F (y : Space)| * (1 + (l : ℝ)) ^ 3) := by ring
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left (hC l y) zero_le_two

private theorem scaledAngularWord_const_mul_on_sphere
    (J c : ℝ) (w : List (Fin 3 × Fin 3)) {F : Space → ℝ} (hF : ContDiff ℝ ∞ F)
    (y : UnitSphere) :
    scaledAngularWord J w (fun x => c * F x) (y : Space) =
      c * scaledAngularWord J w F (y : Space) := by
  rw [← congrFun (scaledSphereWord_restrict J w (contDiff_const.mul hF)) y,
    scaledSphereWord_const_mul, scaledSphereWord_restrict J w hF]

/-- Each spatial slice of the homogeneous correction has a smooth ambient
extension. Its mode series is uniformly summable after every angular word. -/
theorem exists_contDiff_angularHeatTraceAdjustment_extension
    {F : Space → ℝ} {r b a t : ℝ} (hF : ContDiff ℝ ∞ F) (hb : 0 < b) (ht : a ≤ t) :
    ∃ G : Space → ℝ, ContDiff ℝ ∞ G ∧
      ∀ y : UnitSphere, G (y : Space) = angularHeatTraceAdjustment r b a F t y := by
  let m (l : ℕ) := heatTraceMode (zonalEigen r l) b a 1 t
  let g (l : ℕ) (x : Space) := (m l * (2 * (l : ℝ) + 1)) * zonalIntegral (legendre l) F x
  have hg (l : ℕ) : ContDiff ℝ ∞ (g l) :=
    contDiff_const.mul (contDiff_zonalIntegral (contDiff_legendre l) hF)
  have hm (l : ℕ) : |m l| ≤ b / 4 :=
    abs_trace_multiplier_le (by unfold zonalEigen; positivity) hb ht
  have heq (w : List (Fin 3 × Fin 3)) (l : ℕ) (y : UnitSphere) :
      scaledAngularWord 1 w (g l) (y : Space) =
        m l * heatSourceMode (fun _ => scaledAngularWord 1 w F) y l a := by
    unfold g
    rw [scaledAngularWord_const_mul_on_sphere 1 _ w (contDiff_zonalIntegral (contDiff_legendre l) hF),
      scaledAngularWord_zonalIntegral 1 w (contDiff_legendre l) hF, heatSourceMode]
    ring
  choose M hM hbound using fun w : List (Fin 3 × Fin 3) =>
    exists_traceDatum_majorant (contDiff_scaledAngularWord 1 w hF) a
  obtain ⟨G, hG, hval⟩ := exists_contDiff_sphereSeries_extension hg
    (B := fun w l => (b / 4) * M w l) (fun w => (hM w).mul_left _) (by
      intro w l y
      rw [heq, abs_mul]
      exact mul_le_mul (hm l) (hbound w l y) (abs_nonneg _) (by positivity))
  refine ⟨G, hG, fun y => ?_⟩
  rw [hval y, angularHeatTraceAdjustment]
  refine tsum_congr fun l => ?_
  exact (heq [] l y).trans (trace_mode_mul_datum _ _ _ _ _).symm

private theorem exists_traceAdjustment_uniform_bound
    {F : Space → ℝ} {r b a : ℝ} (hF : ContDiff ℝ ∞ F) (hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere, |angularHeatTraceAdjustment r b a F t y| ≤ M := by
  obtain ⟨B, hB, hBbound⟩ := exists_traceDatum_majorant hF a
  have hB₀ (l : ℕ) : 0 ≤ B l :=
    (abs_nonneg _).trans (hBbound l (sphereNormalize 0))
  refine ⟨∑' l, (b / 4) * B l, tsum_nonneg (fun l => mul_nonneg (by positivity) (hB₀ l)), ?_⟩
  intro t ht y
  rw [angularHeatTraceAdjustment, ← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (hB.mul_left _).hasSum
  intro l
  rw [Real.norm_eq_abs, trace_mode_mul_datum, abs_mul]
  exact mul_le_mul (abs_trace_multiplier_le (by unfold zonalEigen; positivity) hb ht)
    (hBbound l y) (abs_nonneg _) (by positivity)

private theorem hasDerivWithinAt_normalized_trace_word
    {F : Space → ℝ} {r b a t : ℝ} (hF : ContDiff ℝ ∞ F) (hb : 0 < b)
    (ht : a ≤ t) (w : List (Fin 3 × Fin 3)) (x : Space) :
    HasDerivWithinAt (fun s => normalizedSphereWord 1 (angularHeatTraceAdjustment r b a F) w s x)
      ((r ^ 2 / 2) * ∑ ij : Fin 3 × Fin 3,
        normalizedSphereWord 1 (angularHeatTraceAdjustment r b a F) (ij :: ij :: w) t x)
      (Ici a) t := by
  let y := sphereNormalize x
  have hd := hasDerivWithinAt_angularHeatTraceAdjustment_eq_sphereLaplacian
    (r := r) (contDiff_scaledAngularWord 1 w hF) hb ht y
  have hd' := hd.congr
    (fun s hs => congrFun (scaledSphereWord_angularHeatTraceAdjustment hF 1 hb hs w) y)
    (congrFun (scaledSphereWord_angularHeatTraceAdjustment hF 1 hb ht w) y)
  rw [← scaledSphereWord_angularHeatTraceAdjustment hF 1 hb ht w,
    sphereLaplacian_scaledSphereWord_eq_sum zero_lt_one, ← mul_assoc] at hd'
  simpa only [normalizedSphereWord, y, one_pow, one_div, div_eq_mul_inv, one_mul] using hd'

/-- Every normalized angular word of the homogeneous heat correction is
jointly smooth on the closed time half-line away from the origin. -/
theorem contDiffOn_normalized_angularHeatTraceAdjustment
    {F : Space → ℝ} {r b a : ℝ} (hF : ContDiff ℝ ∞ F) (hb : 0 < b)
    (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞
      (Function.uncurry (normalizedSphereWord 1 (angularHeatTraceAdjustment r b a F) w))
      (normalizedHeatDomain a) := by
  let v := normalizedSphereWord 1 (angularHeatTraceAdjustment r b a F)
  have hspace (w : List (Fin 3 × Fin 3)) (t : ℝ) (ht : a ≤ t) (x : Space) (hx : x ≠ 0) :
      HasFDerivAt (v w t) (∑ ij : Fin 3 × Fin 3,
        v (ij :: w) t x • normalizedHeatSpaceCoefficient 1 ij x) x := by
    obtain ⟨G, hG, heG⟩ := exists_contDiff_angularHeatTraceAdjustment_extension (r := r) hF hb ht
    exact hasFDerivAt_normalizedSphereWord_space zero_lt_one hG heG w hx
  have htime (w : List (Fin 3 × Fin 3)) (t : ℝ) (ht : a ≤ t) (x : Space) :
      HasDerivWithinAt (fun s => v w s x)
        ((r ^ 2 / 2) * ∑ ij : Fin 3 × Fin 3, v (ij :: ij :: w) t x) (Ici a) t :=
    hasDerivWithinAt_normalized_trace_word hF hb ht w x
  have hcont (w : List (Fin 3 × Fin 3)) :
      ContinuousOn (Function.uncurry (v w)) (normalizedHeatDomain a) := by
    choose M hM hbound using fun ij : Fin 3 × Fin 3 =>
      exists_traceAdjustment_uniform_bound (r := r) (a := a)
        (contDiff_scaledAngularWord 1 (ij :: ij :: w) hF) hb
    let K := (r ^ 2 / 2) * ∑ ij, M ij
    have hs : 0 ≤ ∑ ij, M ij := Finset.sum_nonneg fun ij _ => hM ij
    apply continuousOn_of_uniform_time_lipschitz (K := K) (by dsimp [K]; positivity)
    · intro x t s ht hs'
      have hbound' (u : ℝ) (hu : a ≤ u) :
          ‖(r ^ 2 / 2) * ∑ ij : Fin 3 × Fin 3, v (ij :: ij :: w) u x‖ ≤ K := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
        simp only [v, normalizedSphereWord, scaledSphereWord_angularHeatTraceAdjustment hF 1 hb hu]
        exact hbound ij u hu (sphereNormalize x)
      simpa only [dist_eq_norm_sub] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => htime w u hu x) hbound' (convex_Ici a) ht hs'
    · exact fun t ht x hx => (hspace w t ht x hx).continuousAt
  exact contDiffOn_of_normalizedWord_partials (J := 1) (k := r ^ 2 / 2) hcont
    (g := fun _ _ _ => 0) (fun _ => contDiffOn_const)
    (fun w t ht x _ => by simpa only [zero_add] using htime w t ht x) hspace w

/-- The homogeneous correction admits a jointly smooth ambient extension on
the closed time half-line. -/
theorem exists_contDiffOn_angularHeatTraceAdjustment_joint_extension
    {F : Space → ℝ} {r b a : ℝ} (hF : ContDiff ℝ ∞ F) (hb : 0 < b) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = angularHeatTraceAdjustment r b a F t y :=
  exists_contDiffOn_sphere_joint_extension (contDiffOn_normalized_angularHeatTraceAdjustment hF hb [])

/-- Adding the homogeneous correction gives a jointly smooth ambient extension
of the adjusted heat solution up to and including the initial time. -/
theorem exists_contDiffOn_angularHeatAdjusted_joint_extension
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hc : 0 < c) (hcb : c ≤ D₁ ^ 2)
    (h : HasScaledSphereSourceDecay J a c f) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = angularHeatAdjusted J D₁ a f F Uₐ t y := by
  obtain ⟨U, hU, hUeq⟩ := exists_contDiffOn_angularHeatInverse_joint_extension hf hJ ha hb hc hcb h
  let G := fun z : Space => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  obtain ⟨V, hV, hVeq⟩ := exists_contDiffOn_angularHeatTraceAdjustment_joint_extension
    (r := 1 / (2 * J)) (a := a) hG (zero_lt_one.trans_le hb)
  refine ⟨fun p => U p + V p, hU.add hV, fun t ht y => ?_⟩
  change U (t, y) + V (t, y) = _
  rw [hUeq t ht y, hVeq t ht y, angularHeatAdjusted]

end NLW
