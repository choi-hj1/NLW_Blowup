module

public import NLW.Cauchy.LocalExistence
import NLW.Cauchy.Asymmetric
import NLW.Cauchy.ConeFree
import NLW.Cauchy.FullConeSmooth
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring

/-! # Smooth regularity of a forward mild solution on its whole time slab -/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace NLW

private theorem cone_pull_eq_of_mild_wave_on_open_interval (p : ℕ) {u₀ u₁ : Space → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    {l r : ℝ} (hzero : (0 : ℝ) ∈ Ioo l r) {u : (ℝ × Space) →ᵇ ℝ}
    (hmild : ∀ t ∈ Ioo l r, ∀ x : Space,
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb)
    (q : ℝ × Space) (hq : q.1 ∈ Ioo l r) :
    conePull u q = coneFree u₀ u₁ hu₀ hu₁ q - q.1 ^ 2 • coneDuhamel ((conePull u q) ^ p) := by
  ext z
  have hscaled : q.1 * z.val.1 ∈ Ioo l r := by
    simpa only [smul_eq_mul, mul_comm] using
      (convex_Ioo (𝕜 := ℝ) l r).smul_mem_of_zero_mem hzero hq ⟨z.property.1, z.property.2.1⟩
  have hI :
      (∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, u (s * (q.1 * z.val.1),
          q.2 + q.1 • z.val.2 + ((1 - s) * (q.1 * z.val.1)) • (η : Space)) ^ p ∂sphereProb) =
      ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, ((conePull u q) ^ p) (coneSample z (projIcc 0 1 zero_le_one s) η)
          ∂sphereProb := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    refine congrArg ((1 - s) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have htime : s * (q.1 * z.val.1) = q.1 * (s * z.val.1) := by ring
    have hcoef : (1 - s) * (q.1 * z.val.1) = q.1 * ((1 - s) * z.val.1) := by ring
    simp only [pow_apply, conePull_apply, projIcc_of_mem _ hs', coneSample_fst, coneSample_snd]
    rw [htime, hcoef, smul_add, smul_smul, add_assoc]
  simp only [sub_apply, smul_apply, smul_eq_mul, conePull_apply, coneFree_apply, coneDuhamel_apply,
    hmild _ hscaled, hI, mul_pow, mul_assoc]

/-- A bounded continuous forward mild wave extends across time zero to a
bounded continuous mild wave that is jointly smooth on the full open slab.
The extension agrees with the original field at every nonnegative time. -/
theorem exists_smooth_signed_extension_of_mild_wave (p : ℕ) {a : ℝ} (ha : 0 < a)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) {u : (ℝ × Space) →ᵇ ℝ}
    (hmild : ∀ t ∈ Ico 0 a, ∀ x : Space,
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) :
    ∃ d : ℝ, 0 < d ∧ ∃ v : (ℝ × Space) →ᵇ ℝ,
      ContDiffOn ℝ ∞ (v : ℝ × Space → ℝ) (Ioo (-d) a ×ˢ univ) ∧
      (∀ t ∈ Ioo (-d) a, ∀ x : Space,
        v (t, x) = freeWave u₀ u₁ t x -
          t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
            ∫ η : UnitSphere, v (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) ∧
      ∀ (t : ℝ) (x : Space), 0 ≤ t → v (t, x) = u (t, x) := by
  obtain ⟨d, hd, w, _, hw, _⟩ := exists_smooth_signed_mild_wave p hu₀ hu₁ hs₀ hs₁
  have hzero (x : Space) : u (0, x) = w (0, x) := by
    have hu0 := hmild 0 ⟨le_rfl, ha⟩ x
    have hw0 := hw 0 ⟨neg_nonpos.mpr hd.le, hd.le⟩ x
    simp only [zero_pow two_ne_zero, zero_mul, sub_zero] at hu0 hw0
    exact hu0.trans hw0.symm
  let glued : ℝ × Space → ℝ := fun q => if 0 ≤ q.1 then u q else w q
  have hc : Continuous glued := by
    refine continuous_if_le continuous_const continuous_fst u.continuous.continuousOn
      w.continuous.continuousOn ?_
    rintro ⟨t, x⟩ (ht : 0 = t)
    subst t
    exact hzero x
  have hbound (q : ℝ × Space) : ‖glued q‖ ≤ ‖u‖ + ‖w‖ := by
    by_cases ht : 0 ≤ q.1
    · simp only [glued, ite_eq_left ht]
      exact (u.norm_coe_le_norm q).trans (le_add_of_nonneg_right (norm_nonneg w))
    · simp only [glued, ite_eq_right ht]
      exact (w.norm_coe_le_norm q).trans (le_add_of_nonneg_left (norm_nonneg u))
  let v := BoundedContinuousFunction.ofNormedAddCommGroup glued hc (‖u‖ + ‖w‖) hbound
  have hpos (t : ℝ) (x : Space) (ht : 0 ≤ t) : v (t, x) = u (t, x) := by
    simp only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup, glued, ite_eq_left ht]
  have hneg (t : ℝ) (x : Space) (ht : t ≤ 0) : v (t, x) = w (t, x) := by
    rcases lt_or_eq_of_le ht with ht | rfl
    · simp only [v, BoundedContinuousFunction.coe_ofNormedAddCommGroup, glued, ite_eq_right (not_le.mpr ht)]
    · exact (hpos 0 x le_rfl).trans (hzero x)
  have hintegral (v' : (ℝ × Space) →ᵇ ℝ) (t : ℝ) (x : Space)
      (hmatch : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y : Space, v (s * t, y) = v' (s * t, y)) :
      (∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, v' (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) =
      ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, v (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    refine congrArg ((1 - s) * ·) (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
    exact congrArg (fun z : ℝ => z ^ p) (hmatch s hs _).symm
  have hv (t : ℝ) (ht : t ∈ Ioo (-d) a) (x : Space) :
      v (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, v (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb := by
    by_cases ht0 : 0 ≤ t
    · rw [hpos t x ht0, hmild t ⟨ht0, ht.2⟩ x, hintegral u t x]
      exact fun s hs y => hpos (s * t) y (mul_nonneg hs.1.le ht0)
    · have htNeg := (lt_of_not_ge ht0).le
      rw [hneg t x htNeg, hw t ⟨ht.1.le, htNeg.trans hd.le⟩ x, hintegral w t x]
      exact fun s hs y => hneg (s * t) y (mul_nonpos_of_nonneg_of_nonpos hs.1.le htNeg)
  have hU : IsOpen ((Ioo (-d) a) ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hSmoothPull := contDiffOn_cone_fixedPoint_of_open p hU (contDiff_coneFree hu₀ hu₁).contDiffOn
    (continuous_conePull v) fun q hq => cone_pull_eq_of_mild_wave_on_open_interval p hu₀ hu₁
      ⟨neg_lt_zero.mpr hd, ha⟩ hv q hq.1
  exact ⟨d, hd, v, contDiffOn_of_conePull hSmoothPull, hv, hpos⟩

/-- A forward solution depends only on the field values on its half-open time slab. -/
theorem IsForwardSolution.congr_on_time_interval {p : ℕ} {u₀ u₁ : Space → ℝ} {a : ℝ}
    {v u : ℝ → Space → ℝ} (hv : IsForwardSolution p u₀ u₁ a v)
    (he : ∀ t ∈ Ico 0 a, ∀ x : Space, u t x = v t x) : IsForwardSolution p u₀ u₁ a u := by
  have h0 : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl, hv.1⟩
  have hvel (x : Space) : EqOn
      (fun s => derivWithin (u · x) (Ico 0 a) s)
      (fun s => derivWithin (v · x) (Ico 0 a) s) (Ico 0 a) :=
    fun t ht => derivWithin_congr (fun s hs => he s hs x) (he t ht x)
  refine ⟨hv.1, hv.2.1.congr (fun q hq => he q.1 hq.1 q.2), ?_, ?_⟩
  · intro x
    exact ⟨(he 0 h0 x).trans (hv.2.2.1 x).1, (hvel x h0).trans (hv.2.2.1 x).2⟩
  · intro t ht x
    change derivWithin (fun s => derivWithin (u · x) (Ico 0 a) s) (Ico 0 a) t -
      Laplacian.laplacian (u t) x + u t x ^ p = 0
    rw [derivWithin_congr (hvel x) (hvel x ht), show u t = v t from funext (he t ht)]
    exact hv.2.2.2 t ht x

/-- A bounded continuous mild solution of the rescaled Duhamel equation with
smooth compactly supported data is a classical solution through its initial time
on the entire given forward interval. -/
theorem isForwardSolution_of_forward_mild_wave (p : ℕ) {a : ℝ} (ha : 0 < a)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁) {u : (ℝ × Space) →ᵇ ℝ}
    (hmild : ∀ t ∈ Ico 0 a, ∀ x : Space,
      u (t, x) = freeWave u₀ u₁ t x -
        t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
          ∫ η : UnitSphere, u (s * t, x + ((1 - s) * t) • (η : Space)) ^ p ∂sphereProb) :
    IsForwardSolution p u₀ u₁ a (fun t x => u (t, x)) := by
  obtain ⟨d, hd, v, hv, hvMild, hpos⟩ := exists_smooth_signed_extension_of_mild_wave
    p ha hu₀ hu₁ hs₀ hs₁ hmild
  exact IsForwardSolution.congr_on_time_interval
    (isForwardSolution_of_rescaled_duhamel_asymmetric hd ha hu₀ hu₁ hv hvMild)
    (fun t ht x => (hpos t x ht.1).symm)

end NLW

end
