module

public import NLW.Radial.PrincipalSmallOuterHalf
public import NLW.Radial.JoinedLinearBridgeEnergy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The components of a field with the radial cutoff

Proposition 5.7, step 4 of the proof. Let `χ` be the radial cutoff which is one for `1/8 ≤ κ ≤ 1.4
K` and zero for `κ ≤ 1/16` and for `κ ≥ 1.45 K`. The function `χ F`, its derivatives `∂ₓ`, `∂_Ω` and
its scaled rotations are bounded at each point by those of `F` and by `F`, and vanish off the
support of `χ`. The part up to the interface of a weighted integral over the extended line is the
integral over the outer interval.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable {q : JoinedParams}

/-- The derivatives of the radial cutoff along the fields of the joined norms. -/
theorem small_abs_outerField_plateau_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (k : SmallDirection) (z : Outer) : |(q.outerField k q.smallPlateau : Outer → ℝ) z| ≤ 36 * M := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hl (j : Fin 2 ⊕ Fin 3) : joinedSmoothLetter q.S j q.smallPlateau = 0 :=
    joinedSmoothLetter_radialFunction _ _ _ _
  rcases k with _ | _ | i
  · have h₀ := hasDerivAt_joinedLinearRadial q.smallPlateau z.1 z.2
    have hd (t : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    have h₁ : HasDerivAt (fun x => 1 + q.ε * x) q.ε z.1 := by
      have h := ((hasDerivAt_id' z.1).const_mul q.ε).const_add 1
      rwa [mul_one] at h
    have h₂ := (hd (16 * (1 + q.ε * z.1) - 1)).comp z.1 ((h₁.const_mul 16).sub_const 1)
    have h₃ := (hd (29 - 20 * ((1 + q.ε * z.1) / q.K))).comp z.1
      (((h₁.div_const q.K).const_mul 20).const_sub 29)
    have h₄ := h₀.unique (h₂.mul h₃)
    change |(joinedSmoothRadial q.smallPlateau : Outer → ℝ) z| ≤ _
    refine (congrArg abs h₄).trans_le ?_
    have hT (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    have hε₀ := q.eps_pos
    have hε₁ := q.eps_lt_one.le
    have hK := q.one_le_K
    have h₅ : |16 * q.ε| ≤ 16 := by
      rw [abs_of_pos (by positivity)]
      linarith
    have h₆ : |-(20 * (q.ε / q.K))| ≤ 20 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      have h := div_le_one_of_le₀ (hε₁.trans hK) (zero_le_one.trans hK)
      linarith
    have h₇ := mul_le_mul (mul_le_mul (hM (16 * (1 + q.ε * z.1) - 1)) h₅ (abs_nonneg _) hM₀)
      (hT (29 - 20 * ((1 + q.ε * z.1) / q.K))) (abs_nonneg _) (by positivity)
    have h₈ := mul_le_mul (hT (16 * (1 + q.ε * z.1) - 1))
      (mul_le_mul (hM (29 - 20 * ((1 + q.ε * z.1) / q.K))) h₆ (abs_nonneg _) hM₀)
      (by positivity) zero_le_one
    refine (abs_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ h₇)
      (le_of_eq_of_le ?_ h₈)).trans (by linarith))
    · rw [abs_mul, abs_mul _ (16 * q.ε)]
    · rw [abs_mul, abs_mul _ (-(20 * (q.ε / q.K)))]
      rfl
  · have h : q.outerField (some none) q.smallPlateau = 0 := by
      change q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) q.smallPlateau +
        q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) q.smallPlateau = 0
      rw [hl, hl, smul_zero, smul_zero, add_zero]
    rw [h]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · have h : q.outerField (some (some i)) q.smallPlateau = 0 := hl (Sum.inr i)
    rw [h]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity

/-- The components of a field with the radial cutoff. -/
theorem small_abs_component_plateau_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (a : Option SmallDirection) (F : Smooth) (z : Outer) :
    |(q.smallComponent a (q.smallPlateau * F) : Outer → ℝ) z| ≤
      |(q.smallComponent a F : Outer → ℝ) z| + 36 * M * |(F : Outer → ℝ) z| := by
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h₁ := q.smallPlateau_mem_Icc z
  have h₂ : |(q.smallPlateau : Outer → ℝ) z| ≤ 1 := by
    rw [abs_of_nonneg h₁.1]
    exact h₁.2
  rcases a with - | k
  · change |(q.smallPlateau : Outer → ℝ) z * (F : Outer → ℝ) z| ≤ |(F : Outer → ℝ) z| + _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (abs_nonneg _)))
  · have h₃ : (q.outerField k (q.smallPlateau * F) : Outer → ℝ) z =
        (q.smallPlateau : Outer → ℝ) z * (q.outerField k F : Outer → ℝ) z +
          (F : Outer → ℝ) z * (q.outerField k q.smallPlateau : Outer → ℝ) z := by
      rw [Derivation.leibniz]
      rfl
    change |(q.outerField k (q.smallPlateau * F) : Outer → ℝ) z| ≤
      |(q.outerField k F : Outer → ℝ) z| + _
    rw [h₃]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, mul_comm (36 * M)]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h₂)
      (mul_le_mul_of_nonneg_left (small_abs_outerField_plateau_le hM k z) (abs_nonneg _))

/-- The components of a field with the radial cutoff vanish off `1/16 ≤ κ ≤ 1.45 K`. -/
theorem small_component_plateau_eq_zero (a : Option SmallDirection) (F : Smooth) {z : Outer}
    (hz : 1 + q.ε * z.1 < 1 / 16 ∨ 29 / 20 * q.K < 1 + q.ε * z.1) :
    (q.smallComponent a (q.smallPlateau * F) : Outer → ℝ) z = 0 := by
  have hc : Continuous fun y : Outer => 1 + q.ε * y.1 := by fun_prop
  have h : (q.smallPlateau * F : Outer → ℝ) =ᶠ[𝓝 z] ((0 : Smooth) : Outer → ℝ) := by
    have h₁ : ∀ᶠ y : Outer in 𝓝 z, 1 + q.ε * y.1 < 1 / 16 ∨ 29 / 20 * q.K < 1 + q.ε * y.1 := by
      rcases hz with hz | hz
      · exact (hc.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ h => Or.inl h
      · exact (hc.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ h => Or.inr h
    filter_upwards [h₁] with y hy
    change (q.smallPlateau : Outer → ℝ) y * (F : Outer → ℝ) y = 0
    rw [q.smallPlateau_eq_zero (hy.imp le_of_lt le_of_lt), zero_mul]
  rcases a with - | k
  · exact h.self_of_nhds
  · refine (joinedLinearDerivation_congr (q.outerField k) h).self_of_nhds.trans ?_
    rw [map_zero]
    rfl

/-- Every component of a periodic field is periodic. -/
theorem smallComponent_periodic {F : Smooth} (hF : F ∈ smallPeriodic) (a : Option SmallDirection) :
    q.smallComponent a F ∈ smallPeriodic := by
  rcases a with - | k
  · exact hF
  · exact q.small_outerField_periodic hF k

/-- The part up to the interface of the weighted integral over the line of a function which vanishes
for `x ≤ x_-` is the integral over the outer interval. -/
theorem small_integral_weight_outer (i : Option UnitSphere) {φ : Smooth} (hφ : φ ∈ smallPeriodic)
    (hφ₀ : ∀ w : Outer, w.1 ≤ q.left → (φ : Outer → ℝ) w = 0)
    (hi : Integrable (fun z => q.smallWeight i z.2.2 * smallLineFun φ z) (smallLineMeasure q.S)) :
    ∫ z in Iic q.right ×ˢ univ, q.smallWeight i z.2.2 * smallLineFun φ z ∂smallLineMeasure q.S =
      ∫ w, (φ : Outer → ℝ) w ∂q.outerMeasure i := by
  let μ := joinedAngularArea q.S • outerTransverseMeasure
  have h₁ : ∫ z in Iic q.right ×ˢ univ, q.smallWeight i z.2.2 * smallLineFun φ z
        ∂smallLineMeasure q.S =
      ∫ z in Ioc q.left q.right ×ˢ univ, q.smallWeight i z.2.2 * smallLineFun φ z
        ∂smallLineMeasure q.S := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Iic.prod .univ)
      (prod_mono Ioc_subset_Iic_self Subset.rfl) fun z hz => ?_
    have hz₁ : z.1 ≤ q.left := not_lt.1 fun h' => hz.2 ⟨⟨h', hz.1.1⟩, mem_univ _⟩
    have hz₂ : smallLineFun φ z = 0 := hφ₀ _ hz₁
    rw [hz₂, mul_zero]
  have h₂ : (smallLineMeasure q.S).restrict (Ioc q.left q.right ×ˢ univ) =
      (volume.restrict (Ioc q.left q.right)).prod μ := by
    rw [smallLineMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  have h₃ := hi.integrableOn (s := Ioc q.left q.right ×ˢ univ)
  rw [IntegrableOn, h₂] at h₃
  rw [h₁, h₂, integral_prod_symm _ h₃]
  refine Eq.trans ?_ (q.integral_outerMeasure i hφ)
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine Eq.trans ?_ (intervalIntegral.integral_of_le q.left_lt_right.le).symm
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [outerWeight_eq_smallWeight]
  rfl

end JoinedParams

end NLW
