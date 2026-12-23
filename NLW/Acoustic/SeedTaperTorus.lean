module

public import NLW.Angular.LayerActualMotionJets
import NLW.Angular.InwardSelectedCoreMean
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Uniqueness and translations for the time inverse on the torus

Section 4.1: the layer is built in charts in which the two angles are translated. The time
derivative `(∂₁ + √2 ∂₂)/P` has only the constants in its kernel, so its inverse on functions of
mean zero commutes with translations of the angles.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ

/-- A smooth function on the torus whose derivative along `(1, √2)/P` vanishes
is constant. -/
theorem seedTaper_eq_of_flow_deriv_eq_zero {w : Angles → ℝ} (hw : ContDiff ℝ ∞ w)
    (h₁ : ∀ t, Function.Periodic (fun s ↦ w (s, t)) (2 * Real.pi))
    (h₂ : ∀ s, Function.Periodic (fun t ↦ w (s, t)) (2 * Real.pi)) {P : ℕ} (hP : 0 < P)
    (hd : ∀ θ, HasDerivAt (fun t : ℝ ↦ w (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))) 0 0)
    (θ : Angles) : w θ = w 0 := by
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hline (θ : Angles) (t : ℝ) :
      w (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) = w θ := by
    have hdiff : Differentiable ℝ fun t : ℝ ↦
        w (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) :=
      (hw.differentiable (by simp)).comp (by fun_prop)
    have h0 := is_const_of_deriv_eq_zero hdiff (fun t ↦ by
      have h1 := hd (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
      have h2 : (fun u : ℝ ↦ w (θ + u • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))) =
          (fun u : ℝ ↦ w (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
            u • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))) ∘ fun u ↦ u - t := by
        funext u
        change w _ = w _
        rw [add_assoc, ← add_smul, add_sub_cancel]
      rw [h2]
      have h3 : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := (hasDerivAt_id' t).sub_const t
      have h4 := HasDerivAt.comp (h₂ := fun u : ℝ ↦
        w (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) +
          u • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))) (h₂' := 0) t (by rwa [sub_self]) h3
      rw [zero_mul] at h4
      exact h4.deriv) t 0
    simpa only [zero_smul, add_zero] using h0
  have hflow (s t u : ℝ) : w (s + u, t + Real.sqrt 2 * u) = w (s, t) := by
    have h := hline (s, t) (u * P)
    rw [← h]
    refine congrArg w (Prod.ext ?_ ?_)
    · change s + u = s + u * P * (1 / P)
      field_simp
    · change t + Real.sqrt 2 * u = t + u * P * (Real.sqrt 2 / P)
      field_simp
  let S : AddSubgroup ℝ := AddSubgroup.closure {2 * Real.pi * Real.sqrt 2, 2 * Real.pi}
  have hS : Dense (S : Set ℝ) := by
    refine dense_addSubgroupClosure_pair_iff.mpr ?_
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact irrational_sqrt_two
  have hshift : ∀ s ∈ S, ∀ x, w (0, x + s) = w (0, x) := by
    intro s hs
    induction hs using AddSubgroup.closure_induction with
    | mem s hs =>
      intro x
      rcases hs with rfl | hs
      · have h1 := h₁ (x + 2 * Real.pi * Real.sqrt 2) 0
        have h3 := hflow 0 x (2 * Real.pi)
        rw [mul_comm (Real.sqrt 2)] at h3
        exact h1.symm.trans h3
      · rw [mem_singleton_iff.mp hs]
        exact h₂ 0 x
    | zero => exact fun x ↦ by rw [add_zero]
    | add a b _ _ ha hb => exact fun x ↦ by rw [← add_assoc, hb, ha]
    | neg a _ ha => exact fun x ↦ by rw [← ha (x + -a), neg_add_cancel_right]
  have hconst : (fun x : ℝ ↦ w (0, x)) = fun _ ↦ w (0, 0) := by
    refine Continuous.ext_on hS (hw.continuous.comp (by fun_prop)) continuous_const fun s hs ↦ ?_
    simpa only [zero_add] using hshift s hs 0
  have h3 := hflow 0 (θ.2 - Real.sqrt 2 * θ.1) θ.1
  rw [zero_add, sub_add_cancel] at h3
  exact h3.trans (congrFun hconst _)

/-- The inverse of the time derivative on a function of the two angles. -/
@[expose] def seedTaperTorusInv (P : ℕ) (h : Angles → ℝ) (θ : Angles) : ℝ :=
  inwardTemporalCorrector P 0 (fun _ ↦ torusTiltLatticeCoeff fun α ↦ (h α : ℂ)) 0 θ

/-- The time inverse commutes with translations of the angles. -/
theorem seedTaperTorusInv_translate {P : ℕ} (hP : 0 < P) {h : Angles → ℝ} (hh : ContDiff ℝ ∞ h)
    (h₁ : ∀ t, Function.Periodic (fun s ↦ h (s, t)) (2 * Real.pi))
    (h₂ : ∀ s, Function.Periodic (fun t ↦ h (s, t)) (2 * Real.pi)) (c θ : Angles) :
    seedTaperTorusInv P (fun α ↦ h (α + c)) θ = seedTaperTorusInv P h (θ + c) := by
  let Ω : Angles := (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))
  have key {h : Angles → ℝ} (hh : ContDiff ℝ ∞ h)
      (h₁ : ∀ t, Function.Periodic (fun s ↦ h (s, t)) (2 * Real.pi))
      (h₂ : ∀ s, Function.Periodic (fun t ↦ h (s, t)) (2 * Real.pi)) :
      ContDiff ℝ ∞ (seedTaperTorusInv P h) ∧ angularMean (seedTaperTorusInv P h) = 0 ∧
        (∀ θ, HasDerivAt (fun t : ℝ ↦ seedTaperTorusInv P h (θ + t • Ω))
          (h θ - angularMean h) 0) ∧
        (∀ t, Function.Periodic (fun s ↦ seedTaperTorusInv P h (s, t)) (2 * Real.pi)) ∧
        ∀ s, Function.Periodic (fun t ↦ seedTaperTorusInv P h (s, t)) (2 * Real.pi) := by
    have hF : ContDiff ℝ ∞ fun p : ProfilePoint × Angles ↦ h p.2 := hh.comp contDiff_snd
    obtain ⟨hm, hd⟩ := layerMovingDefectPrimitive_spec hP 0 hF (fun _ t ↦ h₁ t) (fun _ s ↦ h₂ s) 0
    refine ⟨?_, hm, hd, fun t s ↦ ?_, fun s t ↦ ?_⟩
    · exact (contDiff_layerMovingDefectPrimitive_of_periodic (P := P) (d := 0) hF
        (fun _ t ↦ h₁ t) (fun _ s ↦ h₂ s)).comp
          (contDiff_prodMk_right (0 : ProfilePoint) : ContDiff ℝ ∞ fun θ : Angles ↦
            ((0 : ProfilePoint), θ))
    · exact congrArg Complex.re ((layer_fast_inverse_periodic P 0
        (fun _ ↦ torusTiltLatticeCoeff fun α ↦ (h α : ℂ)) 0 (0, t) 0).1 s)
    · exact congrArg Complex.re ((layer_fast_inverse_periodic P 0
        (fun _ ↦ torusTiltLatticeCoeff fun α ↦ (h α : ℂ)) 0 (s, 0) 0).2 t)
  have hc : ContDiff ℝ ∞ fun α ↦ h (α + c) := hh.comp (by fun_prop)
  have hc₁ (t : ℝ) : Function.Periodic (fun s ↦ h ((s, t) + c)) (2 * Real.pi) := fun s ↦ by
    have h3 := h₁ (t + c.2) (s + c.1)
    change h (s + 2 * Real.pi + c.1, t + c.2) = h (s + c.1, t + c.2)
    rw [add_right_comm]
    exact h3
  have hc₂ (s : ℝ) : Function.Periodic (fun t ↦ h ((s, t) + c)) (2 * Real.pi) := fun t ↦ by
    have h3 := h₂ (s + c.1) (t + c.2)
    change h (s + c.1, t + 2 * Real.pi + c.2) = h (s + c.1, t + c.2)
    rw [add_right_comm]
    exact h3
  obtain ⟨a0, a1, a2, a3, a4⟩ := key hh h₁ h₂
  obtain ⟨b0, b1, b2, b3, b4⟩ := key hc hc₁ hc₂
  have hmean : angularMean (fun α ↦ h (α + c)) = angularMean h :=
    angularMean_phase_translate h₁ h₂ c
  let w : Angles → ℝ := fun θ ↦ seedTaperTorusInv P (fun α ↦ h (α + c)) θ -
    seedTaperTorusInv P h (θ + c)
  have hs : ContDiff ℝ ∞ fun θ ↦ seedTaperTorusInv P h (θ + c) := a0.comp (by fun_prop)
  have hw : ContDiff ℝ ∞ w := b0.sub hs
  have hconst := seedTaper_eq_of_flow_deriv_eq_zero hw (fun t s ↦ by
      have h3 := a3 (t + c.2) (s + c.1)
      change _ - seedTaperTorusInv P h (s + 2 * Real.pi + c.1, t + c.2) =
        _ - seedTaperTorusInv P h (s + c.1, t + c.2)
      rw [add_right_comm]
      exact congrArg₂ (· - ·) (b3 t s) h3) (fun s t ↦ by
      have h3 := a4 (s + c.1) (t + c.2)
      change _ - seedTaperTorusInv P h (s + c.1, t + 2 * Real.pi + c.2) =
        _ - seedTaperTorusInv P h (s + c.1, t + c.2)
      rw [add_right_comm]
      exact congrArg₂ (· - ·) (b4 s t) h3) hP (fun θ ↦ by
      have h3 := (b2 θ).sub (a2 (θ + c))
      rw [hmean, sub_self] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change _ - seedTaperTorusInv P h (θ + t • Ω + c) =
        _ - seedTaperTorusInv P h (θ + c + t • Ω)
      rw [add_right_comm])
  have h0 : angularMean w = 0 := by
    have h3 : angularMean (fun θ ↦ seedTaperTorusInv P h (θ + c)) =
        angularMean (seedTaperTorusInv P h) := angularMean_phase_translate a3 a4 c
    change angularMean (fun θ ↦ seedTaperTorusInv P (fun α ↦ h (α + c)) θ -
      seedTaperTorusInv P h (θ + c)) = 0
    rw [angularMean_sub b0.continuous hs.continuous, h3, a1, b1, sub_zero]
  have h4 : angularMean w = w 0 := by
    rw [show w = fun _ ↦ w 0 from funext hconst, angularMean_const]
  exact sub_eq_zero.mp ((hconst θ).trans (h4.symm.trans h0))

end NLW
