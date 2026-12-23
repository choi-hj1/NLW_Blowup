module

public import NLW.Scalar.WaveEnergyIdentity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Forward uniqueness for the homogeneous adjoint wave evolution

The squared-energy identity gives a forward Grönwall estimate on each compact
time interval. Zero fields on a past interval therefore stay zero into the
homogeneous evolution.
-/

public section

open Set

namespace NLW.WaveEnergySystem

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem le_exp_mul_of_hasDerivAt_le {E : ℝ → ℝ} {a T C : ℝ}
    (hE : ContinuousOn E (Icc a T))
    (hD : ∀ s ∈ Ioo a T, ∃ d, HasDerivAt E d s ∧ d ≤ C * E s) :
    ∀ t ∈ Icc a T, E t ≤ Real.exp (C * (t - a)) * E a := by
  let w (s : ℝ) := Real.exp (-(C * (s - a)))
  have hw : Continuous w :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_id.sub continuous_const)).neg)
  have hwD (s : ℝ) : HasDerivAt w (-(C * w s)) s := by
    simpa only [w, id_eq, mul_one, Pi.neg_apply, neg_mul, mul_comm] using
      ((((hasDerivAt_id s).sub_const a).const_mul C).neg.exp)
  have hprod (s : ℝ) (hs : s ∈ Ioo a T) :
      ∃ d, HasDerivAt (fun u ↦ w u * E u) d s ∧ d ≤ 0 := by
    obtain ⟨d, hd, hb⟩ := hD s hs
    refine ⟨_, (hwD s).mul hd, ?_⟩
    calc
      _ = w s * (d - C * E s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hb)
  have hanti : AntitoneOn (fun u ↦ w u * E u) (Icc a T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a T) (hw.continuousOn.mul hE)
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, hd, _⟩ := hprod s hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_, hd, hb⟩ := hprod s hs
      change deriv (fun u ↦ w u * E u) s ≤ 0
      rwa [hd.deriv]
  intro t ht
  have hb := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hdiv : E t / Real.exp (C * (t - a)) ≤ E a := by
    simpa only [w, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg,
      ← div_eq_inv_mul, div_one] using hb
  exact mul_comm (E a) (Real.exp (C * (t - a))) ▸
    (div_le_iff₀ (Real.exp_pos _)).mp hdiv

section Homogeneous

variable (W : WaveEnergySystem V H) {a T : ℝ} {Z₁ Z₂ r₁ : ℝ → V}
  {r₂ : ℝ → H} {A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {c Λ L K R₁ R₂ : ℝ}
  (hc : 0 ≤ c)
  (hEll : ∀ s ∈ Ioo a T, ∀ x,
    ‖x‖ ^ 2 ≤ c ^ 2 * (‖W.inclusion x‖ ^ 2 + W.form s x x))
  (hΛ : ∀ s ∈ Ioo a T, ‖W.form s‖ ≤ Λ) (hL : ∀ s ∈ Ioo a T, ‖A' s‖ ≤ L)
  (hK₀ : 0 ≤ K)
  (hK : ∀ s ∈ Ioo a T, ∀ x y, |W.formCommutator s x y| ≤ K * ‖x‖ * ‖y‖)
  (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
  (hr₁ : ∀ s ∈ Ioo a T, ‖r₁ s‖ ≤ R₁ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
  (hr₂ : ∀ s ∈ Ioo a T, ‖r₂ s‖ ≤ R₂ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
  (hAcont : ContinuousOn W.form (Icc a T)) (h₁cont : ContinuousOn Z₁ (Icc a T))
  (h₂cont : ContinuousOn (fun s ↦ W.inclusion (Z₂ s)) (Icc a T))
  (hA : ∀ s ∈ Ioo a T, HasDerivAt W.form (A' s) s)
  (eq₁ : ∀ s ∈ Ioo a T, HasDerivAt Z₁
    (Z₂ s - W.transport s (Z₁ s) + W.damping • Z₁ s + r₁ s) s)
  (eq₂ : ∀ s ∈ Ioo a T, HasDerivAt (fun u ↦ W.inclusion (Z₂ u))
    (-W.stiffness s (Z₁ s) - W.inclusion (W.transport s (Z₂ s)) +
      W.damping • W.inclusion (Z₂ s) + r₂ s) s)

include hc hEll hΛ hL hK₀ hK hR₁ hR₂ hr₁ hr₂ hAcont h₁cont h₂cont hA eq₁ eq₂

/-- Forward Grönwall for the squared energy of a homogeneous wave system.
The lower-order errors may be nonzero and are controlled by the fields. -/
theorem squaredEnergy_le_forward_exp :
    ∀ t ∈ Icc a T, W.squaredEnergy t (Z₁ t) (W.inclusion (Z₂ t)) ≤
      Real.exp (2 * W.growthRate c Λ L K R₁ R₂ * (t - a)) *
        W.squaredEnergy a (Z₁ a) (W.inclusion (Z₂ a)) := by
  apply le_exp_mul_of_hasDerivAt_le
  · have hfirst : ContinuousOn (fun s ↦ W.inclusion (Z₁ s)) (Icc a T) :=
      W.inclusion.continuous.comp_continuousOn h₁cont
    exact ((hfirst.norm.pow 2).add ((hAcont.clm_apply h₁cont).clm_apply h₁cont)).add
      (h₂cont.norm.pow 2)
  · intro s hs
    obtain ⟨d, hd, hb⟩ := W.exists_hasDerivAt_squaredEnergy_abs_le (f := (0 : H)) hc
      (hEll s hs) (hΛ s hs) (hL s hs) hK₀ (hK s hs) hR₁ hR₂ (hr₁ s hs) (hr₂ s hs)
      (hA s hs) (eq₁ s hs) (eq₂ s hs) rfl (by rw [add_zero])
    refine ⟨d, hd, (le_abs_self d).trans (hb.trans_eq ?_)⟩
    rw [norm_zero, add_zero, ← W.energy_sq]
    ring

/-- Both fields of a homogeneous wave system vanish on the compact interval
when both initial fields are zero. -/
theorem eq_zero_on_of_zero_initial (ha₁ : Z₁ a = 0) (ha₂ : Z₂ a = 0) :
    ∀ t ∈ Icc a T, Z₁ t = 0 ∧ Z₂ t = 0 := by
  intro t ht
  have hb := W.squaredEnergy_le_forward_exp hc hEll hΛ hL hK₀ hK hR₁ hR₂ hr₁ hr₂
    hAcont h₁cont h₂cont hA eq₁ eq₂ t ht
  have ha : W.squaredEnergy a (Z₁ a) (W.inclusion (Z₂ a)) = 0 := by
    simp only [ha₁, ha₂, squaredEnergy, map_zero, norm_zero, zero_pow two_ne_zero, add_zero]
  rw [ha, mul_zero, squaredEnergy] at hb
  have hfirst : ‖W.inclusion (Z₁ t)‖ ^ 2 ≤ 0 := calc
    _ ≤ ‖W.inclusion (Z₁ t)‖ ^ 2 + W.form t (Z₁ t) (Z₁ t) :=
      le_add_of_nonneg_right (W.nonneg t _)
    _ ≤ _ := (le_add_of_nonneg_right (sq_nonneg ‖W.inclusion (Z₂ t)‖)).trans hb
  have hsecond : ‖W.inclusion (Z₂ t)‖ ^ 2 ≤ 0 :=
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (W.nonneg t (Z₁ t)))).trans hb
  have hinj (x : V) (hx : ‖W.inclusion x‖ ^ 2 ≤ 0) : x = 0 := by
    apply W.inclusion_injective
    rw [map_zero, ← norm_eq_zero]
    exact sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
  exact ⟨hinj _ hfirst, hinj _ hsecond⟩

/-- Vanishing on a past interval propagates across the subsequent homogeneous
interval, with the past interval supplying the zero initial trace. -/
theorem eq_zero_on_of_zero_past {b : ℝ} (hba : b ≤ a)
    (hpast : ∀ t ∈ Icc b a, Z₁ t = 0 ∧ Z₂ t = 0) :
    ∀ t ∈ Icc b T, Z₁ t = 0 ∧ Z₂ t = 0 := by
  have hinit := hpast a (right_mem_Icc.mpr hba)
  have hfuture := W.eq_zero_on_of_zero_initial hc hEll hΛ hL hK₀ hK hR₁ hR₂ hr₁ hr₂
    hAcont h₁cont h₂cont hA eq₁ eq₂ hinit.1 hinit.2
  intro t ht
  rcases Icc_subset_Icc_union_Icc (b := a) ht with hp | hf
  · exact hpast t hp
  · exact hfuture t hf

end Homogeneous
end NLW.WaveEnergySystem
