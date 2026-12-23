module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.OrientedAverage
import NLW.Scalar.RayOrientation
import NLW.Scalar.BackwardWeightedEnd
import NLW.Scalar.ReverseEnd
import NLW.Scalar.CopySign

/-! # Oriented weighted growth for class (ii)

Center jumps select a tail with a positive oriented control average. The magnitude
equation handles returns away from zero. On a tail tending to zero, separation of
the two copies supplies the signed control law, and explicit core and outer
inequalities supply the loss bound for the weighted action.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The copy equation and the small-magnitude control bounds give the interval law
used in the class (ii) weighted growth argument. That same interval law also follows
from the filled-graph projection in `classTwo_of_signLift_path`. -/
theorem exists_signed_control_on_small_interval_of_copy
    {k z g v ρ : ℝ → ℝ} {kSmall vStar : ℝ}
    (hk : ∀ t, 0 ≤ k t) (hz : Continuous z)
    (hg : ∀ r ∈ Ico 0 kSmall, 0 < g r)
    (hcopy : ∀ t, k t ∈ Ico 0 kSmall → z t = g (k t) ∨ z t = -g (k t))
    (hv : ∀ᵐ t ∂volume.restrict (k ⁻¹' Ico 0 kSmall),
      |v t - (if 0 < z t then vStar else -vStar)| ≤ ρ (k t) ∧
        (k t = 0 → v t = if 0 < z t then vStar else -vStar))
    {I : Set ℝ} (hI : IsPreconnected I) (hsmall : ∀ t ∈ I, k t < kSmall) :
    ∃ w, (w = vStar ∨ w = -vStar) ∧
      ∀ᵐ t ∂volume.restrict I, |v t - w| ≤ ρ (k t) ∧ (k t = 0 → v t = w) := by
  have hmap : MapsTo k I (Ico 0 kSmall) := fun t ht ↦ ⟨hk t, hsmall t ht⟩
  obtain ⟨w, hw, _, htail⟩ := exists_ae_control_of_copy
    (P := fun t w ↦ |v t - w| ≤ ρ (k t) ∧ (k t = 0 → v t = w))
    hI hz.continuousOn hmap hg (fun t ht ↦ hcopy t (hmap ht)) hv
  exact ⟨w, hw, htail⟩

/-- Center jumps select a center-free end with the corresponding direction bound
and a lower signed control average of `n₀ / 2`. On that end the escape coordinate
allows the primitive inequality to be used almost everywhere above the threshold. -/
theorem oriented_control_liminf_of_center_jumps
    {centers : Set ℝ} {n escape Fplus Fminus v : ℝ → ℝ}
    {n₀ γ c₄ Bescape Bplus Bminus M : ℝ}
    (h₀ : 0 < n₀) (hγ : 0 < γ) (hclosed : IsClosed centers)
    (hn : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval n x y)
    (hdn : ∀ᵐ t, t ∉ centers → |n t| ≤ n₀ → γ ≤ deriv n t)
    (hleft : ∀ z ∈ centers, ∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t)
    (hEscape : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ →
      AbsolutelyContinuousOnInterval escape x y)
    (hEscapeBound : ∀ t ∉ centers, Bescape ≤ escape t)
    (hdEscapePlus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → escape t ≤ c₄ →
      n₀ / 2 ≤ deriv escape t)
    (hdEscapeMinus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → escape t ≤ c₄ →
      deriv escape t ≤ -(n₀ / 2))
    (hFplus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fplus x y)
    (hFminus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fminus x y)
    (hBplus : ∀ t ∉ centers, n₀ ≤ n t → c₄ ≤ escape t → |Fplus t| ≤ Bplus)
    (hBminus : ∀ t ∉ centers, n t ≤ -n₀ → c₄ ≤ escape t → |Fminus t| ≤ Bminus)
    (hdFplus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → c₄ < escape t →
      n₀ / 2 ≤ deriv Fplus t + v t)
    (hdFminus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → c₄ < escape t →
      deriv Fminus t + v t ≤ -(n₀ / 2))
    (hv : AEMeasurable v volume) (hvBound : ∀ᵐ t, |v t| ≤ M) :
    ((∃ a, ∀ t ≥ a, t ∉ centers ∧ n₀ ≤ n t) ∧
      n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop) ∨
    ((∃ a, ∀ t ≤ a, t ∉ centers ∧ n t ≤ -n₀) ∧
      n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) := by
  rcases ray_orientation_dichotomy_of_center_jumps h₀ hγ hclosed hn hdn hleft hright with
    ⟨a, ha⟩ | ⟨a, ha⟩
  · have hoff {x y : ℝ} (hx : a ≤ x) : Icc x y ⊆ centersᶜ :=
      fun _ ht ↦ (ha _ (hx.trans ht.1)).1
    obtain ⟨b, hab, hhigh, hb⟩ := future_escape_of_ae_le_deriv_on_low (half_pos h₀)
      (hEscapeBound a (ha a le_rfl).1)
      (fun x y hx hxy ↦ hEscape x y hxy (hoff hx))
      (hdEscapePlus.mono fun t ht hat ↦ ht (ha t hat).1 (ha t hat).2)
    have hd : ∀ᵐ t ∂volume.restrict (Ici b), n₀ / 2 ≤ deriv Fplus t + v t := by
      filter_upwards [hb, ae_restrict_of_ae hdFplus, ae_restrict_mem measurableSet_Ici]
        with t hEsc ht hbt
      exact ht (ha t (hab.trans hbt)).1 (ha t (hab.trans hbt)).2 hEsc
    have h := (future_signed_average_of_ae_le_deriv_add (b := 0)
      (fun t ht ↦ hFplus b t ht (hoff hab))
      (fun t ht ↦ hBplus t (ha t (hab.trans ht)).1 (ha t (hab.trans ht)).2 (hhigh t ht))
      hv hvBound hd).2
    exact Or.inl ⟨⟨a, ha⟩, by simpa only [zero_add] using h⟩
  · have hoff {x y : ℝ} (hy : y ≤ a) : Icc x y ⊆ centersᶜ :=
      fun _ ht ↦ (ha _ (ht.2.trans hy)).1
    obtain ⟨b, hba, hhigh, hb⟩ := past_escape_of_ae_deriv_le_on_low (half_pos h₀)
      (hEscapeBound a (ha a le_rfl).1)
      (fun x y hxy hy ↦ hEscape x y hxy (hoff hy))
      (hdEscapeMinus.mono fun t ht hta ↦ ht (ha t hta).1 (ha t hta).2)
    have hd : ∀ᵐ t ∂volume.restrict (Iic b), deriv Fminus t + v t ≤ -(n₀ / 2) := by
      filter_upwards [hb, ae_restrict_of_ae hdFminus, ae_restrict_mem measurableSet_Iic]
        with t hEsc ht htb
      exact ht (ha t (htb.trans hba)).1 (ha t (htb.trans hba)).2 hEsc
    have h := (past_signed_average_of_ae_deriv_add_le (b := 0)
      (fun t ht ↦ hFminus t b ht (hoff hba))
      (fun t ht ↦ hBminus t (ha t (ht.trans hba)).1 (ha t (ht.trans hba)).2 (hhigh t ht))
      hv hvBound hd).2
    exact Or.inr ⟨⟨a, ha⟩, by simpa only [zero_sub] using h⟩

private theorem measurePreserving_neg :
    MeasurePreserving (fun s : ℝ ↦ -s) volume volume := by
  refine ⟨continuous_neg.measurable, ?_⟩
  simpa using Real.map_volume_mul_left (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))

private theorem intervalIntegrable_of_ae_abs_bound
    {v : ℝ → ℝ} {M : ℝ} (hv : AEMeasurable v volume) (hM : ∀ᵐ t, |v t| ≤ M)
    (a b : ℝ) : IntervalIntegrable v volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hv.aestronglyMeasurable
    (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hM))

/-- A bounded class (ii) ray has an end with positive lower oriented control
average and positive upper weighted action rate for every `c ≥ 3 / 4`. Both
integrals use the original parameter and start at zero. The gap on the past end
uses the reversed direction (in the ray geometry, `(1 + n) / α`), and the radial
speed on that end is `-deriv κ`. The regional inequalities are only needed on the
selected zero-magnitude end, with the signed center forced by the control average. -/
theorem class_two_oriented_weighted_growth
    {centers : Set ℝ} {n escape Fplus Fminus k v e κ Jplus Jminus R P
      errPlus errMinus Z phase phaseA radial drift ρ : ℝ → ℝ}
    {n₀ γ c₄ Bescape Bplus Bminus K kMax kSmall vStar δ M D G H κMin ε radialError A
      rateLoss motionLoss coreLoss phaseLoss radialLoss ZMax : ℝ}
    (h₀ : 0 < n₀) (hγ : 0 < γ) (hclosed : IsClosed centers)
    (hn : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval n x y)
    (hdn : ∀ᵐ t, t ∉ centers → |n t| ≤ n₀ → γ ≤ deriv n t)
    (hleft : ∀ z ∈ centers, ∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀)
    (hright : ∀ z ∈ centers, ∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t)
    (hEscape : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ →
      AbsolutelyContinuousOnInterval escape x y)
    (hEscapeBound : ∀ t ∉ centers, Bescape ≤ escape t)
    (hdEscapePlus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → escape t ≤ c₄ →
      n₀ / 2 ≤ deriv escape t)
    (hdEscapeMinus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → escape t ≤ c₄ →
      deriv escape t ≤ -(n₀ / 2))
    (hFplus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fplus x y)
    (hFminus : ∀ x y, x ≤ y → Icc x y ⊆ centersᶜ → AbsolutelyContinuousOnInterval Fminus x y)
    (hBplus : ∀ t ∉ centers, n₀ ≤ n t → c₄ ≤ escape t → |Fplus t| ≤ Bplus)
    (hBminus : ∀ t ∉ centers, n t ≤ -n₀ → c₄ ≤ escape t → |Fminus t| ≤ Bminus)
    (hdFplus : ∀ᵐ t, t ∉ centers → n₀ ≤ n t → c₄ < escape t →
      n₀ / 2 ≤ deriv Fplus t + v t)
    (hdFminus : ∀ᵐ t, t ∉ centers → n t ≤ -n₀ → c₄ < escape t →
      deriv Fminus t + v t ≤ -(n₀ / 2))
    (hkNonneg : ∀ t, 0 ≤ k t) (hkBound : ∀ t, k t ≤ kMax)
    (hkAC : ∀ t, AbsolutelyContinuousOnInterval k 0 t)
    (hkDeriv : ∀ᵐ s, HasDerivAt k ((δ + e s) * v s * k s) s)
    (hv : AEMeasurable v volume) (he : AEMeasurable e volume)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hδ : δ < 1) (hSmall : 0 < kSmall) (hStar : 1 ≤ vStar)
    (hρ : ∀ η > 0, ∃ d > 0, ∀ r ∈ Ico 0 d, ρ r ≤ η)
    (hsmallControl : ∀ I : Set ℝ, IsPreconnected I → (∀ t ∈ I, k t < kSmall) →
      ∃ w, (w = vStar ∨ w = -vStar) ∧
        ∀ᵐ t ∂volume.restrict I, |v t - w| ≤ ρ (k t) ∧ (k t = 0 → v t = w))
    (hκ : ∀ t, AbsolutelyContinuousOnInterval κ 0 t) (hκm : Measurable κ)
    (hκMin : ∀ t, κMin ≤ κ t)
    (hJplus : Measurable Jplus) (hJminus : Measurable Jminus)
    (hR : Measurable R) (hP : Measurable P)
    (hgapPlus : ∀ᵐ s, κ s ≤ K → 0 ≤ Jplus s / R s ∧ Jplus s / R s + |P s| ≤ G)
    (hgapMinus : ∀ᵐ s, κ s ≤ K → 0 ≤ Jminus s / R s ∧ Jminus s / R s + |P s| ≤ G)
    (hG : 0 ≤ G)
    (herrPlus : AEMeasurable errPlus volume) (herrPlusBound : ∀ᵐ s, |errPlus s| ≤ H)
    (herrMinus : AEMeasurable errMinus volume) (herrMinusBound : ∀ᵐ s, |errMinus s| ≤ H)
    (hZ : ∀ t, AbsolutelyContinuousOnInterval Z 0 t) (hZBound : ∀ t, Z t ≤ ZMax)
    (hε : 0 ≤ ε) (hradialError : 0 ≤ radialError) (hA : 0 ≤ A)
    (hrateLoss : 0 ≤ rateLoss) (hmotionLoss : 0 ≤ motionLoss)
    (hcoreLoss : 0 ≤ coreLoss) (hphaseLoss : 0 ≤ phaseLoss) (hradialLoss : 0 ≤ radialLoss)
    (hbudget : max M 1 *
        (2 * A * (4 * (2 * ε + radialError) + √(4 * (2 * ε + radialError))) +
          (rateLoss + motionLoss)) + M * max coreLoss (phaseLoss + radialLoss) < 1 / 2)
    (hregionalPlus : (∃ a, ∀ t ≥ a, t ∉ centers ∧ n₀ ≤ n t) →
      Tendsto k atTop (𝓝 0) →
      (∀ η > 0, ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), |v s - vStar| ≤ η) →
      Tendsto errPlus atTop (𝓝 0) ∧ ∃ T,
      (∀ᵐ s ∂volume.restrict (Ici T), K < κ s → -coreLoss ≤ e s ∧ deriv Z s = 0) ∧
      (∀ᵐ s ∂volume.restrict (Ici T), κ s ≤ K →
        (0 ≤ Jplus s ∧ 0 < R s ∧ P s ≤ ε ∧
          (Jplus s / R s) / 4 - P s - (radialError + errPlus s) ≤ deriv κ s) ∧
        (phaseA s - phaseLoss ≤ phase s ∧ |radial s| ≤ radialLoss ∧
          |e s - (phase s + radial s)| ≤
            A * (Jplus s / R s + √(Jplus s / R s)) + rateLoss + |errPlus s| ∧
          v s * phaseA s = -deriv Z s + drift s ∧
          |drift s| ≤ A * (Jplus s / R s + |P s| + √(Jplus s / R s)) +
            motionLoss + |errPlus s|)))
    (hregionalMinus : (∃ a, ∀ t ≤ a, t ∉ centers ∧ n t ≤ -n₀) →
      Tendsto k atBot (𝓝 0) →
      (∀ η > 0, ∃ T, ∀ᵐ s ∂volume.restrict (Iic T), |v s - (-vStar)| ≤ η) →
      Tendsto errMinus atBot (𝓝 0) ∧ ∃ T,
      (∀ᵐ s ∂volume.restrict (Iic T), K < κ s → -coreLoss ≤ e s ∧ deriv Z s = 0) ∧
      (∀ᵐ s ∂volume.restrict (Iic T), κ s ≤ K →
        (0 ≤ Jminus s ∧ 0 < R s ∧ P s ≤ ε ∧
          (Jminus s / R s) / 4 - P s - (radialError + errMinus s) ≤ -deriv κ s) ∧
        (phaseA s - phaseLoss ≤ phase s ∧ |radial s| ≤ radialLoss ∧
          |e s - (phase s + radial s)| ≤
            A * (Jminus s / R s + √(Jminus s / R s)) + rateLoss + |errMinus s| ∧
          v s * phaseA s = -deriv Z s + drift s ∧
          |drift s| ≤ A * (Jminus s / R s + |P s| + √(Jminus s / R s)) +
            motionLoss + |errMinus s|))) :
    ((n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop) ∧
      ∀ c ≥ 3 / 4, 0 < limsup (fun T ↦ (∫ t in 0..T, (2 * c + e t) * v t) / T) atTop) ∨
    ((n₀ / 2 ≤ liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) ∧
      ∀ c ≥ 3 / 4, 0 < limsup (fun T ↦ (∫ t in 0..(-T), (2 * c + e t) * v t) / T) atTop) := by
  have hStarPos : 0 < vStar := zero_lt_one.trans_le hStar
  rcases oriented_control_liminf_of_center_jumps h₀ hγ hclosed hn hdn hleft hright
    hEscape hEscapeBound hdEscapePlus hdEscapeMinus hFplus hFminus hBplus hBminus hdFplus
    hdFminus hv hvBound with ⟨horient, havg⟩ | ⟨horient, havg⟩
  · have hcontrol : 0 < liminf (timeAverage v) atTop := (half_pos h₀).trans_le havg
    have hbranch (hk : Tendsto k atTop (𝓝 0)) :
        ∃ w, (w = vStar ∨ w = -vStar) ∧
          ∃ T, ∀ᵐ s ∂volume.restrict (Ici T), k s < kSmall → |v s - w| ≤ ρ (k s) := by
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.1 hk).2 kSmall hSmall)
      obtain ⟨w, hw, hdev⟩ := hsmallControl (Ici T) isPreconnected_Ici hT
      exact ⟨w, hw, T, hdev.mono fun _ hs _ ↦ hs.1⟩
    refine Or.inl ⟨havg, fun c hc ↦ ?_⟩
    apply ray_weighted_end_limsup_pos
      (fun t _ ↦ hkNonneg t) (fun t _ ↦ hkBound t) (fun t _ ↦ hkAC t)
      (fun _ _ ↦ ae_restrict_of_ae hkDeriv) hv he hvBound heBound hc hδ hcontrol hSmall hStar
      hρ hbranch (fun t _ ↦ hκ t) hκm (fun t _ ↦ hκMin t) hJplus hR hP hgapPlus hG
      herrPlus herrPlusBound (fun t _ ↦ hZ t) (fun t _ ↦ hZBound t)
      hε hradialError hA hrateLoss hmotionLoss hcoreLoss hphaseLoss hradialLoss hbudget
    intro hk
    obtain ⟨w, hw, htail⟩ := hbranch hk
    have hclose := (ray_zero_positive_branch hSmall hStarPos hk
      (.of_forall hkNonneg) hρ hw htail (fun t _ ↦ intervalIntegrable_of_ae_abs_bound hv hvBound 0 t)
      hcontrol).2.1
    exact hregionalPlus horient hk hclose
  · have hcontrol := (half_pos h₀).trans_le havg
    have hbranch (hk : Tendsto k atBot (𝓝 0)) :
        ∃ w, (w = vStar ∨ w = -vStar) ∧
          ∃ T, ∀ᵐ s ∂volume.restrict (Iic T), k s < kSmall → |v s - w| ≤ ρ (k s) := by
      obtain ⟨T, hT⟩ := eventually_atBot.1 ((tendsto_order.1 hk).2 kSmall hSmall)
      obtain ⟨w, hw, hdev⟩ := hsmallControl (Iic T) isPreconnected_Iic hT
      exact ⟨w, hw, T, hdev.mono fun _ hs _ ↦ hs.1⟩
    refine Or.inr ⟨havg, fun c hc ↦ ?_⟩
    apply backward_ray_weighted_end_limsup_pos
      (fun t _ ↦ hkNonneg t) (fun t _ ↦ hkBound t) (fun t _ ↦ hkAC t)
      (fun _ _ ↦ ae_restrict_of_ae hkDeriv) hv he hvBound heBound hc hδ hcontrol hSmall hStar
      hρ hbranch (fun t _ ↦ hκ t) hκm (fun t _ ↦ hκMin t) hJminus hR hP hgapMinus hG
      herrMinus herrMinusBound (fun t _ ↦ hZ t) (fun t _ ↦ hZBound t)
      hε hradialError hA hrateLoss hmotionLoss hcoreLoss hphaseLoss hradialLoss hbudget
    intro hk
    obtain ⟨w, hw, T, htail⟩ := hbranch hk
    have hrev : ∀ᵐ s ∂volume.restrict (Ici (-T)), k (-s) < kSmall →
        |-v (-s) - (-w)| ≤ ρ (k (-s)) := by
      have h := (ae_Ici_reverse_iff (T := -T)).mpr (by simpa only [neg_neg] using htail)
      simpa only [neg_sub_neg, abs_sub_comm] using h
    have hwrev : -w = vStar ∨ -w = -vStar := by
      rcases hw with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    have havgRev : 0 < liminf (timeAverage (fun s ↦ -v (-s))) atTop := by
      rw [show timeAverage (fun s ↦ -v (-s)) = _ from
        funext (reverse_control_average (v := v))]
      exact hcontrol
    have hpres := measurePreserving_neg.quasiMeasurePreserving
    have hvRev := (hv.comp_quasiMeasurePreserving hpres).neg
    have hboundRev : ∀ᵐ s : ℝ, |-v (-s)| ≤ M := by
      simpa only [abs_neg] using hpres.ae hvBound
    have hcloseRev := (ray_zero_positive_branch hSmall hStarPos
      (hk.comp tendsto_neg_atTop_atBot) (.of_forall fun s ↦ hkNonneg (-s)) hρ hwrev
      ⟨-T, hrev⟩ (fun t _ ↦ intervalIntegrable_of_ae_abs_bound hvRev hboundRev 0 t) havgRev).2.1
    apply hregionalMinus horient hk
    intro η hη
    obtain ⟨U, hU⟩ := hcloseRev η hη
    refine ⟨-U, ae_Ici_reverse_iff.mp ?_⟩
    filter_upwards [hU] with s hs
    have hsign : -v (-s) - vStar = -(v (-s) - (-vStar)) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]
    rwa [hsign, abs_neg] at hs

end NLW
