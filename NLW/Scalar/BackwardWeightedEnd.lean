module

public import NLW.Scalar.WeightedEnd
import NLW.Scalar.ReverseEnd
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Weighted action on a backward ray end

The geometric estimates are stated in the original time parameter. Reflection
turns the backward radial speed into a forward derivative and preserves the
loss budget in the weighted action estimate.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem measurePreserving_neg_real :
    MeasurePreserving (fun s : ℝ ↦ -s) volume volume := by
  refine ⟨continuous_neg.measurable, ?_⟩
  simpa using Real.map_volume_mul_left (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))

/-- Reflection transports an almost-everywhere condition on a left ray
to the corresponding right ray. -/
theorem ae_Ici_reverse_iff {T : ℝ} {p : ℝ → Prop} :
    (∀ᵐ s ∂volume.restrict (Ici T), p (-s)) ↔
      ∀ᵐ s ∂volume.restrict (Iic (-T)), p s := by
  have hpre : (fun s : ℝ ↦ -s) ⁻¹' Iic (-T) = Ici T := by
    ext s
    change -s ≤ -T ↔ T ≤ s
    exact neg_le_neg_iff
  have hneg := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap := hneg.restrict_map (volume : Measure ℝ) (Iic (-T))
  change (Measure.map (fun s : ℝ ↦ -s) volume).restrict (Iic (-T)) =
    Measure.map (fun s : ℝ ↦ -s) (volume.restrict ((fun s : ℝ ↦ -s) ⁻¹' Iic (-T))) at hmap
  rw [measurePreserving_neg_real.map_eq, hpre] at hmap
  rw [hmap]
  exact hneg.ae_map_iff.symm

/-- A positive lower signed control average on a backward end gives positive
upper weighted action growth, including when the magnitude tends to zero.
Here `J` is the gap for the backward direction, expressed along the original
path (for example, `(1 + n) / α` for the original normalized momentum `n`).
The outer radial estimate uses the backward speed `-deriv κ`, and the chain
rule uses the original control and original derivatives. -/
theorem backward_ray_weighted_end_limsup_pos
    {k v e κ J R P err Z phase phaseA radial drift ρ : ℝ → ℝ}
    {K kMax kSmall vStar c δ M D G H κMin ε radialError A rateLoss motionLoss
      coreLoss phaseLoss radialLoss ZMax : ℝ}
    (hkNonneg : ∀ t ≤ 0, 0 ≤ k t) (hkBound : ∀ t ≤ 0, k t ≤ kMax)
    (hkAC : ∀ t ≤ 0, AbsolutelyContinuousOnInterval k 0 t)
    (hkDeriv : ∀ t ≤ 0, ∀ᵐ s ∂volume.restrict (uIcc 0 t),
      HasDerivAt k ((δ + e s) * v s * k s) s)
    (hv : AEMeasurable v volume) (he : AEMeasurable e volume)
    (hvBound : ∀ᵐ s, |v s| ≤ M) (heBound : ∀ᵐ s, |e s| ≤ D)
    (hc : 3 / 4 ≤ c) (hδ : δ < 1)
    (hcontrol : 0 < liminf (fun T ↦ (∫ s in 0..(-T), v s) / T) atTop)
    (hSmall : 0 < kSmall) (hStar : 1 ≤ vStar)
    (hρ : ∀ η > 0, ∃ d > 0, ∀ r ∈ Ico 0 d, ρ r ≤ η)
    (hbranch : Tendsto k atBot (𝓝 0) → ∃ w, (w = vStar ∨ w = -vStar) ∧
      ∃ T, ∀ᵐ s ∂volume.restrict (Iic T), k s < kSmall → |v s - w| ≤ ρ (k s))
    (hκ : ∀ t ≤ 0, AbsolutelyContinuousOnInterval κ 0 t) (hκm : Measurable κ)
    (hκMin : ∀ t ≤ 0, κMin ≤ κ t)
    (hJ : Measurable J) (hR : Measurable R) (hP : Measurable P)
    (hgapBound : ∀ᵐ s, κ s ≤ K → 0 ≤ J s / R s ∧ J s / R s + |P s| ≤ G)
    (hG : 0 ≤ G)
    (herr : AEMeasurable err volume) (herrBound : ∀ᵐ s, |err s| ≤ H)
    (hZ : ∀ t ≤ 0, AbsolutelyContinuousOnInterval Z 0 t) (hZBound : ∀ t ≤ 0, Z t ≤ ZMax)
    (hε : 0 ≤ ε) (hradialError : 0 ≤ radialError) (hA : 0 ≤ A)
    (hrateLoss : 0 ≤ rateLoss) (hmotionLoss : 0 ≤ motionLoss)
    (hcoreLoss : 0 ≤ coreLoss) (hphaseLoss : 0 ≤ phaseLoss) (hradialLoss : 0 ≤ radialLoss)
    (hbudget : max M 1 *
        (2 * A * (4 * (2 * ε + radialError) + √(4 * (2 * ε + radialError))) +
          (rateLoss + motionLoss)) + M * max coreLoss (phaseLoss + radialLoss) < 1 / 2)
    (hregional : Tendsto k atBot (𝓝 0) → Tendsto err atBot (𝓝 0) ∧ ∃ T,
      (∀ᵐ s ∂volume.restrict (Iic T), K < κ s → -coreLoss ≤ e s ∧ deriv Z s = 0) ∧
      (∀ᵐ s ∂volume.restrict (Iic T), κ s ≤ K →
        (0 ≤ J s ∧ 0 < R s ∧ P s ≤ ε ∧
          (J s / R s) / 4 - P s - (radialError + err s) ≤ -deriv κ s) ∧
        (phaseA s - phaseLoss ≤ phase s ∧ |radial s| ≤ radialLoss ∧
          |e s - (phase s + radial s)| ≤ A * (J s / R s + √(J s / R s)) + rateLoss + |err s| ∧
          v s * phaseA s = -deriv Z s + drift s ∧
          |drift s| ≤ A * (J s / R s + |P s| + √(J s / R s)) + motionLoss + |err s|))) :
    0 < limsup (fun T ↦ (∫ s in 0..(-T), (2 * c + e s) * v s) / T) atTop := by
  have hlimit (hk : Tendsto (fun s : ℝ ↦ k (-s)) atTop (𝓝 0)) :
      Tendsto k atBot (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using hk.comp tendsto_neg_atBot_atTop
  have hAC {f : ℝ → ℝ} (hf : ∀ t ≤ 0, AbsolutelyContinuousOnInterval f 0 t)
      (t : ℝ) (ht : 0 ≤ t) : AbsolutelyContinuousOnInterval (fun s ↦ f (-s)) 0 t :=
    absolutelyContinuousOnInterval_reverse
      (by simpa only [neg_zero] using hf (-t) (neg_nonpos.mpr ht))
  have hDeriv (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ s ∂volume.restrict (uIcc 0 t),
      HasDerivAt (fun r ↦ k (-r)) ((δ + e (-s)) * (-v (-s)) * k (-s)) s :=
    ae_hasDerivAt_ray_reverse
      (by simpa only [neg_zero] using hkDeriv (-t) (neg_nonpos.mpr ht))
  have hq := measurePreserving_neg_real.quasiMeasurePreserving
  have havg : 0 < liminf (timeAverage (fun s ↦ -v (-s))) atTop := by
    rw [show timeAverage (fun s ↦ -v (-s)) = _ from
      funext (reverse_control_average (v := v))]
    exact hcontrol
  have h := ray_weighted_end_limsup_pos
    (k := fun s ↦ k (-s)) (v := fun s ↦ -v (-s)) (e := fun s ↦ e (-s))
    (κ := fun s ↦ κ (-s)) (J := fun s ↦ J (-s)) (R := fun s ↦ R (-s))
    (P := fun s ↦ P (-s)) (err := fun s ↦ err (-s)) (Z := fun s ↦ Z (-s))
    (phase := fun s ↦ phase (-s)) (phaseA := fun s ↦ phaseA (-s))
    (radial := fun s ↦ radial (-s)) (drift := fun s ↦ -drift (-s))
    (fun t ht ↦ hkNonneg (-t) (neg_nonpos.mpr ht))
    (fun t ht ↦ hkBound (-t) (neg_nonpos.mpr ht))
    (hAC hkAC) hDeriv (hv.comp_quasiMeasurePreserving hq).neg
    (he.comp_quasiMeasurePreserving hq) (by simpa only [abs_neg] using hq.ae hvBound)
    (hq.ae heBound) hc hδ havg hSmall hStar hρ
    (by
      intro hk
      obtain ⟨w, hw, T, hT⟩ := hbranch (hlimit hk)
      refine ⟨-w, ?_, -T, ?_⟩
      · rcases hw with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)
      · have htail := (ae_Ici_reverse_iff (T := -T)).mpr
          (by simpa only [neg_neg] using hT)
        filter_upwards [htail] with s hs
        intro hsmall
        rw [show -v (-s) - -w = -(v (-s) - w) by
          simp only [sub_eq_add_neg, neg_add, neg_neg], abs_neg]
        exact hs hsmall)
    (hAC hκ) (hκm.comp continuous_neg.measurable)
    (fun t ht ↦ hκMin (-t) (neg_nonpos.mpr ht))
    (hJ.comp continuous_neg.measurable) (hR.comp continuous_neg.measurable)
    (hP.comp continuous_neg.measurable) (hq.ae hgapBound) hG
    (herr.comp_quasiMeasurePreserving hq) (hq.ae herrBound)
    (hAC hZ) (fun t ht ↦ hZBound (-t) (neg_nonpos.mpr ht)) hε hradialError hA
    hrateLoss hmotionLoss hcoreLoss hphaseLoss hradialLoss hbudget
    (by
      intro hk
      obtain ⟨hErr, T, hcore, houter⟩ := hregional (hlimit hk)
      refine ⟨hErr.comp tendsto_neg_atTop_atBot, -T, ?_, ?_⟩
      · have htail := (ae_Ici_reverse_iff (T := -T)).mpr
          (by simpa only [neg_neg] using hcore)
        simpa only [deriv_comp_neg, neg_eq_zero] using htail
      · have htail := (ae_Ici_reverse_iff (T := -T)).mpr
          (by simpa only [neg_neg] using houter)
        filter_upwards [htail] with s hs
        intro hsκ
        obtain ⟨hmotion, hp, hr, hrate, hchain, hdrift⟩ := hs hsκ
        refine ⟨?_, hp, hr, hrate, ?_, ?_⟩
        · simpa only [deriv_comp_neg] using hmotion
        · simpa only [deriv_comp_neg, neg_neg, neg_add, neg_mul] using
            congrArg (fun x : ℝ ↦ -x) hchain
        · simpa only [abs_neg] using hdrift)
  rw [← show timeAverage (fun s ↦ (2 * c + e (-s)) * (-v (-s))) = _ from
    funext (reverse_weighted_average (c := c) (e := e) (v := v))]
  exact h

end NLW
