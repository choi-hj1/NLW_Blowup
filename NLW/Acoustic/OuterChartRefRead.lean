module

public import NLW.Acoustic.OuterChartRefTransfer
public import NLW.Acoustic.OuterChartRefReact
public import NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterChartRefMap
import all NLW.Acoustic.OuterChartRefTransfer
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chart functions read in a cap

Section 6.3, for the proof of (6.9). A function of a chart is read on the lifted slab at a smooth
retraction of the direction to a cap. Its weighted words are bounded by its weighted derivatives on
the chart. Let `J⁻¹` and the slow coordinates divided by the radius `ε J` be at most `κ`. Then the
coefficients of the rotations are bounded with small words of positive order, and those quotients
have words of size `κ`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => ℝ × ((ℝ × ℝ) × Space)
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- A small function is a member of the class with a small factor. -/
theorem OuterChartRefTame.of_small {J lam tau δ η C : ℝ} {M : ℕ} {f : ℝ × E → ℝ} {q : ℝ × E}
    (h : OuterChartRefTame J lam tau 1 M (C * δ) f q) (hC : 0 ≤ C) (hδ : δ ≤ η) (hη : η ≤ 1) :
    OuterChartRefTame J lam tau η M C f q := by
  have h₁ : C * δ ≤ C * η := mul_le_mul_of_nonneg_left hδ hC
  refine ⟨h.smooth, h.value.trans (h₁.trans (mul_le_of_le_one_right hC hη)), fun w hw₀ hw ↦ ?_⟩
  exact ((h.word w hw₀ hw).trans_eq (mul_one _)).trans h₁

/-- A member of the class at a point of a cap gives one read at the retraction. The constant depends
on the retraction and on the order only. -/
theorem exists_outerChartRefTame_retract {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (M : ℕ) : ∃ K ≥ (1 : ℝ), ∀ {J lam tau η C : ℝ} {f : Phys → ℝ}
      {t : ℝ} {θ : ℝ × ℝ} {y : UnitSphere}, 1 ≤ J → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → 0 ≤ η →
      ContDiff ℝ ∞ f → OuterChartRefTame J lam tau η M C f (t, (θ, (ρ (y : Space) : Space))) →
      OuterChartRefTame J lam tau η M (K * C) (fun z ↦ f (outerSlowRetract ρ z)) (t, (θ, (y : Space))) := by
  obtain ⟨K, hK, h⟩ := exists_outerSlowWord_retract hρ M
  refine ⟨K, hK, ?_⟩
  intro J lam tau η C f t θ y hJ hl hl₁ ht ht₁ hη hf H
  have hC := H.nonneg
  have hr : ContDiff ℝ ∞ (fun z ↦ f (outerSlowRetract ρ z)) := hf.comp (contDiff_outerSlowRetract hρ)
  refine ⟨Eventually.of_forall fun z ↦ hr.contDiffAt, H.value.trans (le_mul_of_one_le_left hC hK), ?_⟩
  let c := f (t, (θ, (ρ (y : Space) : Space)))
  have hword {u : ℝ × E → ℝ} (hu : ContDiff ℝ ∞ u) {w : List MixedLetter} (hw : w ≠ []) (q : ℝ × E) :
      dampingAmbientWord J (fun z ↦ -c + u z • (1 : ℝ)) w q = dampingAmbientWord J u w q := by
    rw [outerSlowWord_affine (Eventually.of_forall fun z ↦ hu.contDiffAt), ite_eq_right hw, zero_add,
      smul_eq_mul, mul_one]
  have h₁ := h (a := C * η) hJ hl hl₁ ht ht₁ (F := fun z ↦ -c + f z • (1 : ℝ))
    (contDiff_const.add (hf.smul contDiff_const)) t θ y fun w hw ↦ ?_
  · intro w hw₀ hw
    have h₂ := h₁ w hw
    rw [hword (u := fun z ↦ f (outerSlowRetract ρ z)) hr (List.ne_nil_of_length_pos hw₀)] at h₂
    rw [mul_assoc]
    exact h₂
  · rcases eq_or_ne w [] with rfl | hw₀
    · have h₂ : -c + f (outerSlowRetract ρ (t, (θ, (y : Space)))) • (1 : ℝ) = 0 := by
        rw [smul_eq_mul, mul_one]
        exact neg_add_cancel c
      change _ * |-c + f (outerSlowRetract ρ (t, (θ, (y : Space)))) • (1 : ℝ)| ≤ _
      rw [h₂, abs_zero, mul_zero]
      exact mul_nonneg hC hη
    · rw [hword hf hw₀]
      exact H.word w (List.length_pos_iff.mpr hw₀) hw

/-- A linear function of the direction, of norm at most one. -/
theorem outerChartRef_linear_tame {J lam tau η C : ℝ} {M : ℕ} (hJ : 1 ≤ J) (hl : 0 < lam) (hl₁ : lam ≤ 1)
    (ht : 0 < tau) (ht₁ : tau ≤ 1) {T : Space →L[ℝ] ℝ} (hT : ‖T‖ ≤ 1) {z : Phys} (hz : ‖z.2.2‖ ≤ 1)
    (hv : |T z.2.2| ≤ C) (hη : J⁻¹ ≤ C * η) :
    OuterChartRefTame J lam tau η M C (fun z : Phys ↦ T z.2.2) z := by
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨Eventually.of_forall fun z ↦ (T.contDiff.comp contDiff_snd.snd).contDiffAt, hv, fun w hw₀ _ ↦ ?_⟩
  have h₁ := outerChartRef_linear_word hJ T w z
  rw [ite_eq_right (List.ne_nil_of_length_pos hw₀)] at h₁
  have hTz : ‖T‖ * ‖z.2.2‖ ≤ 1 := (mul_le_mul hT hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine (mul_le_of_le_one_left (abs_nonneg _) (mixedWordWeight_le_one hl ht hl₁ ht₁ w)).trans (h₁.trans ?_)
  exact (mul_le_of_le_one_right (inv_pos.mpr hJ₀).le hTz).trans hη

/-- The building blocks of the scalars over a chart, read in a cap: functions of the chart, the
coefficients of the rotations and the slow coordinates divided by the radius. -/
theorem exists_outerChartRef_read {ρ : Space → UnitSphere} (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space)))
    (M : ℕ) (C : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {ε J lam tau κ : ℝ} {e : Fin 2 → Space} {F : OuterFrame} {t : ℝ}
      {θ : ℝ × ℝ} {y : UnitSphere}, ε ≠ 0 → 1 ≤ J → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → (∀ v, ‖e v‖ ≤ 1) →
      (∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) → J⁻¹ ≤ κ → (∀ v, |⟪e v, (ρ (y : Space) : Space)⟫_ℝ| ≤ κ) →
      (∀ {f : OuterChartPoint → ℝ} {B η : ℝ}, 0 ≤ η →
        OuterChartRefGain lam tau η M B f (outerChartRefMap ε (ε * J) e F (t, (θ, (ρ (y : Space) : Space)))) →
        OuterChartRefTame J lam tau η M (K * B)
          (fun z ↦ f (outerChartRefMap ε (ε * J) e F (outerSlowRetract ρ z))) (t, (θ, (y : Space)))) ∧
      (∀ {η : ℝ}, κ ≤ η → ∀ j v, OuterChartRefTame J lam tau η M K
        (fun z ↦ outerChartRefCoef e j v (outerSlowRetract ρ z).2.2) (t, (θ, (y : Space)))) ∧
      ∀ v, OuterChartRefTame J lam tau 1 M (K * κ)
        (fun z ↦ ⟪e v, (outerSlowRetract ρ z).2.2⟫_ℝ) (t, (θ, (y : Space))) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_outerChartRefTame_map M C
  obtain ⟨K₂, hK₂, h₂⟩ := exists_outerChartRefTame_retract hρ M
  refine ⟨K₂ * K₁, one_le_mul_of_one_le_of_one_le hK₂ hK₁, ?_⟩
  intro ε J lam tau κ e F t θ y hε hJ hl hl₁ ht ht₁ he hF hκ hX
  have hK₂₀ := zero_le_one.trans hK₂
  have hy : ‖(ρ (y : Space) : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ (y : Space)).2
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hκ₀ : 0 ≤ κ := (inv_pos.mpr hJ₀).le.trans hκ
  have hKK : K₂ ≤ K₂ * K₁ := le_mul_of_one_le_right hK₂₀ hK₁
  refine ⟨fun {f B η} hη H ↦ ?_, fun {η} hη j v ↦ ?_, fun v ↦ ?_⟩
  · have h₃ := (h₁ (F := F) (e := e) (z := (t, (θ, (ρ (y : Space) : Space)))) hε hJ hl hl₁ ht ht₁ he hF
      hy.le).2 hη H
    refine (h₂ hJ hl hl₁ ht ht₁ hη (H.smooth.comp (outerChartRefMap ε (ε * J) e F).contDiff) h₃).mono hη
      (le_of_eq ?_)
    ring
  · have hη₀ : 0 ≤ η := hκ₀.trans hη
    let T : Space →L[ℝ] ℝ := (innerSL ℝ (e v)).comp (rotCLM j)
    have hT : ‖T‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have k₁ : ‖rotCLM j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul, rotCLM_apply]
        exact norm_rotation_le j x
      rw [innerSL_apply_norm]
      exact (mul_le_mul (he v) k₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h₃ := outerChartRef_linear_tame (M := M) (η := η) (C := 1) hJ hl hl₁ ht ht₁ hT
      (z := (t, (θ, (ρ (y : Space) : Space)))) hy.le
        ((T.le_opNorm _).trans ((mul_le_mul hT hy.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
          (by rw [one_mul]; exact hκ.trans hη)
    refine (h₂ hJ hl hl₁ ht ht₁ hη₀ (T.contDiff.comp contDiff_snd.snd) h₃).mono hη₀ ?_
    rw [mul_one]
    exact hKK
  · let T : Space →L[ℝ] ℝ := innerSL ℝ (e v)
    have hT : ‖T‖ ≤ 1 := by
      rw [innerSL_apply_norm]
      exact he v
    have h₃ := outerChartRef_linear_tame (M := M) (η := 1) (C := κ) hJ hl hl₁ ht ht₁ hT
      (z := (t, (θ, (ρ (y : Space) : Space)))) hy.le (hX v) (by rwa [mul_one])
    exact (h₂ hJ hl hl₁ ht ht₁ zero_le_one (T.contDiff.comp contDiff_snd.snd) h₃).mono zero_le_one
      (mul_le_mul_of_nonneg_right hKK hκ₀)

end NLW
