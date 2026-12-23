module

public import NLW.Acoustic.OuterChartRefModel
public import NLW.Acoustic.OuterExactFootWords
import all NLW.Acoustic.OuterChartRefModel
import all NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.OuterChartRefRead
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterDampingPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The size of the metric error of a chart potential

The residual `F` in the proof of Corollary 6.4. At fixed height the words of the metric error
through the order `M` are at most a constant times `ε⁻² κ B`. Here `B` bounds the derivatives of the
potential through the order `M + 2`, and `κ` the reciprocal of `J` and the slow coordinates divided
by the radius `ε J`. This is used for the residual of chart solutions in
`exists_outerChartRef_forcing`. -/

public section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

private theorem weight_one (u : List (Option BootLetter)) : outerChartRefWeight 1 1 u = 1 := by
  induction u with
  | nil => rfl
  | cons j u ih => cases j <;> simp only [outerChartRefWeight, ih, one_mul]

private theorem weight_ge {lam tau μ : ℝ} (hμ : 0 < μ) (hl : μ ≤ lam) (ht : μ ≤ tau)
    (u : List (Option BootLetter)) : μ ^ u.length ≤ outerChartRefWeight lam tau u := by
  induction u with
  | nil => exact le_rfl
  | cons j u ih =>
    have h₁ : 0 ≤ μ ^ u.length := (pow_pos hμ _).le
    cases j <;> rw [List.length_cons, pow_succ', outerChartRefWeight]
    · exact mul_le_mul ht ih h₁ (hμ.le.trans ht)
    · exact mul_le_mul hl ih h₁ (hμ.le.trans hl)

/-- Bounds without weights from weighted ones. -/
theorem OuterChartRefGain.unweighted {lam tau μ C : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ} {ζ : OuterChartPoint}
    (h : OuterChartRefGain lam tau 1 M C f ζ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hl : μ ≤ lam) (ht : μ ≤ tau) :
    OuterChartRefBounded 1 1 M (C * (μ ^ M)⁻¹) f ζ := by
  have hC := h.nonneg
  have hp : 0 < μ ^ M := pow_pos hμ M
  have h₁ : 1 ≤ (μ ^ M)⁻¹ := (one_le_inv₀ hp).mpr (pow_le_one₀ hμ.le hμ₁)
  refine ⟨h.smooth, fun u hu ↦ ?_⟩
  rw [weight_one, one_mul]
  rcases Nat.eq_zero_or_pos u.length with h₀ | h₀
  · obtain rfl := List.length_eq_zero_iff.mp h₀
    exact h.value.trans (le_mul_of_one_le_right hC h₁)
  · have h₂ := h.word u h₀ hu
    rw [mul_one] at h₂
    have h₃ : μ ^ M ≤ outerChartRefWeight lam tau u :=
      (pow_le_pow_of_le_one hμ.le hμ₁ hu).trans (weight_ge hμ hl ht u)
    rw [← div_eq_mul_inv, le_div_iff₀' hp]
    exact (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans h₂

/-- The metric error at a point of the sphere at fixed height, when the derivatives of the potential
are at most `B` there and the slow coordinates divided by the radius at most `κ`. -/
theorem exists_outerChartRefMetric_le (M : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ K ≥ (0 : ℝ), ∀ {ε J κ B : ℝ} {Ω : Angles}
    {e : Fin 2 → Space} {F : OuterFrame} {g : OuterChartPoint → ℝ} {x : Phys}, OuterChartRefSetting ε J Ω e F →
    (∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) → ‖x.2.2‖ = 1 → J⁻¹ ≤ κ → κ ≤ 1 → (∀ v, |⟪e v, x.2.2⟫_ℝ| ≤ κ) →
    OuterChartRefBounded 1 1 (M + 2) B g (outerChartRefMap ε (ε * J) e F x) →
    OuterChartRefTame J 1 1 1 M (K * (ε⁻¹ ^ 2 * (κ * B))) (outerChartRefMetric ε J e F g) x := by
  obtain ⟨K, hK, hmap⟩ := exists_outerChartRefTame_map M C
  have hK₀ := zero_le_one.trans hK
  let k : ℝ := 2 ^ M
  have hk : 0 ≤ k := by positivity
  let c₁ := K * (4 * C)
  let c₂ := K * (4 * (C * (4 * C)))
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨2 * (k * (2 * (k * c₂))) + 2 * (2 * (k * c₁)), by positivity, ?_⟩
  intro ε J κ B Ω e F g x S hF hx hJκ hκ₁ hX Hg
  have hε := S.eps_pos
  have hB := Hg.nonneg
  have hκ₀ : 0 ≤ κ := (abs_nonneg _).trans (hX 0)
  have hJp : 0 ≤ J⁻¹ := (inv_pos.mpr (zero_lt_one.trans_le S.one_le)).le
  have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.one_le
  have hone : (0 : ℝ) ≤ 1 := zero_le_one
  have he (v : Fin 2) : ‖e v‖ ≤ 1 := by
    have h₁ := S.frame v v
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₁
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₁.le
  have hm {f : OuterChartPoint → ℝ} {D : ℝ} (h : OuterChartRefBounded 1 1 M D f
      (outerChartRefMap ε (ε * J) e F x)) : OuterChartRefTame J 1 1 1 M (K * D)
        (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) x :=
    (hmap (F := F) (e := e) (z := x) hε.ne' S.one_le one_pos le_rfl one_pos le_rfl he hF hx.le).1 h
  have hd (v : Fin 2) : OuterChartRefBounded 1 1 (M + 1) (4 * (C * B)) (outerDir (F.Y ε v) g)
      (outerChartRefMap ε (ε * J) e F x) := by
    have h₁ := Hg.dir one_pos one_pos (hF v)
    simpa only [one_mul] using h₁
  have hd₂ (u v : Fin 2) : OuterChartRefBounded 1 1 M (4 * (C * (4 * (C * B)))) (outerDir (F.Y ε u)
      (outerDir (F.Y ε v) g)) (outerChartRefMap ε (ε * J) e F x) := by
    have h₁ := (hd v).dir one_pos one_pos (hF u)
    simpa only [one_mul] using h₁
  have bX (v : Fin 2) : OuterChartRefTame J 1 1 1 M κ (fun x : Phys ↦ ⟪e v, x.2.2⟫_ℝ) x :=
    outerChartRef_linear_tame (T := innerSL ℝ (e v)) S.one_le one_pos le_rfl one_pos le_rfl
      (by rw [innerSL_apply_norm]; exact he v) hx.le (hX v) (by rwa [mul_one])
  have slow {f : Fin 2 → Phys → ℝ} {c : ℝ} (hf : ∀ v, OuterChartRefTame J 1 1 1 M c (f v) x) :
      OuterChartRefTame J 1 1 1 M (2 * (k * (κ * c))) (fun x ↦ ∑ v, ⟪e v, x.2.2⟫_ℝ * f v x) x := by
    have h₁ := OuterChartRefTame.sum Finset.univ hone one_pos one_pos fun (v : Fin 2) _ ↦
      (bX v).mul (hf v) one_pos one_pos hone le_rfl
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    exact h₁.mono hone (le_of_eq (by push_cast; rfl))
  have l₁ := slow fun v ↦ (slow fun u ↦ hm (hd₂ u v))
  have l₂ := (slow fun v ↦ (hm ((hd v).lower (Nat.le_succ M)))).const_mul (2 * J⁻¹)
  refine ((l₁.add l₂ one_pos one_pos).const_mul (-(ε⁻¹ ^ 2 / 2))).mono hone ?_
  rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have e₁ : 2 * (k * (κ * (2 * (k * (κ * (K * (4 * (C * (4 * (C * B)))))))))) ≤
      2 * (k * (2 * (k * c₂))) * (κ * B) := by
    have h₁ : κ * κ ≤ κ := mul_le_of_le_one_left hκ₀ hκ₁
    calc _ = 2 * (k * (2 * (k * c₂))) * (κ * κ * B) := by
          simp only [c₂]
          ring
      _ ≤ _ := by gcongr
  have e₂ : 2 * J⁻¹ * (2 * (k * (κ * (K * (4 * (C * B)))))) ≤ 2 * (2 * (k * c₁)) * (κ * B) := by
    calc _ ≤ 2 * 1 * (2 * (k * (κ * (K * (4 * (C * B)))))) := by gcongr
      _ = _ := by
        simp only [c₁]
        ring
  calc _ ≤ ε⁻¹ ^ 2 / 2 * (2 * (k * (2 * (k * c₂))) * (κ * B) + 2 * (2 * (k * c₁)) * (κ * B)) :=
        mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) (by positivity)
    _ ≤ _ := by
      have : 0 ≤ ε⁻¹ ^ 2 / 2 * (2 * (k * (2 * (k * c₂))) * (κ * B) + 2 * (2 * (k * c₁)) * (κ * B)) := by positivity
      linarith only [this]

end NLW
