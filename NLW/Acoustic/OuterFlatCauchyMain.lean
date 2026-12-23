module

public import NLW.Acoustic.OuterFlatCauchyExists
public import NLW.Acoustic.OuterFlatCauchyStart

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing solution from Cauchy data

Section 4.4, Proposition 4.6: smooth periodic Cauchy data at `s₀ = ε² R₀` for the difference system
(4.19) give a solution up to `s = 3 / 2` on the shrinking disks, with the bounds (4.23), under the
profile bounds and a size bound for the velocity data. The only hypothesis about solutions is that
short-time solutions with these data satisfy the initial bounds (4.24); these include derivatives in
`s`, which are determined by the equations and by the data.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The logarithm of the initial radius is small compared with this radius. -/
theorem layerLog_le_two_sqrt {R₀ : ℝ} (hR : 1 ≤ R₀) : ChartSystem.layerLog R₀ ≤ 2 * √R₀ := by
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have h₁ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR₀)
  rw [Real.log_sqrt hR₀.le] at h₁
  unfold ChartSystem.layerLog
  linarith only [h₁]

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- Data of size `ε² log R₀` satisfy the conditions for local existence when `R₀`
is large and `ε` is small. -/
theorem exists_cauchyData {n : ℕ} (h : OuterProfileBounds n ε Ω O F) {C c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ i, ε i ^ 2 * R₀ ≤ 3 / 2 → ∀ {r : ℝ} {o : ℝ × ℝ},
      (∀ x ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀),
        (ε i ^ 2 * R₀, outerChartSection x) ∈ Ω i) → (O i).Periodic →
      ∀ {w₀ : InwardTraceParameters → ℝ} {p₀ : Fin 2 → InwardTraceParameters → ℝ},
      ContDiff ℝ ∞ w₀ → (OuterChartPeriodic fun z ↦ w₀ z.2) → (∀ v, ContDiff ℝ ∞ (p₀ v)) →
      (∀ v, OuterChartPeriodic fun z ↦ p₀ v z.2) →
      (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
        |w₀ Y| ≤ c₀ * (ε i ^ 2 * ChartSystem.layerLog R₀)) →
      IsOuterCauchyData (O i) (F i) (ε i) R₀ r o w₀ p₀ := by
  obtain ⟨D, hD, hd⟩ := h.bounded_a₁.bound
  refine ⟨max 1 (max (4 * D) ((24 * c₀) ^ 2)), le_max_left _ _, ?_⟩
  intro R₀ hR i hs r o hΩ hp w₀ p₀ hw hwp hpw hpp hb
  have hR₁ : 1 ≤ R₀ := (le_max_left _ _).trans hR
  have hR₂ : 4 * D ≤ R₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR₃ : (24 * c₀) ^ 2 ≤ R₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR₁
  have hε := (h.small i).1
  have hε2 : 0 < ε i ^ 2 := pow_pos hε 2
  have hlog : 12 * (c₀ * ChartSystem.layerLog R₀) ≤ R₀ := by
    have h₁ : 24 * c₀ ≤ √R₀ := Real.le_sqrt_of_sq_le hR₃
    have h₂ := mul_le_mul_of_nonneg_left (layerLog_le_two_sqrt hR₁) hc₀
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg R₀)
    rw [Real.mul_self_sqrt hR₀.le] at h₃
    linarith only [h₂, h₃]
  have hsize (Y : InwardTraceParameters) (hY : bootRadius o Y.1 < r) :
      |w₀ Y| ≤ ε i ^ 2 * R₀ / 12 := by
    refine (hb Y hY).trans ?_
    have := mul_le_mul_of_nonneg_left hlog hε2.le
    linarith only [this]
  refine ⟨hw, hwp, hpw, hpp, fun Y hY ↦ (hsize Y hY).trans (by linarith only [hs]), fun Y hY ↦ ?_⟩
  have hx : outerChartCover Y ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀) := by
    refine cover_mem_slab ?_
    change bootRadius o Y.1 < r - outgoingReach C (ε i) R₀ (ε i ^ 2 * R₀)
    rwa [outgoingReach_initial, sub_zero]
  have hz := hΩ _ hx
  have e₁ : (O i).a₁ (F i) (ε i) (ε i ^ 2 * R₀, outerChartSection (outerChartCover Y)) =
      (O i).a₁ (F i) (ε i) (ε i ^ 2 * R₀, Y) := outerChartField_cover hp.a₁ _ Y
  have e₂ : (O i).speed (F i) (ε i) (ε i ^ 2 * R₀, outerChartSection (outerChartCover Y)) =
      (O i).speed (F i) (ε i) (ε i ^ 2 * R₀, Y) := outerChartField_cover hp.speed _ Y
  have h₁ := hd i _ hz
  have h₂ := (h.speed i _ hz).1
  rw [e₁] at h₁
  rw [e₂] at h₂
  have h₃ := hsize Y hY
  change 1 / 2 * (ε i ^ 2 * R₀) ≤ ε i ^ 2 * R₀ + ε i ^ 2 * (O i).a₁ (F i) (ε i) (ε i ^ 2 * R₀, Y) -
    w₀ Y * (((O i).speed (F i) (ε i) (ε i ^ 2 * R₀, Y))⁻¹ *
      ((O i).speed (F i) (ε i) (ε i ^ 2 * R₀, Y) + w₀ Y)⁻¹)
  set U := (O i).speed (F i) (ε i) (ε i ^ 2 * R₀, Y)
  set a := (O i).a₁ (F i) (ε i) (ε i ^ 2 * R₀, Y)
  have h₄ : -(ε i ^ 2 * R₀ / 4) ≤ ε i ^ 2 * a := by
    have k₁ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hε2.le
    have k₂ := mul_le_mul_of_nonneg_left hR₂ hε2.le
    linarith only [k₁, k₂]
  have h₅ : |w₀ Y * (U⁻¹ * (U + w₀ Y)⁻¹)| ≤ ε i ^ 2 * R₀ / 4 := by
    have k₀ : |w₀ Y| ≤ 1 / 8 := h₃.trans (by linarith only [hs])
    have k₁ : 5 / 8 ≤ U + w₀ Y := by linarith only [(abs_le.mp k₀).1, h₂]
    have k₂ : |U⁻¹| ≤ 4 / 3 := by
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) h₂))]
      exact (inv_anti₀ (by norm_num) h₂).trans_eq (by norm_num)
    have k₃ : |(U + w₀ Y)⁻¹| ≤ 8 / 5 := by
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num) k₁))]
      exact (inv_anti₀ (by norm_num) k₁).trans_eq (by norm_num)
    rw [abs_mul, abs_mul]
    have k₄ := mul_le_mul k₂ k₃ (abs_nonneg _) (by norm_num)
    have k₅ := mul_le_mul h₃ k₄ (by positivity) (by positivity)
    refine k₅.trans ?_
    have : 0 < ε i ^ 2 * R₀ := by positivity
    linarith only [this]
  linarith only [h₄, (abs_le.mp h₅).2]

/-- Section 4.4, Proposition 4.6, existence from Cauchy data. The data are smooth and periodic, and
`w₁` has the size of (4.24) on the initial disk. The hypothesis `hinit` says that solutions with
these data and `|w₁| ≤ 1 / 2` on any short interval satisfy the initial bounds (4.24), including the
derivatives in `s` at `s₀`. Then there is a smooth periodic solution up to `s = 3 / 2` with these
data and with the bounds (4.23), on the shrinking disks of initial radius `r - 2`. No existence or
continuation property is assumed. The order of the constants is `Q`, `R₀`, `c₁`, `ε`. -/
theorem exists_solution_of_cauchy {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 22 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {r : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ r →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      ∀ {w₀ : InwardTraceParameters → ℝ} {p₀ : Fin 2 → InwardTraceParameters → ℝ},
      ContDiff ℝ ∞ w₀ → (OuterChartPeriodic fun z ↦ w₀ z.2) → (∀ v, ContDiff ℝ ∞ (p₀ v)) →
      (∀ v, OuterChartPeriodic fun z ↦ p₀ v z.2) →
      (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
        |w₀ Y| ≤ c₀ * (ε i ^ 2 * ChartSystem.layerLog R₀)) →
      (∀ {s : ℝ} {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ},
        ε i ^ 2 * R₀ < s → s ≤ 3 / 2 → ContDiff ℝ ∞ w → OuterChartPeriodic w →
        (∀ v, ContDiff ℝ ∞ (p v)) → (∀ v, OuterChartPeriodic (p v)) →
        (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) →
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r - 1 →
          w (ε i ^ 2 * R₀, Y) = w₀ Y ∧ ∀ v, p v (ε i ^ 2 * R₀, Y) = p₀ v Y) →
        (∀ z ∈ outerChartRegion C (ε i) R₀ (r - 1) o s, |w z| ≤ 1 / 2) →
        ((O i).system (F i) (ε i) w p).Solves (ε i) (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j)
          (outerChartRegion C (ε i) R₀ (r - 1) o s) →
        ((O i).jetSystem (F i) (ε i) J w p).IsInitialPointwise (ε i) C R₀ (r - 1) o j c₀ c₁) →
      ∃ w p, IsOuterSolution (O i) (F i) (ε i) J C R₀ (r - 2) o j c₀ c₁ (3 / 2) w p ∧
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r - 2 →
          w (ε i ^ 2 * R₀, Y) = w₀ Y ∧ ∀ v, p v (ε i ^ 2 * R₀, Y) = p₀ v Y) ∧
        (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
          Y.1 ∈ slowDisk C (ε i) R₀ (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
        ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ (r - 2) o j t := by
  have hper (i : P) : (O i).Periodic := ⟨hm.Q i, hm.r i, hm.e i⟩
  obtain ⟨Q, hQ, R₁, hR₁, hmain⟩ := h.exists_solution_of_start hJ j hj hm hF hC hCκ hκ hc₀
  obtain ⟨R₂, hR₂, hdata⟩ := h.exists_cauchyData (C := C) hc₀
  obtain ⟨ε₂, hε₂, hregion⟩ := h.exists_flatChartRegion hper (by linarith only [hC] : 0 < C) hκ
  refine ⟨Q, hQ, max R₁ R₂, hR₁.trans (le_max_left _ _), fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hcont⟩ := hmain R₀ ((le_max_left _ _).trans hR) c₁ hc₁
  have hR₁' : 1 ≤ R₀ := (hR₁.trans (le_max_left _ _)).trans hR
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR₁'
  refine ⟨min ε₁ (min ε₂ (1 / R₀)), by positivity, ?_⟩
  intro i hi r o hr hΩ w₀ p₀ hw hwp hpw hpp hb hinit
  have hi₁ := hi.trans (min_le_left _ _)
  have hi₂ := hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₃ := hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := (h.small i).1
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₀ : ε i ^ 2 * R₀ ≤ 1 := by
    have h₁ := (le_div_iff₀ hRp).mp hi₃
    have h₂ := mul_le_mul_of_nonneg_left h₁ hε.le
    have h₃ := (h.small i).2
    linarith only [h₂, h₃]
  have hs₀' : ε i ^ 2 * R₀ ≤ 3 / 2 := hs₀.trans (by norm_num)
  obtain ⟨e, he, hreg⟩ := hregion i hi₂ hRp hs₀' hΩ
  have hd := hdata R₀ ((le_max_right _ _).trans hR) i hs₀'
    (hΩ _ (left_mem_Icc.mpr hs₀')) (hper i) hw hwp hpw hpp hb
  -- The solution on a short interval.
  obtain ⟨s, h₁, -, w₁, p₁, k₁, k₂, k₃, k₄, k₅, k₆, k₈, k₇⟩ := hd.exists_solution (h.smooth i) (hper i)
    (h.ne_zero i) hC₀ hε hRp (by linarith only [hr, hC] : 0 < r)
    (lt_of_le_of_lt hs₀' he) hreg (sub_one_lt r)
  have hs₁ : ε i ^ 2 * R₀ < min s (3 / 2) := lt_min h₁ (lt_of_le_of_lt hs₀ (by norm_num))
  have hsub : outerChartRegion C (ε i) R₀ (r - 1) o (min s (3 / 2)) ⊆
      outerChartRegion C (ε i) R₀ (r - 1) o s := by
    rintro z ⟨m₁, m₂⟩
    exact ⟨⟨m₁.1, m₁.2.trans_le (min_le_left _ _)⟩, m₂⟩
  have hsol : ((O i).system (F i) (ε i) w₁ p₁).Solves (ε i)
      (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j)
        (outerChartRegion C (ε i) R₀ (r - 1) o (min s (3 / 2))) :=
    ⟨fun z hz ↦ k₇.velocity z (hsub hz), fun z hz ↦ k₇.gradient z (hsub hz)⟩
  have hstart : IsOuterSolution (O i) (F i) (ε i) J C R₀ (r - 1) o j c₀ c₁ (min s (3 / 2)) w₁ p₁ :=
    ⟨k₁, k₂, k₃, k₄, k₅, hs₁, min_le_right _ _, hsol,
      hinit hs₁ (min_le_right _ _) k₁ k₂ k₃ k₄ k₅ k₆
        (fun z hz ↦ k₈ z (hsub hz)) hsol⟩
  -- The continuation.
  obtain ⟨w, p, hwp', hag, hsz, hctrl⟩ := hcont i hi₁ (r := r - 1) (o := o) (by linarith only [hr])
    (fun t ht x hx ↦ hΩ t ht x (by
      rw [bootSlabDisk_eq] at hx ⊢
      exact chartDisk_mono (by linarith only) hx)) hstart
  have e₁ : r - 1 - 1 = r - 2 := by ring
  rw [e₁] at hwp' hag hsz
  simp only [e₁] at hctrl
  refine ⟨w, p, hwp', fun Y hY ↦ ?_, hsz, hctrl⟩
  have hYd : Y.1 ∈ slowDisk C (ε i) R₀ (r - 2) o (ε i ^ 2 * R₀) := by
    change bootRadius o Y.1 < r - 2 - outgoingReach C (ε i) R₀ (ε i ^ 2 * R₀)
    rwa [outgoingReach_initial, sub_zero]
  obtain ⟨m₁, m₂⟩ := hag (ε i ^ 2 * R₀, Y) le_rfl hs₁ hYd
  obtain ⟨m₃, m₄⟩ := k₆ Y (hY.trans (by linarith only))
  exact ⟨m₁.trans m₃, fun v ↦ (m₂ v).trans (m₄ v)⟩

end OuterProfileBounds

end NLW
