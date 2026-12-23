module

public import NLW.Acoustic.OuterChartBootControl

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pointwise bounds of the outgoing proposition

Section 4.4, (4.23): local embedding on the disks turns the closed bootstrap bounds into supremum
bounds for all words with four fewer letters, up to both ends of the time interval, and gives `A ≍
s` with numerical constants.
-/

public section

namespace NLW

open MeasureTheory Set Multiset Filter
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j : ℕ}

/-- A pointwise bound on the open interval holds at its ends. -/
theorem IsBootSolution.le_of_interior (hS : S.IsBootSolution ε c κ C R₀ r s o k j)
    {φ : ℝ → BootPlane → ℝ} {B : ℝ → ℝ}
    (hφ : ContinuousOn (fun q : ℝ × BootPlane ↦ φ q.1 q.2) (Icc (ε ^ 2 * R₀) s ×ˢ univ))
    (hB : ContinuousOn B (Icc (ε ^ 2 * R₀) s))
    (h : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t, |φ t x| ≤ B t) :
    ∀ t ∈ Icc (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t, |φ t x| ≤ B t := by
  intro t ht x hx
  have hsub : Ioo (ε ^ 2 * R₀) s ⊆ Icc (ε ^ 2 * R₀) s := Ioo_subset_Icc_self
  have hne : (𝓝[Ioo (ε ^ 2 * R₀) s] t).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo hS.start.ne]
    exact ht
  have h₁ : ContinuousWithinAt (fun t ↦ |φ t x|) (Ioo (ε ^ 2 * R₀) s) t := by
    have hc : ContinuousOn (fun t ↦ φ t x) (Icc (ε ^ 2 * R₀) s) :=
      hφ.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h ↦ ⟨h, mem_univ _⟩
    exact ((hc t ht).mono hsub).abs
  have h₂ : ContinuousWithinAt B (Ioo (ε ^ 2 * R₀) s) t := (hB t ht).mono hsub
  have h₃ : ∀ᶠ τ in 𝓝[Ioo (ε ^ 2 * R₀) s] t, x ∈ bootSlabDisk C ε R₀ r o τ :=
    ((hS.level_cont t ht).mono hsub).eventually_lt_const hx
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [h₃, self_mem_nhdsWithin] with τ hτ hτ'
  exact h τ hτ' x hτ

/-- Section 4.4, (4.23), from the bounds (4.26) on the interval. -/
theorem IsBootSolution.sup_le (hS : S.IsBootSolution ε c κ C R₀ r s o k j)
    (hboot : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) {z : Multiset ChartMixed}
    (hz : card z + 4 ≤ j) : ∀ t ∈ Icc (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t,
      |S.w z t x| ≤ chartSup * chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z) ∧
        ∀ v, |S.p v z t x| ≤
          chartSup * (√t * chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z)) := by
  have hε := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hb := continuousOn_chartBound j hε hRp s (chartRadial z)
  have hw := hS.le_of_interior (hS.system.jet_w.cont z (by omega)) (hb.const_mul chartSup)
    fun t ht x hx ↦ by
      rw [bootSlabDisk_eq] at hx
      exact sup_le_of_size (IsChartField.mono (hS.system.jet_w.slice ht) (Nat.le_succ j))
        (hS.radius t ⟨ht.1.le, ht.2.le⟩) hz rfl
        (fun y z' h₁ h₂ ↦ (hboot t ht y z' h₁).1.trans_eq (by rw [h₂])) hx
  have hp (v : Fin 2) := hS.le_of_interior ((hS.system.jet_p v).cont z (by omega))
    ((Real.continuous_sqrt.continuousOn.mul hb).const_mul chartSup) fun t ht x hx ↦ by
      rw [bootSlabDisk_eq] at hx
      exact sup_le_of_size (IsChartField.mono ((hS.system.jet_p v).slice ht) (Nat.le_succ j))
        (hS.radius t ⟨ht.1.le, ht.2.le⟩) hz rfl
        (fun y z' h₁ h₂ ↦ ((hboot t ht y z' h₁).2 v).trans_eq (by rw [h₂]; rfl)) hx
  exact fun t ht x hx ↦ ⟨hw t ht x hx, fun v ↦ hp v t ht x hx⟩

private theorem exists_power_threshold (K : ℝ) :
    ∃ Rmin ≥ (1 : ℝ), ∀ R ≥ Rmin, K * R ^ (-(3 / 8) : ℝ) ≤ 1 / 2 := by
  have h : Tendsto (fun R : ℝ ↦ K * R ^ (-(3 / 8) : ℝ)) atTop (𝓝 (K * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num)).const_mul K
  rw [mul_zero] at h
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  exact ⟨max R₁ 1, le_max_right _ _, fun R hR ↦ hR₁ R ((le_max_left _ _).trans hR)⟩

/-- Section 4.4, Proposition 4.6: `A ≍ s` with numerical constants, under the bounds (4.26), for
`R₀` large and then `ε` small. -/
theorem exists_time_coefficient (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) :
    ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε κ C R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      ∀ t ∈ Icc (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t,
        |S.A ε 0 t x - t| ≤ 1 / 2 * t := by
  obtain ⟨c', hcc', ε₁, hε₁, hε₁1, hframe⟩ := exists_isFrame j hj hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hc'₀ : 0 ≤ c' := hc₀.trans hcc'
  have hD := capConstant_nonneg j
  have hE := chartSup_nonneg
  obtain ⟨Rmin, hRmin, hthr⟩ := exists_power_threshold
    (c + chartSup * (c' * capConstant j))
  refine ⟨Rmin, hRmin, ε₁, hε₁, ?_⟩
  intro ε κ C R₀ r s S o k hε hR hS hboot
  have hεp := hS.pos
  have hR1 := hS.layer
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR1
  refine hS.le_of_interior (φ := fun t x ↦ S.A ε 0 t x - t)
    (((hS.system.jet_A hεp.ne').cont 0 (by simp)).sub continuous_fst.continuousOn)
    (continuousOn_const.mul continuousOn_id) fun t ht x hx ↦ ?_
  have htp : 0 < t := hS.initial_pos.trans ht.1
  have hst := Real.sqrt_pos.mpr htp
  have hbt := hboot t ht
  obtain ⟨hεt, _, hfr⟩ := hframe hε hS t ht hbt
  have hcap1 : 1 ≤ outgoingBootstrapCap j ε R₀ t :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR1 (by norm_num))
      (one_le_pow₀ (one_le_outgoingLog hεp hRp ht.1.le))
  obtain ⟨hr, hF⟩ := hfr hcap1 le_rfl fun y z hz h ↦ (hbt y z hz).1.trans_eq (by
    rw [h]; exact ite_eq_left rfl)
  have ha := hS.system.coef_a.bound 0 (by simp) t ⟨ht.1.le, ht.2.le⟩ x hx
  rw [bootSlabDisk_eq] at hx
  have hq := sup_le_of_size (z := 0) (i := 0) (B := c' * (ε ^ 2 * outgoingBootstrapCap j ε R₀ t))
    (hF.field_q.mono (Nat.le_succ j)) hr.radius (by rw [card_zero]; omega) rfl
    (fun y z' h₁ h₂ ↦ (hF.size_q y z' h₁).trans_eq (by rw [h₂]; rfl)) hx
  have hcap := outgoingBootstrapCap_scaled_time_le j hεp hR1 ht.1.le
  change _ ≤ capConstant j * R₀ ^ (-(3 / 8) : ℝ) at hcap
  set μ := outgoingBootstrapCap j ε R₀ t
  set ϱ := R₀ ^ (-(3 / 8) : ℝ)
  have hϱ : 0 ≤ ϱ := Real.rpow_nonneg hRp.le _
  have h₁ : ε ^ 2 * μ ≤ capConstant j * ϱ * t := by
    have h₂ := mul_le_mul ((div_le_iff₀ hst).mp hcap) hεt hεp.le (by positivity)
    have e : capConstant j * ϱ * √t * √t = capConstant j * ϱ * t := by
      rw [mul_assoc, Real.mul_self_sqrt htp.le]
    rw [e] at h₂
    linarith only [h₂]
  have h₂ : ε ^ 2 ≤ ϱ * t := by
    have h₃ : R₀⁻¹ ≤ ϱ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    calc
      ε ^ 2 = R₀⁻¹ * (ε ^ 2 * R₀) := by field_simp
      _ ≤ ϱ * t := mul_le_mul h₃ ht.1.le hS.initial_pos.le hϱ
  have h₃ := mul_le_mul_of_nonneg_right (hthr R₀ hR) htp.le
  have h₄ : |ε ^ 2 * S.a 0 t x| ≤ c * (ϱ * t) := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hεp), mul_comm]
    have : |S.a 0 t x| ≤ c := ha.trans_eq (by simp [chartRadial])
    exact mul_le_mul this h₂ (sq_nonneg ε) hc₀
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hc'₀) hE
  rw [A_nil]
  have e : t + ε ^ 2 * S.a 0 t x - S.q 0 t x - t = ε ^ 2 * S.a 0 t x - S.q 0 t x := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith only [h₃, h₄, h₅, hq]

/-- Section 4.4, the bounds of Proposition 4.6: a solution of (4.19) on the shrinking disks up to `s
≤ 3 / 2`, with initial bounds (4.24), satisfies `A ≍ t`, (4.23) for all words with at most `j - 4`
letters, and `|∂ₛ w₁| ≤ Q R₀^(-3/8)`. Existence up to `s` is a hypothesis, and no bound on `w₁`,
`p₁` after the initial time is assumed. The order of the constants is `c₀`, `R₀`, `c₁`, `ε`. -/
theorem exists_out_control (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ {ε r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ →
      S.IsBootSolution ε c κ C R₀ r s o k j → S.IsInitialPointwise ε C R₀ r o j c₀ c₁ →
      ∀ t ∈ Icc (ε ^ 2 * R₀) s, S.IsHalfBound ε C R₀ r o j t ∧
        ∀ x ∈ bootSlabDisk C ε R₀ r o t,
        |S.A ε 0 t x - t| ≤ 1 / 2 * t ∧
        (∀ z, card z + 4 ≤ j → chartRadial z = 0 →
          |S.w z t x| ≤ Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ t) ∧
          ∀ v, |S.p v z t x| ≤ Q * (ε ^ 2 * √t * outgoingBootstrapCap j ε R₀ t)) ∧
        (∀ z, card z + 4 ≤ j → 1 ≤ chartRadial z →
          |S.w z t x| ≤ Q * (ε ^ 3 * outgoingBootstrapCap j ε R₀ t / √t) ∧
          ∀ v, |S.p v z t x| ≤ Q * (ε ^ 3 * outgoingBootstrapCap j ε R₀ t)) ∧
        |(ε ^ 2)⁻¹ * S.w {none} t x| ≤ Q * R₀ ^ (-(3 / 8) : ℝ) := by
  obtain ⟨_, _, R₁, hR₁, ε₁, hε₁, hboot⟩ := exists_bootstrap j hj hc hC hCκ
    (by positivity : 0 ≤ 4 * (c₀ + 1))
  obtain ⟨R₂, _, ε₂, hε₂, hcoef⟩ := exists_time_coefficient j hj hc
  have hE := chartSup_nonneg
  have hD := capConstant_nonneg j
  refine ⟨chartSup * (1 + capConstant j), by positivity, max R₁ R₂, le_max_of_le_left hR₁,
    fun R₀ hR c₁ hc₁ ↦ ⟨min (min ε₁ ε₂) (1 / (1 + c₁)), by positivity, ?_⟩⟩
  intro ε r s S o k hε hS hinit
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hεa := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε * c₁ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 1 + c₁)).mp (hε.trans (min_le_right _ _))
    linarith only [this, hεp]
  have hdata := hinit.data hS hc₀ hc₁ hεc
  have hall := hboot hεa ((le_max_left _ _).trans hR) hS hdata
  have hbound : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t := fun t ht ↦
    (hall t ⟨ht.1.le, ht.2.le⟩).1.bound hεp hRp ht.1.le
  intro t ht
  refine ⟨(hall t ht).1, fun x hx ↦ ⟨hcoef hεb ((le_max_right _ _).trans hR) hS hbound t ht x hx,
    fun z hz h₀ ↦ ?_, fun z hz h₁ ↦ ?_, ?_⟩⟩
  all_goals
    have hst := Real.sqrt_pos.mpr (hS.initial_pos.trans_le ht.1)
    have hμ := outgoingCap_pos j hεp hRp ht.1
    have hQ : chartSup ≤ chartSup * (1 + capConstant j) :=
      le_mul_of_one_le_right hE (le_add_of_nonneg_right hD)
  · obtain ⟨h₁, h₂⟩ := hS.sup_le hbound hz t ht x hx
    have e : chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z) =
        ε ^ 2 * outgoingBootstrapCap j ε R₀ t := ite_eq_left h₀
    rw [e] at h₁ h₂
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hQ (by positivity)), fun v ↦ (h₂ v).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_eq ?_
    ring
  · obtain ⟨h₃, h₄⟩ := hS.sup_le hbound hz t ht x hx
    have e : chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z) =
        ε ^ 3 * outgoingBootstrapCap j ε R₀ t / √t := ite_eq_right (by omega)
    rw [e] at h₃ h₄
    refine ⟨h₃.trans (mul_le_mul_of_nonneg_right hQ (by positivity)), fun v ↦ (h₄ v).trans ?_⟩
    refine (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_eq ?_
    field_simp
  · have h₃ := (hS.sup_le hbound (z := {none}) (by rw [Multiset.card_singleton]; omega)
      t ht x hx).1
    have e : chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial {none}) =
        ε ^ 2 * (ε * outgoingBootstrapCap j ε R₀ t / √t) := by
      have h₁ : chartRadial ({none} : Multiset ChartMixed) = 1 := chartRadial_none 0
      rw [h₁]
      refine (ite_eq_right one_ne_zero).trans ?_
      ring
    have hcap := outgoingBootstrapCap_scaled_time_le j hεp hS.layer ht.1
    change _ ≤ capConstant j * R₀ ^ (-(3 / 8) : ℝ) at hcap
    have hϱ : 0 ≤ R₀ ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg hRp.le _
    rw [e] at h₃
    rw [abs_mul, abs_of_pos (by positivity : 0 < (ε ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    have e₂ : (ε ^ 2)⁻¹ * (chartSup * (ε ^ 2 * (ε * outgoingBootstrapCap j ε R₀ t / √t))) =
        chartSup * (ε * outgoingBootstrapCap j ε R₀ t / √t) := by field_simp
    rw [e₂]
    have h₄ := mul_le_mul_of_nonneg_left hcap hE
    have h₅ := mul_nonneg hE hϱ
    linarith only [h₄, h₅]

end ChartSystem

end NLW
