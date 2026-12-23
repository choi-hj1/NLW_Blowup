module

public import NLW.Acoustic.OuterChartBootBackground
public import NLW.Acoustic.OuterChartDataStart

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing bounds for matched initial data

Section 4.4, Proposition 4.6: the closed bootstrap with the initial bounds (4.24) derived from the
matching with the transition approximation at `s₀ = ε² R₀`. Existence of the solution on the disks
up to the time considered is assumed.
-/

public section

namespace NLW

open Set Multiset Filter
open scoped Topology ContDiff

/-- The displacement `d_prop(s)` of (4.22) is bounded by a numerical multiple of the constant `C`.
-/
theorem outgoingReach_le {C ε R₀ t : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 1 ≤ R₀)
    (ht : ε ^ 2 * R₀ ≤ t) (ht' : t ≤ 3 / 2) : outgoingReach C ε R₀ t ≤ 4 * C := by
  have hs₀ : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have htp := hs₀.trans_le ht
  have h₁ : √t ≤ 5 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  set y := t / (ε ^ 2 * R₀)
  have hy : 0 < y := div_pos htp hs₀
  have h₂ : √y ≤ √t / ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt htp.le]
    exact div_le_div_of_nonneg_left htp.le (sq_pos_of_pos hε)
      (le_mul_of_one_le_right (sq_nonneg ε) hR)
  have h₃ : ε * Real.log y ≤ 2 * √t := by
    have h₄ := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
    rw [Real.log_sqrt hy.le] at h₄
    have h₅ : Real.log y ≤ 2 * (√t / ε) := by linarith only [h₂, h₄]
    refine (mul_le_mul_of_nonneg_left h₅ hε.le).trans_eq ?_
    field_simp
  have h₆ := Real.sqrt_nonneg (ε ^ 2 * R₀)
  unfold outgoingReach
  have h₇ : √t - √(ε ^ 2 * R₀) + ε * Real.log y ≤ 4 := by linarith only [h₁, h₃, h₆]
  have h₈ := mul_le_mul_of_nonneg_left h₇ hC
  linarith only [h₈]

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

theorem mono {n n' : ℕ} (h : OuterProfileBounds n ε Ω O F) (hn : n' ≤ n) :
    OuterProfileBounds n' ε Ω O F :=
  ⟨h.small, h.Q.mono (by omega), h.r.mono (by omega), h.e.mono hn, h.frame, h.ne_zero, h.speed⟩

/-- Section 4.4, the bounds of Proposition 4.6 with matched data. The solution `L.w`, `L.p` of the
difference system (4.19) on the shrinking disks of initial radius `r ≥ 3 + 4 C`, up to `s ≤ 3 / 2`,
agrees with the transition approximation at `s₀ = ε² R₀` in the sense of `OuterInitialLayer.Matches`
with a constant `T` which may depend on `R₀`. Then (4.23), `A ≍ t` and `|∂ₛ w₁| ≤ Q R₀^(-3/8)` hold
on these disks. The order of the constants is `Q`, `R₀`, `T`, `ε`. Existence up to `s` and the
matching at `s₀` are hypotheses. -/
theorem exists_out_control_of_matches {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 8 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {Γmax D : ℝ}
    (hmax : 0 < Γmax) (hD : 0 ≤ D) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ T ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {L : OuterInitialLayer} {Ω' : Set OuterChartPoint} {r s : ℝ} {o : ℝ × ℝ}, IsOpen Ω' →
      ContDiff ℝ ∞ L.w → OuterChartPeriodic L.w → (∀ v, ContDiff ℝ ∞ (L.p (F i) (ε i) v)) →
      (∀ v, OuterChartPeriodic (L.p (F i) (ε i) v)) →
      (∀ z, (O i).speed (F i) (ε i) z + L.w z ≠ 0) →
      ((O i).system (F i) (ε i) L.w (L.p (F i) (ε i))).Solves (ε i)
        (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) Ω' →
      ε i ^ 2 * R₀ < s → s ≤ 3 / 2 → 3 + 4 * C ≤ r →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      (∀ t ∈ Ioo (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω') →
      (∀ x ∈ bootSlabDisk C (ε i) R₀ r o (ε i ^ 2 * R₀),
        L.Matches (j + 1) (ε i) R₀ T Γmax D (outerChartSection x)) →
      ∀ t ∈ Icc (ε i ^ 2 * R₀) s,
        ((O i).jetSystem (F i) (ε i) J L.w (L.p (F i) (ε i))).IsOutControl Q (ε i) C R₀ r o j t := by
  obtain ⟨c₀, hc₀, hdata⟩ := (h.mono (by omega : j ≤ _)).exists_initial_data j hmax hD
  obtain ⟨Q, hQ, Rmin, hRmin, hcontrol⟩ := h.exists_out_control hJ j hj hm hF hC hCκ hκ hc₀
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR T hT ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hb⟩ := hcontrol R₀ hR (c₀ * T) (mul_nonneg hc₀ hT)
  have hR1 : 1 ≤ R₀ := hRmin.trans hR
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR1
  refine ⟨min ε₁ (1 / (T * R₀ + 1)), by positivity, ?_⟩
  intro i hi L Ω' r s o hΩo hw hwp hp hpp hne hsys hs hs' hr hΩ hΩ' hmatch
  have hε := (h.small i).1
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hsmall : T * ε i * R₀ ≤ 1 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < T * R₀ + 1)).mp (hi.trans (min_le_right _ _))
    linarith only [h₁, hε]
  have hm₀ : ε i ^ 2 * R₀ ∈ Icc (ε i ^ 2 * R₀) s := left_mem_Icc.mpr hs.le
  refine hb i (hi.trans (min_le_left _ _)) hw hwp hp hpp hne hsys hs hs' (fun t ht ↦ ?_) hΩ hΩ' ?_
  · have h₁ := outgoingReach_le hC₀ hε hR1 ht.1 (ht.2.trans hs')
    unfold ChartSystem.chartRadius
    linarith only [h₁, hr]
  · intro z hz x hx
    -- The initial point is a limit of points where the equations hold.
    have hcl : (ε i ^ 2 * R₀, outerChartSection x) ∈ closure Ω' := by
      have hlev := ((isBootDisk_chart (s := s) hC₀ hε hRp o r).level_deriv _ hm₀).continuousAt
      have hev : ∀ᶠ t in 𝓝[>] (ε i ^ 2 * R₀), (t, outerChartSection x) ∈ Ω' := by
        filter_upwards [(hlev.eventually_lt_const hx).filter_mono nhdsWithin_le_nhds,
          Ioo_mem_nhdsGT hs] with t h₁ h₂
        exact hΩ' t h₂ x h₁
      have hlim : Tendsto (fun t : ℝ ↦ (t, outerChartSection x)) (𝓝[>] (ε i ^ 2 * R₀))
          (𝓝 (ε i ^ 2 * R₀, outerChartSection x)) :=
        ((continuous_id.prodMk continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto hlim hev
    obtain ⟨h₁, h₂, h₃⟩ := hdata i hR1 hT hsmall hΩo (hmatch x hx) hne hsys hcl
      (hΩ _ hm₀ x hx) z hz
    exact ⟨fun h₀ ↦ ⟨h₁, fun v ↦ (h₃ v).1 h₀⟩, fun h₀ ↦
      ⟨h₂ (Nat.one_le_iff_ne_zero.mp h₀), fun v ↦ (h₃ v).2 (Nat.one_le_iff_ne_zero.mp h₀)⟩⟩

end OuterProfileBounds

end NLW
