module

public import NLW.Radial.BallEllipticRegular
public import NLW.Radial.BasicBCloseConnectActualClock

import NLW.Radial.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds of the chart coefficients on the ball

Section 5.1, (5.1), and Section 5.5 (the elliptic part of (5.44)). In every chart of fixed size
contained in the ball of radius `ξ_K + 1`, all fixed derivatives of the coefficients of `L_b` are
bounded by a fixed power of `ε⁻¹`, and the ellipticity constant is at least a fixed power of `ε`.
The charts which contain the center of the ball are included.
-/

public section

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

private theorem exists_uniform_order {P : ℕ → ℝ → ℝ → Prop} {F : Filter ℝ}
    (h : ∀ n, ∃ C ≥ (0 : ℝ), ∀ᶠ ε in F, P n C ε)
    (hmono : ∀ n C C' ε, C ≤ C' → P n C ε → P n C' ε) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε in F, ∀ n ≤ N, P n C ε := by
  choose C hC hP using h
  refine ⟨∑ n ∈ Finset.range (N + 1), C n, Finset.sum_nonneg fun n _ => hC n, ?_⟩
  have := (Finset.range (N + 1)).eventually_all.mpr fun n _ => hP n
  filter_upwards [this] with ε hε n hn
  have hn' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  exact hmono n _ _ ε (Finset.single_le_sum (fun n _ => hC n) hn') (hε n hn')

/-- Polynomial bounds of the derivatives of the two profiles on the ball of radius
`ξ_K + 1`, with one constant for all orders at most `N`. -/
theorem eventually_ball_profiles (N : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
          ∀ r ∈ Icc 0 (radialXi α L K + 1),
            BallPointJetLe N v r (C / ε ^ (4 * N)) ∧
              BallPointJetLe N (fun t => α / (1 - v t ^ 2)) r (C / ε ^ (4 * N)) := by
  let P (n : ℕ) (C ε : ℝ) : Prop :=
    let L := ε ^ 2 * ℓ
    let K := radialCut ε
    ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
        0 < ε → ε < 1 → ∀ r ∈ Icc 0 (radialXi α L K + 1),
          |iteratedDeriv n v r| ≤ C / ε ^ (4 * n) ∧
            |iteratedDeriv n (fun t => α / (1 - v t ^ 2)) r| ≤ C / ε ^ (4 * n)
  obtain ⟨C, hC, h⟩ := exists_uniform_order (P := P) (F := 𝓝[>] 0) (fun n => by
    obtain ⟨C₁, h₁, e₁⟩ := eventually_abs_iteratedDeriv_radial_slope_le_on_ball n hℓ
    obtain ⟨C₂, h₂, e₂⟩ := eventually_abs_iteratedDeriv_acoustic_ratio_le_on_ball n hℓ
    refine ⟨C₁ + C₂, add_nonneg h₁ h₂, ?_⟩
    filter_upwards [e₁, e₂] with ε e₁ e₂ α hα hα₁ hr hl v hv hε _ r hr'
    have hp : 0 < ε ^ (4 * n) := pow_pos hε _
    exact ⟨(e₁ α hα hα₁ hr hl v hv.odd hv.smooth hv.equation hv.compare r hr').trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right h₂) hp.le),
      (e₂ α hα hα₁ hr hl v hv.odd hv.smooth hv.equation hv.compare r hr').trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left h₁) hp.le)⟩)
    (fun n C C' ε hCC h α hα hα₁ hr hl v hv hε hε₁ r hr' => by
      have hp : 0 < ε ^ (4 * n) := pow_pos hε _
      have := h α hα hα₁ hr hl v hv hε hε₁ r hr'
      exact ⟨this.1.trans (div_le_div_of_nonneg_right hCC hp.le),
        this.2.trans (div_le_div_of_nonneg_right hCC hp.le)⟩) N
  refine ⟨C, hC, ?_⟩
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h, hε₀, hε₁] with ε h hε hε₁
  intro L K α hα hα₁ hr hl v hv r hr'
  have hj (j : ℕ) (hj : j ≤ N) := h j hj α hα hα₁ hr hl v hv hε hε₁ r hr'
  have hm (j : ℕ) (hj : j ≤ N) : C / ε ^ (4 * j) ≤ C / ε ^ (4 * N) :=
    div_le_div_of_nonneg_left hC (pow_pos hε _)
      (pow_le_pow_of_le_one hε.le hε₁.le (Nat.mul_le_mul_left 4 hj))
  exact ⟨ballPointJetLe_real_iff.mpr fun j h => (hj j h).1.trans (hm j h),
    ballPointJetLe_real_iff.mpr fun j h => (hj j h).2.trans (hm j h)⟩

/-- Polynomial bounds of the derivatives of the velocity field in every unit chart,
including the charts near the center of the ball. -/
theorem eventually_velocity_jets (N : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
          0 < radialXi α L K → ∀ x y : Space, ‖x‖ ≤ 1 →
            acousticChartRadius y x ≤ radialXi α L K + 1 →
              BallPointJetLe N (acousticChartVelocity v y) x (C / ε ^ (8 * (N + 1))) := by
  have hη : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos
  obtain ⟨C₀, hC₀, h₀⟩ := exists_velocity_jets_near_center N
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_ball_profiles (2 * N + 1) hℓ
  choose A hA hA' using fun n => eventually_norm_iteratedFDeriv_acousticChartVelocity_le n hℓ hη
  have hall := (Finset.range (N + 1)).eventually_all.mpr fun n _ => hA' n
  let S := ∑ n ∈ Finset.range (N + 1), A n
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ => hA n
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  refine ⟨S + C₀ * C₁, by positivity, ?_⟩
  filter_upwards [h₁, hall, hε₀, hε₁] with ε h₁ hall hε hε₁
  intro L K α hα hα₁ hr hl v hv hξ x y hx hxy
  have hp : 0 < ε ^ (8 * (N + 1)) := pow_pos hε _
  rcases le_total (Real.arsinh 1) (acousticChartRadius y x) with h | h
  · intro i hi
    have hi' : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    refine (hall i hi' α hα hα₁ hr hl v hv.odd hv.smooth hv.equation hv.compare x y hx h hxy).trans ?_
    have h₃ : A i ≤ S + C₀ * C₁ := (Finset.single_le_sum (fun n _ => hA n) hi').trans
      (le_add_of_nonneg_right (by positivity))
    exact div_le_div₀ (by positivity) h₃ hp
      (pow_le_pow_of_le_one hε.le hε₁.le (by omega))
  · have hz : ‖joinedHyperboloidBoost x y‖ ≤ 1 := Real.arsinh_le_arsinh.mp h
    have h₂ := h₀ v hv.smooth hv.odd (C₁ / ε ^ (4 * (2 * N + 1))) (fun j hj s hs =>
      ballPointJetLe_real_iff.mp (h₁ α hα hα₁ hr hl v hv s ⟨hs.1, by linarith only [hs.2, hξ]⟩).1
        j hj) x y hx hz
    refine h₂.mono le_rfl ?_
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (le_add_of_nonneg_left hS) hp
      (pow_le_pow_of_le_one hε.le hε₁.le (by omega))

theorem IsActualRadialSlope.one_sub_sq_pos {α : ℝ} {v : ℝ → ℝ} (hv : IsActualRadialSlope α v)
    (hα : 0 < α) (s : ℝ) : 0 < 1 - v s ^ 2 := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < 1 - v t ^ 2 := by
    have := hv.bounds t ht
    nlinarith only [this.1, this.2, hα]
  rcases lt_trichotomy s 0 with h | rfl | h
  · have := hpos (-s) (neg_pos.mpr h)
    rwa [hv.odd s, neg_sq] at this
  · rw [hv.odd.map_zero]
    norm_num
  · exact hpos s h

/-- Section 5.1, (5.1). In every chart of radius at most one half inside the ball of radius `ξ_K +
1` the coefficients of `L_b` are regular in the sense of the elliptic estimate, with one polynomial
constant in `ε⁻¹`. The exponent `q` depends only on `M`. -/
theorem eventually_ballOperatorData_regular (M : ℕ) :
    ∃ q : ℕ, ∀ {ℓ : ℝ}, 0 < ℓ → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α → ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
          ∀ (y : Space) (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 →
            (∀ x ∈ closedBall (0 : Space) (2 * ρ),
              acousticChartRadius y x ≤ radialXi α L K + 1) →
            (ballOperatorData α v y).Regular M ρ (C / ε ^ q) := by
  refine ⟨4 * (8 * (M + 2)), fun {ℓ} hℓ => ?_⟩
  obtain ⟨C₀, hC₀, h₀⟩ := exists_ballOperatorData_jets M
  obtain ⟨C₁, hC₁, h₁⟩ := eventually_ball_profiles (2 * M + 1) hℓ
  obtain ⟨C₂, hC₂, h₂⟩ := eventually_velocity_jets (M + 1) hℓ
  let D : ℝ := 1 + C₁ + C₂
  have hD : 1 ≤ D := by linarith only [hC₁, hC₂]
  let e : ℝ := Real.exp 2 / ℓ
  have he : 0 < e := div_pos (Real.exp_pos _) hℓ
  let p : ℕ := 8 * (M + 2)
  refine ⟨C₀ * D ^ 4 + e, ?_, ?_⟩
  · have h : 1 ≤ C₀ * D ^ 4 := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hD)
    linarith only [h, he]
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [h₁, h₂, hε₀, hε₁, tendsto_radialCut_atTop.eventually_ge_atTop 1,
    eventually_radial_interior_coefficient hℓ] with ε h₁ h₂ hε hε₁ hK hint
  intro L K α hα hα₁ hr hl v hv y ρ hρ hρ₁ hchart
  obtain ⟨hξ, hA⟩ := hint α hα hα₁ hr hl v hv.odd.map_zero hv.smooth hv.equation hv.compare
  let Λ := D / ε ^ p
  have hp : 0 < ε ^ p := pow_pos hε _
  have hp₁ : ε ^ p ≤ 1 := pow_le_one₀ hε.le hε₁.le
  have hΛ : 1 ≤ Λ := (one_le_div hp).mpr (hp₁.trans hD)
  have hd (s : ℝ) := (hv.one_sub_sq_pos hα s).ne'
  have hΛ₄ : C₀ * Λ ^ 4 ≤ (C₀ * D ^ 4 + e) / ε ^ (4 * p) := by
    rw [show Λ ^ 4 = D ^ 4 / ε ^ (4 * p) by rw [div_pow, ← pow_mul, mul_comm p 4], ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (pow_nonneg hε.le _)
  have hjets (x : Space) (hx : x ∈ closedBall (0 : Space) (2 * ρ)) := by
    have hx₁ : ‖x‖ ≤ 1 := (mem_closedBall_zero_iff.mp hx).trans hρ₁
    refine h₀ α v hα.le hα₁.le hv.smooth hv.odd hd x y Λ hΛ hx₁ (fun s hs₀ hs₁ => ?_) ?_
    · have hs : s ∈ Icc 0 (radialXi α L K + 1) :=
        ⟨hs₀, hs₁.trans (max_le (by linarith only [hξ]) (hchart x hx))⟩
      have h := h₁ α hα hα₁ hr hl v hv s hs
      have hle : C₁ / ε ^ (4 * (2 * M + 1)) ≤ Λ := div_le_div₀ (by positivity)
        (by linarith only [hC₂]) hp (pow_le_pow_of_le_one hε.le hε₁.le (by omega))
      exact ⟨h.1.mono le_rfl hle, h.2.mono le_rfl hle⟩
    · refine (h₂ α hα hα₁ hr hl v hv hξ x y hx₁ (hchart x hx)).mono le_rfl ?_
      exact div_le_div_of_nonneg_right (by linarith only [hC₁]) hp.le
  obtain ⟨s₁, s₂, s₃, s₄⟩ := contDiff_ballOperatorData (α := α) hv.smooth hv.odd hd y
  refine ⟨s₁, s₂, s₃, s₄,
    fun i => ballCoeffLe_of_pointJetLe (s₁ i) fun x hx => ((hjets x hx).1 i).mono le_rfl hΛ₄,
    fun k => ballCoeffLe_of_pointJetLe (s₂ k) fun x hx => ((hjets x hx).2.1 k).mono le_rfl hΛ₄,
    fun k => ballCoeffLe_of_pointJetLe (s₃ k) fun x hx => ((hjets x hx).2.2.1 k).mono le_rfl hΛ₄,
    ballCoeffLe_of_pointJetLe s₄ fun x hx => (hjets x hx).2.2.2.mono le_rfl hΛ₄, fun ξ => ?_⟩
  rw [ballOperatorData_symbol]
  have h0 : (0 : Space) ∈ closedBall (0 : Space) (2 * ρ) := by
    rw [mem_closedBall_zero_iff, norm_zero]; positivity
  let κ := Real.exp (-2) * L * K
  have hκ : 0 ≤ κ := by positivity
  have hκ₁ : κ ≤ 1 := by
    have h := hA 0 ⟨le_rfl, by linarith only [hξ]⟩
    rw [hv.odd.map_zero] at h
    norm_num at h
    exact h
  have h := acousticChartSpatialSymbol_lower_bound hv.smooth hv.odd 0 y ξ hα.le hκ hκ₁
    (hv.one_sub_sq_pos hα _) (hA _ ⟨Real.arsinh_nonneg_iff.mpr (norm_nonneg _), hchart 0 h0⟩)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  rw [inv_div]
  have hC : 0 < C₀ * D ^ 4 := by positivity
  calc
    ε ^ (4 * p) / (C₀ * D ^ 4 + e) ≤ ε ^ 2 / e :=
      div_le_div₀ (sq_nonneg ε) (pow_le_pow_of_le_one hε.le hε₁.le (by omega)) he
        (le_add_of_nonneg_left hC.le)
    _ = Real.exp (-2) * L * 1 := by
      simp only [e, L, Real.exp_neg]
      have := (Real.exp_pos 2).ne'
      field_simp
    _ ≤ κ := mul_le_mul_of_nonneg_left hK (by positivity)

end NLW
