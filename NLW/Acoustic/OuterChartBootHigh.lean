module

public import NLW.Acoustic.OuterChartBootHighBudget

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The induction with radial derivatives

Proposition 4.6, Step 5 of the proof: under the bounds (4.26) the fields with `m ≥ 1` radial
derivatives are bounded by induction in the number `l` of spatial derivatives, simultaneously for
all `m`. The velocities on the right have smaller `l`, even when their radial count is larger.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j l m : ℕ}

private theorem three_sq_le (a b d : ℝ) : (a + b + d) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * d ^ 2 := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]

private theorem sum_sq_le {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 ≤ (a + b + d + e) ^ 2 := by
  have h₁ := mul_nonneg ha hb
  have h₂ := mul_nonneg ha hd
  have h₃ := mul_nonneg ha he
  have h₄ := mul_nonneg hb hd
  have h₅ := mul_nonneg hb he
  have h₆ := mul_nonneg hd he
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The spacetime norm of the budget. -/
private theorem integral_budget_le (hS : S.IsBootSolution ε c κ C R₀ r s o k j) {K F Ξ Y : ℝ}
    {y : ℝ × ℝ} (hm : 1 ≤ m) (hF : 0 ≤ F) (hΞ : 0 ≤ Ξ) (hY : 0 ≤ Y)
    (hint : ∀ z, card z ≤ j → 1 ≤ chartRadial z → chartSpatial z < l →
      (∫ τ in (ε ^ 2 * R₀)..s, chartSize o (chartRadius C ε R₀ r τ) τ S.w y z ^ 2) ≤
        (ε ^ 3 * Y) ^ 2) :
    let G : ℝ → ℝ := fun t ↦ K ^ 2 * (3 * (ε ^ 3 * F) ^ 2) +
      (K ^ 2 * (3 * (2 * wordCount j)) *
          ∑ z ∈ lowerWords j m l, chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2 +
        (K ^ 2 * (3 * (2 * wordCount j * Ξ ^ 2)) *
          ∑ z ∈ lowerWords j (m + 1) l, chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2 +
        K ^ 2 * (3 * (ε ^ 3) ^ 2) * (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2))
    IntervalIntegrable G volume (ε ^ 2 * R₀) s ∧ (∫ t in (ε ^ 2 * R₀)..s, G t) ≤
      (ε ^ 3 * (K * (3 * F + 3 * wordCount j * Y + 3 * wordCount j * (Ξ * Y) +
        3 * outgoingCapConstant j ^ 2))) ^ 2 := by
  intro G
  have hεp := hS.pos
  have hRp : 0 < R₀ := zero_lt_one.trans_le hS.layer
  have hC₀ : 0 ≤ C := by linarith only [hS.reach]
  have hs₀ := hS.initial_pos
  have hN := wordCount_nonneg j
  set N := wordCount j
  have hi (z : Multiset ChartMixed) (hz : card z ≤ j) :
      IntervalIntegrable (fun t ↦ chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2) volume
        (ε ^ 2 * R₀) s := by
    simp only [chartSize_eq_slab]
    exact intervalIntegrable_sq_chartNorm hC₀ hεp hRp r o y hS.start.le
      (hS.system.jet_w.cont z (by omega))
  have hsum (m' : ℕ) (hm' : 1 ≤ m') :
      IntervalIntegrable (fun t ↦ ∑ z ∈ lowerWords j m' l,
        chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2) volume (ε ^ 2 * R₀) s ∧
      (∫ t in (ε ^ 2 * R₀)..s, ∑ z ∈ lowerWords j m' l,
        chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2) ≤ N * (ε ^ 3 * Y) ^ 2 := by
    have hmem {z : Multiset ChartMixed} (hz : z ∈ lowerWords j m' l) :
        card z ≤ j ∧ chartRadial z = m' ∧ chartSpatial z < l :=
      ⟨mem_chartWords.mp (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    have hfun : (fun t ↦ ∑ z ∈ lowerWords j m' l,
        chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2) = ∑ z ∈ lowerWords j m' l,
          fun t ↦ chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2 := by
      funext t
      rw [Finset.sum_apply]
    refine ⟨hfun ▸ IntervalIntegrable.sum _ fun z hz ↦ hi z (hmem hz).1, ?_⟩
    rw [intervalIntegral.integral_finsetSum fun z hz ↦ hi z (hmem hz).1]
    exact sum_filter_words_le (sq_nonneg _) fun z hz h ↦ hint z hz (by omega) h.2
  obtain ⟨i₁, j₁⟩ := hsum m hm
  obtain ⟨i₂, j₂⟩ := hsum (m + 1) (by omega)
  obtain ⟨i₃, j₃⟩ := integral_outgoingCap_four_le j hεp hS.layer hS.start.le
  have i₀ : IntervalIntegrable (fun _ : ℝ ↦ K ^ 2 * (3 * (ε ^ 3 * F) ^ 2)) volume
    (ε ^ 2 * R₀) s := intervalIntegrable_const
  refine ⟨i₀.add ((i₁.const_mul _).add ((i₂.const_mul _).add (i₃.const_mul _))), ?_⟩
  rw [intervalIntegral.integral_add i₀ ((i₁.const_mul _).add ((i₂.const_mul _).add
      (i₃.const_mul _))), intervalIntegral.integral_add (i₁.const_mul _) ((i₂.const_mul _).add
      (i₃.const_mul _)), intervalIntegral.integral_add (i₂.const_mul _) (i₃.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  set q := outgoingCapConstant j
  have hq : 0 ≤ q := zero_le_one.trans (one_le_outgoingCapConstant j)
  have a₀ : (s - ε ^ 2 * R₀) * (K ^ 2 * (3 * (ε ^ 3 * F) ^ 2)) ≤
      3 / 2 * (K ^ 2 * (3 * (ε ^ 3 * F) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hS.stop, hs₀]) (by positivity)
  have a₁ := mul_le_mul_of_nonneg_left j₁ (by positivity : 0 ≤ K ^ 2 * (3 * (2 * N)))
  have a₂ := mul_le_mul_of_nonneg_left j₂ (by positivity : 0 ≤ K ^ 2 * (3 * (2 * N * Ξ ^ 2)))
  have a₃ := mul_le_mul_of_nonneg_left j₃ (by positivity : 0 ≤ K ^ 2 * (3 * (ε ^ 3) ^ 2))
  have hsq := mul_le_mul_of_nonneg_left (sum_sq_le (by positivity : 0 ≤ 3 * F)
    (by positivity : 0 ≤ 3 * N * Y) (by positivity : 0 ≤ 3 * N * (Ξ * Y))
    (by positivity : 0 ≤ 3 * q ^ 2)) (by positivity : 0 ≤ (ε ^ 3) ^ 2 * K ^ 2)
  have e : (ε ^ 3 * (K * (3 * F + 3 * N * Y + 3 * N * (Ξ * Y) + 3 * q ^ 2))) ^ 2 =
      (ε ^ 3) ^ 2 * K ^ 2 * (3 * F + 3 * N * Y + 3 * N * (Ξ * Y) + 3 * q ^ 2) ^ 2 := by ring
  rw [e]
  have p₀ : 0 ≤ (ε ^ 3) ^ 2 * K ^ 2 * F ^ 2 := by positivity
  have p₁ : 0 ≤ (ε ^ 3) ^ 2 * K ^ 2 * (N * Y) ^ 2 := by positivity
  have p₂ : 0 ≤ (ε ^ 3) ^ 2 * K ^ 2 * (N * (Ξ * Y)) ^ 2 := by positivity
  have p₃ : 0 ≤ (ε ^ 3) ^ 2 * K ^ 2 * q ^ 4 := by positivity
  linarith only [a₀, a₁, a₂, a₃, hsq, p₀, p₁, p₂, p₃]

/-- One step of the induction in the spatial order, for all radial orders. -/
theorem exists_high_step (j l : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) {c₀ A B : ℝ} (hc₀ : 0 ≤ c₀) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ B' ≥ B, ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) →
      (∀ m, 1 ≤ m → m + l ≤ j → S.IsInitialBound ε C R₀ r o m l (ε ^ 3 * (c₀ * layerLog R₀))) →
      (∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsLowBound ε C R₀ r o j (j + 1) A t) →
      (∀ t ∈ Ioc (ε ^ 2 * R₀) s, S.IsHighBound ε C R₀ r o j l B t) →
      S.IsHighBound ε C R₀ r o j (l + 1) B' s := by
  obtain ⟨Q, hQ, R₁, hR₁, ε₁, hε₁, h⟩ := exists_high_word_estimate j l hj hc hC hCκ
  obtain ⟨c', hcc', ε₂, hε₂, hε₂1, hframe⟩ := exists_isFrame j hj hc
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨R₂, hR₂, ε₃, hε₃, hthr⟩ := outgoing_twoLevel_budget_threshold j A hA₀
  have hc'1 : 1 ≤ c' := hc.trans hcc'
  set N := wordCount j
  have hN : 0 ≤ N := wordCount_nonneg j
  set K := sourceConstant c' j
  have hK : 0 ≤ K := sourceConstant_nonneg (zero_le_one.trans hc'1) j
  set q := outgoingCapConstant j
  set D := capConstant j
  have hD : 0 ≤ D := capConstant_nonneg j
  let W := c₀ + K * (3 * (1 + 2 * N * B + 5 * N * (A + D) + N * D) + 3 * N * B +
    3 * N * (A * B) + 3 * q ^ 2)
  let B' := B + Q * W
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hBB' : B ≤ B' := le_add_of_nonneg_right (by positivity)
  refine ⟨B', hBB', max R₁ R₂, le_max_of_le_left hR₁, min (min ε₁ ε₂) (ε₃ / 2), by positivity, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot hinit hlow hhigh y z hz hm hzl
  have hεp := hS.pos
  have hR1 := hS.layer
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR1
  have hs₀ := hS.initial_pos
  have hεa := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεd : ε < ε₃ := by linarith only [hε.trans (min_le_right _ _), hε₃]
  have hε1 : ε ≤ 1 := hεb.trans hε₂1
  have hL := one_le_outgoingLog hεp hRp hS.start.le
  have hΛ := one_le_layerLog hR1
  have hhs := hhigh s ⟨hS.start, le_rfl⟩
  set L := outgoingBootstrapLog ε R₀ s with hLdef
  set Λ := layerLog R₀
  set P := L ^ (j + 1)
  have hP : 1 ≤ P := one_le_pow₀ hL
  have hΛ₀ := zero_le_one.trans hΛ
  have hP₀ := zero_le_one.trans hP
  set Y := highSize ε R₀ B j l s with hYdef
  have hYe : Y = B * (Λ ^ (l + 1) * P ^ l) := rfl
  have hY : 0 ≤ Y := by rw [hYe]; positivity
  set T := Λ ^ (l + 1 + 1) * P ^ (l + 1)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ) (one_le_pow₀ hP)
  have hYT : Y ≤ B * T := by
    rw [hYe]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hΛ (Nat.le_succ _))
      (pow_le_pow_right₀ hP (Nat.le_succ _)) (by positivity) (by positivity)) hB₀
  have hB'T : highSize ε R₀ B' j (l + 1) s = B' * T := rfl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hzl with hlt | heq
  · obtain ⟨k₁, k₂, k₃⟩ := hhs y z hz hm hlt
    have hle : ε ^ 3 * Y ≤ ε ^ 3 * highSize ε R₀ B' j (l + 1) s := by
      rw [hB'T]
      exact mul_le_mul_of_nonneg_left (hYT.trans (mul_le_mul_of_nonneg_right hBB'
        (zero_le_one.trans hT))) (by positivity)
    exact ⟨k₁.trans hle, fun v ↦ (k₂ v).trans hle,
      k₃.trans (pow_le_pow_left₀ (by positivity) hle 2)⟩
  · have hcard := chartRadial_add_spatial z
    obtain ⟨m, hzm⟩ : ∃ m, chartRadial z = m := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := hzm ▸ hm
    have hml : m + l ≤ j := by omega
    let Ξ := A * (Λ * P)
    have hΞ : 0 ≤ Ξ := by dsimp only [Ξ]; positivity
    have hF : 0 ≤ fixedPart j Y Ξ := by unfold fixedPart; positivity
    obtain ⟨hGi, hG⟩ := integral_budget_le (l := l) (y := y) hS hm1 hF hΞ hY
      fun z' h₁ h₂ h₃ ↦ (hhs y z' h₁ h₂ h₃).2.2
    set Z := ε ^ 3 * (K * (3 * fixedPart j Y Ξ + 3 * N * Y + 3 * N * (Ξ * Y) + 3 * q ^ 2))
    have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
    have hres := h hεa ((le_max_left _ _).trans hR) hS hboot hm1 hml
      (by positivity : 0 ≤ ε ^ 3 * (c₀ * Λ)) (hinit m hm1 hml) y hGi hZ hG ?_ z hzm heq
    · have hfin : Q * (ε ^ 3 * (c₀ * Λ) + Z) ≤ ε ^ 3 * highSize ε R₀ B' j (l + 1) s := by
        have hΛT : Λ ≤ T := by
          refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP))
          exact le_self_pow₀ hΛ (by omega)
        have hΞT : Ξ ≤ A * T := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (le_self_pow₀ hΛ (by omega))
            (le_self_pow₀ hP (by omega)) hP₀ (by positivity)) hA₀
        have hΞY : Ξ * Y = A * B * T := by
          rw [hYe]
          dsimp only [Ξ, T]
          ring
        have hFT : fixedPart j Y Ξ ≤ (1 + 2 * N * B + 5 * N * (A + D) + N * D) * T := by
          have b₁ := mul_le_mul_of_nonneg_left hYT (by positivity : 0 ≤ 2 * N)
          have b₂ := mul_le_mul_of_nonneg_left hΞT (by positivity : 0 ≤ 5 * N)
          have b₃ := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 5 * N * D + N * D)
          unfold fixedPart
          linarith only [hT, b₁, b₂, b₃]
        have hZT : c₀ * Λ + K * (3 * fixedPart j Y Ξ + 3 * N * Y + 3 * N * (Ξ * Y) + 3 * q ^ 2) ≤
            W * T := by
          have b₁ := mul_le_mul_of_nonneg_left hΛT hc₀
          have b₂ := mul_le_mul_of_nonneg_left hYT (by positivity : 0 ≤ 3 * N)
          have b₃ := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 3 * q ^ 2)
          have b₄ : 3 * fixedPart j Y Ξ + 3 * N * Y + 3 * N * (Ξ * Y) + 3 * q ^ 2 ≤
              (3 * (1 + 2 * N * B + 5 * N * (A + D) + N * D) + 3 * N * B + 3 * N * (A * B) +
                3 * q ^ 2) * T := by
            rw [hΞY]
            linarith only [hFT, b₂, b₃]
          have b₅ := mul_le_mul_of_nonneg_left b₄ hK
          dsimp only [W]
          linarith only [b₁, b₅]
        have hBT : 0 ≤ B * T := mul_nonneg hB₀ (zero_le_one.trans hT)
        have b₆ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZT hQ)
          (by positivity : 0 ≤ ε ^ 3)
        have b₇ := mul_nonneg (by positivity : 0 ≤ ε ^ 3) hBT
        rw [hB'T]
        dsimp only [B', Z]
        linarith only [b₆, b₇]
      have hX₀ : 0 ≤ Q * (ε ^ 3 * (c₀ * Λ) + Z) := by positivity
      simp only [chartSize_eq_slab]
      exact ⟨hres.1.trans hfin, fun v ↦ (hres.2.1 v).trans hfin,
        hres.2.2.trans (pow_le_pow_left₀ hX₀ hfin 2)⟩
    · intro t ht z' h₁ h₂
      have hz' : card z' ≤ j := by
        have := chartRadial_add_spatial z'
        omega
      have hbt := hboot t ht
      have hlt := hlow t ⟨ht.1, ht.2.le⟩
      obtain ⟨_, _, hfr⟩ := hframe hεb hS t ht hbt
      have hLt := one_le_outgoingLog hεp hRp ht.1.le
      have hLs := outgoingLog_mono hεp hRp ht.1.le ht.2.le
      set Lt := outgoingBootstrapLog ε R₀ t
      have hΞ1 : 1 ≤ A * (Λ * Lt ^ (j + 1)) := one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hΛ (one_le_pow₀ hLt))
      have hPt : Lt ^ (j + 1) ≤ P := pow_le_pow_left₀ (zero_le_one.trans hLt) hLs _
      have hΞt : A * (Λ * Lt ^ (j + 1)) ≤ Ξ :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPt hΛ₀) hA₀
      have hcapt : A * (Λ * Lt ^ (j + 1)) ≤ outgoingBootstrapCap j ε R₀ t := by
        have b₁ := hthr ((le_max_right _ _).trans hR) hεp hεd ht.1.le (ht.2.le.trans hS.stop)
          (n := 1) (d := j + 1) (by omega) (by nlinarith only [Nat.zero_le j])
        have b₂ : 0 ≤ outgoingBootstrapRemainder j A ε R₀ t := by
          have : 0 ≤ Lt := zero_le_one.trans hLt
          unfold outgoingBootstrapRemainder
          positivity
        rw [pow_one] at b₁
        have b₃ : A * (1 + Real.log R₀) * Lt ^ (j + 1) = A * (Λ * Lt ^ (j + 1)) := mul_assoc _ _ _
        linarith only [b₁, b₂, b₃]
      have hwords {z : Multiset ChartMixed} (hz : card z ≤ j) : chartSpatial z < j + 1 := by
        have := chartRadial_add_spatial z
        omega
      obtain ⟨hr, hFr⟩ := hfr hΞ1 hcapt fun y z hz h ↦ (hlt y z hz h (hwords hz)).1.trans_eq (by
        rw [mul_assoc A])
      have hlowt : ∀ z, card z ≤ j → chartRadial z = 0 →
          chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤ ε ^ 2 * Ξ ∧
            ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤ √t * (ε ^ 2 * Ξ) := by
        intro z hz h
        obtain ⟨b₁, b₂⟩ := hlt y z hz h (hwords hz)
        have b₃ : ε ^ 2 * (A * Λ * Lt ^ (j + 1)) ≤ ε ^ 2 * Ξ :=
          mul_le_mul_of_nonneg_left ((mul_assoc _ _ _).trans_le hΞt) (sq_nonneg ε)
        exact ⟨b₁.trans b₃, fun v ↦ (b₂ v).trans
          (mul_le_mul_of_nonneg_left b₃ (Real.sqrt_nonneg t))⟩
      have hhight : ∀ z, card z ≤ j → chartRadial z = m → chartSpatial z < l →
          ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤ ε ^ 3 * Y := by
        intro z hz h h' v
        refine ((hhigh t ⟨ht.1, ht.2.le⟩ y z hz (by omega) h').2.1 v).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hPt l) (by positivity)) hB₀
      have hbud := high_budget_le (l := l) hm1 hR1 ht.1.le hY hr hbt hΞt hlowt hhight
      have hbud₀ := budget_nonneg hεp.le (zero_le_one.trans hr.one_le_size) hr.time_pos.le S o
        (chartRadius C ε R₀ r t) (outgoingBootstrapCap j ε R₀ t) j m l y
      have hsq := (pow_le_pow_left₀ hbud₀ hbud 2).trans (three_sq_le _ _ _)
      have hV := sq_velocityPart_le S o (chartRadius C ε R₀ r t) t j m l Ξ y
      have hall {n : ℝ} (hn₀ : 0 ≤ n) (hn : n ≤ K * S.budget ε (A * (Λ * Lt ^ (j + 1)))
          (outgoingBootstrapCap j ε R₀ t) o (chartRadius C ε R₀ r t) t j m l y) :
          n ^ 2 ≤ K ^ 2 * (3 * (ε ^ 3 * fixedPart j Y Ξ) ^ 2) +
            (K ^ 2 * (3 * (2 * N)) *
              ∑ z ∈ lowerWords j m l, chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2 +
            (K ^ 2 * (3 * (2 * N * Ξ ^ 2)) *
              ∑ z ∈ lowerWords j (m + 1) l, chartSize o (chartRadius C ε R₀ r t) t S.w y z ^ 2 +
            K ^ 2 * (3 * (ε ^ 3) ^ 2) * (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t) ^ 2)) := by
        have b₁ := pow_le_pow_left₀ hn₀ hn 2
        rw [mul_pow] at b₁
        have b₂ := mul_le_mul_of_nonneg_left (hsq.trans (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hV (by norm_num))) le_rfl)) (sq_nonneg K)
        refine (b₁.trans b₂).trans_eq ?_
        rw [mul_pow (ε ^ 3) (outgoingBootstrapCap j ε R₀ t ^ 2 * ε / t)]
        ring
      have hη := hS.lift_le hε1 hcc' hc'1
      rw [bootSlabDisk_eq]
      exact ⟨hall (chartNorm_nonneg _ _ _) (velocityRest_le hr hFr hη hz' h₁ h₂ y).2,
        fun v ↦ hall (chartNorm_nonneg _ _ _) (gradientRest_le hr hFr hη hz' h₁ h₂ v y).2⟩

end ChartSystem

end NLW
