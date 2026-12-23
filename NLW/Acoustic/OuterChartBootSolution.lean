module

public import NLW.Acoustic.OuterChartBootForce
public import NLW.Acoustic.OuterChartBootScalar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bootstrap bounds for the outgoing chart system

Section 4.4, (4.26): solutions of the undifferentiated system on the shrinking disks of (4.22), the
bootstrap bounds on all words with at most `j` letters, and the resulting bounds at one time. The
reciprocal term of the time coefficient satisfies the bounds of the velocity difference.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

theorem IsChartKnown.mono {ε c c' ρ t : ℝ} {o : ℝ × ℝ} {K : ℕ} {u : ChartJet} (hu : IsChartKnown c ε o ρ t K u)
    (hε : 0 ≤ ε) (hc : c ≤ c') : IsChartKnown c' ε o ρ t K u :=
  ⟨hu.cont, fun z hz x hx ↦ (hu.bound z hz x hx).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hε _))⟩

theorem IsChartKnown.lower {ε c ρ t : ℝ} {o : ℝ × ℝ} {K K' : ℕ} {u : ChartJet} (hu : IsChartKnown c ε o ρ t K u)
    (h : K' ≤ K) : IsChartKnown c ε o ρ t K' u :=
  ⟨fun z hz ↦ hu.cont z (hz.trans h), fun z hz x hx ↦ hu.bound z (hz.trans h) x hx⟩

namespace ChartSystem

/-- The radius of the disk at time `t`. -/
@[expose] noncomputable def chartRadius (C ε R₀ r t : ℝ) : ℝ := r - outgoingReach C ε R₀ t

/-- A solution of (4.19) on the disks of (4.22) for `s₀ = ε² R₀ ≤ t ≤ s`, with coefficients bounded
as in (4.20). The disks keep radius at least three, and the slow transport is `O(ε)` with the
constant used in (4.22). No bound on the unknown fields is included. -/
structure IsBootSolution (S : ChartSystem) (ε c κ C R₀ r s : ℝ) (o : ℝ × ℝ)
    (k : Fin 2 → Fin 2 → ℝ) (j : ℕ) : Prop where
  pos : 0 < ε
  layer : 1 ≤ R₀
  reach : 4 ≤ C
  start : ε ^ 2 * R₀ < s
  stop : s ≤ 3 / 2
  radius : ∀ t ∈ Icc (ε ^ 2 * R₀) s, 3 ≤ chartRadius C ε R₀ r t
  system : S.IsSystem ε c (ε ^ 2 * R₀) s (j + 1) (bootLift ε k) (bootSlabDisk C ε R₀ r o)
  lift : ∀ i v, |k i v| ≤ c
  slow : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t, ∀ i,
    |S.T₀ (Sum.inr i) / ε + S.T₁ (Sum.inr i) 0 t x| ≤ κ / 2 * ε

/-- The bounds (4.26) at time `t`, for all words with at most `j` letters and all centers of the
weight. -/
@[expose] def IsBootBound (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (j : ℕ) (t : ℝ) : Prop :=
  ∀ y z, card z ≤ j →
    chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤
        chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z) ∧
      ∀ v, chartSize o (chartRadius C ε R₀ r t) t (S.p v) y z ≤
        √t * chartBound ε (outgoingBootstrapCap j ε R₀ t) t (chartRadial z)

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j : ℕ}

theorem IsBootSolution.initial_pos (h : S.IsBootSolution ε c κ C R₀ r s o k j) :
    0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos h.pos) (zero_lt_one.trans_le h.layer)

/-- Restriction to a shorter time interval. -/
theorem IsSystem.restrict {a b b' : ℝ} {K : ℕ} {η : BootLetter → Fin 2 → ℝ}
    {V : ℝ → Set BootPlane} (h : S.IsSystem ε c a b K η V) (hb : b' ≤ b) :
    S.IsSystem ε c a b' K η V := by
  have hI : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl hb
  have hO : Ioo a b' ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hb
  have hj {u : ChartJet} (hu : IsChartJet ε a b K u) : IsChartJet ε a b' K u :=
    hu.subinterval hb
  have hc {u : ChartJet} (hu : IsChartCoefficient c ε a b K V u) :
      IsChartCoefficient c ε a b' K V u :=
    ⟨hj hu.jet, fun z hz t ht x hx ↦ hu.bound z hz t (hI ht) x hx⟩
  exact ⟨hj h.jet_w, hj h.jet_q, fun v ↦ hj (h.jet_p v), hc h.coef_a, hc h.coef_u, hc h.coef_d,
    hc h.coef_c, hc h.coef_g, hc h.coef_f, fun i ↦ hc (h.coef_T₁ i), hc h.coef_kc, hc h.coef_mc,
    fun i ↦ hc (h.coef_kT i), fun i ↦ hc (h.coef_mT i), fun t ht ↦ h.velocity t (hO ht),
    fun t ht ↦ h.gradient t (hO ht), fun t ht ↦ h.reciprocal t (hO ht),
    fun t ht ↦ h.primitive_c t (hO ht), fun t ht ↦ h.primitive_T t (hO ht)⟩

theorem IsBootSolution.restrict (h : S.IsBootSolution ε c κ C R₀ r s o k j) {s' : ℝ}
    (h₀ : ε ^ 2 * R₀ < s') (hs : s' ≤ s) : S.IsBootSolution ε c κ C R₀ r s' o k j :=
  ⟨h.pos, h.layer, h.reach, h₀, hs.trans h.stop, fun t ht ↦ h.radius t ⟨ht.1, ht.2.trans hs⟩,
    h.system.restrict hs, h.lift, fun t ht ↦ h.slow t ⟨ht.1, ht.2.trans_le hs⟩⟩

theorem IsBootSolution.level_cont (h : S.IsBootSolution ε c κ C R₀ r s o k j) :
    ContinuousOn (bootLevel C ε R₀ r) (Icc (ε ^ 2 * R₀) s) := fun τ hτ ↦
  ((isBootDisk_chart (s := s) (by linarith only [h.reach] : 0 ≤ C) h.pos
    (zero_lt_one.trans_le h.layer) o r).level_deriv τ hτ).continuousAt.continuousWithinAt

theorem continuous_height (o : ℝ × ℝ) : Continuous fun x : BootPlane ↦ -bootRadius o x.2 :=
  ((continuous_bootRadius o).comp continuous_snd).neg

theorem IsBootSolution.known (_ : S.IsBootSolution ε c κ C R₀ r s o k j) {u : ChartJet}
    (hu : IsChartCoefficient c ε (ε ^ 2 * R₀) s (j + 1) (bootSlabDisk C ε R₀ r o) u)
    (ht : t ∈ Ioo (ε ^ 2 * R₀) s) :
    IsChartKnown c ε o (chartRadius C ε R₀ r t) t (j + 1) u := by
  have hs := hu.jet.slice ht
  refine ⟨fun z hz ↦ hs.cont z hz, fun z hz x hx ↦ hu.bound z hz t ⟨ht.1.le, ht.2.le⟩ x ?_⟩
  rw [bootSlabDisk_eq]
  exact hx

section Weight

variable {μ Ξ : ℝ}

/-- The bootstrap bounds form an admissible weight. -/
theorem isChartWeight_bound (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : 0 ≤ μ) (hsmall : ε ^ 2 * μ ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 3 / 2) (hεt : ε ≤ √t) (K : ℕ) :
    IsChartWeight 2 ε K (chartBound ε μ t) := by
  have hst := Real.sqrt_pos.mpr ht
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  have hA : 0 ≤ ε ^ 2 * μ := by positivity
  have hB : 0 ≤ ε ^ 3 * μ / √t := by positivity
  have hBA : ε ^ 3 * μ / √t ≤ ε ^ 2 * μ := by
    rw [div_le_iff₀ hst]
    have := mul_le_mul_of_nonneg_left hεt hA
    linarith only [this]
  have hn (i : ℕ) : 0 ≤ chartBound ε μ t i := by unfold chartBound; split_ifs <;> assumption
  have hle (i : ℕ) : chartBound ε μ t i ≤ ε ^ 2 * μ := by
    unfold chartBound; split_ifs; exacts [le_rfl, hBA]
  have hpos {i : ℕ} (hi : 1 ≤ i) : chartBound ε μ t i = ε ^ 3 * μ / √t := ite_eq_right (by omega)
  refine ⟨hn, fun i k _ ↦ ?_, fun i k _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_zero, one_mul, zero_add]
      linarith only [hn k]
    · rw [hpos (by omega : 1 ≤ i + k)]
      have h₁ : ε ^ i ≤ ε := by
        calc
          ε ^ i ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hi
          _ = ε := pow_one ε
      refine (mul_le_mul h₁ (hle k) (hn k) hε.le).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hst]
      have := mul_le_mul_of_nonneg_left hst2 (by positivity : 0 ≤ ε ^ 3 * μ)
      linarith only [this]
  · have h1 (i : ℕ) := (hle i).trans hsmall
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [zero_add]
      have := mul_le_of_le_one_left (hn k) (h1 0)
      linarith only [this, hn k]
    · rw [hpos (by omega : 1 ≤ i + k), hpos hi]
      have := mul_le_of_le_one_right hB (h1 k)
      linarith only [this, hB]

/-- The weight which records the size of the undifferentiated velocity. -/
theorem isChartWeight_plain (hε : 0 < ε) (hε1 : ε ≤ 1) (hΞ : 0 ≤ Ξ) (hsmall : ε ^ 2 * Ξ ≤ 1)
    (K : ℕ) : IsChartWeight 2 ε K fun i ↦ if i = 0 then ε ^ 2 * Ξ else 1 := by
  have hA : 0 ≤ ε ^ 2 * Ξ := by positivity
  have hn (i : ℕ) : 0 ≤ if i = 0 then ε ^ 2 * Ξ else (1 : ℝ) := by
    split_ifs
    exacts [hA, zero_le_one]
  have hle (i : ℕ) : (if i = 0 then ε ^ 2 * Ξ else (1 : ℝ)) ≤ 1 := by
    split_ifs
    exacts [hsmall, le_rfl]
  refine ⟨hn, fun i k _ ↦ ?_, fun i k _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [pow_zero, one_mul, zero_add]
      linarith only [hn k]
    · rw [ite_eq_right (by omega : ¬i + k = 0)]
      have := (mul_le_of_le_one_left (hn k) (pow_le_one₀ hε.le hε1 : ε ^ i ≤ 1)).trans (hle k)
      linarith only [this]
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [zero_add]
      have := mul_le_of_le_one_left (hn k) (hle 0)
      linarith only [this, hn k]
    · rw [ite_eq_right (by omega : ¬i + k = 0)]
      have := (mul_le_of_le_one_left (hn k) (hle i)).trans (hle k)
      linarith only [this]

end Weight

/-- The constant of local embedding on the disks. -/
@[expose] noncomputable def chartSup : ℝ := chartEmbed * chartSpareCount

theorem chartSup_nonneg : 0 ≤ chartSup :=
  mul_nonneg chartEmbed_nonneg (zero_le_one.trans one_le_chartSpareCount)

/-- Local embedding of a field with the bootstrap bounds. -/
theorem sup_le_of_size {ρ B : ℝ} {K i : ℕ} {u : ChartJet} (hu : IsChartField t K u) (hρ : 3 ≤ ρ)
    {z : Multiset ChartMixed} (hz : card z + 4 ≤ K) (hi : chartRadial z = i)
    (hB : ∀ y z', card z' ≤ K → chartRadial z' = i → chartSize o ρ t u y z' ≤ B)
    {x : BootPlane} (hx : x ∈ chartDisk o ρ) : |u z t x| ≤ chartSup * B :=
  IsChartSlice.abs_le_of_forall hu hz hρ (fun y σ hσ ↦
    hB y (σ + z) ((spare_add hσ z).2.trans hz) ((spare_add hσ z).1.trans hi)) hx

/-- Section 4.4, after (4.26): the coefficient bounds and the bounds of all fields at one time,
including the reciprocal term, follow from the bootstrap bounds at that time when `ε` is small. The
size of the velocity without radial derivatives may be replaced by a smaller `Ξ`. -/
theorem exists_isFrame (j : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) :
    ∃ c' ≥ c, ∃ ε₁ > (0 : ℝ), ε₁ ≤ 1 ∧ ∀ {ε κ C R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → S.IsBootSolution ε c κ C R₀ r s o k j →
      ∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t →
        ε ≤ √t ∧ (∀ x ∈ bootSlabDisk C ε R₀ r o t, |S.w 0 t x| ≤ 1 / 4) ∧
        ∀ {Ξ : ℝ}, 1 ≤ Ξ → Ξ ≤ outgoingBootstrapCap j ε R₀ t →
        (∀ y z, card z ≤ j → chartRadial z = 0 →
          chartSize o (chartRadius C ε R₀ r t) t S.w y z ≤ ε ^ 2 * Ξ) →
        IsRange ε c' Ξ (outgoingBootstrapCap j ε R₀ t) (chartRadius C ε R₀ r t) t j ∧
          S.IsFrame ε c' Ξ (outgoingBootstrapCap j ε R₀ t) o (chartRadius C ε R₀ r t) t j := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨Q, hQ, hrec⟩ := exists_reciprocal_bound j hj hc₀ (one_le_two : (1 : ℝ) ≤ 2)
  let D := Real.exp (1 / 2) * 2 ^ (2 * (j + 3) ^ 2) * ((2 * (j + 3) ^ 2).factorial : ℝ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE := chartSup_nonneg
  refine ⟨c + Q, le_add_of_nonneg_right (zero_le_one.trans hQ),
    1 / (4 * (1 + c) * (1 + 2 * D) * (1 + chartSup)), by positivity, ?_, ?_⟩
  · refine (div_le_one (by positivity)).mpr ?_
    have h₁ : 1 ≤ 4 * (1 + c) * (1 + 2 * D) := by nlinarith only [hD, hc₀, mul_nonneg hc₀ hD]
    exact one_le_mul_of_one_le_of_one_le h₁ (by linarith only [hE])
  intro ε κ C R₀ r s S o k hε₁ hS t ht hboot
  have hε := hS.pos
  have hR := hS.layer
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR
  have hs₀ := hS.initial_pos
  have htp : 0 < t := hs₀.trans ht.1
  have hst := Real.sqrt_pos.mpr htp
  have ht' : t ≤ 3 / 2 := ht.2.le.trans hS.stop
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  set μ := outgoingBootstrapCap j ε R₀ t
  have hμ : 0 < μ := outgoingCap_pos j hε hRp ht.1.le
  -- The smallness of `ε`.
  have hεm := (le_div_iff₀ (by positivity : 0 < 4 * (1 + c) * (1 + 2 * D) * (1 + chartSup))).mp hε₁
  have hprod {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (h : ε * (4 * (1 + u) * (1 + 2 * v) * (1 + w)) ≤ 1) :
      ε ≤ 1 ∧ ε * u ≤ 1 / 4 ∧ ε * (2 * v) ≤ 1 / 4 ∧ w * (ε * (2 * v)) ≤ 1 / 4 := by
    have a₁ := mul_nonneg hε.le hu
    have a₂ := mul_nonneg hε.le hv
    have a₃ := mul_nonneg hε.le hw
    have a₄ := mul_nonneg a₁ hv
    have a₅ := mul_nonneg a₁ hw
    have a₆ := mul_nonneg a₂ hw
    have a₇ := mul_nonneg a₄ hw
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h, a₁, a₂, a₃, a₄, a₅, a₆, a₇, hε]
  obtain ⟨hε1, hεc, hεD, hεE⟩ := hprod hc₀ hD hE hεm
  have hcap : ε * μ / √t ≤ D := outgoingCap_div_sqrt_le j hε hR ht.1.le
  have hμs : ε ^ 2 * μ ≤ ε * (2 * D) := by
    have h₁ := (div_le_iff₀ hst).mp hcap
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hst2 hD)) hε.le
    linarith only [h₂]
  have hμ1 : ε ^ 2 * μ ≤ 1 := by linarith only [hμs, hεD]
  have hlayer : ε ≤ √t := by
    refine Real.le_sqrt_of_sq_le ?_
    have := le_mul_of_one_le_right (sq_nonneg ε) hR
    linarith only [this, ht.1]
  have hρ := hS.radius t ⟨ht.1.le, ht.2.le⟩
  have hfield {u : ChartJet} (hu : IsChartJet ε (ε ^ 2 * R₀) s (j + 1) u) :
      IsChartField t (j + 1) u := hu.slice ht
  have hfw := hfield hS.system.jet_w
  have hfq := hfield hS.system.jet_q
  have hw₀ : ∀ x ∈ chartDisk o (chartRadius C ε R₀ r t), |S.w 0 t x| ≤ 1 / 4 := by
    intro x hx
    refine (sup_le_of_size (hfw.mono (Nat.le_succ j)) hρ (z := 0) (i := 0) (B := ε ^ 2 * μ)
      (by rw [card_zero]; omega) rfl (fun y z' h₁ h₂ ↦ ?_) hx).trans ?_
    · refine (hboot y z' h₁).1.trans_eq ?_
      rw [h₂]
      exact ite_eq_left rfl
    · exact (mul_le_mul_of_nonneg_left hμs hE).trans hεE
  refine ⟨hlayer, fun x hx ↦ hw₀ x (by rw [bootSlabDisk_eq] at hx; exact hx), ?_⟩
  intro Ξ hΞ hΞμ hplain
  have hΞ₀ : 0 ≤ Ξ := zero_le_one.trans hΞ
  have hΞ1 : ε ^ 2 * Ξ ≤ 1 := (mul_le_mul_of_nonneg_left hΞμ (sq_nonneg ε)).trans hμ1
  have hku := (hS.known hS.system.coef_u ht).lower (Nat.le_succ j)
  have hrel (z : Multiset ChartMixed) (hz : card z ≤ j) (x : BootPlane)
      (hx : x ∈ chartDisk o (chartRadius C ε R₀ r t)) :=
    hS.system.reciprocal_word (H := bootLevel C ε R₀ r) (height := fun x ↦ -bootRadius o x.2) hε.ne'
      hS.level_cont (continuous_height o) (s := z) (by omega) ht (x := x) (by
        have h : x ∈ bootSlabDisk C ε R₀ r o t := by rw [bootSlabDisk_eq]; exact hx
        exact h)
  have hq₁ := hrec hε.le hε1 hεc hρ hku (hfw.mono (Nat.le_succ j)) (hfq.mono (Nat.le_succ j))
    (isChartWeight_bound hε hε1 hμ.le hμ1 htp ht' hlayer j) hrel hw₀
    fun y z hz ↦ (hboot y z hz).1
  have hq₂ := hrec hε.le hε1 hεc hρ hku (hfw.mono (Nat.le_succ j)) (hfq.mono (Nat.le_succ j))
    (isChartWeight_plain hε hε1 hΞ₀ hΞ1 j) hrel hw₀ fun y z hz ↦ by
      split_ifs with h
      · exact hplain y z hz h
      · refine (hboot y z hz).1.trans ?_
        rw [chartBound, ite_eq_right h, div_le_iff₀ hst]
        have h₁ := mul_le_mul_of_nonneg_left hlayer (by positivity : 0 ≤ ε ^ 2 * μ)
        have h₂ := mul_le_mul_of_nonneg_right hμ1 hst.le
        linarith only [h₁, h₂]
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hcQ : c ≤ c + Q := le_add_of_nonneg_right hQ₀
  have hQc : Q ≤ c + Q := le_add_of_nonneg_left hc₀
  have hr : IsRange ε (c + Q) Ξ μ (chartRadius C ε R₀ r t) t j :=
    ⟨hε, hε1, hc.trans hcQ, hΞ, hμ.le, hρ, htp, ht', hlayer, hj⟩
  have kn {u : ChartJet} (hu : IsChartCoefficient c ε (ε ^ 2 * R₀) s (j + 1)
      (bootSlabDisk C ε R₀ r o) u) := (hS.known hu ht).mono hε.le hcQ
  refine ⟨hr, kn hS.system.coef_a, kn hS.system.coef_c, kn hS.system.coef_d, kn hS.system.coef_g,
    kn hS.system.coef_f, fun i ↦ kn (hS.system.coef_T₁ i), hfw, hfq,
    fun v ↦ hfield (hS.system.jet_p v), fun y z hz ↦ (hboot y z hz).1, hplain,
    fun y z hz ↦ (hq₁ y z hz).trans (mul_le_mul_of_nonneg_right hQc (hr.chartBound_nonneg _)),
    fun y z hz h ↦ ?_⟩
  have h' := hq₂ y z hz
  rw [ite_eq_left h] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hQc (by positivity))

end ChartSystem

end NLW
