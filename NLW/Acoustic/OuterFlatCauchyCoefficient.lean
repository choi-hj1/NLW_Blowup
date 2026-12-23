module

public import NLW.Acoustic.OuterFlatCauchyTame
public import NLW.Acoustic.OuterChartBootSmall

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient estimates on the angular charts

Section 6.3, (6.9), for the outgoing solutions in the angular charts: with weights `ε ^ (1 / 2)` for
each spatial chart derivative and `ε ^ (9 / 4)` for each `∂ₛ`, the derivatives of positive order of
the time coefficient `A` are `O(ε ^ (9 / 4))`, and `∂ₛ A` is bounded. The derivatives of the
reaction coefficient, taken in `ε² ∂ₛ` and the chart coordinates, are bounded. The hypotheses are
(4.23), `|w| ≤ 1 / 4` for the velocity difference `w` and the bounds of the outgoing profiles. The
derivatives are those of the chart; the change to the rotations of the sphere is not made here.
-/

public section

namespace NLW

open Set Multiset
open scoped BigOperators Topology ContDiff

/-- A power of `ε` absorbs the logarithms of the bootstrap bounds, with a constant which
depends on `j` and `R₀`. -/
theorem exists_quarter_cap_le (j : ℕ) {R₀ : ℝ} (hR : 1 ≤ R₀) : ∃ K ≥ (1 : ℝ), ∀ {ε t : ℝ}, 0 < ε →
    ε ≤ 1 → ε ^ 2 * R₀ ≤ t → t ≤ 3 / 2 → ε ^ (1 / 4 : ℝ) * outgoingBootstrapCap j ε R₀ t ≤ K := by
  have hD := ChartSystem.capConstant_nonneg (2 * j + 3)
  set D := ChartSystem.capConstant (2 * j + 3)
  set ρ := R₀ ^ (1 / 8 : ℝ)
  have hρ : 1 ≤ ρ := Real.one_le_rpow hR (by norm_num)
  refine ⟨1 + ρ ^ 3 * (2 * D), le_add_of_nonneg_right (by positivity), ?_⟩
  intro ε t hε hε₁ ht ht'
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have htp : 0 < t := (mul_pos (sq_pos_of_pos hε) hR₀).trans_le ht
  have hst := Real.sqrt_pos.mpr htp
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  set l := outgoingBootstrapLog ε R₀ t
  have hl : 1 ≤ l := one_le_outgoingLog hε hR₀ ht
  have hcap : ε * outgoingBootstrapCap (2 * j + 3) ε R₀ t ≤ 2 * D := by
    have h₁ := (div_le_iff₀ hst).mp (outgoingCap_div_sqrt_le (2 * j + 3) hε hR ht)
    exact (h₁.trans (mul_le_mul_of_nonneg_left hst2 hD)).trans_eq (mul_comm _ _)
  set η := ε ^ (1 / 4 : ℝ)
  have hη : 0 ≤ η := Real.rpow_nonneg hε.le _
  have hη₄ : η ^ 4 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  set x := η * outgoingBootstrapCap j ε R₀ t with hx
  have hx₀ : 0 ≤ x := mul_nonneg hη (outgoingCap_pos j hε hR₀ ht).le
  have hx₄ : x ^ 4 = ρ ^ 3 * (ε * outgoingBootstrapCap (2 * j + 3) ε R₀ t) := by
    have e₁ : 2 * (2 * j + 3 + 3) ^ 2 = 2 * (j + 3) ^ 2 * 4 := by ring
    rw [hx, mul_pow, hη₄]
    unfold outgoingBootstrapCap
    rw [e₁, pow_mul]
    ring
  have hx₅ : x ^ 4 ≤ ρ ^ 3 * (2 * D) := by
    rw [hx₄]
    exact mul_le_mul_of_nonneg_left hcap (by positivity)
  rcases le_total x 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h₁ : x ≤ x ^ 4 := le_self_pow₀ h (by norm_num)
    linarith only [h₁, hx₅]

/-- Jets of multisets are words of lists. -/
theorem word_eq_jet {ε : ℝ} {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : List (Option BootLetter)) (t : ℝ) (x : BootPlane) :
    outerChartWord (outerChartLetter ε) u f (t, outerChartSection x) =
      outerChartJet ε f (u : Multiset ChartMixed) t x := by
  have hperm : u.Perm (u : Multiset ChartMixed).toList :=
    (Multiset.coe_eq_coe.mp (Multiset.coe_toList _)).symm
  exact congrFun (outerChartWord_perm hf hperm) _

/-- The bounds (4.23) for the velocity difference in the form of the word calculus. -/
theorem ChartSystem.IsOutControl.tame {O : OuterProfile} {F : OuterFrame} {ε : ℝ} {J j : ℕ}
    {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {Q C R₀ r t : ℝ} {o : ℝ × ℝ}
    (h : (O.jetSystem F ε J w p).IsOutControl Q ε C R₀ r o j t) (hw : ContDiff ℝ ∞ w) (hj : 4 ≤ j)
    (hδ : ε / √t ≤ 1) {x : BootPlane} (hx : x ∈ bootSlabDisk C ε R₀ r o t) :
    IsTameAt (j - 4) ε (ε / √t) (Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ t)) w
      (t, outerChartSection x) := by
  obtain ⟨_, h₀, h₁, _⟩ := h.2 x hx
  intro u hu
  have hc : card (u : Multiset ChartMixed) + 4 ≤ j := by
    rw [Multiset.coe_card]
    omega
  rw [word_eq_jet hw]
  set μ := outgoingBootstrapCap j ε R₀ t
  have hrad (hn : none ∈ u) : |outerChartJet ε w (u : Multiset ChartMixed) t x| ≤
      Q * (ε ^ 2 * μ) * (ε / √t) := by
    have h₂ : 1 ≤ chartRadial (u : Multiset ChartMixed) :=
      Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hn)
    refine (h₁ _ hc h₂).1.trans_eq ?_
    ring
  refine ⟨?_, hrad⟩
  by_cases hn : none ∈ u
  · refine (hrad hn).trans (mul_le_of_le_one_right ?_ hδ)
    have h₃ := (abs_nonneg _).trans (h₀ 0 (by simpa using hj) (by simp [chartRadial])).1
    exact h₃
  · exact (h₀ _ hc (Multiset.count_eq_zero.mpr hn)).1

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- Section 6.3, (6.9), on the angular charts. -/
theorem exists_coefficient_estimates {j : ℕ} (hj : 4 ≤ j) (h : OuterProfileBounds j ε Ω O F)
    {Q R₀ : ℝ} (hQ : 0 ≤ Q) (hR : 1 ≤ R₀) :
    ∃ K ≥ (0 : ℝ), ∀ i {J : ℕ} {C r t : ℝ} {o : ℝ × ℝ} {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}, ContDiff ℝ ∞ w →
      (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) → ε i ^ 2 * R₀ ≤ t → t ≤ 3 / 2 →
      ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r o j t →
      ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t, (t, outerChartSection x) ∈ Ω i →
      |w (t, outerChartSection x)| ≤ 1 / 4 →
      (∀ z : Multiset ChartMixed, 1 ≤ card z → card z + 4 ≤ j →
        ε i ^ (1 / 4 * chartRadial z + 1 / 2 * chartSpatial z : ℝ) *
          |((O i).jetSystem (F i) (ε i) J w p).A (ε i) z t x| ≤ K * ε i ^ (9 / 4 : ℝ)) ∧
      (∀ z : Multiset ChartMixed, 1 ≤ chartRadial z → card z + 4 ≤ j →
        |((O i).jetSystem (F i) (ε i) J w p).A (ε i) z t x| ≤ K * ε i ^ 2) ∧
      ∀ z : Multiset ChartMixed, card z + 4 ≤ j →
        |outerChartJet (ε i) (fun q ↦ ((O i).system (F i) (ε i) w p).c₀ q +
          ((O i).system (F i) (ε i) w p).c₁ q) z t x| ≤ K := by
  obtain ⟨Kμ, hKμ, hquarter⟩ := exists_quarter_cap_le j hR
  obtain ⟨Cu, hCu, hub⟩ := h.bounded_speed.nonneg_bound
  obtain ⟨Cs, hCs, hsb⟩ := h.bounded_speed_time.nonneg_bound
  obtain ⟨Ca, hCa, hab⟩ := h.bounded_a₁.nonneg_bound
  obtain ⟨Cr, hCr, hrb⟩ := h.bounded_reaction.nonneg_bound
  have hD := ChartSystem.capConstant_nonneg j
  set D := ChartSystem.capConstant j
  set n := j - 4 with hn
  -- The constants of the reciprocals and of the products.
  let K₁ := tameInverse (3 / 4) (2 * Cu) n
  let K₂ := tameInverse (1 / 2) (2 * Cu + Q * (2 * D)) n
  have hK₁ : 0 ≤ K₁ := tameInverse_nonneg (by norm_num) (by positivity) n
  have hK₂ : 0 ≤ K₂ := tameInverse_nonneg (by norm_num) (by positivity) n
  let Kq := 2 ^ n * (Q * (2 ^ n * (K₁ * K₂)))
  have hKq : 0 ≤ Kq := by positivity
  let Kc := 2 ^ n * (Q * (2 * D) * (2 ^ n * (2 * Cs * (2 ^ n * (2 ^ n * (K₁ * K₁) * K₂)))))
  have hKc : 0 ≤ Kc := by positivity
  refine ⟨(Ca + Kq) * Kμ + (1 + Ca + Kq * D) + (Cr + Kc), by positivity, ?_⟩
  intro i J C r t o w p hw hne ht ht' hctrl x hx hΩ hsm
  set z₀ : OuterChartPoint := (t, outerChartSection x) with hz₀
  obtain ⟨hε, hε₁⟩ := h.small i
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have htp : 0 < t := (mul_pos (sq_pos_of_pos hε) hR₀).trans_le ht
  have hst := Real.sqrt_pos.mpr htp
  have hst2 : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [ht']⟩
  set μ := outgoingBootstrapCap j (ε i) R₀ t
  have hμ : 0 < μ := outgoingCap_pos j hε hR₀ ht
  have hμ₁ : 1 ≤ μ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR (by norm_num))
    (one_le_pow₀ (one_le_outgoingLog hε hR₀ ht))
  have hcap : ε i * μ / √t ≤ D := outgoingCap_div_sqrt_le j hε hR ht
  set δ := ε i / √t with hδd
  have hδ : 0 ≤ δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hδd, div_le_one hst]
    exact Real.le_sqrt_of_sq_le ((le_mul_of_one_le_right (sq_nonneg _) hR).trans ht)
  have hεδ : ε i ≤ 2 * δ := by
    have h₁ : ε i = √t * δ := by rw [hδd, mul_div_cancel₀ _ hst.ne']
    have h₂ := mul_le_mul_of_nonneg_right hst2 hδ
    linarith only [h₁, h₂]
  have hμδ : μ * δ ≤ D := (by rw [hδd]; ring : μ * δ = ε i * μ / √t).trans_le hcap
  have hεμ : ε i ^ 2 * μ ≤ 2 * D := by
    have h₁ : ε i * μ ≤ D * √t := (div_le_iff₀ hst).mp hcap
    have h₂ := mul_le_mul_of_nonneg_left hst2 hD
    have h₃ := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hε.le hμ.le)
    linarith only [h₁, h₂, h₃]
  have hO := h.smooth i
  have hU : ContDiff ℝ ∞ ((O i).speed (F i) (ε i)) := hO.speed
  have hnj : n ≤ j := Nat.sub_le j 4
  -- Known functions gain `ε`, which is at most `2 δ`.
  have known {f : OuterChartPoint → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ContDiff ℝ ∞ f)
      (hb : ∀ u : List (Option BootLetter), u.length ≤ j →
        |outerChartWord (outerScaledLetter (ε i)) u f z₀| ≤ c) : IsTameAt n (ε i) δ (2 * c) f z₀ := by
    have k := isTameAt_of_scaled (n := n) hf hε.le hε₁ fun u hu ↦ hb u (hu.trans hnj)
    intro u hu
    obtain ⟨k₁, k₂⟩ := k u hu
    refine ⟨k₁.trans (by linarith only [hc]), fun hm ↦ (k₂ hm).trans ?_⟩
    have := mul_le_mul_of_nonneg_left hεδ hc
    linarith only [this]
  have tU := known hCu hU fun u hu ↦ hub u (hu.trans (Nat.le_succ j)) i z₀ hΩ
  have tS := known hCs (contDiff_outerChartTime hU) fun u hu ↦ hsb u hu i z₀ hΩ
  have tw : IsTameAt n (ε i) δ (Q * (ε i ^ 2 * μ)) w z₀ := hctrl.tame hw hj hδ₁ hx
  have hU34 : 3 / 4 ≤ (O i).speed (F i) (ε i) z₀ := (h.speed i z₀ hΩ).1
  have tUw : IsTameAt n (ε i) δ (2 * Cu + Q * (2 * D))
      (fun q ↦ (O i).speed (F i) (ε i) q + w q) z₀ :=
    (tU.add tw hU hw).mono hδ (add_le_add_right (mul_le_mul_of_nonneg_left hεμ hQ) _)
  have i₁ : IsTameAt n (ε i) δ K₁ (fun q ↦ ((O i).speed (F i) (ε i) q)⁻¹) z₀ :=
    tU.inv (by norm_num) hU (h.ne_zero i) (hU34.trans (le_abs_self _)) hδ
  have i₂ : IsTameAt n (ε i) δ K₂ (fun q ↦ ((O i).speed (F i) (ε i) q + w q)⁻¹) z₀ := by
    refine tUw.inv (by norm_num) (hU.add hw) hne ?_ hδ
    refine le_trans ?_ (le_abs_self _)
    linarith only [hU34, (abs_le.mp hsm).1]
  have s₁ : ContDiff ℝ ∞ fun q ↦ ((O i).speed (F i) (ε i) q)⁻¹ := hU.inv (h.ne_zero i)
  have s₂ : ContDiff ℝ ∞ fun q ↦ ((O i).speed (F i) (ε i) q + w q)⁻¹ := (hU.add hw).inv hne
  -- The reciprocal term.
  let q₀ : OuterChartPoint → ℝ := fun q ↦ w q * (((O i).speed (F i) (ε i) q)⁻¹ *
    ((O i).speed (F i) (ε i) q + w q)⁻¹)
  have hq₀ : ContDiff ℝ ∞ q₀ := hw.mul (s₁.mul s₂)
  have tq : IsTameAt n (ε i) δ (Kq * (ε i ^ 2 * μ)) q₀ z₀ :=
    (tw.mul (i₁.mul i₂ s₁ s₂ hδ) hw (s₁.mul s₂) hδ).mono hδ (le_of_eq (by simp only [Kq]; ring))
  have hAs : ContDiff ℝ ∞ ((O i).a₁ (F i) (ε i)) := h.bounded_a₁.1 i
  have ta : IsTameAt n (ε i) (ε i) Ca ((O i).a₁ (F i) (ε i)) z₀ :=
    isTameAt_of_scaled hAs hε.le hε₁ fun u hu ↦ hab u (hu.trans (hnj.trans (Nat.le_succ j))) i z₀ hΩ
  have hlen {z : Multiset ChartMixed} (hz : card z + 4 ≤ j) : z.toList.length ≤ n := by
    rw [Multiset.length_toList]
    omega
  have hmem {z : Multiset ChartMixed} (hz : 1 ≤ chartRadial z) : none ∈ z.toList := by
    rw [Multiset.mem_toList]
    exact Multiset.count_pos.mp hz
  have hA (z : Multiset ChartMixed) : ((O i).jetSystem (F i) (ε i) J w p).A (ε i) z t x =
      ChartJet.clock (ε i) z t x + (ε i ^ 2 * outerChartWord (outerChartLetter (ε i)) z.toList
        ((O i).a₁ (F i) (ε i)) z₀ + (-1) * outerChartWord (outerChartLetter (ε i)) z.toList q₀ z₀) := rfl
  -- The words with a radial letter.
  have radial (z : Multiset ChartMixed) (hz : 1 ≤ chartRadial z) (hz' : card z + 4 ≤ j) :
      |((O i).jetSystem (F i) (ε i) J w p).A (ε i) z t x| ≤ (1 + Ca + Kq * D) * ε i ^ 2 := by
    rw [hA]
    have h₁ : |ChartJet.clock (ε i) z t x| ≤ ε i ^ 2 := by
      have hz₁ : z ≠ 0 := by
        rintro rfl
        simp [chartRadial] at hz
      unfold ChartJet.clock
      rw [ite_eq_right hz₁]
      split_ifs
      · exact (abs_of_nonneg (sq_nonneg _)).le
      · rw [abs_zero]
        exact sq_nonneg _
    have h₂ : |ε i ^ 2 * outerChartWord (outerChartLetter (ε i)) z.toList
        ((O i).a₁ (F i) (ε i)) z₀| ≤ ε i ^ 2 * Ca := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (ta _ (hlen hz')).1 (sq_nonneg _)
    have h₃ : |(-1) * outerChartWord (outerChartLetter (ε i)) z.toList q₀ z₀| ≤
        Kq * D * ε i ^ 2 := by
      rw [abs_mul, abs_neg, abs_one, one_mul]
      refine ((tq _ (hlen hz')).2 (hmem hz)).trans ?_
      have k := mul_le_mul_of_nonneg_left hμδ (mul_nonneg hKq (sq_nonneg (ε i)))
      linarith only [k]
    refine (abs_add_le _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans ?_)
    linarith only
  -- The powers of `ε`.
  have hpow {a b : ℝ} (hab : a ≤ b) : ε i ^ b ≤ ε i ^ a :=
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ hab
  have hsplit : ε i ^ (1 / 4 : ℝ) * ε i ^ 2 = ε i ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε]
    norm_num
  have hhalf : ε i ^ (1 / 2 : ℝ) = ε i ^ (1 / 4 : ℝ) * ε i ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hε]
    norm_num
  have hq9 : 0 ≤ ε i ^ (9 / 4 : ℝ) := Real.rpow_nonneg hε.le _
  have hc₁ : 0 ≤ (Ca + Kq) * Kμ := by positivity
  have hc₂ : 0 ≤ 1 + Ca + Kq * D := by positivity
  have hc₃ : 0 ≤ Cr + Kc := by positivity
  refine ⟨fun z hz hz' ↦ ?_, fun z hz hz' ↦ ?_, fun z hz' ↦ ?_⟩
  · have hcard := chartRadial_add_spatial z
    have hs₀ : (0 : ℝ) ≤ chartSpatial z := Nat.cast_nonneg _
    have hr₀ : (0 : ℝ) ≤ chartRadial z := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos (chartRadial z) with h₀ | h₀
    · -- Only spatial letters.
      have hs₁ : (1 : ℝ) ≤ chartSpatial z := by
        rw [h₀, zero_add] at hcard
        rw [hcard]
        exact_mod_cast hz
      have hAz : |((O i).jetSystem (F i) (ε i) J w p).A (ε i) z t x| ≤
          (Ca + Kq) * (ε i ^ 2 * μ) := by
        rw [hA]
        have h₁ : ChartJet.clock (ε i) z t x = 0 := by
          have hz₁ : z ≠ 0 := by
            rintro rfl
            simp at hz
          have hz₂ : z ≠ {none} := by
            rintro rfl
            simp [chartRadial] at h₀
          unfold ChartJet.clock
          rw [ite_eq_right hz₁, ite_eq_right hz₂]
        have h₂ : |ε i ^ 2 * outerChartWord (outerChartLetter (ε i)) z.toList
            ((O i).a₁ (F i) (ε i)) z₀| ≤ Ca * (ε i ^ 2 * μ) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have k₁ := mul_le_mul_of_nonneg_left (ta _ (hlen hz')).1 (sq_nonneg (ε i))
          have k₂ := mul_le_mul_of_nonneg_left hμ₁ (mul_nonneg hCa (sq_nonneg (ε i)))
          linarith only [k₁, k₂]
        have h₃ := (tq _ (hlen hz')).1
        rw [h₁, zero_add]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (-1), abs_neg, abs_one, one_mul]
        linarith only [h₂, h₃]
      have h₁ : ε i ^ (1 / 4 * chartRadial z + 1 / 2 * chartSpatial z : ℝ) ≤ ε i ^ (1 / 2 : ℝ) :=
        hpow (by linarith only [hs₁, hr₀])
      refine (mul_le_mul h₁ hAz (abs_nonneg _) (Real.rpow_nonneg hε.le _)).trans ?_
      have h₂ := hquarter hε hε₁ ht ht'
      calc ε i ^ (1 / 2 : ℝ) * ((Ca + Kq) * (ε i ^ 2 * μ))
          = (Ca + Kq) * (ε i ^ (1 / 4 : ℝ) * μ) * ε i ^ (9 / 4 : ℝ) := by
            rw [hhalf, ← hsplit]
            ring
        _ ≤ (Ca + Kq) * Kμ * ε i ^ (9 / 4 : ℝ) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h₂ (add_nonneg hCa hKq)) hq9
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc₂, hc₃]) hq9
    · -- At least one radial letter.
      have h₁ : ε i ^ (1 / 4 * chartRadial z + 1 / 2 * chartSpatial z : ℝ) ≤ ε i ^ (1 / 4 : ℝ) := by
        refine hpow ?_
        have : (1 : ℝ) ≤ chartRadial z := by exact_mod_cast h₀
        linarith only [this, hs₀]
      refine (mul_le_mul h₁ (radial z h₀ hz') (abs_nonneg _) (Real.rpow_nonneg hε.le _)).trans ?_
      calc ε i ^ (1 / 4 : ℝ) * ((1 + Ca + Kq * D) * ε i ^ 2)
          = (1 + Ca + Kq * D) * ε i ^ (9 / 4 : ℝ) := by
            rw [← hsplit]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc₁, hc₃]) hq9
  · exact (radial z hz hz').trans (mul_le_mul_of_nonneg_right (by linarith only [hc₁, hc₃])
      (sq_nonneg _))
  · -- The reaction coefficient.
    have hrs : ContDiff ℝ ∞ ((O i).reaction (F i) (ε i)) := h.bounded_reaction.1 i
    have tr := isTameAt_of_scaled (n := n) hrs hε.le hε₁ fun u hu ↦ hrb u (hu.trans hnj) i z₀ hΩ
    have s₃ : ContDiff ℝ ∞ (outerChartTime ((O i).speed (F i) (ε i))) := contDiff_outerChartTime hU
    have tc := tw.mul (tS.mul ((i₁.mul i₁ s₁ s₁ hδ).mul i₂ (s₁.mul s₁) s₂ hδ) s₃
      ((s₁.mul s₁).mul s₂) hδ) hw (s₃.mul ((s₁.mul s₁).mul s₂)) hδ
    have hcs := hw.mul (s₃.mul ((s₁.mul s₁).mul s₂))
    have h₁ := (tr _ (hlen hz')).1
    have h₂ := (tc _ (hlen hz')).1
    change |outerChartWord (outerChartLetter (ε i)) z.toList (fun q ↦ (O i).reaction (F i) (ε i) q +
      w q * (outerChartTime ((O i).speed (F i) (ε i)) q * (((O i).speed (F i) (ε i) q)⁻¹ *
        ((O i).speed (F i) (ε i) q)⁻¹ * ((O i).speed (F i) (ε i) q + w q)⁻¹))) z₀| ≤ _
    rw [outerChartWord_add hrs hcs]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h₃ : 2 ^ n * (Q * (ε i ^ 2 * μ) * (2 ^ n * (2 * Cs * (2 ^ n * (2 ^ n * (K₁ * K₁) * K₂))))) ≤
        Kc := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεμ hQ) ?_) (by positivity)
      positivity
    linarith only [h₃, hc₁, hc₂]

end OuterProfileBounds

end NLW
