module

public import NLW.Acoustic.OuterChartRefSupply
import all NLW.Acoustic.OuterChartRefSupply
import all NLW.Acoustic.OuterFlatCauchyCoefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart bounds at the exact solution

Section 6.3, (6.9), on the angular charts: the weighted bounds of the coefficients of the scaled
equation at a solution with (4.23). The reaction coefficient is that of the linearization at the
exact solution, so that the evolution derivative of the velocity difference enters. It is bounded by
the second part of (4.23).
-/

public section

open Set Multiset
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Values and words of a periodic function at the representative of a point. -/
theorem OuterChartRefGain.of_section {lam tau η C : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ} {t : ℝ}
    {Y : InwardTraceParameters} (hp : OuterChartPeriodic f)
    (h : OuterChartRefGain lam tau η M C f (t, outerChartSection (outerChartCover Y))) :
    OuterChartRefGain lam tau η M C f (t, Y) := by
  have hw (u : List (Option BootLetter)) : OuterChartPeriodic (outerChartWord (outerScaledLetter 1) u f) := by
    induction u with
    | nil => exact hp
    | cons l u ih => exact ih.directional _
  have he {f' : OuterChartPoint → ℝ} (hf : OuterChartPeriodic f') :
      f' (t, outerChartSection (outerChartCover Y)) = f' (t, Y) := outerChartField_cover hf t Y
  refine ⟨h.smooth, he hp ▸ h.value, fun u hu₀ hu ↦ ?_⟩
  rw [← he (hw u)]
  exact h.word u hu₀ hu

/-- One evolution derivative of a function with bounds in the letters `ε² ∂ₛ`, `∂`. -/
theorem isTameAt_time {n : ℕ} {ε B : ℝ} {f : OuterChartPoint → ℝ} {z : OuterChartPoint} (hf : ContDiff ℝ ∞ f)
    (hε : ε ≠ 0) (h : ∀ u : List (Option BootLetter), u.length ≤ n + 1 → none ∈ u →
      |outerChartWord (outerChartLetter ε) u f z| ≤ B * ε ^ 2) : IsTameAt n ε 1 B (outerChartTime f) z := by
  have hd : ContDiff ℝ ∞ (outerChartTime f) := contDiff_outerChartTime hf
  have key (u : List (Option BootLetter)) (hu : u.length ≤ n) :
      |outerChartWord (outerChartLetter ε) u (outerChartTime f) z| ≤ B := by
    have h₁ := h (u ++ [none]) (by simpa using hu) (by simp)
    rw [outerChartWord_append] at h₁
    have h₂ : outerChartWord (outerChartLetter ε) [none] f = fun z ↦ ε ^ 2 * outerChartTime f z := by
      funext z
      change fderiv ℝ f z (ε ^ 2, 0) = ε ^ 2 * fderiv ℝ f z (1, 0)
      have h₃ : ((ε ^ 2, 0) : OuterChartPoint) = ε ^ 2 • ((1, 0) : OuterChartPoint) :=
        Prod.ext (mul_one _).symm (smul_zero _).symm
      rw [h₃, map_smul, smul_eq_mul]
    rw [h₂, outerChartWord_const_mul _ hd, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm] at h₁
    exact le_of_mul_le_mul_right h₁ (by positivity)
  exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one B).symm⟩

/-- The words of the evolution variable. -/
private theorem word_clock (ε : ℝ) (u : List (Option BootLetter)) (t : ℝ) (x : BootPlane) :
    outerChartWord (outerChartLetter ε) u (fun z : OuterChartPoint ↦ z.1) (t, outerChartSection x) =
      ChartJet.clock ε (u : Multiset ChartMixed) t x := by
  rcases List.eq_nil_or_concat u with rfl | ⟨v, l, rfl⟩
  · rfl
  rw [List.concat_eq_append, outerChartWord_append]
  have h₁ : outerChartWord (outerChartLetter ε) [l] (fun z : OuterChartPoint ↦ z.1) =
      fun _ ↦ if l = none then ε ^ 2 else 0 := by
    funext z
    change fderiv ℝ (fun z : OuterChartPoint ↦ z.1) z (outerChartLetter ε l) = _
    have h₂ : HasFDerivAt (fun z : OuterChartPoint ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters) z :=
      hasFDerivAt_fst
    rw [h₂.fderiv]
    cases l <;> rfl
  have h₀ : ((v ++ [l] : List (Option BootLetter)) : Multiset ChartMixed) ≠ 0 := by simp
  rw [h₁, ChartJet.clock, ite_eq_right h₀]
  rcases eq_or_ne v [] with rfl | hv
  · simp
  · rw [outerChartWord_const _ hv]
    have h₂ : ((v ++ [l] : List (Option BootLetter)) : Multiset ChartMixed) ≠ {none} := fun h ↦ by
      have h₃ := congrArg Multiset.card h
      rw [Multiset.coe_card, Multiset.card_singleton, List.length_append, List.length_singleton] at h₃
      exact hv (List.length_eq_zero_iff.mp (by omega))
    rw [ite_eq_right h₂]

/-- The undifferentiated time coefficient of the jets is that of the difference system. -/
theorem outerChartRef_time_jet (O : OuterProfile) (F : OuterFrame) (ε : ℝ) (J : ℕ) (w : OuterChartPoint → ℝ)
    (p : Fin 2 → OuterChartPoint → ℝ) (t : ℝ) (x : BootPlane) :
    (O.jetSystem F ε J w p).A ε 0 t x = (O.system F ε w p).A (t, outerChartSection x) := by
  have h (f : OuterChartPoint → ℝ) : outerChartJet ε f 0 t x = f (t, outerChartSection x) := by
    simp [outerChartJet, outerChartField]
  change ChartJet.clock ε 0 t x + (ε ^ 2 * outerChartJet ε (O.a₁ F ε) 0 t x + (-1) * outerChartJet ε
    (fun z ↦ w z * ((O.speed F ε z)⁻¹ * (O.speed F ε z + w z)⁻¹)) 0 t x) = _
  rw [h, h, ChartJet.clock, ite_eq_left rfl]
  change _ = t + ε ^ 2 * O.a₁ F ε (t, outerChartSection x) - _
  ring

private theorem weight_rpow {ε : ℝ} (hε : 0 < ε) (u : List (Option BootLetter)) :
    outerChartRefWeight (ε ^ (1 / 2 : ℝ)) (ε ^ (1 / 4 : ℝ)) u =
      ε ^ (1 / 4 * chartRadial (u : Multiset ChartMixed) + 1 / 2 * chartSpatial (u : Multiset ChartMixed) : ℝ) := by
  induction u with
  | nil => simp [outerChartRefWeight, chartRadial, chartSpatial]
  | cons l u ih =>
    rw [← Multiset.cons_coe]
    rcases l with _ | l
    · have h₁ : chartRadial (none ::ₘ (u : Multiset ChartMixed)) = chartRadial (u : Multiset ChartMixed) + 1 :=
        Multiset.count_cons_self _ _
      have h₂ : chartSpatial (none ::ₘ (u : Multiset ChartMixed)) = chartSpatial (u : Multiset ChartMixed) :=
        Multiset.countP_cons_of_neg _ (by simp)
      rw [outerChartRefWeight, ih, h₁, h₂, ← Real.rpow_add hε]
      push_cast
      congr 1
      ring
    · have h₁ : chartRadial (some l ::ₘ (u : Multiset ChartMixed)) = chartRadial (u : Multiset ChartMixed) :=
        Multiset.count_cons_of_ne (by simp) _
      have h₂ : chartSpatial (some l ::ₘ (u : Multiset ChartMixed)) = chartSpatial (u : Multiset ChartMixed) + 1 :=
        Multiset.countP_cons_of_pos _ (by simp)
      rw [outerChartRefWeight, ih, h₁, h₂, ← Real.rpow_add hε]
      push_cast
      congr 1
      ring

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile} {F : P → OuterFrame}

/-- Section 6.3, (6.9), for the coefficients at a solution of the outgoing problem with (4.23). The
order is `M` with `M + 5 ≤ j`, and the constant depends on the family, `Q`, `R₀` and `j`. -/
theorem exists_outerChartRef_chartBounds {j M : ℕ} (hM : M + 5 ≤ j) (h : OuterProfileBounds j ε Ω O F)
    {Q R₀ : ℝ} (hQ : 0 ≤ Q) (hR : 1 ≤ R₀) :
    ∃ C ≥ (0 : ℝ), ∀ i {J : ℕ} {C₀ r t : ℝ} {o : ℝ × ℝ} {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}, ContDiff ℝ ∞ w →
      (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) → ε i ^ 2 * R₀ ≤ t → t ≤ 3 / 2 →
      ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C₀ R₀ r o j t →
      ∀ x ∈ bootSlabDisk C₀ (ε i) R₀ r o t, (t, outerChartSection x) ∈ Ω i →
      |w (t, outerChartSection x)| ≤ 1 / 4 →
      OuterChartRefChartBounds (ε i) C M (O i) (F i) w p (t, outerChartSection x) := by
  have hj : 4 ≤ j := by omega
  obtain ⟨Cf, hCf⟩ := h.frame
  obtain ⟨Ka, hKa, hcoef⟩ := h.exists_coefficient_estimates hj hQ hR
  obtain ⟨Cd, hCd, hdb⟩ := h.bounded_d₁.nonneg_bound
  obtain ⟨CT, hCT, hTb⟩ := (h.bounded_d₁.dir (V := fun i ↦ (F i).D) fun i j ↦ (hCf i j).1).nonneg_bound
  choose CS hCS hSb using fun v ↦ (h.slope_space v).nonneg_bound
  choose CY hCY hYb using fun v ↦ (h.bounded_d₁.dir (V := fun i ↦ (F i).Y (ε i) v)
    fun i j ↦ (hCf i j).2 v).nonneg_bound
  choose C2 hC2 h2b using fun q : Fin 2 × Fin 2 ↦ ((h.slope_space q.2).dir (V := fun i ↦ (F i).Y (ε i) q.1)
    fun i j ↦ (hCf i j).2 q.1).nonneg_bound
  obtain ⟨Cu, hCu, hub⟩ := h.bounded_speed.nonneg_bound
  obtain ⟨Cs, hCs, hsb⟩ := h.bounded_speed_time.nonneg_bound
  have hD := ChartSystem.capConstant_nonneg j
  set D := ChartSystem.capConstant j
  let K₂ := tameInverse (1 / 2) (Cu + 2 * Q * D) M
  have hK₂ : 0 ≤ K₂ := tameInverse_nonneg (by norm_num) (by positivity) M
  let Kr := 2 ^ M * ((Cs + Q * D) * (2 ^ M * (K₂ * K₂)))
  have hKr : 0 ≤ Kr := by positivity
  have hS₀ : 0 ≤ ∑ v, CS v := Finset.sum_nonneg fun v _ ↦ hCS v
  have hY₀ : 0 ≤ ∑ v, CY v := Finset.sum_nonneg fun v _ ↦ hCY v
  have h2₀ : 0 ≤ ∑ q, C2 q := Finset.sum_nonneg fun q _ ↦ hC2 q
  refine ⟨|Cf| + (Ka + 3) + Cd + CT + ∑ v, CS v + ∑ v, CY v + ∑ q, C2 q + Kr, by positivity, ?_⟩
  set C := |Cf| + (Ka + 3) + Cd + CT + ∑ v, CS v + ∑ v, CY v + ∑ q, C2 q + Kr with hC
  have hCf₀ := abs_nonneg Cf
  intro i J C₀ r t o w p hw hne ht ht' hctrl x hx hΩ hsm
  obtain ⟨hε, hε₁⟩ := h.small i
  set z₀ : OuterChartPoint := (t, outerChartSection x) with hz₀
  have hlam : 0 < ε i ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hlam₁ : ε i ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have htp : 0 < t := (mul_pos (sq_pos_of_pos hε) hR₀).trans_le ht
  -- Known functions, with the letters `ε ∂ₛ`.
  have known {f : P → OuterChartPoint → ℝ} {n : ℕ} {B : ℝ} (hf : OuterBounded n ε Ω f) (hn : M ≤ n)
      (hB : ∀ u : List (Option BootLetter), u.length ≤ n → ∀ i, ∀ z ∈ Ω i,
        |outerChartWord (outerScaledLetter (ε i)) u (f i) z| ≤ B) :
      OuterChartRefGain (ε i ^ (1 / 2 : ℝ)) (ε i ^ (9 / 4 : ℝ)) (ε i ^ (1 / 2 : ℝ)) M B (f i) z₀ := by
    refine outerChartRef_gain_of_scaled (a := ε i ^ (5 / 4 : ℝ)) (c := ε i) (hf.1 i) hlam hlam₁
      (Real.rpow_pos_of_pos hε _) (Real.rpow_le_one hε.le hε₁ (by norm_num)) le_rfl
        (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)) ?_ (fun u hu ↦ hB u (hu.trans hn) i z₀ hΩ) hε.le
    nth_rewrite 3 [← Real.rpow_one (ε i)]
    rw [← Real.rpow_add hε]
    norm_num
  have up {f : OuterChartPoint → ℝ} {η B : ℝ} (hη : 0 ≤ η)
      (hf : OuterChartRefGain (ε i ^ (1 / 2 : ℝ)) (ε i ^ (9 / 4 : ℝ)) η M B f z₀) (hB : B ≤ C) :
      OuterChartRefGain (ε i ^ (1 / 2 : ℝ)) (ε i ^ (9 / 4 : ℝ)) η M C f z₀ :=
    ⟨hf.smooth, hf.value.trans hB, fun u hu₀ hu ↦ (hf.word u hu₀ hu).trans (mul_le_mul_of_nonneg_right hB hη)⟩
  -- Functions with bounds in the letters `ε² ∂ₛ`.
  have tame {f : OuterChartPoint → ℝ} {B : ℝ} (hf : ContDiff ℝ ∞ f) (hB : IsTameAt M (ε i) 1 B f z₀) :
      OuterChartRefGain (ε i ^ (1 / 2 : ℝ)) (ε i ^ (9 / 4 : ℝ)) 1 M B f z₀ := by
    refine outerChartRef_gain_of_scaled (a := ε i ^ (1 / 4 : ℝ)) (c := ε i ^ 2) hf hlam hlam₁
      (Real.rpow_pos_of_pos hε _) (Real.rpow_le_one hε.le hε₁ (by norm_num)) hlam₁
        (Real.rpow_le_one hε.le hε₁ (by norm_num)) ?_ (fun u hu ↦ ?_) (sq_nonneg _)
    · rw [← Real.rpow_natCast, ← Real.rpow_add hε]
      norm_num
    · have e : outerScaledLetter (ε i ^ 2) = outerChartLetter (ε i) := by
        funext l
        cases l <;> rfl
      rw [e]
      exact (hB u hu).1
  have hlamn := hlam.le
  refine ⟨fun v l ↦ ((hCf i l).2 v).trans ((le_abs_self Cf).trans ?_), ?_, ?_, fun v ↦ ?_, fun u v ↦ ?_, ?_,
    fun v ↦ ?_, ?_⟩
  · linarith only [hC, hKa, hCd, hCT, hS₀, hY₀, h2₀, hKr]
  · -- The time coefficient.
    have hO := h.smooth i
    have hAs : ContDiff ℝ ∞ ((O i).system (F i) (ε i) w p).A := by
      have hU : ContDiff ℝ ∞ ((O i).speed (F i) (ε i)) := hO.speed
      exact (contDiff_fst.add (contDiff_const.mul (h.bounded_a₁.1 i))).sub
        (hw.mul ((hU.inv (h.ne_zero i)).mul ((hU.add hw).inv hne)))
    let q₀ : OuterChartPoint → ℝ := fun z ↦ w z * (((O i).speed (F i) (ε i) z)⁻¹ *
      ((O i).speed (F i) (ε i) z + w z)⁻¹)
    have hU : ContDiff ℝ ∞ ((O i).speed (F i) (ε i)) := hO.speed
    have hqs : ContDiff ℝ ∞ q₀ := hw.mul ((hU.inv (h.ne_zero i)).mul ((hU.add hw).inv hne))
    have has : ContDiff ℝ ∞ ((O i).a₁ (F i) (ε i)) := h.bounded_a₁.1 i
    have hword (u : List (Option BootLetter)) :
        outerChartWord (outerChartLetter (ε i)) u ((O i).system (F i) (ε i) w p).A z₀ =
          ((O i).jetSystem (F i) (ε i) J w p).A (ε i) (u : Multiset ChartMixed) t x := by
      have e : ((O i).system (F i) (ε i) w p).A = fun z ↦ z.1 +
          (ε i ^ 2 * (O i).a₁ (F i) (ε i) z + (-1) * q₀ z) := funext fun z ↦ by
        change z.1 + ε i ^ 2 * (O i).a₁ (F i) (ε i) z - q₀ z = _
        ring
      have s₁ : ContDiff ℝ ∞ fun z ↦ ε i ^ 2 * (O i).a₁ (F i) (ε i) z := contDiff_const.mul has
      have s₂ : ContDiff ℝ ∞ fun z ↦ (-1 : ℝ) * q₀ z := contDiff_const.mul hqs
      rw [e, outerChartWord_add contDiff_fst (s₁.add s₂), outerChartWord_add s₁ s₂, outerChartWord_const_mul _ has,
        outerChartWord_const_mul _ hqs]
      change outerChartWord (outerChartLetter (ε i)) u (fun z : OuterChartPoint ↦ z.1) (t, outerChartSection x) +
        (ε i ^ 2 * outerChartWord (outerChartLetter (ε i)) u ((O i).a₁ (F i) (ε i)) (t, outerChartSection x) +
          (-1) * outerChartWord (outerChartLetter (ε i)) u q₀ (t, outerChartSection x)) = _
      rw [word_clock, word_eq_jet has, word_eq_jet hqs]
      rfl
    have hKaC : Ka + 3 ≤ C := by linarith only [hC, hCf₀, hCd, hCT, hS₀, hY₀, h2₀, hKr]
    have h94 : 0 ≤ ε i ^ (9 / 4 : ℝ) := Real.rpow_nonneg hε.le _
    refine ⟨hAs, ?_, fun u hu₀ hu ↦ ?_⟩
    · have h₁ := (hctrl.2 x hx).1
      have h₂ : ((O i).system (F i) (ε i) w p).A z₀ = ((O i).jetSystem (F i) (ε i) J w p).A (ε i) 0 t x :=
        hword []
      rw [h₂]
      refine le_trans ?_ hKaC
      have h₃ := abs_le.mp h₁
      exact abs_le.mpr ⟨by linarith only [h₃.1, htp, hKa], by linarith only [h₃.2, ht', hKa]⟩
    · have h₁ := (hcoef i hw hne ht ht' hctrl x hx hΩ hsm).1 (u : Multiset ChartMixed)
        (by rw [Multiset.coe_card]; omega) (by rw [Multiset.coe_card]; omega)
      rw [← hword, ← weight_rpow hε] at h₁
      have e : outerScaledLetter (ε i ^ 2) = outerChartLetter (ε i) := by
        funext l
        cases l <;> rfl
      have h₂ := outerChartRef_word_scaled (ε i ^ 2) hAs u z₀
      rw [e] at h₂
      have hw₀ : 0 ≤ outerChartRefWeight 1 (ε i ^ 2) u :=
        (outerChartRefWeight_pos one_pos (sq_pos_of_pos hε) u).le
      rw [h₂, abs_mul, abs_of_nonneg hw₀, ← mul_assoc, ← weight_mul, ← Real.rpow_natCast, ← Real.rpow_add hε] at h₁
      norm_num at h₁
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (show Ka ≤ C by linarith only [hKaC]) h94)
      norm_num
      exact h₃
  · exact up hlamn (known h.bounded_d₁ (by omega) hdb) (by
      linarith only [hC, hCf₀, hKa, hCT, hS₀, hY₀, h2₀, hKr])
  · refine up hlamn (known (h.slope_space v) (by omega) (hSb v)) ?_
    have := Finset.single_le_sum (fun v _ ↦ hCS v) (Finset.mem_univ v)
    linarith only [this, hC, hCf₀, hKa, hCd, hCT, hY₀, h2₀, hKr]
  · have h₁ := known ((h.slope_space v).dir (V := fun i ↦ (F i).Y (ε i) u) fun i j ↦ (hCf i j).2 u)
      (by omega) (h2b (u, v))
    have h₂ := up hlamn h₁ (by
      have := Finset.single_le_sum (fun q _ ↦ hC2 q) (Finset.mem_univ (u, v))
      linarith only [this, hC, hCf₀, hKa, hCd, hCT, hS₀, hY₀, hKr])
    exact ⟨h₂.smooth, h₂.value, fun u hu₀ hu ↦ (h₂.word u hu₀ hu).trans
      (mul_le_mul_of_nonneg_left hlam₁ h₂.nonneg)⟩
  · exact up hlamn (known (h.bounded_d₁.dir (V := fun i ↦ (F i).D) fun i j ↦ (hCf i j).1) (by omega) hTb) (by
      linarith only [hC, hCf₀, hKa, hCd, hS₀, hY₀, h2₀, hKr])
  · refine up hlamn (known (h.bounded_d₁.dir (V := fun i ↦ (F i).Y (ε i) v) fun i j ↦ (hCf i j).2 v)
      (by omega) (hYb v)) ?_
    have := Finset.single_le_sum (fun v _ ↦ hCY v) (Finset.mem_univ v)
    linarith only [this, hC, hCf₀, hKa, hCd, hCT, hS₀, h2₀, hKr]
  · -- The reaction coefficient.
    have hO := h.smooth i
    have hU : ContDiff ℝ ∞ ((O i).speed (F i) (ε i)) := hO.speed
    have hst := Real.sqrt_pos.mpr htp
    set μ := outgoingBootstrapCap j (ε i) R₀ t
    have hcap : ε i * μ / √t ≤ D := outgoingCap_div_sqrt_le j hε hR ht
    have tU : IsTameAt M (ε i) 1 Cu ((O i).speed (F i) (ε i)) z₀ :=
      (isTameAt_of_scaled hU hε.le hε₁ fun u hu ↦ hub u (by omega) i z₀ hΩ).weaken hε₁
    have tS : IsTameAt M (ε i) 1 Cs (outerChartTime ((O i).speed (F i) (ε i))) z₀ :=
      (isTameAt_of_scaled (contDiff_outerChartTime hU) hε.le hε₁ fun u hu ↦ hsb u (by omega) i z₀ hΩ).weaken hε₁
    have tw : IsTameAt M (ε i) 1 (2 * Q * D) w z₀ := by
      have key (u : List (Option BootLetter)) (hu : u.length ≤ M) :
          |outerChartWord (outerChartLetter (ε i)) u w z₀| ≤ 2 * Q * D := by
        rw [word_eq_jet hw]
        refine (hctrl.abs_le hQ hε hε₁ hR ht ht' hx (z := (u : Multiset ChartMixed)) ?_).1.trans ?_
        · rw [Multiset.coe_card]
          omega
        · exact mul_le_of_le_one_right (by positivity) hε₁
      exact fun u hu ↦ ⟨key u hu, fun _ ↦ (key u hu).trans_eq (mul_one _).symm⟩
    have tW : IsTameAt M (ε i) 1 (Q * D) (outerChartTime w) z₀ := by
      refine isTameAt_time hw hε.ne' fun u hu hn ↦ ?_
      rw [word_eq_jet hw]
      have h₁ : 1 ≤ chartRadial (u : Multiset ChartMixed) :=
        Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hn)
      refine ((hctrl.2 x hx).2.2.1 _ (by rw [Multiset.coe_card]; omega) h₁).1.trans ?_
      calc Q * (ε i ^ 3 * μ / √t) = Q * (ε i * μ / √t) * ε i ^ 2 := by ring
        _ ≤ Q * D * ε i ^ 2 := by gcongr
    have hU34 : 3 / 4 ≤ (O i).speed (F i) (ε i) z₀ := (h.speed i z₀ hΩ).1
    have i₂ : IsTameAt M (ε i) 1 K₂ (fun q ↦ ((O i).speed (F i) (ε i) q + w q)⁻¹) z₀ := by
      refine (tU.add tw hU hw).inv (by norm_num) (hU.add hw) hne ?_ zero_le_one
      refine le_trans ?_ (le_abs_self _)
      linarith only [hU34, (abs_le.mp hsm).1]
    have s₂ : ContDiff ℝ ∞ fun q ↦ ((O i).speed (F i) (ε i) q + w q)⁻¹ := (hU.add hw).inv hne
    have s₃ := contDiff_outerChartTime hU
    have s₄ := contDiff_outerChartTime hw
    have tp := (tS.add tW s₃ s₄).mul (i₂.mul i₂ s₂ s₂ zero_le_one) (s₃.add s₄) (s₂.mul s₂) zero_le_one
    have e : (fun ζ ↦ outerChartTime (fun ζ ↦ (O i).speed (F i) (ε i) ζ + w ζ) ζ *
        ((O i).speed (F i) (ε i) ζ + w ζ)⁻¹ ^ 2) = fun q ↦ (outerChartTime ((O i).speed (F i) (ε i)) q +
          outerChartTime w q) * (((O i).speed (F i) (ε i) q + w q)⁻¹ * ((O i).speed (F i) (ε i) q + w q)⁻¹) := by
      funext q
      have h₁ : outerChartTime (fun ζ ↦ (O i).speed (F i) (ε i) ζ + w ζ) q = _ :=
        congrFun (outerChartDirectional_add' hU hw (1, 0)) q
      rw [h₁, sq]
      rfl
    rw [e]
    exact up zero_le_one (tame ((s₃.add s₄).mul (s₂.mul s₂)) tp) (by
      linarith only [hC, hCf₀, hKa, hCd, hCT, hS₀, hY₀, h2₀])

end OuterProfileBounds

end NLW
