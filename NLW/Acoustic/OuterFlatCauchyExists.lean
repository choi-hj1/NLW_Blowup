module

public import NLW.Acoustic.OuterFlatCauchyRegion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing solution up to `s = 3 / 2`

Section 4.4, Proposition 4.6: a solution of the difference system (4.19) on the shrinking disks up
to some time after `s₀`, with the initial bounds (4.24), gives a solution up to `s = 3 / 2` with the
bounds (4.23), under the profile bounds. The continuation uses the local Cauchy theory of Appendix
B.2 for this system (`OuterFlatCauchyRestart`, `OuterFlatCauchyGlue`, `OuterFlatCauchyStep`). The
disks lose one unit of radius in total.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- A solution on the disks is a solution on smaller disks and shorter
intervals. -/
theorem IsOuterSolution.shrink {O : OuterProfile} {F : OuterFrame} {ε : ℝ} {J : ℕ}
    {C R₀ r : ℝ} {o : ℝ × ℝ} {j : ℕ} {c₀ c₁ s : ℝ} {w : OuterChartPoint → ℝ}
    {p : Fin 2 → OuterChartPoint → ℝ} (h : IsOuterSolution O F ε J C R₀ r o j c₀ c₁ s w p)
    {r' s' : ℝ} (hr : r' ≤ r) (hs : s' ≤ s) (hs₀ : ε ^ 2 * R₀ < s') :
    IsOuterSolution O F ε J C R₀ r' o j c₀ c₁ s' w p := by
  have hsub : outerChartRegion C ε R₀ r' o s' ⊆ outerChartRegion C ε R₀ r o s := by
    rintro z ⟨h₁, h₂⟩
    refine ⟨⟨h₁.1, h₁.2.trans_le hs⟩, h₂.trans_le ?_⟩
    unfold ChartSystem.chartRadius
    linarith only [hr]
  refine ⟨h.smooth_w, h.periodic_w, h.smooth_p, h.periodic_p, h.ne_zero, hs₀, hs.trans h.stop,
    ⟨fun z hz ↦ h.solves.velocity z (hsub hz), fun z hz ↦ h.solves.gradient z (hsub hz)⟩,
    fun m hm x hx ↦ h.initial m hm x ?_⟩
  rw [bootSlabDisk_eq] at hx ⊢
  exact chartDisk_mono (by linarith only [hr]) hx

theorem outgoingCap_mono (j : ℕ) {ε R₀ t t' : ℝ} (hε : 0 < ε) (hR : 0 < R₀) (ht : ε ^ 2 * R₀ ≤ t)
    (h : t ≤ t') : outgoingBootstrapCap j ε R₀ t ≤ outgoingBootstrapCap j ε R₀ t' := by
  unfold outgoingBootstrapCap
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (one_le_outgoingLog hε hR ht)) (outgoingLog_mono hε hR ht h) _)
      (Real.rpow_nonneg hR.le _)

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- The profile bounds on the shrinking disks give the bounds for the flux
condition up to a time after `3 / 2`, for small `ε`. -/
theorem exists_flatChartRegion {n : ℕ} (h : OuterProfileBounds n ε Ω O F)
    (hp : ∀ i, (O i).Periodic) {κ C : ℝ} (hC : 0 < C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) :
    ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ → ∀ {R₀ r : ℝ} {o : ℝ × ℝ}, 0 < R₀ → ε i ^ 2 * R₀ ≤ 3 / 2 →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      ∃ e, 3 / 2 < e ∧ IsChartRegion (O i) (F i) (ε i) κ C R₀ r e o := by
  obtain ⟨D, hD, hd⟩ := h.bounded_d₁.bound
  refine ⟨1 / (D + 1), by positivity, fun i hiD R₀ r o hR hs hΩ ↦ ?_⟩
  have hε := (h.small i).1
  refine exists_chartRegion (F := F i) (κ := κ) (r := r) (o := o) (h.smooth i) (hp i) hC hε hR hs
    (h.ne_zero i) fun t ht x hx ↦ ?_
  have hz := hΩ t ht x hx
  have hd₂ : |(O i).d (ε i) (t, outerChartSection x)| ≤ 2 := by
    have k₁ : ε i * D ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < D + 1)).mp hiD
      linarith only [this, hε]
    have k₂ : |ε i * (O i).d₁ (ε i) (t, outerChartSection x)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hd i _ hz) hε.le).trans k₁
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [k₂])
  refine ⟨(h.speed i _ hz).1, hd₂, fun a ↦ ?_⟩
  rw [outerCoeff_D_slow, zero_div, zero_add, OuterProfile.T₁_slow, abs_neg, abs_mul,
    abs_of_pos (half_pos hε), abs_mul]
  have k₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul hd₂ (hκ i a _ hz) (abs_nonneg _) zero_le_two) (half_pos hε).le
  linarith only [k₃]

/-- Section 4.4, Proposition 4.6: continuation to `s = 3 / 2`. The solution on a short interval,
with the bounds (4.24) at `s₀ = ε² R₀`, is a hypothesis; its length may depend on all parameters. No
continuation property is assumed. The new solution agrees with the given one as long as the latter
is defined. The order of the constants is `Q`, `R₀`, `c₁`, `ε`. -/
theorem exists_solution_of_start {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 22 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {r : ℝ} {o : ℝ × ℝ}, 4 + 4 * C ≤ r →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      ∀ {s₁ : ℝ} {w₀ : OuterChartPoint → ℝ} {p₀ : Fin 2 → OuterChartPoint → ℝ},
      IsOuterSolution (O i) (F i) (ε i) J C R₀ r o j c₀ c₁ s₁ w₀ p₀ →
      ∃ w p, IsOuterSolution (O i) (F i) (ε i) J C R₀ (r - 1) o j c₀ c₁ (3 / 2) w p ∧
        (∀ z : OuterChartPoint, ε i ^ 2 * R₀ ≤ z.1 → z.1 < s₁ →
          z.2.1 ∈ slowDisk C (ε i) R₀ (r - 1) o z.1 → w z = w₀ z ∧ ∀ v, p v z = p₀ v z) ∧
        (∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
          Y.1 ∈ slowDisk C (ε i) R₀ (r - 1) o t → |w (t, Y)| ≤ 1 / 4) ∧
        ∀ t ∈ Icc (ε i ^ 2 * R₀) (3 / 2),
          ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ (r - 1) o j t := by
  obtain ⟨Q, hQ, Rmin, hRmin, hcontrol⟩ :=
    h.exists_out_control hJ j (by omega) hm hF hC hCκ hκ hc₀
  obtain ⟨D, hD, hregion⟩ := h.exists_flatChartRegion (fun i ↦ ⟨hm.Q i, hm.r i, hm.e i⟩)
    (by linarith only [hC] : 0 < C) hκ
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hb⟩ := hcontrol R₀ hR c₁ hc₁
  have hcap := ChartSystem.capConstant_nonneg j
  refine ⟨min ε₁ (min D (1 / (8 * Q * ChartSystem.capConstant j + 1))),
    by positivity, ?_⟩
  rintro i hi r o hr hΩ s₁ w₀ p₀ hsol
  have hiε₁ := hi.trans (min_le_left _ _)
  have hiD := hi.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hiQ := hi.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := (h.small i).1
  have hε₁' := (h.small i).2
  have hR₁ : 1 ≤ R₀ := hRmin.trans hR
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR₁
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hO := h.smooth i
  have hOp : (O i).Periodic := ⟨hm.Q i, hm.r i, hm.e i⟩
  have hU := h.ne_zero i
  have hs₀ : 0 < ε i ^ 2 * R₀ := by positivity
  have hs₀e : ε i ^ 2 * R₀ < 3 / 2 := hsol.start.trans_le hsol.stop
  have hsmall : 2 * Q * ChartSystem.capConstant j * ε i ≤ 1 / 4 := by
    have k := (le_div_iff₀ (by positivity : 0 < 8 * Q * ChartSystem.capConstant j + 1)).mp hiQ
    linarith only [k, hε]
  -- The profile bounds on the disks.
  obtain ⟨e, he, hreg⟩ := hregion i hiD hRp hs₀e.le hΩ
  -- The bounds on a prefix.
  have bounds {r' s : ℝ} (hr' : r - 1 ≤ r') (hr'r : r' ≤ r) {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}
      (hs : IsOuterSolution (O i) (F i) (ε i) J C R₀ r' o j c₀ c₁ s w p) :
      ∀ t ∈ Icc (ε i ^ 2 * R₀) s,
        ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r' o j t := by
    refine hb i hiε₁ hs.smooth_w hs.periodic_w hs.smooth_p hs.periodic_p hs.ne_zero hs.solves
      hs.start hs.stop (fun t ht ↦ ?_) (fun t ht x hx ↦ hΩ t ⟨ht.1, ht.2.trans hs.stop⟩ x ?_)
      (fun t ht x hx ↦ section_mem_region ht hx) hs.initial
    · have h₁ := outgoingReach_le hC₀ hε hR₁ ht.1 (ht.2.trans hs.stop)
      unfold ChartSystem.chartRadius
      linarith only [h₁, hr, hr']
    · rw [bootSlabDisk_eq] at hx ⊢
      exact chartDisk_mono (by linarith only [hr'r]) hx
  -- The bounds of the data at a restart.
  set K := Q * (ε i ^ 2 * 2 * outgoingBootstrapCap j (ε i) R₀ (3 / 2))
  have restart {r' s : ℝ} (hr' : r - 1 ≤ r') (hr'r : r' ≤ r) {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}
      (hs : IsOuterSolution (O i) (F i) (ε i) J C R₀ r' o j c₀ c₁ s w p) {t : ℝ}
      (ht : t ∈ Icc (ε i ^ 2 * R₀) s) : IsRestart (O i) (F i) (ε i) C R₀ r' K o t w p := by
    have hc := bounds hr' hr'r hs t ht
    have hte : t ≤ 3 / 2 := ht.2.trans hs.stop
    have hcapt := outgoingCap_mono j hε hRp ht.1 hte
    have hcap₀ := (outgoingCap_pos j hε hRp ht.1).le
    have hst : √t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hte]⟩
    have hsz (Y : InwardTraceParameters) (hY : Y.1 ∈ slowDisk C (ε i) R₀ r' o t) :=
      IsOutControl_small hs.periodic_w hOp hQ hε hε₁' hR₁ ht.1 hte (by omega) hsmall hc hY
    refine ⟨fun Y hY ↦ (hsz Y hY).1, fun Y hY ↦ (hsz Y hY).2, fun Y hY v hv ↦ ?_,
      fun Y hY v hv a ↦ ?_⟩
    · refine (IsOutControl_word hs.smooth_w hs.periodic_w hs.smooth_p hs.periodic_p hc hY
        (v := v) (by omega)).1.trans (mul_le_mul_of_nonneg_left ?_ hQ)
      refine mul_le_mul ?_ hcapt hcap₀ (by positivity)
      linarith only [sq_nonneg (ε i)]
    · refine ((IsOutControl_word hs.smooth_w hs.periodic_w hs.smooth_p hs.periodic_p hc hY
        (v := v) (by omega)).2 a).trans (mul_le_mul_of_nonneg_left ?_ hQ)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hst (sq_nonneg _)) hcapt hcap₀ (by positivity)
  have hrp : 0 < r := by linarith only [hr, hC]
  obtain ⟨δ, hδ, hlocal⟩ := exists_restart_solutions (F := F i) (o := o) hO hOp hU hC₀ hε hRp hrp
    he.le hreg K
  -- One step.
  have step {r' s η : ℝ} (hη : 0 < η) (hr' : r - 1 ≤ r') (hr'r : r' ≤ r) (hse : s < 3 / 2)
      {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}
      (hs : IsOuterSolution (O i) (F i) (ε i) J C R₀ r' o j c₀ c₁ s w p) :
      ∃ w' p', IsOuterSolution (O i) (F i) (ε i) J C R₀ (r' - η) o j c₀ c₁
        (min (s + δ / 2) (3 / 2)) w' p' ∧ ∀ z : OuterChartPoint, ε i ^ 2 * R₀ ≤ z.1 → z.1 < s →
          z.2.1 ∈ slowDisk C (ε i) R₀ (r' - η) o z.1 → w' z = w z ∧ ∀ v, p' v z = p v z := by
    set σ := max ((ε i ^ 2 * R₀ + s) / 2) (s - δ / 4)
    have hσ₁ : ε i ^ 2 * R₀ < σ := lt_of_lt_of_le (by linarith only [hs.start]) (le_max_left _ _)
    have hσ₂ : σ < s := max_lt (by linarith only [hs.start]) (by linarith only [hδ])
    have hσ₃ : s - δ / 4 ≤ σ := le_max_right _ _
    have hσt : σ ∈ Icc (ε i ^ 2 * R₀) (3 / 2) := ⟨hσ₁.le, hσ₂.le.trans hse.le⟩
    have hdata := restart hr' hr'r hs ⟨hσ₁.le, hσ₂.le⟩
    obtain ⟨U, hUp, hUs, hUw⟩ := exists_glued_solution (F := F i) (κ := κ) (δ := δ) hO hOp hU hC hCκ
      hε hRp hrp hreg hr'r hσ₁.le hs.smooth_w hs.periodic_w hs.smooth_p hs.periodic_p
      fun y₀ hy₀ ↦ by
        obtain ⟨u, q, h₁, h₂⟩ := hlocal σ hσt r' hr'r w p hs.smooth_w hs.periodic_w hs.smooth_p
          hs.periodic_p hdata y₀ hy₀
        refine ⟨u, q, h₁, fun x hx hxr a ↦ ?_, fun x hx hxr ↦ (h₂ x hx hxr).2⟩
        rcases a with _ | v
        · exact (h₂ x hx hxr).1.1
        · exact (h₂ x hx hxr).1.2 v
    have hs's : min (s + δ / 2) (3 / 2) ≤ s + δ / 2 := min_le_left _ _
    refine exists_extension_step (F := F i) (κ := κ) (δ := δ) hO hOp hU hC₀ hε hRp hreg hr'r hs
      (fun t ht Y hY ↦ (restart hr' hr'r hs ⟨ht.1, ht.2.le⟩).small Y hY) hσ₁ hσ₂
      (le_min (by linarith only [hδ]) hse.le) (min_le_right _ _)
      ((min_le_right _ _).trans_lt he) (by linarith only [hs's, hσ₃, hδ]) hη hUp hUs
      (hUw s fun τ hτ₁ hτ₂ _ Y hY ↦ ?_)
    have hr₂ := restart hr' hr'r hs (t := τ) ⟨hσ₁.le.trans hτ₁, hτ₂.le⟩
    have hz : ((τ, Y) : OuterChartPoint) ∈ outerChartRegion C (ε i) R₀ r' o s :=
      ⟨⟨hσ₁.trans_le hτ₁, hτ₂⟩, hY⟩
    exact ⟨⟨fun z hz' ↦ hs.solves.velocity z (by rw [mem_singleton_iff.mp hz']; exact hz),
      fun z hz' ↦ hs.solves.gradient z (by rw [mem_singleton_iff.mp hz']; exact hz)⟩,
        hr₂.small Y hY, hr₂.time Y hY⟩
  -- Finitely many steps with a total loss of one unit.
  obtain ⟨N, hN⟩ := exists_nat_ge ((3 / 2) / (δ / 2))
  have hN₁ : (0 : ℝ) < N + 1 := by positivity
  have hsteps (n : ℕ) (hn : n ≤ N + 1) : ∃ w p, IsOuterSolution (O i) (F i) (ε i) J C R₀
      (r - n / (N + 1)) o j c₀ c₁ (min (s₁ + n * (δ / 2)) (3 / 2)) w p ∧
        ∀ z : OuterChartPoint, ε i ^ 2 * R₀ ≤ z.1 → z.1 < s₁ →
          z.2.1 ∈ slowDisk C (ε i) R₀ (r - n / (N + 1)) o z.1 → w z = w₀ z ∧ ∀ v, p v z = p₀ v z := by
    induction n with
    | zero =>
      refine ⟨w₀, p₀, ?_⟩
      have e₁ : r - ((0 : ℕ) : ℝ) / (N + 1) = r := by simp
      have e₂ : min (s₁ + ((0 : ℕ) : ℝ) * (δ / 2)) (3 / 2) = s₁ := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_left hsol.stop]
      rw [e₁, e₂]
      exact ⟨hsol, fun _ _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
    | succ n ih =>
      obtain ⟨w, p, hwp, hag⟩ := ih (by omega)
      have hnN : (n : ℝ) / (N + 1) ≤ 1 := by
        rw [div_le_one hN₁]
        have : (n : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
        linarith only [this]
      have hn₀ : 0 ≤ (n : ℝ) / (N + 1) := by positivity
      have e₁ : r - ((n + 1 : ℕ) : ℝ) / (N + 1) = r - n / (N + 1) - 1 / (N + 1) := by
        push_cast
        ring
      have e₂ : s₁ + ((n + 1 : ℕ) : ℝ) * (δ / 2) = s₁ + n * (δ / 2) + δ / 2 := by
        push_cast
        ring
      rw [e₁, e₂]
      have hpos : (0 : ℝ) < 1 / (N + 1) := by positivity
      have hsub (t : ℝ) : slowDisk C (ε i) R₀ (r - n / (N + 1) - 1 / (N + 1)) o t ⊆
          slowDisk C (ε i) R₀ (r - n / (N + 1)) o t := fun y hy ↦ by
        have h₁ : bootRadius o y < r - n / (N + 1) - 1 / (N + 1) - outgoingReach C (ε i) R₀ t := hy
        change bootRadius o y < r - n / (N + 1) - outgoingReach C (ε i) R₀ t
        linarith only [h₁, hpos]
      rcases lt_or_ge (s₁ + n * (δ / 2)) (3 / 2) with hlt | hge
      · rw [min_eq_left hlt.le] at hwp
        obtain ⟨w', p', h₁, h₂⟩ := step hpos (by linarith only [hnN]) (by linarith only [hn₀]) hlt hwp
        refine ⟨w', p', h₁, fun z hz hz' hzd ↦ ?_⟩
        obtain ⟨k₁, k₂⟩ := h₂ z hz (hz'.trans_le (le_add_of_nonneg_right (by positivity))) hzd
        obtain ⟨k₃, k₄⟩ := hag z hz hz' (hsub _ hzd)
        exact ⟨k₁.trans k₃, fun v ↦ (k₂ v).trans (k₄ v)⟩
      · refine ⟨w, p, hwp.shrink (by linarith only [hpos]) ?_ ?_, fun z hz hz' hzd ↦
          hag z hz hz' (hsub _ hzd)⟩
        · rw [min_eq_right hge, min_eq_right (hge.trans (by linarith only [hδ]))]
        · rw [min_eq_right (hge.trans (by linarith only [hδ]))]
          exact hs₀e
  obtain ⟨w, p, hwp, hag⟩ := hsteps (N + 1) le_rfl
  have e₁ : r - ((N + 1 : ℕ) : ℝ) / (N + 1) = r - 1 := by
    push_cast
    rw [div_self hN₁.ne']
  have e₂ : min (s₁ + ((N + 1 : ℕ) : ℝ) * (δ / 2)) (3 / 2) = 3 / 2 := by
    refine min_eq_right ?_
    have h₁ := (div_le_iff₀ (half_pos hδ)).mp hN
    have h₂ : 0 < s₁ := hs₀.trans hsol.start
    push_cast
    linarith only [h₁, h₂, hδ]
  rw [e₁, e₂] at hwp
  rw [e₁] at hag
  exact ⟨w, p, hwp, hag, fun t ht Y hY ↦ (restart le_rfl (by linarith only) hwp ht).small Y hY,
    bounds le_rfl (by linarith only) hwp⟩

end OuterProfileBounds

end NLW
