module

public import NLW.Scalar.JoinFar
public import NLW.Scalar.JoinedSchedule
public import NLW.Scalar.RegularSchedule

import NLW.Scalar.TerminalPotential
import NLW.Scalar.WeylTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The far joining brackets on a regular smooth schedule

Choose the coefficient moment delays on the ambient time measure. They then
apply on every sufficiently late tail of the same smooth schedule.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket

/-- The decay thresholds give a conditional estimate almost everywhere on the
ambient measure, so the same thresholds apply after restriction. -/
private theorem exists_joinFarMoment_delay_ae {μ : Measure ℝ} {H : ℝ → ℝ} {c : ST → ℂ}
    (hH : ∀ᵐ a ∂μ, 0 < H a) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hm : ∀ j : ℕ, ∀ᵐ a ∂μ,
      Integrable (fun z ↦ lam z ^ j * ‖c (a, z)‖) ∧
      (∫ z, lam z ^ j * ‖c (a, z)‖) ≤ C j * H a ^ (-(((j + 5 : ℕ) : ℝ) / 2)))
    (k R : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ᵐ a ∂μ, ∀ i : ℕ, H a ≤ ε i →
        H a ^ (-((i : ℝ) / 32)) * joinFarMoment (H a) k (fun z ↦ c (a, z)) ≤ H a ^ R := by
  let n (i : ℕ) := k + R + i + 2
  let D (i : ℕ) := (2 : ℝ) ^ n i * C (k + n i)
  let ε (i : ℕ) := (max 1 (D i))⁻¹
  have hε (i : ℕ) : ε i ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),
      (inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_left _ _)⟩
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hH, ae_all_iff.mpr hm] with a ha hm'
  intro i hs
  let E : ℝ := 4 * (n i : ℝ) - ((k + n i + 5 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - (R : ℝ)
  have hE : 1 ≤ E := by
    dsimp [E, n]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) R,
      Nat.cast_nonneg (α := ℝ) i]
  have ha₁ : H a ≤ 1 := hs.trans (hε i).2
  have hd : 0 ≤ D i := mul_nonneg (by positivity) (hC _)
  have hpay : D i * H a ^ E ≤ 1 := by
    calc
      _ ≤ D i * H a := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ha.le ha₁ hE) hd
      _ ≤ max 1 (D i) * H a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
      _ ≤ max 1 (D i) * ε i := mul_le_mul_of_nonneg_left hs (zero_le_one.trans (le_max_left _ _))
      _ = 1 := mul_inv_cancel₀ (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have ht := joinFarMoment_le (n := n i) ha (hm' k).1 (hm' (k + n i)).1
  calc
    _ ≤ H a ^ (-((i : ℝ) / 32)) * ((2 * H a ^ 4) ^ n i *
        (C (k + n i) * H a ^ (-(((k + n i + 5 : ℕ) : ℝ) / 2)))) :=
      mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left (hm' _).2 (by positivity)))
        (Real.rpow_nonneg ha.le _)
    _ = (D i * H a ^ E) * H a ^ R := by
      dsimp only [D, E]
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (H a) (4 * n i),
        Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_natCast (H a) R]
      rw [show (4 * (n i : ℝ) - ((k + n i + 5 : ℕ) : ℝ) / 2 - (i : ℝ) / 32 - (R : ℝ)) =
        (-((i : ℝ) / 32) + 4 * (n i : ℝ) + -(((k + n i + 5 : ℕ) : ℝ) / 2)) - R by ring,
        Real.rpow_sub ha, Real.rpow_add ha, Real.rpow_add ha]
      field_simp [(Real.rpow_pos_of_pos ha (R : ℝ)).ne']
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpay (pow_nonneg ha.le R)

private theorem memLp_joinFar_cubic_of_moment {μ : Measure ℝ} [SFinite μ] {h δ H₀ : ℝ}
    (hh : 0 < h) (h₀ : H₀ ∈ Ioo (0 : ℝ) 1) {N : ℝ → ℕ} {F₀ f : ℝ → ℝ}
    (hF₀ : Measurable F₀) (hf : Measurable f)
    {c u : ST → ℂ} {r : ℝ → Space → Space → ℂ}
    (hc : Measurable c) (hu : Measurable u)
    (hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
    {D : ℝ} (hD : 0 ≤ D) {s d R : ℕ} (hk : 3 + d + s = 5)
    (horder : ∀ a ξ η, ‖r a ξ η‖ ≤ D * max (lam ξ) (lam η) ^ d)
    (hsmall : ∀ᵐ a ∂μ, sourceScheduleScale h δ a ≤ H₀)
    (hfull : ∀ᵐ a ∂μ, Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c (a, z)‖))
    (htail : ∀ᵐ a ∂μ, sourceScheduleScale h δ a ^ (-((N a : ℝ) / 32)) *
      joinFarMoment (sourceScheduleScale h δ a) 5 (fun z ↦ c (a, z)) ≤
        sourceScheduleScale h δ a ^ (R + s + 1))
    (hweight : ∀ᵐ a ∂μ, Real.exp (f a) ≤
      Real.exp (F₀ a) * sourceScheduleScale h δ a ^ (-((N a : ℝ) / 32))) :
    let H := sourceScheduleScale h δ
    let U := fun x : ST ↦ (Real.exp (F₀ x.1) * H x.1 ^ s) •
      (lam x.2 ^ (-(s : ℤ)) • u x)
    let V := fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • joinFarCommutator h δ c u r x)
    MemLp U 2 (μ.prod volume) → MemLp V 2 (μ.prod volume) ∧
      lpNorm V 2 (μ.prod volume) ≤ (32 * H₀ ^ R) * (D * lpNorm U 2 (μ.prod volume)) := by
  intro H U V hin
  let U₀ (a : ℝ) := Real.exp (F₀ a) * H a ^ s
  let V₀ (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let cost (a : ℝ) := D * 32 * joinFarMoment (H a) 5 (fun z ↦ c (a, z))
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHm : Measurable H := by unfold H sourceScheduleScale; fun_prop
  have hU : Measurable U₀ := (Real.measurable_exp.comp hF₀).mul (hHm.pow_const s)
  have hV : Measurable V₀ := (hHm.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
  have hlog : ∀ᵐ a ∂μ, 0 < Real.log (H a)⁻¹ :=
    hsmall.mono fun a ha ↦ Real.log_pos ((one_lt_inv₀ (hH a)).2 (ha.trans_lt h₀.2))
  have hD₀ : 0 ≤ D * 32 := mul_nonneg hD (by norm_num)
  have hbound : ∀ᵐ a ∂μ, V₀ a * cost a ≤ (D * 32 * H₀ ^ R) * U₀ a := by
    filter_upwards [hsmall, htail, hweight] with a ha ht hw
    have ha₁ : H a ≤ 1 := ha.trans h₀.2.le
    have htW : sourceTimeWeight H a ≤ (H a)⁻¹ := by
      have hi : 1 ≤ (H a)⁻¹ := (one_le_inv₀ (hH a)).2 ha₁
      unfold sourceTimeWeight
      exact (Real.rpow_le_rpow (Real.log_nonneg hi)
        ((Real.log_le_sub_one_of_pos (inv_pos.mpr (hH a))).trans (sub_le_self _ zero_le_one))
        (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans
          (Real.rpow_le_self_of_one_le hi (by norm_num))
    have hcost : 0 ≤ cost a := mul_nonneg hD₀
      (integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))
    calc
      _ ≤ ((H a)⁻¹ * (Real.exp (F₀ a) * H a ^ (-((N a : ℝ) / 32)))) * cost a :=
        mul_le_mul_of_nonneg_right (mul_le_mul htW hw (Real.exp_pos _).le
          (inv_nonneg.mpr (hH a).le)) hcost
      _ = (D * 32 * Real.exp (F₀ a) * (H a)⁻¹) *
          (H a ^ (-((N a : ℝ) / 32)) * joinFarMoment (H a) 5 (fun z ↦ c (a, z))) := by
        dsimp only [cost]; ring
      _ ≤ (D * 32 * Real.exp (F₀ a) * (H a)⁻¹) * H a ^ (R + s + 1) :=
        mul_le_mul_of_nonneg_left ht
          (mul_nonneg (mul_nonneg hD₀ (Real.exp_pos _).le) (inv_nonneg.mpr (hH a).le))
      _ = (D * 32 * H a ^ R) * U₀ a := by
        dsimp only [U₀]
        rw [pow_succ, pow_add]
        field_simp [(hH a).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hH a).le ha R) hD₀)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hH a).le _))
  have hj : Measurable (fun x : ST ↦ lam x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hslice : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ lam ξ ^ (3 : ℕ) • joinFarCommutator h δ c u r (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ lam ξ ^ (3 : ℕ) • joinFarCommutator h δ c u r (a, ξ)) 2 volume ≤
        cost a * lpNorm (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume := by
    filter_upwards [hlog, hfull] with a ha hm
    simpa only [hk, cost, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using
      memLp_joinFarCommutator_slice hh ha hD hc hu hr s 3 d (horder a) (by simpa only [hk])
  obtain ⟨_, hv, hb⟩ := memLp_two_prod_smul_and_lpNorm_le_of_slice
    ((hj.pow_const (-(s : ℤ))).smul hu)
    ((hj.pow_const (3 : ℕ)).smul (measurable_joinFarCommutator hc hu hr))
    hU hV (.of_forall fun a ↦ mul_pos (Real.exp_pos _) (pow_pos (hH a) _))
    (hlog.mono fun a ha ↦ mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _))
    (mul_nonneg hD₀ (pow_nonneg h₀.1.le _)) hbound hin hslice
  change lpNorm V 2 (μ.prod volume) ≤ (D * 32 * H₀ ^ R) * lpNorm U 2 (μ.prod volume) at hb
  exact ⟨hv, hb.trans_eq (by ring)⟩

/-- For any prescribed gain, the two far joining brackets share a single regular
time schedule. The given stage scale caps are retained. On every sufficiently
late tail, the sum of the first-order bracket on the time derivative and the
second-order bracket on the field lies in the strong source space with the
actual smooth exponent and plus weight. -/
theorem exists_regular_schedule_sourceX_joinFar_pair {μ : Measure ℝ} [SFinite μ]
    {h δ K₁ Cplus : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (K D E hShift b τ M ε₀ : ℕ → ℝ) (γ c₀ a₀ : ℝ)
    (hK₁ : 0 < K₁) (hK : ∀ i, K₁ ≤ K i) (hE : ∀ i, 1 ≤ E i) (hD : 1 ≤ D 0)
    (hShift_pos : ∀ i, 0 < hShift i) (hτ : ∀ i, 0 < τ i)
    (hε₀ : ∀ i, ε₀ i ∈ Ioc (0 : ℝ) 1)
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0)
    (c : Bool → ST → ℂ) (hc : ∀ i, Measurable (c i)) (C : Bool → ℕ → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hdec : ∀ i j, ∀ᵐ a ∂μ, ∀ z,
      ‖c i (a, z)‖ ≤ C i j * sourceScheduleScale h δ a ^ (-((j : ℝ) / 2)) * lam z ^ (-(j : ℤ)))
    (R : ℕ) :
    ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
      ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
      max a₀ 0 ≤ aₛ ∧
      (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, b i < A i / 2) ∧
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < hShift i ∧
        E i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
        E i * sourceScheduleScale h δ a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
        |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
        (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
          (10 ^ 6 : ℝ)⁻¹)) ∧
      let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
      let H := sourceScheduleScale h δ
      (∀ a, 0 ≤ a → levelDelayLog h δ a ^ (-(1 / 2) : ℝ) *
        levelReconstructionSum D (levels a).card ≤ 1) ∧
      (∀ a, aₛ ≤ a →
        let i := (levels a).card
        let n := 365 + i
        (c₀ ^ (-(n : ℝ)) + c₀ ^ (4 - (n : ℝ))) * M i *
          H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
      (∀ a, aₛ ≤ a → H a ≤ ε₀ (levels a).card) ∧
      ∀ {aStar : ℝ}, aₛ ≤ aStar →
        let ν := (μ.restrict (Ioi aStar)).prod (volume : Measure Space)
        let f := smoothLevelLimit γ (δ / 32) A t
        let W := sourcePlusWeight levels K (smoothStageIncrement A t δ) (fun a ↦ γ * a) H Cplus
        ∀ {wₐ w : ST → ℂ}, Measurable wₐ → Measurable w →
        ∀ {r₁ r₂ : ℝ → Space → Space → ℂ},
        Measurable (fun z : ST × Space ↦ r₁ z.1.1 z.1.2 z.2) →
        Measurable (fun z : ST × Space ↦ r₂ z.1.1 z.1.2 z.2) →
        ∀ {D₁ D₂ : ℝ}, 0 ≤ D₁ → 0 ≤ D₂ →
        (∀ a ξ η, ‖r₁ a ξ η‖ ≤ D₁ * max (lam ξ) (lam η) ^ (1 : ℕ)) →
        (∀ a ξ η, ‖r₂ a ξ η‖ ≤ D₂ * max (lam ξ) (lam η) ^ (2 : ℕ)) →
        let U₁ := fun x : ST ↦ (Real.exp (γ * x.1) * H x.1) • ((lam x.2)⁻¹ • wₐ x)
        let U₂ := fun x : ST ↦ Real.exp (γ * x.1) • w x
        let g := fun x : ST ↦
          joinFarCommutator h δ (c false) wₐ r₁ x + joinFarCommutator h δ (c true) w r₂ x
        MemLp U₁ 2 ν → MemLp U₂ 2 ν →
          MemLp (sourceX0Profile H W g) 2 ν ∧ MemLp (sourceHighProfile H f g) 2 ν ∧
          sourceX ν H f W g ≤ (64 * H aStar ^ R) * (D₁ * lpNorm U₁ 2 ν + D₂ * lpNorm U₂ 2 ν) := by
  let H := sourceScheduleScale h δ
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hm i := join_coefficient_moment_of_decay (hc i) (C i) (hdec i)
  obtain ⟨ε₁, hε₁, htail₁⟩ := exists_joinFarMoment_delay_ae (H := H) (.of_forall hH)
    (fun j ↦ C false (j + 5) * weylMomentConstant)
    (fun j ↦ mul_nonneg (hC false (j + 5)) weylMomentConstant_nonneg) (hm false) 5 (R + 1 + 1)
  obtain ⟨ε₂, hε₂, htail₂⟩ := exists_joinFarMoment_delay_ae (H := H) (.of_forall hH)
    (fun j ↦ C true (j + 5) * weylMomentConstant)
    (fun j ↦ mul_nonneg (hC true (j + 5)) weylMomentConstant_nonneg) (hm true) 5 (R + 0 + 1)
  let ε (i : ℕ) := min (min (ε₀ i) (1 / 2)) (min (ε₁ i) (ε₂ i))
  have hε (i : ℕ) : ε i ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (lt_min (hε₀ i).1 (by norm_num)) (lt_min (hε₁ i).1 (hε₂ i).1),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (hε₀ i).2⟩
  obtain ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap, hhalf, hb, hKdelay, hstage,
    hrec, hcoeff, hbounds⟩ :=
    exists_regular_schedule_delays K D E hShift b τ M ε γ c₀ a₀
      hh hδ hK₁ hK hE hD hShift_pos hτ hε hzero
  refine ⟨aₛ, t, A, hB, haₛ, ht, hA, hmono, hlim, hgap, hhalf, hb, hKdelay, hstage,
    hrec, hcoeff, fun a ha ↦ ((hbounds a ha).1.trans (min_le_left _ _)).trans (min_le_left _ _), ?_⟩
  intro aStar hStar ν f W wₐ w hwₐ hw r₁ r₂ hr₁ hr₂ D₁ D₂ hD₁ hD₂ ho₁ ho₂ U₁ U₂ g hU₁ hU₂
  let ρ := μ.restrict (Ioi aStar)
  let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
  let N (a : ℝ) := (levels a).card
  have hlate : ∀ᵐ a ∂ρ, aStar < a := ae_restrict_mem measurableSet_Ioi
  have hA₀ i : 0 ≤ A i := zero_le_four.trans (hA i).le
  have hnonneg : 0 ≤ aStar := (le_max_right a₀ 0).trans (haₛ.trans hStar)
  have hHmono : Antitone H := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hδ.le))) hh.le
  have h₀ : H aStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨hH _, (((hbounds aStar hStar).1.trans (min_le_left _ _)).trans
      (min_le_right _ _)).trans_lt (by norm_num)⟩
  have hsmall : ∀ᵐ a ∂ρ, H a ≤ min (H aStar) (ε (N a)) :=
    hlate.mono fun a ha ↦ le_min (hHmono ha.le) (hbounds a (hStar.trans ha.le)).1
  have hHtail : ∀ᵐ a ∂ρ, H a ≤ H aStar := hsmall.mono fun _ ha ↦ ha.trans (min_le_left _ _)
  have hεtail₁ : ∀ᵐ a ∂ρ, H a ≤ ε₁ (N a) := hsmall.mono fun _ ha ↦
    (ha.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεtail₂ : ∀ᵐ a ∂ρ, H a ≤ ε₂ (N a) := hsmall.mono fun _ ha ↦
    (ha.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf : Measurable f := (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hF₀ : Measurable (fun a : ℝ ↦ γ * a) := measurable_const.mul measurable_id
  have hweight : ∀ᵐ a ∂ρ, Real.exp (f a) ≤
      Real.exp (γ * a) * H a ^ (-((N a : ℝ) / 32)) := by
    filter_upwards [hlate] with a ha
    have hcap j hj := ((hbounds a (hStar.trans ha.le)).2 j hj).2.2
    change Real.exp (smoothLevelLimit γ (δ / 32) A t a) ≤ _
    rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
    exact exp_sourceFullExponent_le_join_active_count (hH a) hcap
  have hfst : QuasiMeasurePreserving Prod.fst ν ρ := Measure.quasiMeasurePreserving_fst
  have hscaleTime : ∀ᵐ a ∂ρ, 0 ≤ H a ∧ H a ≤ 1 :=
    hHtail.mono fun a ha ↦ ⟨(hH a).le, ha.trans h₀.2.le⟩
  have hscale : ∀ᵐ x ∂ν, 0 ≤ H x.1 ∧ H x.1 ≤ 1 := hfst.ae hscaleTime
  have hW : Measurable W ∧ ∀ x, 0 < W x :=
    measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ Cplus⁻¹
  have hplus : ∀ᵐ x ∂ν, 0 ≤ W x ∧ W x ≤ Real.exp (f x.1) :=
    (hfst.ae hlate).mono fun x hx ↦
      ⟨(hW.2 x).le, sourcePlusWeight_smooth_le_exp ht hA₀ hB hδ.le x (hnonneg.trans hx.le)⟩
  have hgm : Measurable g := (measurable_joinFarCommutator (h := h) (δ := δ) (hc false) hwₐ hr₁).add
    (measurable_joinFarCommutator (h := h) (δ := δ) (hc true) hw hr₂)
  have ht₁ := (ae_restrict_of_ae (s := Ioi aStar) htail₁).and hεtail₁ |>.mono
    fun a ha ↦ ha.1 (N a) ha.2
  have ht₂ := (ae_restrict_of_ae (s := Ioi aStar) htail₂).and hεtail₂ |>.mono
    fun a ha ↦ ha.1 (N a) ha.2
  have hv₁ := memLp_joinFar_cubic_of_moment (μ := ρ) hh h₀ hF₀ hf (hc false) hwₐ hr₁ hD₁
    (s := 1) (R := R) (by decide) ho₁ hHtail (ae_restrict_of_ae ((hm false 5).mono fun _ h ↦ h.1))
    ht₁ hweight (by simpa only [pow_one, Nat.cast_one, zpow_neg_one] using hU₁)
  have hv₂ := memLp_joinFar_cubic_of_moment (μ := ρ) hh h₀ hF₀ hf (hc true) hw hr₂ hD₂
    (s := 0) (R := R) (by decide) ho₂ hHtail (ae_restrict_of_ae ((hm true 5).mono fun _ h ↦ h.1))
    ht₂ hweight (by simpa only [pow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero, one_smul] using hU₂)
  simp only [pow_one, Nat.cast_one, zpow_neg_one] at hv₁
  simp only [pow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero, one_smul] at hv₂
  have hv := hv₁.1.add hv₂.1
  have hbV := (lpNorm_add_le hv₁.1 (by norm_num)).trans (add_le_add hv₁.2 hv₂.2)
  have hV : (fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • g x)) =
      (fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
        (lam x.2 ^ (3 : ℕ) • joinFarCommutator h δ (c false) wₐ r₁ x)) +
      (fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
        (lam x.2 ^ (3 : ℕ) • joinFarCommutator h δ (c true) w r₂ x)) := by
    funext x
    simp only [g, Pi.add_apply, smul_add]
  rw [← hV] at hv hbV
  have hHm : Measurable H := by unfold H sourceScheduleScale; fun_prop
  obtain ⟨hx₀, hx₃, hx⟩ := sourceX_le_two_of_joinFar_cubic
    hHm hf hW.1 hgm hscale hplus hv
  refine ⟨hx₀, hx₃, hx.trans ((mul_le_mul_of_nonneg_left hbV (by norm_num)).trans_eq ?_)⟩
  dsimp only [U₁, U₂]
  ring

end NLW
