module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.BackwardCommutators
public import NLW.Scalar.JoinSymbol
public import NLW.Scalar.SourceNorm

import NLW.Scalar.TerminalPotential
import NLW.Scalar.TerminalPotentialDecay
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Noncomparable frequency shifts in the logarithmic join -/

public section

namespace NLW

open MeasureTheory Set
open scoped ENNReal

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket

/-- A pair of Japanese brackets lies outside the closed factor-two range. -/
@[expose] def JoinFar (ξ η : Space) : Prop :=
  2 * lam η < lam ξ ∨ 2 * lam ξ < lam η

/-- The strict factor-two separation is equivalent to being outside the
closed interval for the ratio of output and input brackets. -/
theorem joinFar_iff_ratio_notMem_Icc (ξ η : Space) :
    JoinFar ξ η ↔ lam ξ / lam η ∉ Icc (1 / 2 : ℝ) 2 := by
  rw [JoinFar, mem_Icc, not_and_or, not_le, not_le,
    div_lt_iff₀ (japaneseBracket_pos η), lt_div_iff₀ (japaneseBracket_pos η)]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith only [h])
  · rintro (h | h)
    · exact Or.inr (by linarith only [h])
    · exact Or.inl h

/-- If the multiplier constant below the transition changes, the shift is at
least half the larger bracket and half the lower transition threshold. -/
theorem JoinFar.shift_bounds {ξ η : Space} (hfar : JoinFar ξ η)
    {H : ℝ} {p : Space → ℝ} (hlo : ∀ ζ, lam ζ ≤ (H ^ 4)⁻¹ → p ζ = 1)
    (hp : p η ≠ p ξ) :
    max (lam ξ) (lam η) / 2 ≤ ‖ξ - η‖ ∧ (H ^ 4)⁻¹ / 2 ≤ ‖ξ - η‖ := by
  have h₁ : lam ξ ≤ lam η + ‖ξ - η‖ := by
    simpa only [add_sub_cancel] using japaneseBracket_add_le η (ξ - η)
  have h₂ : lam η ≤ lam ξ + ‖ξ - η‖ := by
    rw [← norm_sub_rev]
    simpa only [add_sub_cancel] using japaneseBracket_add_le ξ (η - ξ)
  have hm : max (lam ξ) (lam η) / 2 ≤ ‖ξ - η‖ := by
    rcases hfar with h | h
    · rw [max_eq_left (by linarith only [h, japaneseBracket_pos η])]
      linarith only [h, h₁]
    · rw [max_eq_right (by linarith only [h, japaneseBracket_pos ξ])]
      linarith only [h, h₂]
  refine ⟨hm, ?_⟩
  have hcut : (H ^ 4)⁻¹ ≤ max (lam ξ) (lam η) := by
    by_contra! h
    exact hp ((hlo η ((le_max_right _ _).trans h.le)).trans
      (hlo ξ ((le_max_left _ _).trans h.le)).symm)
  linarith only [hcut, hm]

/-- The actual joining multiplier changes on a noncomparable pair only
when the coefficient shift exceeds both separation thresholds. -/
theorem joinSymbol_far_shift_bounds {h δ a : ℝ} (hh : 0 < h)
    (hlog : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) {ξ η : Space}
    (hfar : lam ξ / lam η ∉ Icc (1 / 2 : ℝ) 2)
    (hp : joinSymbol h δ (a, η) ≠ joinSymbol h δ (a, ξ)) :
    max (lam ξ) (lam η) / 2 ≤ ‖ξ - η‖ ∧
      (sourceScheduleScale h δ a ^ 4)⁻¹ / 2 ≤ ‖ξ - η‖ :=
  ((joinFar_iff_ratio_notMem_Icc ξ η).2 hfar).shift_bounds
    (H := sourceScheduleScale h δ a) (fun ζ hz ↦ joinSymbol_eq_one hh (x := (a, ζ)) hlog hz) hp

/-- The baseline inverse-order input for the time derivative follows from
the temporal multiplier with at most one inverse power of the scale. -/
theorem joinFar_baseline_temporal_weight_le {H : ℝ} (hH : 0 < H) (h₁ : H ≤ 1)
    (ξ : Space) : H * (lam ξ)⁻¹ ≤ 2 * (lam ξ + H⁻¹)⁻¹ := by
  have hl := japaneseBracket_pos ξ
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hl (add_pos hl (inv_pos.mpr hH))]
  rw [mul_add, mul_inv_cancel₀ hH.ne']
  linarith only [mul_le_of_le_one_left hl.le h₁, one_le_japaneseBracket ξ]

/-- The coefficient moment restricted to the actual large shifts of the join. -/
@[expose] noncomputable def joinFarMoment (H : ℝ) (k : ℕ) (c : Space → ℂ) : ℝ :=
  ∫ z in {z : Space | (H ^ 4)⁻¹ / 2 ≤ ‖z‖}, lam z ^ k * ‖c z‖

/-- A full moment of order k + n controls the large-shift moment of order k
with gain (2 H⁴)^n. -/
theorem joinFarMoment_le {H : ℝ} (hH : 0 < H) {c : Space → ℂ} {k n : ℕ}
    (hk : Integrable (fun z ↦ lam z ^ k * ‖c z‖))
    (hkn : Integrable (fun z ↦ lam z ^ (k + n) * ‖c z‖)) :
    joinFarMoment H k c ≤ (2 * H ^ 4) ^ n * ∫ z, lam z ^ (k + n) * ‖c z‖ := by
  have hs : MeasurableSet {z : Space | (H ^ 4)⁻¹ / 2 ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hH₄ := pow_pos hH 4
  have hbase : 0 ≤ 2 * H ^ 4 := by positivity
  unfold joinFarMoment
  calc
    _ ≤ ∫ z in {z : Space | (H ^ 4)⁻¹ / 2 ≤ ‖z‖},
        (2 * H ^ 4) ^ n * (lam z ^ (k + n) * ‖c z‖) := by
      apply setIntegral_mono_on hk.integrableOn (hkn.const_mul _).integrableOn hs
      intro z hz
      have hz' : (H ^ 4)⁻¹ / 2 ≤ lam z := hz.trans (norm_le_japaneseBracket z)
      have hone : 1 ≤ (2 * H ^ 4) * lam z := by
        have h := mul_le_mul_of_nonneg_left hz' hbase
        rw [show 2 * H ^ 4 * ((H ^ 4)⁻¹ / 2) = 1 by field_simp] at h
        exact h
      calc
        _ ≤ (lam z ^ k * ‖c z‖) * ((2 * H ^ 4) * lam z) ^ n :=
          le_mul_of_one_le_right (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)) (one_le_pow₀ hone)
        _ = _ := by rw [mul_pow, pow_add]; ac_rfl
    _ ≤ ∫ z, (2 * H ^ 4) ^ n * (lam z ^ (k + n) * ‖c z‖) :=
      setIntegral_le_integral (hkn.const_mul _) (.of_forall fun z ↦ mul_nonneg (pow_nonneg hbase _) (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

/-- Pointwise Fourier decay at every order gives full coefficient moments,
using five extra derivatives for spatial integration. -/
theorem join_coefficient_moment_of_decay {μ : Measure ℝ} {H : ℝ → ℝ}
    {c : ST → ℂ} (hc : Measurable c) (C : ℕ → ℝ)
    (hdec : ∀ j : ℕ, ∀ᵐ a ∂μ, ∀ z,
      ‖c (a, z)‖ ≤ C j * H a ^ (-((j : ℝ) / 2)) * lam z ^ (-(j : ℤ))) (k : ℕ) :
    ∀ᵐ a ∂μ, Integrable (fun z ↦ lam z ^ k * ‖c (a, z)‖) ∧
      (∫ z, lam z ^ k * ‖c (a, z)‖) ≤
        (C (k + 5) * weylMomentConstant) * H a ^ (-(((k + 5 : ℕ) : ℝ) / 2)) := by
  filter_upwards [hdec (k + 5)] with a ha
  let A := C (k + 5) * H a ^ (-(((k + 5 : ℕ) : ℝ) / 2))
  have hm := integrable_weyl_moment_majorant.const_mul A
  have hle (z : Space) : lam z ^ k * ‖c (a, z)‖ ≤ A * lam z ^ (-5 : ℤ) := by
    calc
      _ ≤ lam z ^ k * (A * lam z ^ (-((k + 5 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left (ha z) (pow_nonneg (japaneseBracket_pos z).le _)
      _ = _ := by
        rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ (japaneseBracket_pos z).ne']
        congr 2
        omega
  have hi : Integrable (fun z ↦ lam z ^ k * ‖c (a, z)‖) :=
    hm.mono' ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const k).mul
      (hc.comp (measurable_const.prodMk measurable_id)).norm).aestronglyMeasurable
      (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]; exact hle z)
  refine ⟨hi, (integral_mono hi hm hle).trans_eq ?_⟩
  rw [integral_const_mul, ← weylMomentConstant]
  dsimp [A]
  ring

/-- Choose a scale threshold for each active count. Below that threshold the
restricted moment absorbs the count and leaves any prescribed power of H. -/
theorem exists_joinFarMoment_delay {μ : Measure ℝ} {H : ℝ → ℝ} {c : ST → ℂ}
    (hH : ∀ᵐ a ∂μ, 0 < H a) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hm : ∀ j : ℕ, ∀ᵐ a ∂μ,
      Integrable (fun z ↦ lam z ^ j * ‖c (a, z)‖) ∧
      (∫ z, lam z ^ j * ‖c (a, z)‖) ≤ C j * H a ^ (-(((j + 5 : ℕ) : ℝ) / 2)))
    (k R : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ N : ℝ → ℕ, (∀ᵐ a ∂μ, H a ≤ ε (N a)) →
        ∀ᵐ a ∂μ, H a ^ (-((N a : ℝ) / 32)) * joinFarMoment (H a) k (fun z ↦ c (a, z)) ≤ H a ^ R := by
  let n (i : ℕ) := k + R + i + 2
  let D (i : ℕ) := (2 : ℝ) ^ n i * C (k + n i)
  let ε (i : ℕ) := (max 1 (D i))⁻¹
  have hε (i : ℕ) : ε i ∈ Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _)),
      (inv_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))).2 (le_max_left _ _)⟩
  refine ⟨ε, hε, fun N hsmall ↦ ?_⟩
  filter_upwards [hH, hsmall, ae_all_iff.mpr hm] with a ha hs hm'
  let i := N a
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


/-- The Fourier action of the noncomparable part of a single coefficient
term in the bracket with the actual logarithmic joining symbol. -/
@[expose] noncomputable def joinFarCommutator (h δ : ℝ) (c u : ST → ℂ)
    (r : ℝ → Space → Space → ℂ) (x : ST) : ℂ :=
  backwardFourierShift volume (fun z ↦ c (x.1, z))
    (fun ξ η ↦ {y : Space × Space | JoinFar y.1 y.2}.indicator
      (fun y ↦ r x.1 y.1 y.2 *
        ((joinSymbol h δ (x.1, y.2) - joinSymbol h δ (x.1, y.1) : ℝ) : ℂ)) (ξ, η))
    (fun η ↦ u (x.1, η)) x.2

private theorem measurable_joinFarSet :
    MeasurableSet {y : Space × Space | JoinFar y.1 y.2} := by
  have hx : Measurable (fun y : Space × Space ↦ lam y.1) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_fst
  have hy : Measurable (fun y : Space × Space ↦ lam y.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  exact (measurableSet_lt (hy.const_mul 2) hx).union (measurableSet_lt (hx.const_mul 2) hy)

private theorem measurable_joinFarSymbol {h δ : ℝ} :
    Measurable (joinSymbol h δ) := by
  unfold joinSymbol
  apply contDiff_joinCutoff.continuous.measurable.comp
  have hH : Continuous (sourceScheduleScale h δ) := by unfold sourceScheduleScale; fun_prop
  exact (((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).log).div
    ((hH.measurable.comp measurable_fst).inv.log)).sub_const 4

/-- The far commutator has a jointly measurable Fourier representative. -/
theorem measurable_joinFarCommutator {h δ : ℝ} {c u : ST → ℂ}
    {r : ℝ → Space → Space → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2)) :
    Measurable (joinFarCommutator h δ c u r) := by
  let e : ST × Space → ST := fun z ↦ (z.1.1, z.1.2 - z.2)
  have he : Measurable e := measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  have hs : Measurable (fun z : ST × Space ↦ (z.1.2, z.1.2 - z.2)) :=
    measurable_fst.snd.prodMk (measurable_fst.snd.sub measurable_snd)
  have hp : Measurable (fun z : ST × Space ↦
      ((joinSymbol h δ (e z) - joinSymbol h δ z.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_joinFarSymbol.comp he).sub (measurable_joinFarSymbol.comp measurable_fst))
  have hP := ((hr.comp (measurable_fst.prodMk he.snd)).mul hp).indicator
    (hs measurable_joinFarSet)
  have hK := hP.mul ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hu.comp he))
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

/-- The actual shift moment gives a spatial bound from order −s to order t.
The differential symbol has order d, so the moment degree is t + d + s. -/
theorem memLp_joinFarCommutator_slice {h δ a D : ℝ} (hh : 0 < h)
    (hlog : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (hD : 0 ≤ D)
    {c u : ST → ℂ} {r : ℝ → Space → Space → ℂ} (hc : Measurable c) (hu : Measurable u)
    (hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
    (s t d : ℕ) (horder : ∀ ξ η, ‖r a ξ η‖ ≤ D * max (lam ξ) (lam η) ^ d)
    (hm : Integrable (fun z ↦ lam z ^ (t + d + s) * ‖c (a, z)‖))
    (hin : MemLp (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume) :
    let v := fun ξ ↦ lam ξ ^ t • joinFarCommutator h δ c u r (a, ξ)
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤
      (D * 2 ^ (t + d + s) * joinFarMoment (sourceScheduleScale h δ a) (t + d + s)
        (fun z ↦ c (a, z))) * lpNorm (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume := by
  classical
  let H := sourceScheduleScale h δ a
  let k := t + d + s
  let E : Set Space := {z | (H ^ 4)⁻¹ / 2 ≤ ‖z‖}
  let F : Set (Space × Space) := {y | JoinFar y.1 y.2}
  let p (ξ : Space) := joinSymbol h δ (a, ξ)
  let P (y : Space × Space) := F.indicator
    (fun y ↦ r a y.1 y.2 * ((p y.2 - p y.1 : ℝ) : ℂ)) y
  let K (ξ z : Space) := lam ξ ^ t • (P (ξ, ξ - z) * (c (a, z) * u (a, ξ - z)))
  let B : Space → ℝ := E.indicator (fun z ↦ lam z ^ k * ‖c (a, z)‖)
  have hlam : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hp : Measurable p := measurable_joinFarSymbol.comp (measurable_const.prodMk measurable_id)
  have hP : Measurable P := ((hr.comp ((measurable_const.prodMk measurable_fst).prodMk
    measurable_snd)).mul (Complex.continuous_ofReal.measurable.comp
      ((hp.comp measurable_snd).sub (hp.comp measurable_fst)))).indicator measurable_joinFarSet
  have hsub : Measurable (fun y : Space × Space ↦ y.1 - y.2) := measurable_fst.sub measurable_snd
  have hK : Measurable (Function.uncurry K) :=
    ((hlam.comp measurable_fst).pow_const t).smul
      ((hP.comp (measurable_fst.prodMk hsub)).mul
        ((hc.comp (measurable_const.prodMk measurable_snd)).mul
          (hu.comp (measurable_const.prodMk hsub))))
  have hE : MeasurableSet E := measurableSet_le measurable_const continuous_norm.measurable
  have hB : Integrable B := hm.indicator hE
  have hB₀ (z : Space) : 0 ≤ B z := by
    by_cases hz : z ∈ E
    · rw [show B z = _ from indicator_of_mem hz _]
      exact mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
    · exact (indicator_of_notMem hz _).ge
  have hdom (ξ z : Space) : ‖K ξ z‖ ≤
      (D * 2 ^ k * B z) * ‖lam (ξ - z) ^ (-(s : ℤ)) • u (a, ξ - z)‖ := by
    by_cases hPz : P (ξ, ξ - z) = 0
    · simp only [K, hPz, zero_mul, smul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hB₀ z)) (norm_nonneg _)
    have hf : (ξ, ξ - z) ∈ F := by
      by_contra hf
      exact hPz (indicator_of_notMem hf _)
    have hdiff : p (ξ - z) ≠ p ξ := by
      intro heq
      apply hPz
      simp only [P, indicator_of_mem hf, heq, sub_self, Complex.ofReal_zero, mul_zero]
    have ⟨hmax, hshift⟩ := JoinFar.shift_bounds (H := H) hf (fun ζ hζ ↦ joinSymbol_eq_one hh (x := (a, ζ)) hlog hζ) hdiff
    rw [sub_sub_cancel] at hmax hshift
    have hM : max (lam ξ) (lam (ξ - z)) ≤ 2 * lam z := by
      linarith only [hmax, norm_le_japaneseBracket z]
    have hb (x : Space) := (joinSymbol_mem_Icc (h := h) (δ := δ) (a, x))
    have hdiff₁ : ‖((p (ξ - z) - p ξ : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      change -1 ≤ joinSymbol h δ (a, ξ - z) - joinSymbol h δ (a, ξ) ∧
        joinSymbol h δ (a, ξ - z) - joinSymbol h δ (a, ξ) ≤ 1
      exact ⟨by linarith only [(hb (ξ - z)).1, (hb ξ).2],
        by linarith only [(hb (ξ - z)).2, (hb ξ).1]⟩
    have horder' : ‖P (ξ, ξ - z)‖ ≤ D * (2 * lam z) ^ d := by
      rw [show P (ξ, ξ - z) = r a ξ (ξ - z) * ((p (ξ - z) - p ξ : ℝ) : ℂ) from
        indicator_of_mem hf _, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hdiff₁).trans
        ((horder ξ (ξ - z)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ((japaneseBracket_pos ξ).le.trans (le_max_left _ _)) hM d) hD))
    have hinv : lam (ξ - z) ^ (-(s : ℤ)) * lam (ξ - z) ^ s = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (japaneseBracket_pos _).ne')]
    have hout : lam ξ ≤ 2 * lam z := (le_max_left _ _).trans hM
    have hin' : lam (ξ - z) ≤ 2 * lam z := (le_max_right _ _).trans hM
    simp only [K, B, indicator_of_mem (show z ∈ E from hshift), norm_mul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _),
      Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos (ξ - z)).le _)]
    calc
      _ = (lam ξ ^ t * ‖P (ξ, ξ - z)‖ * lam (ξ - z) ^ s) *
          (‖c (a, z)‖ * (lam (ξ - z) ^ (-(s : ℤ)) * ‖u (a, ξ - z)‖)) := by
        calc
          _ = _ * (lam (ξ - z) ^ (-(s : ℤ)) * lam (ξ - z) ^ s) := by rw [hinv, mul_one]
          _ = _ := by ring
      _ ≤ ((2 * lam z) ^ t * (D * (2 * lam z) ^ d) * (2 * lam z) ^ s) *
          (‖c (a, z)‖ * (lam (ξ - z) ^ (-(s : ℤ)) * ‖u (a, ξ - z)‖)) := by
        have hξ₀ := (japaneseBracket_pos ξ).le
        have hz₀ := (japaneseBracket_pos z).le
        have hη₀ := (japaneseBracket_pos (ξ - z)).le
        gcongr
      _ = _ := by
        rw [show (2 * lam z) ^ t * (D * (2 * lam z) ^ d) * (2 * lam z) ^ s =
          D * (2 * lam z) ^ k by dsimp only [k]; rw [pow_add, pow_add]; ring, mul_pow]
        ring
  obtain ⟨_, hm', hn⟩ := memLp_integral_of_norm_le_shift hK.aestronglyMeasurable
    (hB.const_mul (D * 2 ^ k)) (.of_forall fun z ↦ mul_nonneg (by positivity) (hB₀ z))
    hin (.of_forall fun ξ ↦ .of_forall (hdom ξ))
  simpa only [K, P, F, p, joinFarCommutator, backwardFourierShift, integral_smul,
    integral_const_mul, B, E, integral_indicator hE, joinFarMoment] using And.intro hm' hn


private theorem join_time_weight_le_inv {H : ℝ → ℝ} {a : ℝ}
    (hH : 0 < H a) (h₁ : H a ≤ 1) : sourceTimeWeight H a ≤ (H a)⁻¹ := by
  have hi : 1 ≤ (H a)⁻¹ := (one_le_inv₀ hH).2 h₁
  unfold sourceTimeWeight
  exact (Real.rpow_le_rpow (Real.log_nonneg hi)
    (by linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hH)]) (by norm_num : 0 ≤ (1 / 4 : ℝ))).trans
      (Real.rpow_le_self_of_one_le hi (by norm_num))

/-- The far coefficient term gains any fixed power of the initial scale in
joint weighted L² at any fixed nonnegative spatial order. The baseline
input permits an inverse-scale loss of order l at Sobolev order −s.
The scale delay is selected from the actual coefficient decay constants
before the input and the active count are specified. -/
theorem exists_memLp_joinFarCommutator {μ : Measure ℝ} [SFinite μ] {h δ : ℝ}
    (hh : 0 < h) {c : ST → ℂ} (hc : Measurable c) (C : ℕ → ℝ)
    (hC : ∀ j, 0 ≤ C j)
    (hdec : ∀ j : ℕ, ∀ᵐ a ∂μ, ∀ z,
      ‖c (a, z)‖ ≤ C j * sourceScheduleScale h δ a ^ (-((j : ℝ) / 2)) * lam z ^ (-(j : ℤ)))
    (s t d l R : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ {H₀ : ℝ} (_h₀ : H₀ ∈ Ioo (0 : ℝ) 1) (N : ℝ → ℕ)
        (F₀ f : ℝ → ℝ) (_hF₀ : Measurable F₀) (_hf : Measurable f)
        (_hsmall : ∀ᵐ a ∂μ, sourceScheduleScale h δ a ≤ min H₀ (ε (N a)))
        (_hweight : ∀ᵐ a ∂μ, Real.exp (f a) ≤
          Real.exp (F₀ a) * sourceScheduleScale h δ a ^ (-((N a : ℝ) / 32)))
        {u : ST → ℂ} {r : ℝ → Space → Space → ℂ}
        (_hu : Measurable u) (_hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
        {D : ℝ} (_hD : 0 ≤ D)
        (_horder : ∀ a ξ η, ‖r a ξ η‖ ≤ D * max (lam ξ) (lam η) ^ d),
        let H := sourceScheduleScale h δ
        let U := fun x : ST ↦ (Real.exp (F₀ x.1) * H x.1 ^ l) •
          (lam x.2 ^ (-(s : ℤ)) • u x)
        let V := fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
          (lam x.2 ^ t • joinFarCommutator h δ c u r x)
        MemLp U 2 (μ.prod volume) →
          MemLp V 2 (μ.prod volume) ∧ lpNorm V 2 (μ.prod volume) ≤
            (D * 2 ^ (t + d + s) * H₀ ^ R) * lpNorm U 2 (μ.prod volume) := by
  let H := sourceScheduleScale h δ
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHm : Measurable H := by unfold H sourceScheduleScale; fun_prop
  let k := t + d + s
  have hm := join_coefficient_moment_of_decay hc C hdec
  obtain ⟨ε, hε, hdelay⟩ := exists_joinFarMoment_delay (H := H) (.of_forall hH)
    (fun j ↦ C (j + 5) * weylMomentConstant)
    (fun j ↦ mul_nonneg (hC _) weylMomentConstant_nonneg) hm k (R + l + 1)
  refine ⟨ε, hε, ?_⟩
  intro H₀ h₀ N F₀ f hF₀ hf hsmall hweight u r hu hr D hD horder _ U V hin
  let U₀ (a : ℝ) := Real.exp (F₀ a) * H a ^ l
  let V₀ (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let cost (a : ℝ) := D * 2 ^ k * joinFarMoment (H a) k (fun z ↦ c (a, z))
  have hU : Measurable U₀ := (Real.measurable_exp.comp hF₀).mul (hHm.pow_const l)
  have hV : Measurable V₀ := (hHm.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
  have hlog : ∀ᵐ a ∂μ, 0 < Real.log (H a)⁻¹ :=
    hsmall.mono fun a ha ↦ Real.log_pos ((one_lt_inv₀ (hH a)).2 ((ha.trans (min_le_left _ _)).trans_lt h₀.2))
  have hbound : ∀ᵐ a ∂μ, V₀ a * cost a ≤ (D * 2 ^ k * H₀ ^ R) * U₀ a := by
    filter_upwards [hsmall, hweight, hdelay N (hsmall.mono fun _ ha ↦ ha.trans (min_le_right _ _))]
      with a ha hw ht
    have hHa := hH a
    have ha₀ : H a ≤ H₀ := ha.trans (min_le_left _ _)
    have ha₁ : H a ≤ 1 := ha₀.trans h₀.2.le
    have hm₀ : 0 ≤ joinFarMoment (H a) k (fun z ↦ c (a, z)) :=
      integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)
    have hDk : 0 ≤ D * (2 : ℝ) ^ k := by positivity
    calc
      _ ≤ ((H a)⁻¹ * (Real.exp (F₀ a) * H a ^ (-((N a : ℝ) / 32)))) * cost a :=
        mul_le_mul_of_nonneg_right (mul_le_mul (join_time_weight_le_inv hHa ha₁) hw
          (Real.exp_pos _).le (inv_nonneg.mpr hHa.le)) (mul_nonneg hDk hm₀)
      _ = (D * 2 ^ k * Real.exp (F₀ a) * (H a)⁻¹) *
          (H a ^ (-((N a : ℝ) / 32)) * joinFarMoment (H a) k (fun z ↦ c (a, z))) := by
        dsimp only [cost]
        ring
      _ ≤ (D * 2 ^ k * Real.exp (F₀ a) * (H a)⁻¹) * H a ^ (R + l + 1) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = (D * 2 ^ k * H a ^ R) * U₀ a := by
        dsimp only [U₀]
        rw [pow_succ, pow_add]
        field_simp [hHa.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHa.le ha₀ R) hDk)
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg hHa.le _))
  have hj : Measurable (fun x : ST ↦ lam x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hslice : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ lam ξ ^ t • joinFarCommutator h δ c u r (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ lam ξ ^ t • joinFarCommutator h δ c u r (a, ξ)) 2 volume ≤
        cost a * lpNorm (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume := by
    filter_upwards [hlog, hm k] with a ha hm' using
      memLp_joinFarCommutator_slice hh ha hD hc hu hr s t d (horder a) hm'.1
  exact (memLp_two_prod_smul_and_lpNorm_le_of_slice
    ((hj.pow_const (-(s : ℤ))).smul hu)
    ((hj.pow_const t).smul (measurable_joinFarCommutator hc hu hr))
    hU hV (.of_forall fun a ↦ mul_pos (Real.exp_pos _) (pow_pos (hH a) _))
    (hlog.mono fun a ha ↦ mul_pos (Real.rpow_pos_of_pos ha _) (Real.exp_pos _))
    (mul_nonneg (by positivity) (pow_nonneg h₀.1.le _)) hbound hin hslice).2


/-- The full exponential cubic profile controls both terms of the strong
source norm. This comparison also applies after a spatial cutoff. -/
theorem sourceX_le_two_of_joinFar_cubic {ν : Measure ST} {H f : ℝ → ℝ}
    {W : ST → ℝ} {g : ST → ℂ} (hH : Measurable H) (hf : Measurable f)
    (hW : Measurable W) (hg : Measurable g)
    (hscale : ∀ᵐ x ∂ν, 0 ≤ H x.1 ∧ H x.1 ≤ 1)
    (hweight : ∀ᵐ x ∂ν, 0 ≤ W x ∧ W x ≤ Real.exp (f x.1))
    (hv : MemLp (fun x ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • g x)) 2 ν) :
    MemLp (sourceX0Profile H W g) 2 ν ∧ MemLp (sourceHighProfile H f g) 2 ν ∧
      sourceX ν H f W g ≤ 2 * lpNorm
        (fun x ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) • (lam x.2 ^ (3 : ℕ) • g x)) 2 ν := by
  let v (x : ST) := (sourceTimeWeight H x.1 * Real.exp (f x.1)) • (lam x.2 ^ (3 : ℕ) • g x)
  have ht : Measurable (fun x : ST ↦ sourceTimeWeight H x.1) :=
    (hH.comp measurable_fst).inv.log.pow_const (1 / 4 : ℝ)
  have hp : Measurable (fun x : ST ↦ Real.exp (f x.1)) :=
    Real.measurable_exp.comp (hf.comp measurable_fst)
  have hl : Measurable (fun x : ST ↦ lam x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have h0m : Measurable (sourceX0Profile H W g) := ht.smul ((hW.mul hl.inv).smul hg)
  have h3m : Measurable (sourceHighProfile H f g) :=
    (ht.smul ((hp.mul (((hH.comp measurable_fst).pow_const (20 : ℕ)).mul
      (hl.pow_const (3 : ℕ)))).smul hg)).indicator (measurableSet_sourceHighSet hH)
  have h0 : ∀ᵐ x ∂ν, ‖sourceX0Profile H W g x‖ ≤ ‖v x‖ := by
    filter_upwards [hweight] with x hx
    have hl₀ := (japaneseBracket_pos x.2).le
    have hli := inv_nonneg.mpr hl₀
    have hpow : 0 ≤ lam x.2 ^ (3 : ℕ) := pow_nonneg hl₀ _
    have he := (Real.exp_pos (f x.1)).le
    simp only [sourceX0Profile, v, norm_smul, Real.norm_of_nonneg (mul_nonneg hx.1 hli),
      Real.norm_of_nonneg hpow, norm_mul, Real.norm_of_nonneg he]
    have hmul : W x * (lam x.2)⁻¹ ≤ Real.exp (f x.1) * lam x.2 ^ (3 : ℕ) :=
      mul_le_mul hx.2 (((inv_le_one₀ (japaneseBracket_pos x.2)).2
        (one_le_japaneseBracket x.2)).trans (one_le_pow₀ (one_le_japaneseBracket x.2))) hli he
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hmul (norm_nonneg (g x))) (norm_nonneg (sourceTimeWeight H x.1))
  have h3 : ∀ᵐ x ∂ν, ‖sourceHighProfile H f g x‖ ≤ ‖v x‖ := by
    filter_upwards [hscale] with x hx
    by_cases hmem : x ∈ sourceHighSet H
    · rw [sourceHighProfile, indicator_of_mem hmem]
      have hpow : 0 ≤ lam x.2 ^ (3 : ℕ) := pow_nonneg (japaneseBracket_pos x.2).le _
      have he := (Real.exp_pos (f x.1)).le
      simp only [v, norm_smul, norm_mul, Real.norm_of_nonneg he, Real.norm_of_nonneg hpow,
        Real.norm_of_nonneg (pow_nonneg hx.1 20)]
      have hm := mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1 hx.2 (n := 20)) hpow
      rw [one_mul] at hm
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm he) (norm_nonneg (g x)))
        (norm_nonneg (sourceTimeWeight H x.1))
    · rw [sourceHighProfile, indicator_of_notMem hmem, norm_zero]
      exact norm_nonneg _
  refine ⟨hv.of_le h0m.aestronglyMeasurable h0, hv.of_le h3m.aestronglyMeasurable h3, ?_⟩
  unfold sourceX sourceX0 sourceXHigh
  rw [two_mul]
  exact add_le_add
    (ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae h0m.aestronglyMeasurable h0))
    (ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae h3m.aestronglyMeasurable h3))

/-- A single coefficient term of either far bracket belongs to the strong
source space. Use s = 1 for the time derivative with one spatial derivative
and s = 0 for the field with two. The baseline time weight allows an
inverse-scale loss for the first input. -/
theorem exists_sourceX_joinFarCommutator {μ : Measure ℝ} [SFinite μ] {h δ : ℝ}
    (hh : 0 < h) {c : ST → ℂ} (hc : Measurable c) (C : ℕ → ℝ)
    (hC : ∀ j, 0 ≤ C j)
    (hdec : ∀ j : ℕ, ∀ᵐ a ∂μ, ∀ z,
      ‖c (a, z)‖ ≤ C j * sourceScheduleScale h δ a ^ (-((j : ℝ) / 2)) * lam z ^ (-(j : ℤ)))
    (s d R : ℕ) (hsd : s + d = 2) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ {H₀ : ℝ} (_h₀ : H₀ ∈ Ioo (0 : ℝ) 1) (N : ℝ → ℕ)
        (F₀ f : ℝ → ℝ) (_hF₀ : Measurable F₀) (_hf : Measurable f)
        (_hsmall : ∀ᵐ a ∂μ, sourceScheduleScale h δ a ≤ min H₀ (ε (N a)))
        (_hweight : ∀ᵐ a ∂μ, Real.exp (f a) ≤
          Real.exp (F₀ a) * sourceScheduleScale h δ a ^ (-((N a : ℝ) / 32)))
        {W : ST → ℝ} (_hW : Measurable W)
        (_hplus : ∀ᵐ x ∂(μ.prod (volume : Measure Space)), 0 ≤ W x ∧ W x ≤ Real.exp (f x.1))
        {u : ST → ℂ} {r : ℝ → Space → Space → ℂ}
        (_hu : Measurable u) (_hr : Measurable (fun z : ST × Space ↦ r z.1.1 z.1.2 z.2))
        {D : ℝ} (_hD : 0 ≤ D)
        (_horder : ∀ a ξ η, ‖r a ξ η‖ ≤ D * max (lam ξ) (lam η) ^ d),
        let H := sourceScheduleScale h δ
        let U := fun x : ST ↦ (Real.exp (F₀ x.1) * H x.1 ^ s) •
          (lam x.2 ^ (-(s : ℤ)) • u x)
        let g := joinFarCommutator h δ c u r
        let ν := μ.prod (volume : Measure Space)
        MemLp U 2 ν → MemLp (sourceX0Profile H W g) 2 ν ∧
          MemLp (sourceHighProfile H f g) 2 ν ∧
          sourceX ν H f W g ≤ (64 * D * H₀ ^ R) * lpNorm U 2 ν := by
  obtain ⟨ε, hε, htail⟩ := exists_memLp_joinFarCommutator hh hc C hC hdec s 3 d s R
  refine ⟨ε, hε, ?_⟩
  intro H₀ h₀ N F₀ f hF₀ hf hsmall hweight W hW hplus u r hu hr D hD horder H U g ν hin
  obtain ⟨hv, hb⟩ := htail h₀ N F₀ f hF₀ hf hsmall hweight hu hr hD horder hin
  have hH : Measurable H := by unfold H sourceScheduleScale; fun_prop
  have hfst : QuasiMeasurePreserving Prod.fst ν μ := Measure.quasiMeasurePreserving_fst
  have hscaleTime : ∀ᵐ a ∂μ, 0 ≤ H a ∧ H a ≤ 1 :=
    hsmall.mono fun a ha ↦ ⟨(mul_pos hh (Real.exp_pos _)).le,
      (ha.trans (min_le_left _ _)).trans h₀.2.le⟩
  have hscale : ∀ᵐ x ∂ν, 0 ≤ H x.1 ∧ H x.1 ≤ 1 := hfst.ae hscaleTime
  obtain ⟨hx₀, hx₃, hx⟩ := sourceX_le_two_of_joinFar_cubic hH hf hW
    (measurable_joinFarCommutator hc hu hr) hscale hplus hv
  refine ⟨hx₀, hx₃, hx.trans ?_⟩
  have hk : 3 + d + s = 5 := by omega
  rw [hk] at hb
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)


/-- After a fixed spatial cutoff, the cubic profile still controls the full
strong source norm. The cutoff is supplied by its normalized Fourier
coefficient and costs eight times its absolute cubic moment. -/
theorem sourceX_cutoff_le_of_joinFar_cubic {μ : Measure ℝ} [SFinite μ]
    {H f : ℝ → ℝ} {W : ST → ℝ} {g : ST → ℂ} {q : Space → ℂ}
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W) (hg : Measurable g)
    (hq : Measurable q) (hm : Integrable (fun z ↦ lam z ^ (3 : ℕ) * ‖q z‖))
    (hscale : ∀ᵐ a ∂μ, 0 < H a ∧ H a < 1)
    (hweight : ∀ᵐ x ∂(μ.prod (volume : Measure Space)), 0 ≤ W x ∧ W x ≤ Real.exp (f x.1))
    (hv : MemLp (fun x ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • g x)) 2 (μ.prod volume)) :
    let ν := μ.prod (volume : Measure Space)
    let gχ := fun x : ST ↦ complexConvolution q (fun ξ ↦ g (x.1, ξ)) x.2
    MemLp (sourceX0Profile H W gχ) 2 ν ∧ MemLp (sourceHighProfile H f gχ) 2 ν ∧
      sourceX ν H f W gχ ≤ (16 * ∫ z, lam z ^ (3 : ℕ) * ‖q z‖) *
        lpNorm (fun x ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
          (lam x.2 ^ (3 : ℕ) • g x)) 2 ν := by
  intro ν gχ
  let U (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let M := 8 * ∫ z, lam z ^ (3 : ℕ) * ‖q z‖
  have hgm : Measurable gχ :=
    measurable_complexConvolution (f := fun (_ : ℝ) ξ ↦ q ξ) (g := fun a ξ ↦ g (a, ξ))
      (hq.comp measurable_snd) hg
  have hU : Measurable U := (hH.inv.log.pow_const (1 / 4 : ℝ)).mul (Real.measurable_exp.comp hf)
  have hUp : ∀ᵐ a ∂μ, 0 < U a := hscale.mono fun a ha ↦
    mul_pos (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ ha.1).2 ha.2)) _) (Real.exp_pos _)
  have hM : 0 ≤ M := mul_nonneg (by norm_num)
    (integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))
  have hj : Measurable (fun x : ST ↦ lam x.2 ^ (3 : ℕ)) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const 3
  have hslice : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ lam ξ ^ (3 : ℕ) • g (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ lam ξ ^ (3 : ℕ) • gχ (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ lam ξ ^ (3 : ℕ) • gχ (a, ξ)) 2 volume ≤
          M * lpNorm (fun ξ ↦ lam ξ ^ (3 : ℕ) • g (a, ξ)) 2 volume :=
    .of_forall fun a ha ↦ by
      simpa only [M, gχ, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
        (terminal_young_nat_memLp_and_lpNorm_le (n := 3) hq hm ha).2
  obtain ⟨_, hvχ, hb⟩ := memLp_two_prod_smul_and_lpNorm_le_of_slice
    (hj.smul hg) (hj.smul hgm) hU hU hUp hUp hM
    (.of_forall fun a ↦ le_of_eq (mul_comm (U a) M)) hv hslice
  have hfst : QuasiMeasurePreserving Prod.fst ν μ := Measure.quasiMeasurePreserving_fst
  have hs : ∀ᵐ a ∂μ, 0 ≤ H a ∧ H a ≤ 1 := hscale.mono fun _ ha ↦ ⟨ha.1.le, ha.2.le⟩
  obtain ⟨hx₀, hx₃, hx⟩ := sourceX_le_two_of_joinFar_cubic hH hf hW hgm (hfst.ae hs) hweight hvχ
  refine ⟨hx₀, hx₃, hx.trans ?_⟩
  change lpNorm (fun x : ST ↦ U x.1 • (lam x.2 ^ (3 : ℕ) • gχ x)) 2 ν ≤
    M * lpNorm (fun x : ST ↦ U x.1 • (lam x.2 ^ (3 : ℕ) • g x)) 2 ν at hb
  exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by dsimp only [M, U]; ring)


/-- Capping each active increment by one thirty-second of the scale
logarithm bounds the ratio of the full weight to the baseline weight. -/
theorem exp_sourceFullExponent_le_join_active_count {H F₀ : ℝ → ℝ}
    {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ} {a : ℝ} (hH : 0 < H a)
    (hcap : ∀ i ∈ levels a, Δ i a ≤ Real.log (H a)⁻¹ / 32) :
    Real.exp (sourceFullExponent levels Δ F₀ a) ≤
      Real.exp (F₀ a) * H a ^ (-(((levels a).card : ℝ) / 32)) := by
  rw [sourceFullExponent, Real.exp_add, Real.rpow_def_of_pos hH]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  calc
    _ ≤ ∑ _i ∈ levels a, Real.log (H a)⁻¹ / 32 := Finset.sum_le_sum hcap
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Real.log_inv]; ring

/-- A common stage delay gives the cubic bound for the sum of a term from
the first-order bracket on the time derivative and a term from the
second-order bracket on the field. Their input norms are respectively
the baseline H⁻¹ norm with one scale factor and the baseline L² norm. -/
theorem exists_memLp_joinFar_pair {μ : Measure ℝ} [SFinite μ] {h δ : ℝ}
    (hh : 0 < h) (c : Bool → ST → ℂ) (hc : ∀ i, Measurable (c i)) (C : Bool → ℕ → ℝ)
    (hC : ∀ i j, 0 ≤ C i j)
    (hdec : ∀ i j, ∀ᵐ a ∂μ, ∀ z,
      ‖c i (a, z)‖ ≤ C i j * sourceScheduleScale h δ a ^ (-((j : ℝ) / 2)) * lam z ^ (-(j : ℤ)))
    (R : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ {H₀ : ℝ}, H₀ ∈ Ioo (0 : ℝ) 1 →
        ∀ (N : ℝ → ℕ) (F₀ f : ℝ → ℝ), Measurable F₀ → Measurable f →
        (∀ᵐ a ∂μ, sourceScheduleScale h δ a ≤ min H₀ (ε (N a))) →
        (∀ᵐ a ∂μ, Real.exp (f a) ≤
          Real.exp (F₀ a) * sourceScheduleScale h δ a ^ (-((N a : ℝ) / 32))) →
        ∀ {wₐ w : ST → ℂ}, Measurable wₐ → Measurable w →
        ∀ {r₁ r₂ : ℝ → Space → Space → ℂ},
        Measurable (fun z : ST × Space ↦ r₁ z.1.1 z.1.2 z.2) →
        Measurable (fun z : ST × Space ↦ r₂ z.1.1 z.1.2 z.2) →
        ∀ {D₁ D₂ : ℝ}, 0 ≤ D₁ → 0 ≤ D₂ →
        (∀ a ξ η, ‖r₁ a ξ η‖ ≤ D₁ * max (lam ξ) (lam η) ^ (1 : ℕ)) →
        (∀ a ξ η, ‖r₂ a ξ η‖ ≤ D₂ * max (lam ξ) (lam η) ^ (2 : ℕ)) →
        let H := sourceScheduleScale h δ
        let U₁ := fun x : ST ↦ (Real.exp (F₀ x.1) * H x.1) • ((lam x.2)⁻¹ • wₐ x)
        let U₂ := fun x : ST ↦ Real.exp (F₀ x.1) • w x
        let V := fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
          (lam x.2 ^ (3 : ℕ) •
            (joinFarCommutator h δ (c false) wₐ r₁ x + joinFarCommutator h δ (c true) w r₂ x))
        let ν := μ.prod (volume : Measure Space)
        MemLp U₁ 2 ν → MemLp U₂ 2 ν → MemLp V 2 ν ∧
          lpNorm V 2 ν ≤ (32 * H₀ ^ R) * (D₁ * lpNorm U₁ 2 ν + D₂ * lpNorm U₂ 2 ν) := by
  obtain ⟨ε₁, hε₁, hb₁⟩ := exists_memLp_joinFarCommutator hh (hc false) (C false)
    (hC false) (hdec false) 1 3 1 1 R
  obtain ⟨ε₂, hε₂, hb₂⟩ := exists_memLp_joinFarCommutator hh (hc true) (C true)
    (hC true) (hdec true) 0 3 2 0 R
  refine ⟨fun i ↦ min (ε₁ i) (ε₂ i), fun i ↦
    ⟨lt_min (hε₁ i).1 (hε₂ i).1, (min_le_left _ _).trans (hε₁ i).2⟩, ?_⟩
  intro H₀ h₀ N F₀ f hF₀ hf hdelay hweight wₐ w hwₐ hw r₁ r₂ hr₁ hr₂
    D₁ D₂ hD₁ hD₂ ho₁ ho₂ H U₁ U₂ V ν hU₁ hU₂
  have hdelay₁ : ∀ᵐ a ∂μ, H a ≤ min H₀ (ε₁ (N a)) :=
    hdelay.mono fun a ha ↦ ha.trans (min_le_min le_rfl (min_le_left _ _))
  have hdelay₂ : ∀ᵐ a ∂μ, H a ≤ min H₀ (ε₂ (N a)) :=
    hdelay.mono fun a ha ↦ ha.trans (min_le_min le_rfl (min_le_right _ _))
  have h₁ := hb₁ h₀ N F₀ f hF₀ hf hdelay₁ hweight hwₐ hr₁ hD₁ ho₁
    (by simpa only [zpow_neg_one, pow_one, Nat.cast_one] using hU₁)
  have h₂ := hb₂ h₀ N F₀ f hF₀ hf hdelay₂ hweight hw hr₂ hD₂ ho₂
    (by simpa only [Nat.cast_zero, neg_zero, zpow_zero, one_smul, pow_zero, mul_one] using hU₂)
  have hV : V = (fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • joinFarCommutator h δ (c false) wₐ r₁ x)) +
    (fun x : ST ↦ (sourceTimeWeight H x.1 * Real.exp (f x.1)) •
      (lam x.2 ^ (3 : ℕ) • joinFarCommutator h δ (c true) w r₂ x)) := by
    funext x
    simp only [V, Pi.add_apply, smul_add]
  rw [hV]
  refine ⟨h₁.1.add h₂.1, (lpNorm_add_le h₁.1 (by norm_num)).trans ?_⟩
  refine (add_le_add h₁.2 h₂.2).trans_eq ?_
  simp only [zpow_neg_one, pow_one, Nat.cast_one, Nat.cast_zero, neg_zero, zpow_zero,
    one_smul, pow_zero, mul_one, U₁, U₂]
  norm_num
  ring

end NLW
