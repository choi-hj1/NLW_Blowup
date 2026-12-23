module

public import NLW.Acoustic.VanishCloseTransportForcing

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauBandLaw
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportForcing
import all NLW.Acoustic.VanishCloseTransportProduct
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.LowCarrierTransition
import all NLW.Scalar.PhysicalCarrierClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low-frequency cutoff in the band balance

Section 8.9, (8.14): the terms carrying a derivative or a commutator of the low-frequency cutoff
live at scaled frequencies at most two, up to large shifts. The band test lives at the larger scaled
frequencies of its bands. The two are therefore separated by a shift of size at least a constant
over the scale, and one shift moment gives a power of the scale.

* `vanishCloseCutoffForcing_below`: the cutoff terms are bounded and concentrate at low scaled
  frequency.
* `GraphJoinFailureSequence.tendsto_bandCutoffRow`: the cutoff terms leave the band balance when the
  bands start above an explicit threshold given by the bound for the metric.
* `GraphJoinFailureSequence.tendsto_bandRemainderRow`: the remainder of the actual band balance
  tends to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Jb" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "χ₁" => (fun s : ℝ ↦ Real.smoothTransition (s - 1))

section Separation

private theorem measurable_Jb : Measurable (Jb : Space → ℝ) :=
  (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable

/-- Late members are measurable and uniformly bounded in `L²`. -/
private def EvBdd (u : ℕ → FT → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, Measurable (u n) ∧ MemLp (u n) 2 MFT ∧ lpNorm (u n) 2 MFT ≤ C

/-- Late members are measurable and square integrable, with norms tending to zero. -/
private def EvSmall (u : ℕ → FT → ℂ) : Prop :=
  (∀ᶠ n in atTop, Measurable (u n) ∧ MemLp (u n) 2 MFT) ∧
    Tendsto (fun n ↦ lpNorm (u n) 2 MFT) atTop (𝓝 0)

private theorem EvSmall.of_bound {u : ℕ → FT → ℂ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (C : ℝ)
    (h : ∀ᶠ n in atTop, Measurable (u n) ∧ MemLp (u n) 2 MFT ∧ lpNorm (u n) 2 MFT ≤ C * a n) :
    EvSmall u := by
  refine ⟨h.mono fun n h ↦ ⟨h.1, h.2.1⟩,
    squeeze_zero' (.of_forall fun _ ↦ lpNorm_nonneg) (h.mono fun n h ↦ h.2.2) ?_⟩
  simpa only [mul_zero] using ha.const_mul C

private theorem EvSmall.congr {u v : ℕ → FT → ℂ} (hu : EvSmall u) (h : ∀ n p, u n p = v n p) :
    EvSmall v :=
  (funext fun n ↦ funext (h n) : u = v) ▸ hu

private theorem EvSmall.add {u v : ℕ → FT → ℂ} (hu : EvSmall u) (hv : EvSmall v) :
    EvSmall (fun n ↦ u n + v n) := by
  have h := hu.2.add hv.2
  rw [add_zero] at h
  exact .of_bound h 1 (by
    filter_upwards [hu.1, hv.1] with n h₁ h₂
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2,
      (lpNorm_add_le h₁.2 (by norm_num)).trans_eq (one_mul _).symm⟩)

private theorem EvSmall.const_smul {u : ℕ → FT → ℂ} (hu : EvSmall u) (c : ℂ) :
    EvSmall (fun n ↦ c • u n) :=
  .of_bound hu.2 ‖c‖ (hu.1.mono fun n h ↦ ⟨h.1.const_smul c, h.2.const_smul c, by
    rw [lpNorm_const_smul, coe_nnNorm]⟩)

private theorem EvBdd.add {u v : ℕ → FT → ℂ} (hu : EvBdd u) (hv : EvBdd v) :
    EvBdd (fun n ↦ u n + v n) := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨D, hD, hv⟩ := hv
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hu, hv] with n h₁ h₂
  exact ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1,
    (lpNorm_add_le h₁.2.1 (by norm_num)).trans (add_le_add h₁.2.2 h₂.2.2)⟩

private theorem EvBdd.const_smul {u : ℕ → FT → ℂ} (hu : EvBdd u) (c : ℂ) :
    EvBdd (fun n ↦ c • u n) := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨‖c‖ * C, by positivity, hu.mono fun n h ↦ ⟨h.1.const_smul c, h.2.1.const_smul c, ?_⟩⟩
  rw [lpNorm_const_smul, coe_nnNorm]
  exact mul_le_mul_of_nonneg_left h.2.2 (norm_nonneg _)

private theorem EvBdd.smul_small {u : ℕ → FT → ℂ} (hu : EvBdd u) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) : EvSmall (fun n ↦ (a n : ℂ) • u n) := by
  obtain ⟨C, hC, hu⟩ := hu
  have h := ha.abs
  rw [abs_zero] at h
  refine .of_bound h C (hu.mono fun n h ↦ ⟨h.1.const_smul _, h.2.1.const_smul _, ?_⟩)
  rw [lpNorm_const_smul, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right h.2.2 (abs_nonneg _)

private theorem EvBdd.indicator {u : ℕ → FT → ℂ} (hu : EvBdd u) {A : ℕ → Set FT}
    (hA : ∀ n, MeasurableSet (A n)) : EvBdd (fun n ↦ (A n).indicator (u n)) := by
  obtain ⟨C, hC, hu⟩ := hu
  refine ⟨C, hC, hu.mono fun n h ↦ ?_⟩
  have hm := h.1.indicator (hA n)
  have hb := memLp_and_lpNorm_le_of_bound hm.aestronglyMeasurable h.2.1 zero_le_one
    (fun x ↦ (norm_indicator_le_norm_self _ _).trans_eq (one_mul _).symm)
  exact ⟨hm, hb.1, (hb.2.trans_eq (one_mul _)).trans h.2.2⟩

/-- The joint shift integral bound with a pointwise majorant. -/
private theorem shift_memLp {σ : Measure Space} [SFinite σ] {κ : FT → Space → ℂ}
    (hκ : Measurable (uncurry κ)) {W : Space → ℝ} (hWm : Measurable W) (hWi : Integrable W σ)
    (hW₀ : ∀ z, 0 ≤ W z) {g : FT → ℂ} (hgm : Measurable g) (hg : MemLp g 2 MFT)
    (hdom : ∀ p z, ‖κ p z‖ ≤ W z * ‖g (p.1, p.2 - z)‖) :
    Measurable (fun p ↦ ∫ z, κ p z ∂σ) ∧ MemLp (fun p ↦ ∫ z, κ p z ∂σ) 2 MFT ∧
      lpNorm (fun p ↦ ∫ z, κ p z ∂σ) 2 MFT ≤ (∫ z, W z ∂σ) * lpNorm g 2 MFT := by
  have hT : Measurable (fun p ↦ ∫ z, κ p z ∂σ) :=
    hκ.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hT, memLp_metric_remainder_of_slice_bound (integral_nonneg hW₀) hg hT ?_⟩
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hgm hg).1] with t ht
  have hm : Measurable (fun r : Space × Space ↦ ((t, r.1), r.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (memLp_integral_of_norm_le_parametric_shift (s := id) (K := fun x z ↦ κ (t, x) z)
    measurable_id (hκ.comp hm) hWm hWi hW₀
    (hgm.comp measurable_prodMk_left) ht (fun x z ↦ hdom (t, x) z)).2

private theorem EvSmall.shift {σ : Measure Space} [SFinite σ] {κ : ℕ → FT → Space → ℂ}
    {g : ℕ → FT → ℂ} (hg : EvSmall g) {W : Space → ℝ} (hWm : Measurable W) (hWi : Integrable W σ)
    (hW₀ : ∀ z, 0 ≤ W z) (hκ : ∀ᶠ n in atTop, Measurable (uncurry (κ n)))
    (hdom : ∀ᶠ n in atTop, ∀ p z, ‖κ n p z‖ ≤ W z * ‖g n (p.1, p.2 - z)‖) :
    EvSmall (fun n p ↦ ∫ z, κ n p z ∂σ) :=
  .of_bound hg.2 (∫ z, W z ∂σ) (by
    filter_upwards [hg.1, hκ, hdom] with n h₁ h₂ h₃
    exact shift_memLp h₂ hWm hWi hW₀ h₁.1 h₁.2 h₃)

private theorem EvBdd.shift {σ : Measure Space} [SFinite σ] {κ : ℕ → FT → Space → ℂ}
    {g : ℕ → FT → ℂ} (hg : EvBdd g) {W : Space → ℝ} (hWm : Measurable W) (hWi : Integrable W σ)
    (hW₀ : ∀ z, 0 ≤ W z) (hκ : ∀ᶠ n in atTop, Measurable (uncurry (κ n)))
    (hdom : ∀ᶠ n in atTop, ∀ p z, ‖κ n p z‖ ≤ W z * ‖g n (p.1, p.2 - z)‖) :
    EvBdd (fun n p ↦ ∫ z, κ n p z ∂σ) := by
  obtain ⟨C, hC, hg⟩ := hg
  refine ⟨(∫ z, W z ∂σ) * C, mul_nonneg (integral_nonneg hW₀) hC, ?_⟩
  filter_upwards [hg, hκ, hdom] with n h₁ h₂ h₃
  obtain ⟨a, b, c⟩ := shift_memLp h₂ hWm hWi hW₀ h₁.1 h₁.2.1 h₃
  exact ⟨a, b, c.trans (mul_le_mul_of_nonneg_left h₁.2.2 (integral_nonneg hW₀))⟩

variable {k : ℕ → ℝ} (hk₀ : ∀ n, 0 < k n) (hk : Tendsto k atTop (𝓝 0))

include hk₀ hk

/-- A kernel which only acts across shifts of size at least `c / k n` is small. -/
private theorem EvBdd.separated {σ : Measure Space} [SFinite σ] {κ : ℕ → FT → Space → ℂ}
    {u : ℕ → FT → ℂ} (hu : EvBdd u) {W : Space → ℝ} (hWm : Measurable W)
    (hWi : Integrable (fun z ↦ W z * Jb z) σ) (hW₀ : ∀ z, 0 ≤ W z) {c : ℝ} (hc : 0 < c)
    (hκ : ∀ᶠ n in atTop, Measurable (uncurry (κ n)))
    (hdom : ∀ n p z, κ n p z ≠ 0 →
      c ≤ k n * Jb z ∧ ‖κ n p z‖ ≤ W z * ‖u n (p.1, p.2 - z)‖) :
    EvSmall (fun n p ↦ ∫ z, κ n p z ∂σ) := by
  have ha : Tendsto (fun n ↦ k n / c) atTop (𝓝 0) := by simpa only [zero_div] using hk.div_const c
  refine (hu.smul_small ha).shift (W := fun z ↦ W z * Jb z) (hWm.mul measurable_Jb) hWi
    (fun z ↦ mul_nonneg (hW₀ z) (japaneseBracket_pos z).le) hκ (.of_forall fun n p z ↦ ?_)
  have hz := (japaneseBracket_pos z).le
  have hkc : 0 ≤ k n / c := div_nonneg (hk₀ n).le hc.le
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hkc]
  by_cases h : κ n p z = 0
  · rw [h, norm_zero]
    exact mul_nonneg (mul_nonneg (hW₀ z) hz) (mul_nonneg hkc (norm_nonneg _))
  · obtain ⟨h₁, h₂⟩ := hdom n p z h
    have h₃ : 1 ≤ k n / c * Jb z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
      exact h₁
    calc
      _ ≤ (W z * ‖u n (p.1, p.2 - z)‖) * 1 := by rwa [mul_one]
      _ ≤ (W z * ‖u n (p.1, p.2 - z)‖) * (k n / c * Jb z) :=
        mul_le_mul_of_nonneg_left h₃ (mul_nonneg (hW₀ z) (norm_nonneg _))
      _ = _ := by ring

omit hk₀ hk in
private theorem scaled_shift_le {H : ℝ} (hH : 0 ≤ H) (x z : Space) :
    H * Jb x ≤ H * Jb (x - z) + H * Jb z := by
  have h := japaneseBracket_add_le (x - z) z
  rw [sub_add_cancel] at h
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (by
    linarith only [norm_le_japaneseBracket z])) hH

omit hk₀ hk in
private theorem scaled_midpoint_le {H : ℝ} (hH : 0 ≤ H) (x z : Space) :
    H * Jb (x - (1 / 2 : ℝ) • z) ≤ H * Jb (x - z) + H * Jb z := by
  have he : x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z := by module
  have h := japaneseBracket_add_le (x - z) ((1 / 2 : ℝ) • z)
  rw [← he, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (by
    linarith only [norm_le_japaneseBracket z, norm_nonneg z])) hH

omit hk₀ hk in
private theorem cutoff_eq_one {s : ℝ} (hs : 2 ≤ s) : χ₁ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hs])

variable {H : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH₀ : ∀ n t, 0 < H n t)
  (hHk : ∀ n t, 0 < t → H n t ≤ k n)

include hHm hH₀ hHk

/-- Above the transition a commutator with the cutoff acts only across large shifts. -/
private theorem commutator_above {b : ℝ} (hb : 2 < b) {σ : Measure Space} [SFinite σ]
    {m : ℕ → FT → Space → ℂ} (hm : ∀ n, Measurable (uncurry (m n)))
    {B : Space → ℝ} (hBm : Measurable B) (hB₀ : ∀ z, 0 ≤ B z)
    (hBi : Integrable (fun z ↦ B z * Jb z ^ 2) σ)
    (hmB : ∀ n p z, ‖m n p z‖ ≤ B z * Jb (p.2 - z))
    {u : ℕ → FT → ℂ} (hu : EvBdd u) (hu₀ : ∀ n t x, t ≤ 0 → u n (t, x) = 0) :
    EvSmall (fun n p ↦ ∫ z, (if b ≤ H n p.1 * Jb p.2 then
      m n p z * ((χ₁ (H n p.1 * Jb (p.2 - z)) - χ₁ (H n p.1 * Jb p.2) : ℝ) : ℂ) *
        u n (p.1, p.2 - z) else 0) ∂σ) := by
  have hc : 0 < b - 2 := sub_pos.mpr hb
  have hχ : Measurable χ₁ :=
    Real.smoothTransition.continuous.measurable.comp (measurable_id.sub_const _)
  refine hu.separated hk₀ hk (W := fun z ↦ B z * (2 / (b - 2) * Jb z))
    (hBm.mul (measurable_Jb.const_mul _)) ?_
    (fun z ↦ mul_nonneg (hB₀ z) (mul_nonneg (by positivity) (japaneseBracket_pos z).le)) hc ?_ ?_
  · refine (hBi.const_mul (2 / (b - 2))).congr (.of_forall fun z ↦ ?_)
    dsimp only
    ring
  · obtain ⟨C, hC, hu⟩ := hu
    filter_upwards [hu] with n hn
    have hx : Measurable (fun r : FT × Space ↦ H n r.1.1 * Jb r.1.2) :=
      ((hHm n).comp measurable_fst.fst).mul (measurable_Jb.comp measurable_fst.snd)
    have hs : Measurable (fun r : FT × Space ↦ r.1.2 - r.2) := measurable_fst.snd.sub measurable_snd
    have hy : Measurable (fun r : FT × Space ↦ H n r.1.1 * Jb (r.1.2 - r.2)) :=
      ((hHm n).comp measurable_fst.fst).mul (measurable_Jb.comp hs)
    exact Measurable.ite (measurableSet_le measurable_const hx)
      (((hm n).mul ((hχ.comp hy).sub (hχ.comp hx)).complex_ofReal).mul
        (hn.1.comp (measurable_fst.fst.prodMk hs))) measurable_const
  · intro n p z h
    by_cases hbx : b ≤ H n p.1 * Jb p.2
    · rw [ite_eq_left hbx] at h ⊢
      have hu' := right_ne_zero_of_mul h
      have hd := right_ne_zero_of_mul (left_ne_zero_of_mul h)
      have ht : 0 < p.1 := by
        by_contra ht
        exact hu' (hu₀ n _ _ (not_lt.mp ht))
      have h₁ : χ₁ (H n p.1 * Jb p.2) = 1 := cutoff_eq_one (hb.le.trans hbx)
      have hy : H n p.1 * Jb (p.2 - z) < 2 := by
        by_contra hy
        exact hd (by rw [h₁, cutoff_eq_one (not_lt.mp hy), sub_self, Complex.ofReal_zero])
      have hg := scaled_shift_le (hH₀ n p.1).le p.2 z
      have hcH : b - 2 ≤ H n p.1 * Jb z := by linarith only [hg, hy, hbx]
      have hJy := japaneseBracket_pos (p.2 - z)
      have hJz := japaneseBracket_pos z
      refine ⟨hcH.trans (mul_le_mul_of_nonneg_right (hHk n _ ht) hJz.le), ?_⟩
      have hJ : Jb (p.2 - z) ≤ 2 / (b - 2) * Jb z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        calc
          _ ≤ Jb (p.2 - z) * (H n p.1 * Jb z) := mul_le_mul_of_nonneg_left hcH hJy.le
          _ = (H n p.1 * Jb (p.2 - z)) * Jb z := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hy.le hJz.le
      have hdiff : ‖((χ₁ (H n p.1 * Jb (p.2 - z)) - χ₁ (H n p.1 * Jb p.2) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, h₁, abs_le]
        constructor
        · linarith only [Real.smoothTransition.nonneg (H n p.1 * Jb (p.2 - z) - 1)]
        · linarith only [Real.smoothTransition.le_one (H n p.1 * Jb (p.2 - z) - 1)]
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (mul_le_of_le_one_right (norm_nonneg _) hdiff).trans
        ((hmB n p z).trans (mul_le_mul_of_nonneg_left hJ (hB₀ z)))
    · exact absurd (ite_eq_right hbx) h

omit hk₀ hk hHm hH₀ hHk in
/-- The phase points above a scaled frequency. -/
private def aboveSet (H : ℕ → ℝ → ℝ) (b : ℝ) (n : ℕ) : Set FT := {p | b ≤ H n p.1 * Jb p.2}

omit hk₀ hk hH₀ hHk in
private theorem measurableSet_aboveSet (b : ℝ) (n : ℕ) : MeasurableSet (aboveSet H b n) :=
  measurableSet_le measurable_const
    (((hHm n).comp measurable_fst).mul (measurable_Jb.comp measurable_snd))

/-- A bounded sequence with small part above the scaled frequency `b`. -/
private def Below (H : ℕ → ℝ → ℝ) (b : ℝ) (u : ℕ → FT → ℂ) : Prop :=
  EvBdd u ∧ EvSmall (fun n ↦ (aboveSet H b n).indicator (u n))

omit hk₀ hk hHm hH₀ hHk in
private theorem Below.add {b : ℝ} {u v : ℕ → FT → ℂ} (hu : Below H b u) (hv : Below H b v) :
    Below H b (fun n ↦ u n + v n) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have h := hu.2.add hv.2
  exact (funext fun n ↦ (indicator_add' _ _ _).symm :
    (fun n ↦ (aboveSet H b n).indicator (u n) + (aboveSet H b n).indicator (v n)) =
      fun n ↦ (aboveSet H b n).indicator (u n + v n)) ▸ h

omit hk₀ hk hHm hH₀ hHk in
private theorem Below.const_smul {b : ℝ} {u : ℕ → FT → ℂ} (hu : Below H b u) (c : ℂ) :
    Below H b (fun n ↦ c • u n) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  refine (hu.2.const_smul c).congr fun n p ↦ ?_
  by_cases hp : p ∈ aboveSet H b n
  · simp only [Pi.smul_apply, indicator_of_mem hp]
  · simp only [Pi.smul_apply, indicator_of_notMem hp, smul_zero]

omit hk₀ hk hHm hH₀ hHk in
private theorem Below.congr {b : ℝ} {u v : ℕ → FT → ℂ} (hu : Below H b u)
    (h : ∀ n p, u n p = v n p) : Below H b v :=
  (funext fun n ↦ funext (h n) : u = v) ▸ hu

omit hk₀ hk hHm hH₀ hHk in
private theorem Below.sum {b : ℝ} {ι : Type*} (s : Finset ι) {f : ι → ℕ → FT → ℂ}
    (hf : ∀ i, Below H b (f i)) : Below H b (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨0, le_rfl, .of_forall fun n ↦
      ⟨measurable_const, MemLp.zero, (lpNorm_zero _ _).le⟩⟩, ?_⟩
    simp only [indicator_zero']
    exact ⟨.of_forall fun n ↦ ⟨measurable_const, MemLp.zero⟩, by
      simp only [lpNorm_zero, tendsto_const_nhds]⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

/-- Applying an operator of order one to a sequence whose weighted form lies below a scaled
frequency moves it by a fixed amount only. -/
private theorem Below.apply_order_one {q : ℕ → Slice}
    (hqm : ∀ n, Measurable (fun p : PT ↦ q n p.1 p.2.1 p.2.2)) {A : ℝ} (hA : 0 ≤ A)
    (hq : ∀ n t z ξ, ‖q n t z ξ‖ ≤ A * Jb ξ) {G : ℕ → FT → ℂ}
    (hGm : ∀ᶠ n in atTop, Measurable (G n))
    (hG : Below H (5 / 2) (fun n p ↦ Jb p.2 • G n p)) (hG₀ : ∀ n t x, t ≤ 0 → G n (t, x) = 0) :
    Below H (11 / 4) (fun n ↦ graphJoinPhysicalApplyRow (q n) (G n)) := by
  let κ (n : ℕ) (p : FT) (z : Space) : ℂ :=
    q n p.1 z (p.2 - (1 / 2 : ℝ) • z) * G n (p.1, p.2 - z)
  have hκm : ∀ᶠ n in atTop, Measurable (uncurry (κ n)) := by
    filter_upwards [hGm] with n hn
    have h₁ : Measurable (fun r : FT × Space ↦ (r.1.1, r.2, r.1.2 - (1 / 2 : ℝ) • r.2)) := by
      fun_prop
    have h₂ : Measurable (fun r : FT × Space ↦ (r.1.1, r.1.2 - r.2)) := by fun_prop
    exact ((hqm n).comp h₁).mul (hn.comp h₂)
  have hκ (n : ℕ) (p : FT) (z : Space) :
      ‖κ n p z‖ ≤ (2 * A * Jb z) * ‖Jb (p.2 - z) • G n (p.1, p.2 - z)‖ := by
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    calc
      _ ≤ (A * ((2 * Jb z) * Jb (p.2 - z))) * ‖G n (p.1, p.2 - z)‖ :=
        mul_le_mul_of_nonneg_right ((hq _ _ _ _).trans
          (mul_le_mul_of_nonneg_left (japaneseBracket_midpoint_le p.2 z) hA)) (norm_nonneg _)
      _ = _ := by ring
  have hJ₁ := forcing_shift_moment (by decide : 1 ≤ 6)
  have hJ₂ := forcing_shift_moment (by decide : 2 ≤ 6)
  simp only [pow_one] at hJ₁
  have hz₀ (z : Space) := (japaneseBracket_pos z).le
  refine ⟨hG.1.shift (σ := νs) (κ := κ) (measurable_Jb.const_mul (2 * A)) (hJ₁.const_mul _)
    (fun z ↦ mul_nonneg (by positivity) (hz₀ z)) hκm (.of_forall hκ), ?_⟩
  have h4k : Tendsto (fun n ↦ 4 * k n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk.const_mul 4
  have hlow := (hG.1.indicator (A := fun n ↦ (aboveSet H (5 / 2) n)ᶜ)
    (fun n ↦ (measurableSet_aboveSet hHm _ n).compl)).smul_small h4k
  have hmain := (hG.2.add hlow).shift (σ := νs)
    (κ := fun n p z ↦ (aboveSet H (11 / 4) n).indicator (fun p ↦ κ n p z) p)
    (W := fun z ↦ 2 * A * Jb z ^ 2) ((measurable_Jb.pow_const 2).const_mul _) (hJ₂.const_mul _)
    (fun z ↦ by positivity) ?_ ?_
  · refine hmain.congr fun n p ↦ ?_
    by_cases hp : p ∈ aboveSet H (11 / 4) n
    · simp only [indicator_of_mem hp]
      rfl
    · simp only [indicator_of_notMem hp, integral_zero]
  · filter_upwards [hκm] with n hn
    exact Measurable.ite (measurable_fst (measurableSet_aboveSet hHm (11 / 4) n)) hn measurable_const
  · refine .of_forall fun n p z ↦ ?_
    let y : FT := (p.1, p.2 - z)
    let U := ‖Jb (p.2 - z) • G n y‖
    have hU : 0 ≤ U := norm_nonneg _
    have hJ := one_le_japaneseBracket z
    by_cases hp : p ∈ aboveSet H (11 / 4) n
    · rw [indicator_of_mem hp]
      refine (hκ n p z).trans ?_
      by_cases hy : y ∈ aboveSet H (5 / 2) n
      · have hy' : y ∉ (aboveSet H (5 / 2) n)ᶜ := fun h ↦ h hy
        rw [Pi.add_apply, Pi.smul_apply, indicator_of_mem hy, indicator_of_notMem hy', smul_zero,
          add_zero]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hU
        rw [sq]
        exact le_mul_of_one_le_left (hz₀ z) hJ
      · have hy' : y ∈ (aboveSet H (5 / 2) n)ᶜ := hy
        rw [Pi.add_apply, Pi.smul_apply, indicator_of_notMem hy, indicator_of_mem hy', zero_add,
          norm_smul ((4 * k n : ℝ) : ℂ), Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hk₀ n] : 0 ≤ 4 * k n)]
        change 2 * A * Jb z * U ≤ 2 * A * Jb z ^ 2 * (4 * k n * U)
        by_cases ht : 0 < p.1
        · have h₁ : 11 / 4 ≤ H n p.1 * Jb p.2 := hp
          have h₂ : H n p.1 * Jb (p.2 - z) < 5 / 2 := not_le.mp hy
          have h₃ := scaled_shift_le (hH₀ n p.1).le p.2 z
          have h₄ := mul_le_mul_of_nonneg_right (hHk n _ ht) (hz₀ z)
          have h₅ : 1 ≤ 4 * k n * Jb z := by linarith only [h₁, h₂, h₃, h₄]
          calc
            _ ≤ (2 * A * Jb z * U) * (4 * k n * Jb z) :=
              le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity) (hz₀ z)) hU) h₅
            _ = _ := by ring
        · have hU₀ : U = 0 := by
            change ‖Jb (p.2 - z) • G n (p.1, p.2 - z)‖ = 0
            rw [hG₀ n _ _ (not_lt.mp ht), smul_zero, norm_zero]
          rw [hU₀, mul_zero, mul_zero, mul_zero]
    · rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (by positivity) (norm_nonneg _)

/-- Uniformly bounded tests above the scaled frequency three do not see a sequence lying below. -/
private theorem tendsto_symbol_pairing_of_below {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hfc : ∀ n, HasCompactSupport (f n))
    (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, Jb ξ • x.2)) (y, (Jb ξ)⁻¹ • ξ)‖ ≤ C * Jb ξ ^ s)
    (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)
    (hs₁ : 28 * s < 1) {A : ℝ} (hfA : ∀ n p, |f n p| ≤ A)
    (hfH : ∀ n t y ξ, H n t * Jb ξ < 3 → f n (t, y, ξ) = 0)
    {E : ℕ → FT → ℂ} (hE : Below H (11 / 4) E) (hE₀ : ∀ n t x, t ≤ 0 → E n (t, x) = 0) :
    Tendsto (fun n ↦ (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (E n) (u n)).re) atTop (𝓝 0) := by
  classical
  let q (n : ℕ) : Slice := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))
  let hi (n : ℕ) := (aboveSet H (11 / 4) n).indicator (E n)
  let lo (n : ℕ) := (aboveSet H (11 / 4) n)ᶜ.indicator (E n)
  have hlo : EvBdd lo := hE.1.indicator fun n ↦ (measurableSet_aboveSet hHm _ n).compl
  obtain ⟨Dq, hDq, hW⟩ := exists_compact_symbol_amplitude_bounds hK hy₀ hf hfK hC hj
  have hqb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ Dq * Jb ξ := by
    obtain ⟨W, hW₀, -⟩ := hW n t
    refine (W.norm_le z ξ).trans ?_
    rw [hW₀]
    refine mul_le_mul_of_nonneg_left ?_ hDq
    calc
      _ ≤ Jb ξ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by linarith only [hs, hs₁])
      _ = _ := Real.rpow_one _
  have hqm (n : ℕ) : Measurable (fun p : PT ↦ q n p.1 p.2.1 p.2.2) :=
    (GraphJoinFailureSequence.exists_envelope_of_compact_symbol
      (Complex.ofRealCLM.contDiff.comp (hf n)) ((hfc n).comp_left Complex.ofReal_zero)).1
  have hq₀ (n : ℕ) (t : ℝ) (z ξ : Space) (h : H n t * Jb ξ < 3) : q n t z ξ = 0 := by
    have hz : (fun y ↦ (f n (t, y, ξ) : ℂ)) = 0 :=
      funext fun y ↦ by rw [hfH n t y ξ h, Complex.ofReal_zero, Pi.zero_apply]
    have hw : windowSpatialFourier (fun y ξ ↦ (f n (t, y, ξ) : ℂ))
        ((2 * Real.pi : ℝ)⁻¹ • z) ξ = 0 := by
      unfold windowSpatialFourier
      rw [hz]
      simp only [Real.fourier_eq', Pi.zero_apply, smul_zero, integral_zero]
    simp only [q, highSignedShiftAmplitude, signedAtomShiftAmplitude, hw, Pi.zero_apply, ite_self,
      smul_zero]
  -- the low part is separated from the test
  have hJ₃ := forcing_shift_moment (by decide : 3 ≤ 6)
  have hsmall : EvSmall (fun n ↦ graphJoinPhysicalApplyRow (q n) (lo n)) := by
    refine hlo.separated hk₀ hk (σ := νs)
      (κ := fun n p z ↦ q n p.1 z (p.2 - (1 / 2 : ℝ) • z) * lo n (p.1, p.2 - z))
      (W := fun z ↦ 22 * Dq * Jb z ^ 2) ((measurable_Jb.pow_const 2).const_mul _) ?_
      (fun z ↦ by positivity) (by norm_num : (0 : ℝ) < 1 / 4) ?_ ?_
    · refine (hJ₃.const_mul (22 * Dq)).congr (.of_forall fun z ↦ ?_)
      dsimp only
      ring
    · obtain ⟨_, -, hlo⟩ := hlo
      filter_upwards [hlo] with n hn
      have h₁ : Measurable (fun r : FT × Space ↦ (r.1.1, r.2, r.1.2 - (1 / 2 : ℝ) • r.2)) := by
        fun_prop
      have h₂ : Measurable (fun r : FT × Space ↦ (r.1.1, r.1.2 - r.2)) := by fun_prop
      exact ((hqm n).comp h₁).mul (hn.1.comp h₂)
    · intro n p z h
      have hq' := left_ne_zero_of_mul h
      have hl := right_ne_zero_of_mul h
      have hy : H n p.1 * Jb (p.2 - z) < 11 / 4 := by
        by_contra hy
        have hy' : (p.1, p.2 - z) ∉ (aboveSet H (11 / 4) n)ᶜ := fun h ↦ h (not_lt.mp hy)
        exact hl (indicator_of_notMem hy' _)
      have ht : 0 < p.1 := by
        by_contra ht
        refine hl ?_
        change (aboveSet H (11 / 4) n)ᶜ.indicator (E n) (p.1, p.2 - z) = 0
        rw [indicator_apply, hE₀ n _ _ (not_lt.mp ht), ite_self]
      have hm : 3 ≤ H n p.1 * Jb (p.2 - (1 / 2 : ℝ) • z) := by
        by_contra hm
        exact hq' (hq₀ n _ _ _ (not_le.mp hm))
      have hg := scaled_midpoint_le (hH₀ n p.1).le p.2 z
      have hJz := (japaneseBracket_pos z).le
      have hJy := (japaneseBracket_pos (p.2 - z)).le
      have hc : 1 / 4 ≤ H n p.1 * Jb z := by linarith only [hg, hy, hm]
      refine ⟨hc.trans (mul_le_mul_of_nonneg_right (hHk n _ ht) hJz), ?_⟩
      have hJ : Jb (p.2 - z) ≤ 11 * Jb z := by
        have h₁ := mul_le_mul_of_nonneg_left hc hJy
        have h₂ := mul_le_mul_of_nonneg_right hy.le hJz
        have h₃ : Jb (p.2 - z) * (H n p.1 * Jb z) = H n p.1 * Jb (p.2 - z) * Jb z := by ring
        linarith only [h₁, h₂, h₃]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((hqb _ _ _ _).trans ?_) (norm_nonneg _)
      calc
        _ ≤ Dq * ((2 * Jb z) * (11 * Jb z)) := mul_le_mul_of_nonneg_left
          ((japaneseBracket_midpoint_le p.2 z).trans
            (mul_le_mul_of_nonneg_left hJ (by positivity))) hDq
        _ = _ := by ring
  -- the high part tends to zero, and the tests are uniformly bounded
  let hi' (n : ℕ) : FT → ℂ := if Measurable (hi n) ∧ MemLp (hi n) 2 MFT then hi n else 0
  have hhi' (n : ℕ) : Measurable (hi' n) ∧ MemLp (hi' n) 2 MFT := by
    by_cases h : Measurable (hi n) ∧ MemLp (hi n) 2 MFT
    · rw [show hi' n = hi n from ite_eq_left h]
      exact h
    · rw [show hi' n = 0 from ite_eq_right h]
      exact ⟨measurable_const, MemLp.zero⟩
  have hev : ∀ᶠ n in atTop, hi' n = hi n := hE.2.1.mono fun n h ↦ ite_eq_left h
  have hhigh := tendsto_symbol_pairing_of_tendsto_zero hK hy₀ hf hfc hfK hs hC hj hum hu hs₁ hfA
    (fun n ↦ (hhi' n).1) (fun n ↦ (hhi' n).2)
    (hE.2.2.congr' (hev.mono fun n h ↦ congrArg (fun v ↦ lpNorm v 2 MFT) h.symm))
  obtain ⟨B, hB⟩ := hu.2.1
  have hlow : Tendsto (fun n ↦ (graphJoinMidpointPairing νs (q n) (lo n) (u n)).re) atTop (𝓝 0) := by
    have hz : Tendsto (fun n ↦ lpNorm (graphJoinPhysicalApplyRow (q n) (lo n)) 2 MFT * B)
        atTop (𝓝 0) := by simpa only [zero_mul] using hsmall.2.mul_const B
    refine squeeze_zero_norm' ?_ hz
    obtain ⟨_, -, hlo⟩ := hlo
    filter_upwards [hlo] with n hn
    obtain ⟨-, hT, hI⟩ := compact_symbol_apply_memLp (hf n) (hfc n) hn.1 hn.2.1
    rw [midpoint_pairing_eq_apply (hI _ (hum n) (hu.1 n)).1, Real.norm_eq_abs]
    exact (abs_re_integral_mul_conj_le hT (hu.1 n)).trans
      (mul_le_mul_of_nonneg_left (hB n) lpNorm_nonneg)
  have hsum := hhigh.add hlow
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  obtain ⟨_, -, hlo⟩ := hlo
  obtain ⟨_, -, hEb⟩ := hE.1
  filter_upwards [hev, hlo, hEb] with n hn h₁ h₂
  have hsplit : hi' n = E n - lo n := by
    rw [hn]
    exact eq_sub_of_add_eq (indicator_self_add_compl _ _)
  have hI {v : FT → ℂ} (hv : Measurable v) (hv₂ : MemLp v 2 MFT) :=
    (((compact_symbol_apply_memLp (hf n) (hfc n) (hum n) (hu.1 n)).2.2 v hv hv₂).2)
  have h := graph_join_midpoint_pairing_sub_left (hI h₂.1 h₂.2.1) (hI h₁.1 h₁.2.1)
  change (graphJoinMidpointPairing νs (q n) (hi' n) (u n)).re + _ = _
  rw [hsplit, h, Complex.sub_re]
  exact sub_add_cancel _ _

end Separation

section Forcing

private theorem cutoffDrift_zero (σ : Measure Space) (H δ : ℝ) (χ : ℝ → ℝ) (d : Space → Space → ℂ)
    {u : Space → ℂ} (hu : ∀ x, u x = 0) (x : Space) : positiveCutoffDrift σ H δ χ d u x = 0 := by
  simp only [positiveCutoffDrift, positiveVelocityCommutator, highCutoffCommutatorKernel, hu,
    mul_zero, integral_zero, add_zero]

private theorem commutator_zero (σ : Measure Space) (H : ℝ) (χ : ℝ → ℝ) (d : Space → Space → ℂ)
    {u : Space → ℂ} (hu : ∀ x, u x = 0) (x : Space) : lowCarrierCommutator σ H χ d u x = 0 := by
  simp only [lowCarrierCommutator, highCutoffCommutatorKernel, hu, mul_zero, integral_zero]

/-- Above the transition the moving cutoff contributes only its commutator. -/
private theorem cutoffDrift_above (σ : Measure Space) {H δ : ℝ} (d : Space → Space → ℂ)
    (u : Space → ℂ) {x : Space} (hx : 2 < H * Jb x) :
    positiveCutoffDrift σ H δ χ₁ d u x =
      Complex.I * ∫ z, d z (x - (1 / 2 : ℝ) • z) *
        ((χ₁ (H * Jb (x - z)) - χ₁ (H * Jb x) : ℝ) : ℂ) * u (x - z) ∂σ := by
  have h0 : deriv χ₁ (H * Jb x) = 0 :=
    ((hasDerivAt_const (H * Jb x) (1 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_iff_exists_mem.mpr ⟨Ioi 2, Ioi_mem_nhds hx, fun y hy ↦
        cutoff_eq_one (le_of_lt hy)⟩)).deriv
  simp only [positiveCutoffDrift, positiveVelocityCommutator, highCutoffCommutatorKernel, carrierP,
    h0, zero_mul, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]

/-- Section 8.9: the cutoff terms of the forcing are bounded and concentrate below the scaled
frequency `11 / 4`. -/
private theorem vanishCloseCutoffForcing_below {outer : ℝ}
    (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (w : ℕ → CT → ℂ)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n i j, ContDiff ℝ ∞ (b n i j)) (hB : ∀ n, ContDiff ℝ ∞ (B n))
    (hbE : ∀ n i j p, p.2 ∉ K → b n i j p = if i = j then 1 else 0)
    (hw : ∀ n, IsAdjointTest (graphJoinTestBall outer) (w n))
    {k : ℕ → ℝ} (hk₀ : ∀ n, 0 < k n) (hk : Tendsto k atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ n t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ n t i j y = (b n i j (t, y) : ℂ))
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hbj : ∀ n t i j r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (fun x ↦ b n i j (t, x)) y‖ ≤ M)
    (hdA : ∀ n t, ∃ h : WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude (fun i p ↦ B n (levelPhysicalCoordinates p) i) t) 1,
        h.C₀ ≤ A ∧ h.C₁ ≤ A ∧ h.C₂ ≤ A)
    (hamp : ∃ D ≥ (0 : ℝ), ∀ n t, ∃ h : WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b n i j (t, y)) false) 1,
        h.C₀ = D ∧ h.C₁ = D ∧ h.C₂ = D)
    {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ᶠ n in atTop, adjointBracketNorm (w n) ≤ C ∧
      scalarL2Norm (scalarTransport (fun i p ↦ B n (levelPhysicalCoordinates p) i) (w n)) ≤ C) :
    let H (n : ℕ) := carrierScale (k n) δ
    let E (n : ℕ) := vanishCloseCutoffForcing (b n) (B n) (w n) (k n) δ (b₁ n)
    (Below H (11 / 4) (fun n ↦ (E n).1) ∧ Below H (11 / 4) (fun n ↦ (E n).2)) ∧
      ∀ n t x, t ≤ 0 → (E n).1 (t, x) = 0 ∧ (E n).2 (t, x) = 0 := by
  intro H E
  let B₁ (n : ℕ) (i : Fin 3) (p : CT) := B n (levelPhysicalCoordinates p) i
  let d (n : ℕ) := graphJoinCommonDriftAmplitude (B₁ n)
  let β (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) := b n i j (t, y)
  let q (n : ℕ) (t : ℝ) := graphJoinMetricSignedAmplitude (β n t) false
  let v (n : ℕ) := scalarTransport (B₁ n) (w n)
  let w₀ (n : ℕ) := physicalCarrierAngularProfile (w n)
  let v₀ (n : ℕ) := physicalCarrierAngularProfile (v n)
  have hHs (n : ℕ) : ContDiff ℝ ∞ (H n) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHm (n : ℕ) : Measurable (H n) := (hHs n).continuous.measurable
  have hH₀ (n : ℕ) (t : ℝ) : 0 < H n t := mul_pos (hk₀ n) (Real.exp_pos _)
  have hHk (n : ℕ) (t : ℝ) (ht : 0 < t) : H n t ≤ k n :=
    (carrierScale_mem_Icc (hk₀ n).le hδ.le ht.le).2
  have hχ : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨_, L, hL⟩ := hasTemperateGrowth_and_exists_lipschitzWith_highCutoff hχ
    (fun s ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun s hs ↦ Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs))
    (fun s (hs : 2 ≤ s) ↦ cutoff_eq_one hs)
  have hBs (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (B₁ n i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB n).comp levelPhysicalCoordinates.contDiff)
  have hv (n : ℕ) : IsAdjointTest (graphJoinTestBall outer) (v n) := by
    have h : IsTest (v n) := isTest_transport (hBs n) ⟨(hw n).1, (hw n).2.1⟩
    exact ⟨h.1, h.2, fun x hx ↦ (hw n).2.2 x (tsupport_scalarTransport_subset (B₁ n) (w n) hx)⟩
  have hzero {f : CT → ℂ} (hf : IsAdjointTest (graphJoinTestBall outer) f) {t : ℝ} (ht : t ≤ 0)
      (x : Space) : physicalCarrierAngularProfile f (t, x) = 0 := by
    change Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
      scalarSpatialFourier f (adjointAngularCoordinates.symm (t, x)) = 0
    rw [graph_join_signed_fourier_zero hf (z := adjointAngularCoordinates.symm (t, x)) ht, smul_zero]
  have hw₀ (n : ℕ) (t : ℝ) (x : Space) (ht : t ≤ 0) : w₀ n (t, x) = 0 := hzero (hw n) ht x
  have hv₀ (n : ℕ) (t : ℝ) (x : Space) (ht : t ≤ 0) : v₀ n (t, x) = 0 := hzero (hv n) ht x
  have hwm (n : ℕ) : Measurable (w₀ n) := (profile_memLp (hw n).1 (hw n).2.1).1
  have hνv : (volume : Measure FT) = MFT := Measure.volume_eq_prod ℝ Space
  have hW (n : ℕ) : Measurable (fun p : FT ↦ Jb p.2 • w₀ n p) ∧
      MemLp (fun p : FT ↦ Jb p.2 • w₀ n p) 2 MFT ∧
        lpNorm (fun p : FT ↦ Jb p.2 • w₀ n p) 2 MFT = adjointBracketNorm (w n) := by
    have h := physicalCarrierAngularProfile_weight (w n) (fun _ x ↦ Jb x)
    simp only [japaneseBracket_adjointAngularFrequency, hνv] at h
    have ht := scalarBracketFrequency_plancherel (hw n).1 (hw n).2.1
    have hn : lpNorm (fun p : FT ↦ scalarBracketFrequency p.2 • scalarSpatialFourier (w n) p) 2 MFT =
        adjointBracketNorm (w n) := by
      rw [← hνv, ← scalarL2Norm_eq_lpNorm ht.1.aestronglyMeasurable]
      rfl
    exact ⟨(measurable_Jb.comp measurable_snd).smul (hwm n), h.1.mpr (hνv ▸ ht.1), h.2.trans hn⟩
  have hWb : EvBdd (fun n p ↦ Jb p.2 • w₀ n p) :=
    ⟨C, hC, hwC.mono fun n h ↦ ⟨(hW n).1, (hW n).2.1, (hW n).2.2.trans_le h.1⟩⟩
  have hVb : EvBdd v₀ := ⟨C, hC, hwC.mono fun n h ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := profile_memLp (hv n).1 (hv n).2.1
    exact ⟨h₁, h₂, h₃.trans_le h.2⟩⟩
  have hk₁ : ∀ᶠ n in atTop, k n ≤ 1 := (hk.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  choose hd hd₀ hd₁ hd₂ using hdA
  obtain ⟨Q, hQ, Hq⟩ := hamp
  choose hq hq₀ hq₁ hq₂ using Hq
  have hdM (n : ℕ) : Measurable (fun p : PT ↦ d n p.1 p.2.1 p.2.2) :=
    measurable_graph_join_common_drift_family B₁ (fun n i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp (hB n).continuous).measurable) n
  have hdb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖d n t z ξ‖ ≤ A * Jb ξ := by
    rw [← Real.rpow_one (Jb ξ)]
    exact ((hd n t).norm_le z ξ).trans
      (mul_le_mul_of_nonneg_right (hd₀ n t) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
  have hbm (n : ℕ) (i j : Fin 3) : Measurable (fun p : FT ↦ β n p.1 i j p.2) :=
    (hb n i j).continuous.measurable
  have hqm (n : ℕ) := measurable_graph_join_metric_signed_amplitude_family (β n) (hbm n) false
  have hqb (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ Q * Jb ξ := by
    rw [← Real.rpow_one (Jb ξ), ← hq₀ n t]
    exact (hq n t).norm_le z ξ
  have hmid : Measurable (fun r : FT × Space ↦ (r.1.1, r.2, r.1.2 - (1 / 2 : ℝ) • r.2)) := by
    fun_prop
  have hsh : Measurable (fun r : FT × Space ↦ r.1.2 - r.2) := by fun_prop
  have hz₀ (z : Space) := japaneseBracket_pos z
  -- the displacement drift, with one bracket on the output
  let G (n : ℕ) (p : FT) := positiveCutoffDrift νs (H n p.1) δ χ₁ (d n p.1) (fun x ↦ w₀ n (p.1, x)) p.2
  have hGb (n : ℕ) (hn : k n ≤ 1) := memLp_graph_join_weighted_displacement_cutoff (H := H n)
    (χ := χ₁) (hHm n) (fun t ↦ (hH₀ n t).le) (show (0 : ℝ) ≤ 2 by norm_num) hA hL
    (fun t ht ↦ cutoff_eq_one ht) (hdM n) (hdb n) (hwm n) (hW n).2.1
    (.of_forall fun t ↦ by
      by_cases ht : 0 < t
      · exact Or.inl ((hHk n t ht).trans hn)
      · exact Or.inr fun x ↦ hw₀ n t x (not_lt.mp ht)) δ
  have hG : Below H (5 / 2) (fun n p ↦ Jb p.2 • G n p) := by
    constructor
    · let C₁ := (L : ℝ) * |δ| * 2 + 4 * A * ((L : ℝ) * (2 + 2) * Real.sqrt 2) *
        (∫ z, Jb z ^ (4 : ℕ) ∂νs)
      have hC₁ : 0 ≤ C₁ := by
        have hI : 0 ≤ ∫ z, Jb z ^ (4 : ℕ) ∂νs := integral_nonneg fun z ↦ pow_nonneg (hz₀ z).le _
        dsimp only [C₁]
        positivity
      refine ⟨C₁ * C, mul_nonneg hC₁ hC, ?_⟩
      filter_upwards [hk₁, hwC] with n hn h
      obtain ⟨g₁, g₂, g₃⟩ := hGb n hn
      exact ⟨(measurable_Jb.comp measurable_snd).smul g₁, g₂,
        g₃.trans (mul_le_mul_of_nonneg_left ((hW n).2.2.trans_le h.1) hC₁)⟩
    · have hm := commutator_above hk₀ hk hHm hH₀ hHk (by norm_num : (2 : ℝ) < 5 / 2) (σ := νs)
        (m := fun n p z ↦ Complex.I * (Jb p.2 : ℂ) * d n p.1 z (p.2 - (1 / 2 : ℝ) • z) *
          (((Jb (p.2 - z))⁻¹ : ℝ) : ℂ))
        (B := fun z ↦ 4 * A * Jb z ^ 2) ?_ ((measurable_Jb.pow_const 2).const_mul _)
        (fun z ↦ by positivity) ?_ ?_ hWb
        (fun n t x ht ↦ by rw [hw₀ n t x ht, smul_zero])
      · refine hm.congr fun n p ↦ ?_
        by_cases hp : p ∈ aboveSet H (5 / 2) n
        · have hp' : 5 / 2 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_mem hp]
          simp only [ite_eq_left hp']
          change _ = Jb p.2 • positiveCutoffDrift νs (H n p.1) δ χ₁ (d n p.1)
            (fun x ↦ w₀ n (p.1, x)) p.2
          rw [cutoffDrift_above νs _ _ (by linarith only [hp'] : 2 < H n p.1 * Jb p.2),
            Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hJ : (((Jb (p.2 - z))⁻¹ : ℝ) : ℂ) * (Jb (p.2 - z) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hz₀ _).ne', Complex.ofReal_one]
          simp only [Complex.real_smul]
          linear_combination (Complex.I * (Jb p.2 : ℂ) * d n p.1 z (p.2 - (1 / 2 : ℝ) • z) *
            ((χ₁ (H n p.1 * Jb (p.2 - z)) - χ₁ (H n p.1 * Jb p.2) : ℝ) : ℂ) *
              w₀ n (p.1, p.2 - z)) * hJ
        · have hp' : ¬ 5 / 2 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_notMem hp]
          simp only [ite_eq_right hp', integral_zero]
      · intro n
        exact (((measurable_Jb.comp measurable_fst.snd).complex_ofReal.const_mul _).mul
          ((hdM n).comp hmid)).mul (measurable_Jb.comp hsh).inv.complex_ofReal
      · refine ((forcing_shift_moment (by decide : 4 ≤ 6)).const_mul (4 * A)).congr
          (.of_forall fun z ↦ ?_)
        dsimp only
        ring
      · intro n p z
        have hx : Jb p.2 ≤ (2 * Jb z) * Jb (p.2 - z) := by
          have h := japaneseBracket_add_le_mul (p.2 - z) z
          rwa [sub_add_cancel] at h
        have hm := (hdb n p.1 z (p.2 - (1 / 2 : ℝ) • z)).trans
          (mul_le_mul_of_nonneg_left (japaneseBracket_midpoint_le p.2 z) hA)
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (hz₀ p.2).le, Real.norm_of_nonneg (inv_nonneg.mpr (hz₀ (p.2 - z)).le)]
        calc
          _ ≤ ((2 * Jb z) * Jb (p.2 - z)) * (A * ((2 * Jb z) * Jb (p.2 - z))) *
              (Jb (p.2 - z))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hx hm (norm_nonneg _)
              (by positivity [hz₀ z, hz₀ (p.2 - z)])) (inv_nonneg.mpr (hz₀ _).le)
          _ = _ := by
            field_simp [(hz₀ (p.2 - z)).ne']
            ring
  have hG₀ (n : ℕ) (t : ℝ) (x : Space) (ht : t ≤ 0) : G n (t, x) = 0 :=
    cutoffDrift_zero _ _ _ _ _ (fun y ↦ hw₀ n t y ht) x
  have hE₁ : Below H (11 / 4) (fun n ↦ (E n).1) :=
    Below.apply_order_one hk₀ hk hHm hH₀ hHk (q := q) hqm hQ hqb
      (hk₁.mono fun n hn ↦ (hGb n hn).1) hG hG₀
  -- the velocity drift
  let P (n : ℕ) (p : FT) := positiveCutoffDrift νs (H n p.1) δ χ₁ (d n p.1) (fun x ↦ v₀ n (p.1, x)) p.2
  have hP : Below H (11 / 4) P := by
    constructor
    · let C₁ := ((L : ℝ) * |δ| * max 1 2 * Real.sqrt 2) +
        A * 2 * ((L : ℝ) * (2 + 2) * Real.sqrt 2) * (∫ z, Jb z ^ (3 : ℕ) ∂νs)
      have hC₁ : 0 ≤ C₁ := by
        have hi : 0 ≤ ∫ z, Jb z ^ (3 : ℕ) ∂νs := integral_nonneg fun z ↦ pow_nonneg (hz₀ z).le _
        dsimp only [C₁]
        positivity
      refine ⟨C₁ * C, mul_nonneg hC₁ hC, ?_⟩
      filter_upwards [hk₁, hwC] with n hn h
      obtain ⟨g₁, g₂, g₃⟩ := profile_memLp (hv n).1 (hv n).2.1
      have hm := measurable_graph_join_cutoff_drift (σ := νs) (hHm n) hχ.continuous.measurable δ
        (hdM n) g₁
      have hsat := memLp_carrierR_of_memLp (hHm n) (.of_forall fun p : FT ↦ (hH₀ n p.1).le) g₂
      have hr := memLp_graph_join_weak_velocity_cutoff (μ := νs) (δ := δ) (hHm n)
        (show (0 : ℝ) ≤ 2 by norm_num) hA hL (fun t ht ↦ cutoff_eq_one ht)
        (fun t ↦ (hd n t).measurable) (hdb n) (forcing_shift_moment (by decide : 3 ≤ 6)) g₁
        (.of_forall fun t ↦ by
          by_cases ht : 0 < t
          · exact Or.inl ⟨hH₀ n t, (hHk n t ht).trans hn⟩
          · exact Or.inr fun x ↦ hv₀ n t x (not_lt.mp ht)) hm hsat.1
      exact ⟨hm, hr.1, hr.2.trans (mul_le_mul_of_nonneg_left
        (hsat.2.trans (g₃.trans_le h.2)) hC₁)⟩
    · have hm := commutator_above hk₀ hk hHm hH₀ hHk (by norm_num : (2 : ℝ) < 11 / 4) (σ := νs)
        (m := fun n p z ↦ Complex.I * d n p.1 z (p.2 - (1 / 2 : ℝ) • z))
        (B := fun z ↦ 2 * A * Jb z) ?_ (measurable_Jb.const_mul _)
        (fun z ↦ mul_nonneg (by positivity) (hz₀ z).le) ?_ ?_ hVb hv₀
      · refine hm.congr fun n p ↦ ?_
        by_cases hp : p ∈ aboveSet H (11 / 4) n
        · have hp' : 11 / 4 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_mem hp]
          simp only [ite_eq_left hp']
          change _ = positiveCutoffDrift νs (H n p.1) δ χ₁ (d n p.1) (fun x ↦ v₀ n (p.1, x)) p.2
          rw [cutoffDrift_above νs _ _ (by linarith only [hp'] : 2 < H n p.1 * Jb p.2),
            ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
        · have hp' : ¬ 11 / 4 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_notMem hp]
          simp only [ite_eq_right hp', integral_zero]
      · exact fun n ↦ ((hdM n).comp hmid).const_mul _
      · refine ((forcing_shift_moment (by decide : 3 ≤ 6)).const_mul (2 * A)).congr
          (.of_forall fun z ↦ ?_)
        dsimp only
        ring
      · intro n p z
        rw [norm_mul, Complex.norm_I, one_mul]
        exact ((hdb _ _ _ _).trans
          (mul_le_mul_of_nonneg_left (japaneseBracket_midpoint_le p.2 z) hA)).trans_eq (by ring)
  -- the metric commutator
  have hb₁' (n : ℕ) (t : ℝ) (i j : Fin 3) (y : Space) :
      b₁ n t i j y = ((β n t i j y - (if i = j then 1 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, eq_sub_iff_add_eq, add_comm]
    exact hb₁ n t i j y
  have hb₁m (n : ℕ) (i j : Fin 3) :
      Measurable (fun p : FT ↦ unitaryAngularFourier (b₁ n p.1 i j) p.2) := by
    have he : (fun p : FT ↦ b₁ n p.1 i j p.2) =
        fun p : FT ↦ ((β n p.1 i j p.2 - (if i = j then 1 else 0) : ℝ) : ℂ) :=
      funext fun p ↦ hb₁' n p.1 i j p.2
    exact measurable_graph_join_perturbation_fourier (fun t ↦ b₁ n t i j)
      (he.symm ▸ ((hbm n i j).sub_const _).complex_ofReal)
  obtain ⟨Db, hDb, hbdecay⟩ := exists_graph_join_velocity_metric_fourier_decay
    (fun p : ℕ × ℝ ↦ β p.1 p.2) (fun p : ℕ × ℝ ↦ b₁ p.1 p.2) hK
    (fun p ↦ hb₁' p.1 p.2)
    (fun p i j ↦ (hb p.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun p i j y ↦ hbE p.1 i j (p.2, y)) hM (fun p ↦ hbj p.1 p.2)
  let N (i j : Fin 3) (n : ℕ) (p : FT) := lowCarrierCommutator volume (H n p.1) χ₁
    (lowCarrierMetricAmplitude (b₁ n p.1 i j) i j) (fun x ↦ w₀ n (p.1, x)) p.2
  have hN (i j : Fin 3) : Below H (11 / 4) (N i j) := by
    let Am := 2 * Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) * Db
    have hAm : 0 ≤ Am := by positivity
    have ham (n : ℕ) (t : ℝ) (z ξ : Space) : ‖lowCarrierMetricAmplitude (b₁ n t i j) i j z ξ‖ ≤
        (Am * (Jb z ^ (10 : ℕ))⁻¹) * Jb ξ ^ (2 : ℕ) :=
      norm_graph_join_weighted_metric_amplitude (b₁ n t i j) i j hDb z ξ
        (graph_join_velocity_metric_fourier_bound_everywhere (b₁ n t i j) (hbdecay (n, t) i j) z)
    constructor
    · let C₁ := ∫ z : Space, (4 * ((L : ℝ) * (2 + 2) * Real.sqrt 2) * Am) * (Jb z ^ (6 : ℕ))⁻¹
      have hC₁ : 0 ≤ C₁ := integral_nonneg fun z ↦ by positivity [hz₀ z]
      refine ⟨C₁ * C, mul_nonneg hC₁ hC, ?_⟩
      filter_upwards [hk₁, hwC] with n hn h
      have hr := memLp_graph_join_velocity_physical_metric_cutoff (fun t ↦ b₁ n t i j) i j
        (hHm n) (fun t ↦ (hH₀ n t).le) (show (0 : ℝ) ≤ 2 by norm_num) hDb hL
        (fun t ht ↦ cutoff_eq_one ht) (hb₁m n i j) (fun t ↦ hbdecay (n, t) i j) (hwm n) (hW n).2.1
        (.of_forall fun t ↦ by
          by_cases ht : 0 < t
          · exact Or.inl ((hHk n t ht).trans hn)
          · exact Or.inr fun x ↦ hw₀ n t x (not_lt.mp ht))
      exact ⟨hr.1, hr.2.1, hr.2.2.trans (mul_le_mul_of_nonneg_left ((hW n).2.2.trans_le h.1) hC₁)⟩
    · have hm := commutator_above hk₀ hk hHm hH₀ hHk (by norm_num : (2 : ℝ) < 11 / 4)
        (σ := (volume : Measure Space))
        (m := fun n p z ↦ lowCarrierMetricAmplitude (b₁ n p.1 i j) i j z (p.2 - (1 / 2 : ℝ) • z) *
          (((Jb (p.2 - z))⁻¹ : ℝ) : ℂ))
        (B := fun z ↦ 4 * Am * (Jb z ^ (8 : ℕ))⁻¹) ?_ ((measurable_Jb.pow_const 8).inv.const_mul _)
        (fun z ↦ by positivity [hz₀ z]) ?_ ?_ hWb
        (fun n t x ht ↦ by rw [hw₀ n t x ht, smul_zero])
      · refine hm.congr fun n p ↦ ?_
        by_cases hp : p ∈ aboveSet H (11 / 4) n
        · have hp' : 11 / 4 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_mem hp]
          simp only [ite_eq_left hp', N, lowCarrierCommutator, highCutoffCommutatorKernel, carrierP,
            Complex.ofReal_one, one_mul]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hJ : (((Jb (p.2 - z))⁻¹ : ℝ) : ℂ) * (Jb (p.2 - z) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hz₀ _).ne', Complex.ofReal_one]
          simp only [Complex.real_smul]
          linear_combination (lowCarrierMetricAmplitude (b₁ n p.1 i j) i j z
            (p.2 - (1 / 2 : ℝ) • z) *
              ((χ₁ (H n p.1 * Jb (p.2 - z)) - χ₁ (H n p.1 * Jb p.2) : ℝ) : ℂ) *
                w₀ n (p.1, p.2 - z)) * hJ
        · have hp' : ¬ 11 / 4 ≤ H n p.1 * Jb p.2 := hp
          rw [indicator_of_notMem hp]
          simp only [ite_eq_right hp', integral_zero]
      · intro n
        exact ((measurable_graph_join_lowCarrierMetricAmplitude
          (fun p ↦ unitaryAngularFourier (b₁ n p.1 i j) p.2) i j (hb₁m n i j) _).comp hmid).mul
            (measurable_Jb.comp hsh).inv.complex_ofReal
      · refine ((graph_join_inv_bracket_pow_integrable (by decide : 4 ≤ 6)).const_mul
          (4 * Am)).congr (.of_forall fun z ↦ ?_)
        field_simp [(hz₀ z).ne']
      · intro n p z
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hz₀ (p.2 - z)).le)]
        calc
          _ ≤ ((Am * (Jb z ^ (10 : ℕ))⁻¹) * ((2 * Jb z) * Jb (p.2 - z)) ^ (2 : ℕ)) *
              (Jb (p.2 - z))⁻¹ :=
            mul_le_mul_of_nonneg_right ((ham n p.1 z _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hz₀ _).le (japaneseBracket_midpoint_le p.2 z) 2)
              (by positivity [hz₀ z]))) (inv_nonneg.mpr (hz₀ _).le)
          _ = _ := by
            field_simp [(hz₀ (p.2 - z)).ne', (hz₀ z).ne']
            ring
  have hE₂ : Below H (11 / 4) (fun n ↦ (E n).2) := by
    refine (hP.add (Below.sum Finset.univ fun i ↦ Below.sum Finset.univ (hN i))).congr
      fun n p ↦ ?_
    simp only [Pi.add_apply, Finset.sum_apply]
    rfl
  refine ⟨⟨hE₁, hE₂⟩, fun n t x ht ↦ ⟨?_, ?_⟩⟩
  · change (∫ z, q n t z (x - (1 / 2 : ℝ) • z) * G n (t, x - z) ∂νs) = 0
    simp only [hG₀ n t _ ht, mul_zero, integral_zero]
  · change P n (t, x) + ∑ i, ∑ j, N i j n (t, x) = 0
    rw [show P n (t, x) = 0 from cutoffDrift_zero _ _ _ _ _ (fun y ↦ hv₀ n t y ht) x, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      commutator_zero _ _ _ _ (fun y ↦ hw₀ n t y ht) x

end Forcing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The band center variable is at most a constant times the scaled bracket. -/
private theorem bandFrequency_le {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hbM : ∀ i j p, |S.metric (S.σ m) i j p| ≤ M) (t : ℝ) (y ξ : Space) :
    S.bandFrequency m t y ξ ≤ √(1 + 9 * M) * (S.bandScale m t * Jb ξ) := by
  have hH : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hJ : Jb ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hM' : 0 ≤ 1 + 9 * M := by positivity
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hH.le (japaneseBracket_pos ξ).le), ?_⟩
  rw [mul_pow, Real.sq_sqrt hM', mul_pow, hJ]
  have hz (i : Fin 3) : |(S.bandScale m t • ξ : Space) i| ≤ S.bandScale m t * ‖ξ‖ := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hH]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) hH.le
  have hterm (i j : Fin 3) : S.bandMetric m t y i j * (S.bandScale m t • ξ : Space) i *
      (S.bandScale m t • ξ : Space) j ≤ M * (S.bandScale m t * ‖ξ‖) * (S.bandScale m t * ‖ξ‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have hp : 0 ≤ S.bandScale m t * ‖ξ‖ := by positivity
    exact mul_le_mul (mul_le_mul (hbM i j (t, y)) (hz i) (abs_nonneg _) hM) (hz j) (abs_nonneg _)
      (mul_nonneg hM hp)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h₁ : 0 ≤ S.bandScale m t ^ 2 * (9 * M + ‖ξ‖ ^ 2) := by positivity
  have h₂ := add_le_add_right hsum (S.bandScale m t ^ 2)
  refine h₂.trans ?_
  push_cast
  linarith only [h₁]

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (j₀ : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ)

/-- Bands above the threshold do not see scaled frequencies below three. -/
private theorem bandTest_eq_zero_of_low {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hbM : ∀ i j p, |S.metric (S.σ m) i j p| ≤ M) (hw : ∀ j, 0 < w j)
    (hthr : ∀ j ≥ j₀, 3 * √(1 + 9 * M) ≤ n j - w j) {t : ℝ} (y : Space) {ξ : Space}
    (hξ : S.bandScale m t * Jb ξ < 3) : S.bandTest hn hα j₀ w Q m t y ξ = 0 := by
  obtain ⟨-, -, hl, -⟩ := graph_join_band_step_spec
  have hf : S.bandFrequency m t y ξ ≤ 3 * √(1 + 9 * M) :=
    (S.bandFrequency_le hM hbM t y ξ).trans ((mul_le_mul_of_nonneg_left hξ.le
      (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  have hstep (j : ℕ) (hj : j₀ ≤ j) :
      graphJoinBandStep ((S.bandFrequency m t y ξ - n j) / w j) = 0 := by
    refine hl _ ?_
    rw [div_le_iff₀ (hw j)]
    linarith only [hf, hthr j hj]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := (mem_scaledNarrowWindowActive.mp hj).1
  rw [logBandWeight, hstep j hj', hstep (j + 1) (hj'.trans (Nat.le_succ j)), sub_zero, zero_mul,
    mul_zero]

variable {K : Set Space} (hK : IsCompact K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
  {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
  (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  {c cs : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hn₁ : ∀ j, 1 ≤ n j)
  (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j) (hw₁ : ∀ j ≥ j₀, w j ≤ 1)
  (hhigh : ∀ j ≥ j₀, 1 ≤ n j - 3 * w j) (hgap : ∀ j ≥ j₀, n (j + 1) ≤ 2 * n j)
  (hsep : ∀ j ≥ j₀, cs ≤ n (j + 1) - n j)
  (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
  {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
  (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
  (hb₁ : ∀ m t i j y,
    ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ))
  (horder : ∀ j, n j + w j ≤ n (j + 1) - w (j + 1))
  (hthr : ∀ j ≥ j₀, 3 * √(1 + 9 * M) ≤ n j - w j)

include hδ hc₀ hF in
/-- The bracket and transport norms of the late members are bounded. -/
private theorem exists_carrier_bound : ∃ C ≥ (0 : ℝ), ∀ᶠ m in atTop,
    adjointBracketNorm (S.v (S.σ m)) ≤ C ∧ scalarL2Norm (scalarTransport
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) (S.v (S.σ m))) ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((S.tendsto_residual.comp
    S.strictMono.tendsto_atTop).eventually (gt_mem_nhds (zero_lt_one (α := ℝ))))
  let l (m : ℕ) := S.σ (m + N)
  obtain ⟨C, hC, h⟩ := exists_graph_join_normalized_mixed_carrier_budget (fun m ↦ F (S.h (l m))) hδ
    (fun m ↦ hF _ (S.mem (l m)).1) (fun m ↦ S.k (l m)) (fun _ ↦ S.cStar) (fun m ↦ S.k_pos (l m))
    (fun _ ↦ ⟨hc₀.trans S.cStar_mem.1, S.cStar_mem.2⟩) (fun m ↦ S.v (l m))
    (fun m ↦ (S.v_isAdjointTest (l m)).1) (fun m ↦ (S.v_isAdjointTest (l m)).2.1)
    (fun m ↦ (S.mem (l m)).2.2.2) (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).le)
  refine ⟨C, hC, eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩⟩
  obtain ⟨h₁, h₂, -⟩ := h (m - N)
  have hl : l (m - N) = S.σ m := congrArg S.σ (Nat.sub_add_cancel hm)
  rw [hl] at h₁ h₂
  have hB : (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) =
      (F (S.h (S.σ m))).B δ 0 1 (S.k (S.σ m)) 0 := by
    funext i p
    simp only [drift, ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨h₁, hB ▸ h₂⟩

include hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  hB hBE hM₁ hBj hb₁ horder hthr

/-- Section 8.9, (8.14): bands starting above the explicit threshold do not see the terms carrying a
derivative or a commutator of the low-frequency cutoff. -/
theorem tendsto_bandCutoffRow :
    Tendsto (fun m ↦ S.bandCutoffRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m)))
      atTop (𝓝 0) := by
  obtain ⟨K', hK', hKK, hQK, y₀, hy₀⟩ := exists_band_exterior Q hK hQc
  obtain ⟨C, hC, hj⟩ := S.exists_cutBandTest_jets hn hα j₀ w Q hδ hb hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have hs := S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
  have hbE' : ∀ m i j p, p.2 ∉ K' → S.metric (S.σ m) i j p = if i = j then 1 else 0 :=
    fun m i j p hp ↦ hbE m i j p fun h ↦ hp (hKK h)
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK' hy₀ hδ hc₀ hF hb hbE' hM hκ hbj hell plus
  have hwp (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  have hbM (m : ℕ) (i j : Fin 3) (p : FT) : |S.metric (S.σ m) i j p| ≤ M := by
    have h := hbj m p.1 i j 0 (Nat.zero_le _) p.2
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  obtain ⟨Mq, hMq⟩ := hQc.exists_bound_of_continuous hQ.continuous
  have hMq₀ : 0 ≤ Mq := (norm_nonneg _).trans (hMq 0)
  let f := S.cutBandTest hn hα j₀ w Q χ
  have hfA (m : ℕ) (p : PT) : |f m p| ≤ Mq := by
    by_cases hk : S.k (S.σ m) < 1
    · have he : f m p = χ m p.1 * S.bandTest hn hα j₀ w Q m p.1 p.2.1 p.2.2 := ite_eq_left hk
      rw [he, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ m p.1)).trans
        (S.abs_bandTest_le hn hα j₀ w Q m hMq₀ (fun p ↦ (Real.norm_eq_abs _).symm.trans_le (hMq p))
          hwp horder p.1 p.2.1 p.2.2)
    · have he : f m p = 0 := ite_eq_right hk
      rw [he, abs_zero]
      exact hMq₀
  have hfH (m : ℕ) (t : ℝ) (y ξ : Space) (h : carrierScale (S.k (S.σ m)) δ t * Jb ξ < 3) :
      f m (t, y, ξ) = 0 := by
    have hz := S.bandTest_eq_zero_of_low hn hα j₀ w Q hM.le (hbM m) hwp hthr (t := t) y h
    simp only [f, cutBandTest, bandRealTest, hz, mul_zero, ite_self]
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  obtain ⟨⟨A, hA, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj
  obtain ⟨Cw, hCw, hwC⟩ := S.exists_carrier_bound hδ hc₀ hF
  have hk₀ (m : ℕ) : 0 < S.k (S.σ m) := S.k_pos _
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hHm (m : ℕ) : Measurable (carrierScale (S.k (S.σ m)) δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hH₀ (m : ℕ) (t : ℝ) : 0 < carrierScale (S.k (S.σ m)) δ t := mul_pos (hk₀ m) (Real.exp_pos _)
  have hHk (m : ℕ) (t : ℝ) (ht : 0 < t) : carrierScale (S.k (S.σ m)) δ t ≤ S.k (S.σ m) :=
    (carrierScale_mem_Icc (hk₀ m).le hδ.le ht.le).2
  obtain ⟨⟨hE₁, hE₂⟩, hE₀⟩ := vanishCloseCutoffForcing_below (outer := outer)
    (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m)) (fun m ↦ S.v (S.σ m)) hK hb hB hbE
    (fun m ↦ S.v_isAdjointTest _) hk₀ hk hδ b₁ hb₁ hM.le hA
    (fun m t i j r hr y ↦ hbj m t i j r (hr.trans (by norm_num)) y) hdA (hamp false) hCw hwC
  let sgn (plus : Bool) (m : ℕ) (p : FT) : ℂ :=
    (if plus then highSignPlus else highSignMinus) ((S.bandCutoffForcing m (b₁ m)).1 p)
      ((S.bandCutoffForcing m (b₁ m)).2 p)
  have hsgn (plus : Bool) : Below (fun m ↦ carrierScale (S.k (S.σ m)) δ) (11 / 4) (sgn plus) := by
    cases plus
    · exact ((hE₁.add (hE₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ rfl
    · refine ((hE₁.add (hE₂.const_smul (-Complex.I))).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [sgn, ite_true, highSignPlus, bandCutoffForcing, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      ring
  have hsgn₀ (plus : Bool) (m : ℕ) (t : ℝ) (x : Space) (ht : t ≤ 0) : sgn plus m (t, x) = 0 := by
    have h₁ : (S.bandCutoffForcing m (b₁ m)).1 (t, x) = 0 := (hE₀ m t x ht).1
    have h₂ : (S.bandCutoffForcing m (b₁ m)).2 (t, x) = 0 := (hE₀ m t x ht).2
    cases plus <;> simp only [sgn, h₁, h₂, Bool.false_eq_true, ite_false, ite_true, highSignPlus,
      highSignMinus, smul_zero, add_zero, sub_zero]
  have hpair (plus : Bool) := tendsto_symbol_pairing_of_below hk₀ hk hHm hH₀ hHk hK' hy₀
    (fun m ↦ (hs m).1) (fun m ↦ (hs m).2)
    (fun m t y ξ hy ↦ S.cutBandTest_eq_zero hn hα j₀ w Q m t y ξ fun h ↦ hy (hQK h))
    (by norm_num : (0 : ℝ) ≤ 1 / 50) hC hj (hmode plus).1 (hmode plus).2 (by norm_num) hfA hfH
    (hsgn plus) (hsgn₀ plus)
  have hlim := ((hpair true).sub (hpair false)).const_mul 2
  rw [sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small] with m hk
  have he : f m = S.bandRealTest hn hα j₀ w Q m (χ m) := funext fun p ↦ ite_eq_left hk
  have hq : (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))) =
      S.bandAmplitude hn hα j₀ w Q m (χ m) := by
    rw [he]
    rfl
  rw [← hq]
  rfl

/-- Section 8.9, (8.14): the remainder of the actual band balance tends to zero, for each fixed
first band above the threshold. This is the hypothesis on the remainder in the limiting band
balance. -/
theorem tendsto_bandRemainderRow
    {D : ℝ} (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
        P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
    (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
    (hW : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m)))
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hslab : ∀ m, S.bandPair m (S.bandSlabAmplitude hn hα j₀ w Q m (χ m)) = 0) :
    Tendsto (fun m ↦ S.bandRemainderRow hn hα j₀ w Q m (χ m) (b₁ m)) atTop (𝓝 0) :=
  (S.tendsto_bandRemainderRow_iff_cutoff hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc
    hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj hrate hV hW b₁ hb₁ horder hsym
    hslab).2
    (S.tendsto_bandCutoffRow hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc hχ₀ hχ₁
      hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj b₁ hb₁ horder hthr)

end GraphJoinFailureSequence
end NLW
