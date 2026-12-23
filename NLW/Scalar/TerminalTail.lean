module

public import NLW.Scalar.BackwardSlope

import NLW.Scalar.LevelTerminal
import NLW.Scalar.NonproductSource
import NLW.Scalar.ResidualSource
import NLW.Scalar.TailOrder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-! # Initial rapid tails for the scalar regularity argument

The terminal estimate supplies orders four and three for the field and its
time derivative. The crude spatial derivative bounds supply all orders for
the high-frequency parts of the residual and the nonlinear coefficients.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

variable {X E : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

local notation "μ" => (fun b : ℝ ↦ volume.restrict (Ioi b))

/-- The class `Dₙ` of Fourier profiles square-integrable with spatial order
`n` and every positive inverse power of the time scale. -/
@[expose] def scalarTailDecay (H : ℝ → ℝ) (freq : X → ℝ) (n : ℕ)
    (b : ℝ) (ν : Measure X) (u : ℝ × X → E) : Prop :=
  ∀ m : ℝ, 0 < m → MemLp (fun z ↦ (H z.1 ^ (-m) * freq z.2 ^ n) • u z)
    2 ((μ b).prod ν)

/-- The Fourier projection to frequencies at or above `H⁻ʳ`. -/
@[expose] noncomputable def scalarFrequencyTail (H : ℝ → ℝ) (freq : X → ℝ) (r : ℕ)
    (u : ℝ × X → E) : ℝ × X → E :=
  {z | (H z.1 ^ r)⁻¹ ≤ freq z.2}.indicator u

variable {h δ γ b : ℝ} {A t : ℕ → ℝ}

local notation "H" => (sourceScheduleScale h δ)
local notation "level" => (smoothLevelLimit γ (δ / 32) A t)

private theorem continuous_terminal_scale : Continuous H := by
  unfold sourceScheduleScale
  fun_prop

private theorem terminal_scale_pos (hh : 0 < h) (a : ℝ) : 0 < H a :=
  mul_pos hh (Real.exp_pos _)

private theorem exists_inv_scale_rpow_le_exp_level (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (b q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ b, H a ^ (-q) ≤ C * Real.exp (level a) := by
  have he : ∀ᶠ a in atTop, H a ^ (-q) ≤ Real.exp (level a) := by
    filter_upwards [eventually_rpow_mul_inv_scale_rpow_le_exp_smoothLevelLimit
      (h := h) (δ := δ) (γ := γ) hh (show 0 < δ / 32 by positivity) ht hA 0 q 0] with a ha
    simpa only [sourceScheduleScale, Real.rpow_zero, one_mul, zero_mul, sub_zero, Real.rpow_neg_eq_inv_rpow] using ha
  obtain ⟨B, hB⟩ := eventually_atTop.mp he
  let g := fun a : ℝ ↦ H a ^ (-q) * Real.exp (-level a)
  have hg : Continuous g :=
    (continuous_terminal_scale.rpow_const (fun a ↦ Or.inl (terminal_scale_pos hh a).ne')).mul
      (Real.continuous_exp.comp (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous.neg)
  obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left b B)) (f := g) hg.continuousOn
  refine ⟨max 1 (g c), zero_le_one.trans (le_max_left _ _), fun a ha ↦ ?_⟩
  have hga : g a ≤ max 1 (g c) := by
    by_cases haB : B ≤ a
    · apply le_trans _ (le_max_left _ _)
      change H a ^ (-q) * Real.exp (-level a) ≤ 1
      calc
        _ ≤ Real.exp (level a) * Real.exp (-level a) :=
          mul_le_mul_of_nonneg_right (hB a haB) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · exact (hc ⟨ha, (lt_of_not_ge haB).le.trans (le_max_right b B)⟩).trans
        (le_max_right _ _)
  calc
    H a ^ (-q) = g a * Real.exp (level a) := by
      dsimp only [g]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hga (Real.exp_pos _).le

private theorem sourceTimeWeight_lower (hh : 0 < h) (hδ : 0 < δ)
    (hb : 0 < Real.log (H b)⁻¹) :
    0 < sourceTimeWeight H b ∧ ∀ a ≥ b, sourceTimeWeight H b ≤ sourceTimeWeight H a := by
  refine ⟨Real.rpow_pos_of_pos hb _, fun a ha ↦ ?_⟩
  change Real.log (H b)⁻¹ ^ (1 / 4 : ℝ) ≤ Real.log (H a)⁻¹ ^ (1 / 4 : ℝ)
  apply Real.rpow_le_rpow hb.le _ (by norm_num)
  rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hδ.le) le_rfl

/-- A Fourier profile with terminal time weight at spatial order `n`
belongs to `Dₙ`, even if that weight contains the fixed additional scale
factor `Hˡ`. Only measurable representatives are required. -/
theorem scalar_tail_decay_of_backward_wave_weight
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (H b)⁻¹)
    {freq : X → ℝ} (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 ≤ freq x)
    {n : ℕ} {l : ℤ} {u : ℝ × X → E} (hu : Measurable u)
    (hw : MemLp (fun z ↦ (backwardWaveWeight h δ γ A t l z.1 * freq z.2 ^ n) • u z)
      2 ((μ b).prod ν)) :
    scalarTailDecay H freq n b ν u := by
  intro m _
  obtain ⟨C, hC, hbound⟩ :=
    exists_inv_scale_rpow_le_exp_level (γ := γ) (t := t) hh hδ ht hA b (m + l)
  obtain ⟨hT, hTle⟩ := sourceTimeWeight_lower hh hδ hb
  have hfst : QuasiMeasurePreserving Prod.fst ((μ b).prod ν) (μ b) :=
    Measure.quasiMeasurePreserving_fst
  have ha : ∀ᵐ z ∂(μ b).prod ν, z.1 ∈ Ioi b := hfst.ae (ae_restrict_mem measurableSet_Ioi)
  apply hw.of_le_mul (c := C / sourceTimeWeight H b)
  · have hm : Continuous (fun a ↦ H a ^ (-m)) :=
      continuous_terminal_scale.rpow_const (fun a ↦ Or.inl (terminal_scale_pos hh a).ne')
    exact (((hm.measurable.comp measurable_fst).mul
      ((hfreq.comp measurable_snd).pow_const n)).smul hu).aestronglyMeasurable
  · filter_upwards [ha] with z hz
    have hpos := terminal_scale_pos (δ := δ) hh z.1
    have hscale : H z.1 ^ (-m) ≤ (C / sourceTimeWeight H b) *
        backwardWaveWeight h δ γ A t l z.1 := by
      calc
        _ = H z.1 ^ (-(m + (l : ℝ))) * H z.1 ^ l := by
          rw [← Real.rpow_intCast, ← Real.rpow_add hpos]
          congr 1
          ring
        _ ≤ (C * Real.exp (level z.1)) * H z.1 ^ l :=
          mul_le_mul_of_nonneg_right (hbound _ hz.le) (zpow_pos hpos _).le
        _ = (C / sourceTimeWeight H b) *
              (sourceTimeWeight H b * Real.exp (level z.1) * H z.1 ^ l) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hTle _ hz.le)
            (Real.exp_pos _).le) (zpow_pos hpos _).le) (div_nonneg hC hT.le)
    have hweight : 0 ≤ backwardWaveWeight h δ γ A t l z.1 :=
      mul_nonneg (mul_nonneg (hT.le.trans (hTle _ hz.le)) (Real.exp_pos _).le)
        (zpow_pos hpos _).le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _)
      (pow_nonneg (hfreq₀ _) _)), Real.norm_of_nonneg (mul_nonneg hweight (pow_nonneg (hfreq₀ _) _))]
    calc
      _ ≤ (((C / sourceTimeWeight H b) * backwardWaveWeight h δ γ A t l z.1) *
          freq z.2 ^ n) * ‖u z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale (pow_nonneg (hfreq₀ _) _))
          (norm_nonneg _)
      _ = _ := by ring

private theorem memLp_backward_order_of_terminal
    {freq : X → ℝ} (hh : 0 < h) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 < freq x)
    {n k : ℕ} (hnk : n + k = 4) {u : ℝ × X → E} (hu : Measurable u)
    (hw : MemLp (fun z ↦ (backwardWaveWeight h δ γ A t 0 z.1 *
      (d4 (H z.1) (freq z.2) * (freq z.2 ^ k)⁻¹)) • u z) 2 ((μ b).prod ν)) :
    MemLp (fun z ↦ (backwardWaveWeight h δ γ A t 20 z.1 * freq z.2 ^ n) • u z)
      2 ((μ b).prod ν) := by
  have hscale : Measurable H := continuous_terminal_scale.measurable
  have htime : Measurable (sourceTimeWeight H) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hscale.inv)
  have hlevel : Measurable (fun a ↦ Real.exp (level a)) :=
    Real.continuous_exp.measurable.comp (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous.measurable
  apply hw.of_le
  · have hweight : Measurable (backwardWaveWeight h δ γ A t 20) := by
      change Measurable (fun a ↦ sourceTimeWeight H a * Real.exp (level a) * H a ^ (20 : ℕ))
      exact (htime.mul hlevel).mul (hscale.pow_const 20)
    exact (((hweight.comp measurable_fst).mul ((hfreq.comp measurable_snd).pow_const n)).smul
      hu).aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ ?_
    have hH := terminal_scale_pos (δ := δ) hh z.1
    have hx := hfreq₀ z.2
    have hpoly : H z.1 ^ 20 * freq z.2 ^ n ≤
        d4 (H z.1) (freq z.2) * (freq z.2 ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx _), mul_assoc, ← pow_add, hnk, d4,
        mul_pow, ← pow_mul]
      exact le_add_of_nonneg_left zero_le_one
    rw [norm_smul, norm_smul, backwardWaveWeight, backwardWaveWeight, zpow_zero, mul_one,
      show (20 : ℤ) = (20 : ℕ) by rfl, zpow_natCast, mul_assoc,
      norm_mul (sourceTimeWeight H z.1 * Real.exp (level z.1)) (H z.1 ^ 20 * freq z.2 ^ n),
      norm_mul (sourceTimeWeight H z.1 * Real.exp (level z.1))
        (d4 (H z.1) (freq z.2) * (freq z.2 ^ k)⁻¹), Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH.le _) (pow_nonneg hx.le _)),
      Real.norm_of_nonneg (by unfold d4; positivity : 0 ≤
        d4 (H z.1) (freq z.2) * (freq z.2 ^ k)⁻¹)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (norm_nonneg _))
      (norm_nonneg _)

/-- The two weighted bounds of the terminal estimate give `z ∈ D₄` and
`∂ₐz ∈ D₃`. Here `v` is the Fourier representative of the time derivative
appearing in that estimate. -/
theorem scalar_terminal_tail_decay
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (H b)⁻¹)
    {freq : X → ℝ} (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 < freq x)
    {u v : ℝ × X → E} (hu : Measurable u) (hv : Measurable v)
    (hzu : MemLp (fun z ↦ (backwardWaveWeight h δ γ A t 0 z.1 * d4 (H z.1) (freq z.2)) • u z)
      2 ((μ b).prod ν))
    (hzv : MemLp (fun z ↦ (backwardWaveWeight h δ γ A t 0 z.1 *
      (d4 (H z.1) (freq z.2) * (freq z.2)⁻¹)) • v z) 2 ((μ b).prod ν)) :
    scalarTailDecay H freq 4 b ν u ∧ scalarTailDecay H freq 3 b ν v := by
  have hu₄ := memLp_backward_order_of_terminal hh ht hA hfreq hfreq₀
    (n := 4) (k := 0) rfl hu (by simpa only [pow_zero, inv_one, mul_one] using hzu)
  have hv₃ := memLp_backward_order_of_terminal hh ht hA hfreq hfreq₀
    (n := 3) (k := 1) rfl hv (by simpa only [pow_one] using hzv)
  exact ⟨scalar_tail_decay_of_backward_wave_weight hh hδ ht hA hb hfreq
    (fun x ↦ (hfreq₀ x).le) hu hu₄, scalar_tail_decay_of_backward_wave_weight hh hδ ht hA hb
    hfreq (fun x ↦ (hfreq₀ x).le) hv hv₃⟩

private theorem pow_le_scaled_pow_of_inv_pow_le {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    {r n j : ℕ} (hcut : (s ^ r)⁻¹ ≤ x) (hnj : n ≤ j) :
    x ^ n ≤ s ^ (r * (j - n)) * x ^ j := by
  have hprod : 1 ≤ s ^ r * x := by
    have hm := mul_le_mul_of_nonneg_left hcut (pow_nonneg hs.le r)
    rwa [mul_inv_cancel₀ (pow_ne_zero r hs.ne')] at hm
  have hpow : 1 ≤ s ^ (r * (j - n)) * x ^ (j - n) := by
    rw [pow_mul, ← mul_pow]
    exact one_le_pow₀ hprod
  calc
    x ^ n ≤ x ^ n * (s ^ (r * (j - n)) * x ^ (j - n)) :=
      le_mul_of_one_le_right (pow_nonneg hx _) hpow
    _ = s ^ (r * (j - n)) * x ^ j := by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hnj]

/-- A spatial Fourier cutoff at `s⁻ʳ` gains the factor `s^(r*(j-n))`
when an order-`j` spatial estimate is used at order `n`. -/
theorem memLp_frequency_tail_slice
    {s : ℝ} (hs : 0 < s) {freq : X → ℝ} (hfreq : Measurable freq)
    (hfreq₀ : ∀ x, 0 ≤ freq x) {r n j : ℕ} (hnj : n ≤ j)
    {u : X → E} (hu : Measurable u)
    (hj : MemLp (fun x ↦ freq x ^ j • u x) 2 ν) :
    let w := fun x ↦ freq x ^ n • {x | (s ^ r)⁻¹ ≤ freq x}.indicator u x
    MemLp w 2 ν ∧ lpNorm w 2 ν ≤ s ^ (r * (j - n)) * lpNorm (fun x ↦ freq x ^ j • u x) 2 ν := by
  intro w
  let K := s ^ (r * (j - n))
  have hK : 0 ≤ K := pow_nonneg hs.le _
  have hw : AEStronglyMeasurable w ν :=
    ((hfreq.pow_const n).smul (hu.indicator (measurableSet_le measurable_const hfreq))).aestronglyMeasurable
  have hbound (x : X) : ‖w x‖ ≤ ‖K • (freq x ^ j • u x)‖ := by
    by_cases hx : (s ^ r)⁻¹ ≤ freq x
    · have hmem : x ∈ {x | (s ^ r)⁻¹ ≤ freq x} := hx
      dsimp only [w]
      rw [indicator_of_mem hmem, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hK,
        Real.norm_of_nonneg (pow_nonneg (hfreq₀ x) _),
        Real.norm_of_nonneg (pow_nonneg (hfreq₀ x) _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_scaled_pow_of_inv_pow_le hs (hfreq₀ x) hx hnj)
        (norm_nonneg _)
    · have hmem : x ∉ {x | (s ^ r)⁻¹ ≤ freq x} := hx
      dsimp only [w]
      rw [indicator_of_notMem hmem, smul_zero, norm_zero]
      exact norm_nonneg _
  have hmajor := hj.const_smul K
  refine ⟨hmajor.of_le hw (Eventually.of_forall hbound), ?_⟩
  change lpNorm w 2 ν ≤ K * lpNorm (fun x ↦ freq x ^ j • u x) 2 ν
  calc
    _ ≤ lpNorm (K • fun x ↦ freq x ^ j • u x) 2 ν := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top
        (eLpNorm_mono_ae hw (Eventually.of_forall hbound))
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hK]


variable [SFinite ν]

omit [NormedSpace ℝ E] in
private theorem measurable_terminal_slice_norm {u : ℝ × X → E}
    (hu : Measurable u) :
    Measurable (fun a ↦ lpNorm (fun x ↦ u (a, x)) 2 ν) := by
  have hs (a : ℝ) : AEStronglyMeasurable (fun x ↦ u (a, x)) ν :=
    (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  unfold lpNorm
  simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hs _)]
  have hi : Measurable (fun z : ℝ × X ↦ ‖u z‖ₑ ^ (2 : ℝ≥0∞).toReal) :=
    ENNReal.continuous_rpow_const.measurable.comp hu.eNorm
  exact (ENNReal.continuous_rpow_const.measurable.comp hi.lintegral_prod_right').ennreal_toReal

/-- At either frequency cutoff, the spatial derivative bound at the explicit
order `j = 2*n + ⌈m+1⌉₊ + 2` controls the order-`n` slice weighted by
`H⁻ᵐ`. The remaining power `H` is integrable and square-integrable in time.
The derivative hypothesis is the crude Fourier Sobolev bound used for both
the spatially cut off residual and the coefficients in the nonlinear estimate. -/
theorem scalar_frequency_tail_memLp_and_integrable
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hb : 0 ≤ b)
    {freq : X → ℝ} (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 ≤ freq x)
    {u : ℝ × X → E} (hu : Measurable u)
    {r : ℕ} (hr : r = 2 ∨ r = 4) (n : ℕ) (m : ℝ) (C : ℝ) (hC : 0 ≤ C) :
    let j := 2 * n + ⌈m + 1⌉₊ + 2
    let w := fun z : ℝ × X ↦ (H z.1 ^ (-m) * freq z.2 ^ n) • scalarFrequencyTail H freq r u z
    let Y := fun a ↦ lpNorm (fun x ↦ w (a, x)) 2 ν
    (∀ᵐ a ∂μ b, MemLp (fun x ↦ freq x ^ j • u (a, x)) 2 ν ∧
      lpNorm (fun x ↦ freq x ^ j • u (a, x)) 2 ν ≤ C * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ᵐ a ∂μ b, Y a ≤ C * H a) ∧ MemLp Y 2 (μ b) ∧ Integrable Y (μ b) ∧
      MemLp w 2 ((μ b).prod ν) ∧ Integrable (fun z ↦ ‖w z‖ ^ 2) ((μ b).prod ν) := by
  intro j w Y hderiv
  have hm : Continuous (fun a ↦ H a ^ (-m)) :=
    continuous_terminal_scale.rpow_const (fun a ↦ Or.inl (terminal_scale_pos hh a).ne')
  have hfreq' : Measurable (fun z : ℝ × X ↦ freq z.2) := hfreq.comp measurable_snd
  have hscale : Measurable H := continuous_terminal_scale.measurable
  have hproj : Measurable (scalarFrequencyTail H freq r u) :=
    hu.indicator (measurableSet_le ((hscale.comp measurable_fst).pow_const r).inv hfreq')
  have hw : Measurable w := ((hm.measurable.comp measurable_fst).mul (hfreq'.pow_const n)).smul hproj
  have hY : Measurable Y := measurable_terminal_slice_norm hw
  obtain ⟨hnj, horders⟩ := tail_order_bounds n (m + 1)
  have hlate : ∀ᵐ a ∂μ b, a ∈ Ioi b := ae_restrict_mem measurableSet_Ioi
  have hslice : ∀ᵐ a ∂μ b, MemLp (fun x ↦ w (a, x)) 2 ν ∧ Y a ≤ C * H a := by
    filter_upwards [hderiv, hlate] with a ha hab
    have hH := terminal_scale_pos (δ := δ) hh a
    have hHone : H a ≤ 1 := by
      have he : Real.exp (-δ * a) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hδ.le (hb.trans hab.le)))
      exact (mul_le_of_le_one_right hh.le he).trans hh₁
    obtain ⟨hmem, hnorm⟩ := memLp_frequency_tail_slice (r := r) hH hfreq hfreq₀
      hnj.le (hu.comp (measurable_const.prodMk measurable_id)) ha.1
    let v := fun x ↦ freq x ^ n • {x | (H a ^ r)⁻¹ ≤ freq x}.indicator (fun x ↦ u (a, x)) x
    have hEq : (fun x ↦ w (a, x)) = H a ^ (-m) • v := by
      funext x
      have hprojEq : scalarFrequencyTail H freq r u (a, x) =
          {x | (H a ^ r)⁻¹ ≤ freq x}.indicator (fun x ↦ u (a, x)) x := by
        by_cases hx : (H a ^ r)⁻¹ ≤ freq x
        · rw [scalarFrequencyTail,
            indicator_of_mem (show (a, x) ∈ {z | (H z.1 ^ r)⁻¹ ≤ freq z.2} from hx),
            indicator_of_mem (show x ∈ {x | (H a ^ r)⁻¹ ≤ freq x} from hx)]
        · rw [scalarFrequencyTail,
            indicator_of_notMem (show (a, x) ∉ {z | (H z.1 ^ r)⁻¹ ≤ freq z.2} from hx),
            indicator_of_notMem (show x ∉ {x | (H a ^ r)⁻¹ ≤ freq x} from hx)]
      dsimp only [w, v, Pi.smul_apply]
      rw [mul_smul, hprojEq]
    refine ⟨by rw [hEq]; exact hmem.const_smul _, ?_⟩
    have hgain : H a ^ (r * (j - n)) * H a ^ (-2 - (j : ℝ) / 2) ≤ H a ^ (m + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hH, Nat.cast_mul, Nat.cast_sub hnj.le]
      rw [show (r : ℝ) * ((j : ℝ) - n) + (-2 - (j : ℝ) / 2) =
        (r : ℝ) * ((j : ℝ) - n) - 2 - (j : ℝ) / 2 by ring]
      rcases hr with rfl | rfl
      · exact (horders hH hHone).2
      · exact (horders hH hHone).1
    change lpNorm (fun x ↦ w (a, x)) 2 ν ≤ _
    rw [hEq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.rpow_nonneg hH.le _)]
    calc
      _ ≤ H a ^ (-m) * (H a ^ (r * (j - n)) *
          (C * H a ^ (-2 - (j : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (hnorm.trans
          (mul_le_mul_of_nonneg_left ha.2 (pow_nonneg hH.le _))) (Real.rpow_nonneg hH.le _)
      _ = C * (H a ^ (-m) * (H a ^ (r * (j - n)) * H a ^ (-2 - (j : ℝ) / 2))) := by ring
      _ ≤ C * (H a ^ (-m) * H a ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain (Real.rpow_nonneg hH.le _)) hC
      _ = C * H a := by rw [← Real.rpow_add hH, neg_add_cancel_left, Real.rpow_one]
  have hYbound : ∀ᵐ a ∂μ b, ‖Y a‖ ≤ (C * h) * Real.exp (-δ * a) := by
    filter_upwards [hslice] with a ha
    rw [Real.norm_of_nonneg lpNorm_nonneg, mul_assoc]
    exact ha.2
  have hY₂ := (memLp_two_and_lpNorm_le_of_exponential_tail hδ hY.aestronglyMeasurable hYbound).1
  have hY₁ : Integrable Y (μ b) :=
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) b).const_mul (C * h)).mono'
      hY.aestronglyMeasurable hYbound
  have hw₂ := (memLp_prod_two_and_lpNorm_eq_of_slice hw (hslice.mono fun _ ha ↦ ha.1) hY₂).1
  exact ⟨hslice.mono (fun _ ha ↦ ha.2), hY₂, hY₁, hw₂,
    (memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).1 hw₂⟩

/-- The residual and each coefficient with the all-order crude derivative bounds belong to every
`Dₙ` (`𝒮ₙ` in the paper) when restricted to either paper cutoff. Each application uses just the
single order selected for its desired weight. -/
theorem scalar_frequency_tail_decay
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hb : 0 ≤ b)
    {freq : X → ℝ} (hfreq : Measurable freq) (hfreq₀ : ∀ x, 0 ≤ freq x)
    {u : ℝ × X → E} (hu : Measurable u)
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hderiv : ∀ j : ℕ, ∀ᵐ a ∂μ b, MemLp (fun x ↦ freq x ^ j • u (a, x)) 2 ν ∧
      lpNorm (fun x ↦ freq x ^ j • u (a, x)) 2 ν ≤ C j * H a ^ (-2 - (j : ℝ) / 2))
    {r : ℕ} (hr : r = 2 ∨ r = 4) (n : ℕ) :
    scalarTailDecay H freq n b ν (scalarFrequencyTail H freq r u) := by
  intro m _
  let j := 2 * n + ⌈m + 1⌉₊ + 2
  exact (scalar_frequency_tail_memLp_and_integrable hh hh₁ hδ hb hfreq hfreq₀ hu hr n m
    (C j) (hC j) (hderiv j)).2.2.2.1

omit [SFinite ν] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The weighted square norm of a member of `Dₙ` is integrable for each
positive inverse power of the scale. -/
theorem scalarTailDecay.integrable_sq_norm
    {S : ℝ → ℝ} {freq : X → ℝ} {n : ℕ} {u : ℝ × X → E}
    (hu : scalarTailDecay S freq n b ν u) {m : ℝ} (hm : 0 < m) :
    Integrable (fun z ↦ ‖(S z.1 ^ (-m) * freq z.2 ^ n) • u z‖ ^ 2) ((μ b).prod ν) :=
  (memLp_two_iff_integrable_sq_norm (hu m hm).aestronglyMeasurable).1 (hu m hm)

omit [SFinite ν] in
/-- A bounded measurable multiplier supported at or above the cutoff
preserves the decay obtained for the corresponding sharp projection.
This applies to the residual multiplier `1 - pₛ` at the fourth-power cutoff. -/
theorem scalar_tail_decay_smul_of_eq_zero_below_cutoff
    {S : ℝ → ℝ} (hS : Continuous S) (hS₀ : ∀ a, 0 < S a)
    {freq : X → ℝ} (hfreq : Measurable freq) {r n : ℕ} {u : ℝ × X → E}
    (hu : Measurable u) {p : ℝ × X → ℝ} (hp : Measurable p) {B : ℝ}
    (hB : ∀ z, ‖p z‖ ≤ B) (hsupp : ∀ z, freq z.2 < (S z.1 ^ r)⁻¹ → p z = 0)
    (htail : scalarTailDecay S freq n b ν (scalarFrequencyTail S freq r u)) :
    scalarTailDecay S freq n b ν (fun z ↦ p z • u z) := by
  intro m hm
  have hcont : Continuous (fun a ↦ S a ^ (-m)) :=
    hS.rpow_const fun a ↦ Or.inl (hS₀ a).ne'
  have hmeas : Measurable (fun z : ℝ × X ↦ S z.1 ^ (-m) * freq z.2 ^ n) :=
    (hcont.measurable.comp measurable_fst).mul ((hfreq.comp measurable_snd).pow_const n)
  apply (htail m hm).of_le_mul (c := B) (hmeas.smul (hp.smul hu)).aestronglyMeasurable
  refine Eventually.of_forall fun z ↦ ?_
  change ‖(S z.1 ^ (-m) * freq z.2 ^ n) • (p z • u z)‖ ≤
    B * ‖(S z.1 ^ (-m) * freq z.2 ^ n) • scalarFrequencyTail S freq r u z‖
  by_cases hz : (S z.1 ^ r)⁻¹ ≤ freq z.2
  · have hz' : z ∈ {z | (S z.1 ^ r)⁻¹ ≤ freq z.2} := hz
    rw [scalarFrequencyTail, indicator_of_mem hz', smul_comm (S z.1 ^ (-m) * freq z.2 ^ n),
      norm_smul]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  · have hz' : z ∉ {z | (S z.1 ^ r)⁻¹ ≤ freq z.2} := hz
    rw [hsupp z (lt_of_not_ge hz), zero_smul, smul_zero, norm_zero, scalarFrequencyTail,
      indicator_of_notMem hz', smul_zero, norm_zero, mul_zero]

end NLW
