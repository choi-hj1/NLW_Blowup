module

public import NLW.Scalar.TerminalTail
public import NLW.Scalar.TailTime

import NLW.Scalar.SliceMeasurable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! # Terminal decay under spatial products

Joint square integrability passes to the time profile of spatial norms and back by Fubini. This puts
the high-frequency convolution estimate in the `scalarTailDecay` class used in Section 9.4.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

section Slices

variable {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X]
  {μ : Measure T} {ν : Measure X} [SFinite ν]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [SFinite ν] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem lpNorm_two_sq_eq_integral {g : X → E} (hg : AEStronglyMeasurable g ν) :
    lpNorm g 2 ν ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have hnorm : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg ‖g x‖
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hg]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm]
  norm_num

/-- A jointly measurable function is in joint `L²` exactly when almost all slices
are in spatial `L²` and their real-valued norms are in time `L²`. -/
theorem memLp_two_prod_iff_slice {f : T × X → E} (hf : Measurable f) :
    MemLp f 2 (μ.prod ν) ↔
      (∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) 2 ν) ∧
        MemLp (fun t => lpNorm (fun x => f (t, x)) 2 ν) 2 μ := by
  have hs (t : T) : Measurable (fun x => f (t, x)) := hf.comp measurable_prodMk_left
  have hsq : Measurable (fun z => ‖f z‖ ^ 2) := hf.norm.pow_const 2
  have hnorm (t : T) :
      ‖lpNorm (fun x => f (t, x)) 2 ν‖ ^ 2 = ∫ x, ‖‖f (t, x)‖ ^ 2‖ ∂ν := by
    rw [Real.norm_of_nonneg lpNorm_nonneg, lpNorm_two_sq_eq_integral (hs t).aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
  have hmeas : Measurable (fun t => lpNorm (fun x => f (t, x)) 2 ν) := by
    have hi : Measurable (fun t => ∫ x, ‖‖f (t, x)‖ ^ 2‖ ∂ν) :=
      hsq.norm.stronglyMeasurable.integral_prod_right'.measurable
    convert Real.continuous_sqrt.measurable.comp hi using 1
    funext t
    change _ = Real.sqrt (∫ x, ‖‖f (t, x)‖ ^ 2‖ ∂ν)
    rw [← hnorm, Real.norm_of_nonneg lpNorm_nonneg, Real.sqrt_sq lpNorm_nonneg]
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,
    integrable_prod_iff hsq.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  simp_rw [memLp_two_iff_integrable_sq_norm (hs _).aestronglyMeasurable, hnorm]

variable [NormedSpace ℝ E]

/-- A positive measurable time weight factors out of the spatial norm in
the joint `L²` criterion. Slice finiteness is recorded explicitly. -/
theorem memLp_two_prod_smul_iff_slice {f : T × X → E} (hf : Measurable f)
    {w : T → ℝ} (hw : Measurable w) (hwpos : ∀ᵐ t ∂μ, 0 < w t) :
    MemLp (fun z => w z.1 • f z) 2 (μ.prod ν) ↔
      (∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) 2 ν) ∧
        MemLp (fun t => w t * lpNorm (fun x => f (t, x)) 2 ν) 2 μ := by
  have hweighted : Measurable (fun z : T × X => w z.1 • f z) :=
    (hw.comp measurable_fst).smul hf
  rw [memLp_two_prod_iff_slice hweighted]
  have hslice :
      (∀ᵐ t ∂μ, MemLp (fun x => w t • f (t, x)) 2 ν) ↔
        ∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) 2 ν := by
    constructor
    · intro h
      filter_upwards [hwpos, h] with t ht hs
      have hinv := hs.const_smul (w t)⁻¹
      change MemLp (fun x => (w t)⁻¹ • (w t • f (t, x))) 2 ν at hinv
      simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hinv
    · exact fun h => h.mono fun t ht => ht.const_smul (w t)
  have hnorm : (fun t => lpNorm (fun x => w t • f (t, x)) 2 ν) =ᵐ[μ]
      (fun t => w t * lpNorm (fun x => f (t, x)) 2 ν) := by
    filter_upwards [hwpos] with t ht
    change lpNorm (w t • (fun x => f (t, x))) 2 ν = _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht.le]
  rw [hslice, memLp_congr_ae hnorm]

end Slices

local notation "timeMeasure" => (fun a : ℝ => volume.restrict (Ioi a))

private theorem measurable_rpow_real (r : ℝ) : Measurable (fun x : ℝ => x ^ r) := by
  have h : ContinuousOn (fun x : ℝ => x ^ r) ({0} : Set ℝ)ᶜ :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl hx)
  exact h.measurable_of_countable_compl (by simpa only [compl_compl] using countable_singleton 0)

private theorem measurable_bracket_tail_weight {H : ℝ → ℝ} (hH : Measurable H)
    (r k : ℕ) :
    Measurable (fun z : ℝ × Space => bracketTailWeight (H z.1 ^ (-(r : ℝ))) k z.2) := by
  have hf : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hc : Measurable (fun z : ℝ × Space => H z.1 ^ (-(r : ℝ))) :=
    ((measurable_rpow_real (-(r : ℝ))).comp hH).comp measurable_fst
  exact (hf.pow_const k).ite (measurableSet_le hc hf) measurable_const

private theorem weighted_scalar_frequency_tail_eq {H : ℝ → ℝ} (r k : ℕ)
    (u : ℝ × Space → ℂ) (z : ℝ × Space) :
    japaneseBracket z.2 ^ k • scalarFrequencyTail H japaneseBracket r u z =
      bracketTailWeight (H z.1 ^ (-(r : ℝ))) k z.2 • u z := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]
  by_cases hz : (H z.1 ^ r)⁻¹ ≤ japaneseBracket z.2
  · rw [scalarFrequencyTail, indicator_of_mem
      (show z ∈ {y : ℝ × Space | (H y.1 ^ r)⁻¹ ≤ japaneseBracket y.2} from hz),
      bracketTailWeight, ite_eq_left hz]
  · rw [scalarFrequencyTail, indicator_of_notMem
      (show z ∉ {y : ℝ × Space | (H y.1 ^ r)⁻¹ ≤ japaneseBracket y.2} from hz),
      bracketTailWeight, ite_eq_right hz, smul_zero, zero_smul]

/-- The joint terminal decay of a sharp frequency tail is equivalent to spatial
square integrability almost everywhere and time square integrability of the
spatial tail norm against every inverse power of the scale. -/
theorem scalar_tail_decay_frequency_tail_iff_slice {H : ℝ → ℝ} (hH : Measurable H)
    {a : ℝ} (hpos : ∀ᵐ t ∂timeMeasure a, 0 < H t) (r k : ℕ)
    {u : ℝ × Space → ℂ} (hu : Measurable u) :
    scalarTailDecay H japaneseBracket k a volume (scalarFrequencyTail H japaneseBracket r u) ↔
      (∀ᵐ t ∂timeMeasure a, MemLp
        (fun x => bracketTailWeight (H t ^ (-(r : ℝ))) k x • u (t, x)) 2 volume) ∧
      ∀ m : ℝ, 0 < m → MemLp (fun t => H t ^ (-m) *
        lpNorm (fun x => bracketTailWeight (H t ^ (-(r : ℝ))) k x • u (t, x)) 2 volume)
        2 (timeMeasure a) := by
  have heq (m : ℝ) :
      MemLp (fun z => (H z.1 ^ (-m) * japaneseBracket z.2 ^ k) •
        scalarFrequencyTail H japaneseBracket r u z) 2 ((timeMeasure a).prod volume) ↔
      (∀ᵐ t ∂timeMeasure a, MemLp
        (fun x => bracketTailWeight (H t ^ (-(r : ℝ))) k x • u (t, x)) 2 volume) ∧
      MemLp (fun t => H t ^ (-m) *
        lpNorm (fun x => bracketTailWeight (H t ^ (-(r : ℝ))) k x • u (t, x)) 2 volume)
        2 (timeMeasure a) := by
    simp_rw [mul_smul, weighted_scalar_frequency_tail_eq]
    exact memLp_two_prod_smul_iff_slice ((measurable_bracket_tail_weight hH r k).smul hu)
      ((measurable_rpow_real (-m)).comp hH) (hpos.mono fun _ ht => Real.rpow_pos_of_pos ht _)
  constructor
  · intro h
    exact ⟨((heq 1).mp (h 1 one_pos)).1, fun m hm => ((heq m).mp (h m hm)).2⟩
  · rintro ⟨hs, ht⟩ m hm
    exact (heq m).mpr ⟨hs, ht m hm⟩


/-- For a finite convolution, the fourth-power terminal tail inherits the
decay of the second-power input tails. The Fourier masses may grow by fixed
inverse powers of the scale. Spatial integrability of the inputs is required
almost everywhere so that the real-valued spatial norms describe those masses. -/
theorem scalar_tail_decay_frequency_tail_foldl_complexConvolution
    {H : ℝ → ℝ} (hH : Measurable H) {a : ℝ} (k n : ℕ)
    (f : Fin (n + 1) → ℝ → Space → ℂ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hscale : ∀ᵐ t ∂timeMeasure a, 0 < H t ∧ (↑(n + 1) : ℝ) * H t ^ 2 ≤ 1)
    (hint : ∀ᵐ t ∂timeMeasure a, ∀ i, Integrable (f i t))
    {d : Fin (n + 1) → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hmass : ∀ i, MemLp (fun t => H t ^ d i * lpNorm (f i t) 1 volume) ∞ (timeMeasure a))
    (htail : ∀ i, scalarTailDecay H japaneseBracket k a volume
      (scalarFrequencyTail H japaneseBracket 2 (Function.uncurry (f i)))) :
    let F : ℝ × Space → ℂ := fun z =>
      (List.ofFn (fun i : Fin n => f i.succ z.1)).foldl complexConvolution (f 0 z.1) z.2
    scalarTailDecay H japaneseBracket k a volume (scalarFrequencyTail H japaneseBracket 4 F) := by
  intro F
  have hp := hscale.mono fun _ ht => ht.1
  have hin (i : Fin (n + 1)) :=
    (scalar_tail_decay_frequency_tail_iff_slice hH hp 2 k (hf i)).mp (htail i)
  have hinput : ∀ᵐ t ∂timeMeasure a, ∀ i, Integrable (f i t) ∧
      MemLp (fun x => bracketTailWeight (H t ^ (-2 : ℝ)) k x • f i t x) 2 volume := by
    have hs := ae_all_iff.mpr fun i => (hin i).1
    filter_upwards [hint, hs] with t ht hst i
    exact ⟨ht i, hst i⟩
  have hF : Measurable F := by
    simpa only [F, List.ofFn_eq_map] using
      (measurable_foldl_complexConvolution (List.finRange n) (hf 0)
        (g := fun i : Fin n => f i.succ) (fun i _ => hf i.succ))
  apply (scalar_tail_decay_frequency_tail_iff_slice hH hp 4 k hF).mpr
  constructor
  · filter_upwards [hscale, hinput] with t ht hi
    exact (tail_weighted_spatial_product_fin ht.1 k n (fun i => f i t) ht.2 hi).2.2.1
  · intro m hm
    have hY := tail_weighted_spatial_product_memLp_time_all_weights hH k n f hf hscale hinput
      le_rfl hd hmass (fun i => (hin i).2) m hm
    simpa only [F, Nat.cast_ofNat, neg_zero, Real.rpow_zero, one_mul] using hY

/-- Multiplication by a fixed inverse power of a positive scale preserves
terminal decay by using the input estimate at the increased time weight. -/
theorem scalarTailDecay.smul_inverse_scale {H : ℝ → ℝ} {a : ℝ} {k : ℕ}
    {u : ℝ × Space → ℂ} (hu : scalarTailDecay H japaneseBracket k a volume u)
    (hpos : ∀ t, 0 < H t) {c : ℝ} (hc : 0 ≤ c) :
    scalarTailDecay H japaneseBracket k a volume (fun z => H z.1 ^ (-c) • u z) := by
  intro m hm
  apply (hu (m + c) (add_pos_of_pos_of_nonneg hm hc)).ae_eq
  refine Eventually.of_forall fun z => ?_
  change (H z.1 ^ (-(m + c)) * japaneseBracket z.2 ^ k) • u z =
    (H z.1 ^ (-m) * japaneseBracket z.2 ^ k) • (H z.1 ^ (-c) • u z)
  rw [neg_add, Real.rpow_add (hpos z.1), smul_smul]
  congr 1
  ac_rfl

/-- At the exponential scale of Section 9.4, smallness at the start of the time half-line gives the
frequency separation for the entire half-line. A bounded multiplier supported at the fourth-power
cutoff preserves terminal decay, also after multiplication by the nonlinear prefactor `H⁻²`. -/
theorem scalar_tail_decay_sourceScheduleScale_supported_foldl_complexConvolution
    {h δ a : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (k n : ℕ)
    (hsmall : (↑(n + 1) : ℝ) * sourceScheduleScale h δ a ^ 2 ≤ 1)
    (f : Fin (n + 1) → ℝ → Space → ℂ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hint : ∀ᵐ t ∂timeMeasure a, ∀ i, Integrable (f i t))
    {d : Fin (n + 1) → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hmass : ∀ i, MemLp
      (fun t => sourceScheduleScale h δ t ^ d i * lpNorm (f i t) 1 volume) ∞ (timeMeasure a))
    (htail : ∀ i, scalarTailDecay (sourceScheduleScale h δ) japaneseBracket k a volume
      (scalarFrequencyTail (sourceScheduleScale h δ) japaneseBracket 2 (Function.uncurry (f i))))
    {p : ℝ × Space → ℝ} (hp : Measurable p) {B : ℝ} (hB : ∀ z, ‖p z‖ ≤ B)
    (hsupp : ∀ z, japaneseBracket z.2 < (sourceScheduleScale h δ z.1 ^ 4)⁻¹ → p z = 0) :
    let H := sourceScheduleScale h δ
    let F : ℝ × Space → ℂ := fun z =>
      (List.ofFn (fun i : Fin n => f i.succ z.1)).foldl complexConvolution (f 0 z.1) z.2
    scalarTailDecay H japaneseBracket k a volume (fun z => H z.1 ^ (-2 : ℝ) • (p z • F z)) := by
  intro H F
  have hH : Continuous H := by
    unfold H sourceScheduleScale
    fun_prop
  have hpos (t : ℝ) : 0 < H t := mul_pos hh (Real.exp_pos _)
  have hscale : ∀ᵐ t ∂timeMeasure a, 0 < H t ∧ (↑(n + 1) : ℝ) * H t ^ 2 ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := a))]
      with t ht
    have hle : H t ≤ H a :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt ht) (neg_nonpos.mpr hδ))) hh.le
    exact ⟨hpos t, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos t).le hle 2)
      (Nat.cast_nonneg _)).trans hsmall⟩
  have hF : Measurable F := by
    simpa only [F, List.ofFn_eq_map] using
      (measurable_foldl_complexConvolution (List.finRange n) (hf 0)
        (g := fun i : Fin n => f i.succ) (fun i _ => hf i.succ))
  have hdecay := scalar_tail_decay_frequency_tail_foldl_complexConvolution
    hH.measurable k n f hf hscale hint hd hmass htail
  exact (scalar_tail_decay_smul_of_eq_zero_below_cutoff hH hpos
    lipschitzWith_japaneseBracket.continuous.measurable hF hp hB hsupp hdecay).smul_inverse_scale
    hpos (by norm_num)

end NLW
