module

public import NLW.Scalar.WeylBound
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sequences escaping bounded spatial frequencies

The Japanese bracket weights only the spatial Fourier coordinate. All norms
are taken over time and frequency together.
-/

public section

namespace NLW

open Filter MeasureTheory
open scoped ENNReal Topology

variable {T : Type*} [MeasurableSpace T] {μ : Measure (T × Space)}

/-- The inhomogeneous Sobolev weight of order `s` in spatial Fourier coordinates. -/
@[expose] noncomputable def spatialFourierWeight (s : ℝ)
    (u : T × Space → ℂ) (p : T × Space) : ℂ :=
  japaneseBracket p.2 ^ s • u p

omit [MeasurableSpace T] in
/-- The order-zero spatial weight is the identity. -/
@[simp] theorem spatialFourierWeight_zero (u : T × Space → ℂ) :
    spatialFourierWeight 0 u = u := by
  funext p
  rw [spatialFourierWeight, Real.rpow_zero, one_smul]

/-- A sequence is free of bounded frequencies when it is bounded in joint `L²`
and its restriction to each fixed spatial bracket sublevel set tends to zero. -/
@[expose] def free_of_bounded_frequencies (μ : Measure (T × Space))
    (u : ℕ → T × Space → ℂ) : Prop :=
  (∀ n, MemLp (u n) 2 μ) ∧
  (∃ B : ℝ, ∀ n, lpNorm (u n) 2 μ ≤ B) ∧
  ∀ R : ℝ, Tendsto (fun n ↦ lpNorm ({p : T × Space | japaneseBracket p.2 ≤ R}.indicator (u n))
    2 μ) atTop (𝓝 0)

private theorem measurableSet_bracket_le (R : ℝ) :
    MeasurableSet {p : T × Space | japaneseBracket p.2 ≤ R} :=
  measurableSet_le (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)
    measurable_const

omit [MeasurableSpace T] in
private theorem norm_spatialFourierWeight (s : ℝ) (u : T × Space → ℂ) (p : T × Space) :
    ‖spatialFourierWeight s u p‖ = japaneseBracket p.2 ^ s * ‖u p‖ := by
  rw [spatialFourierWeight, norm_smul, Real.norm_of_nonneg
    (Real.rpow_nonneg (japaneseBracket_pos p.2).le s)]

private theorem memLp_and_lpNorm_le_of_bound {v w : T × Space → ℂ} {C : ℝ}
    (hv : AEStronglyMeasurable v μ) (hw : MemLp w 2 μ) (hC : 0 ≤ C)
    (h : ∀ p, ‖v p‖ ≤ C * ‖w p‖) :
    MemLp v 2 μ ∧ lpNorm v 2 μ ≤ C * lpNorm w 2 μ := by
  have hsmul (p : T × Space) : ‖(C • w) p‖ = C * ‖w p‖ := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
  have hdom : ∀ p, ‖v p‖ ≤ ‖(C • w) p‖ := fun p ↦ (h p).trans_eq (hsmul p).symm
  have hf := hw.const_smul C
  refine ⟨hf.mono hv (.of_forall hdom), ?_⟩
  have hle := ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono hv hdom (p := 2))
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hle
  exact hle

/-- A nonpositive spatial Sobolev weight is a contraction on joint `L²`. -/
theorem memLp_spatialFourierWeight_of_nonpos {s : ℝ} {u : T × Space → ℂ}
    (hs : s ≤ 0) (hu : MemLp u 2 μ) :
    MemLp (spatialFourierWeight s u) 2 μ ∧
      lpNorm (spatialFourierWeight s u) 2 μ ≤ lpNorm u 2 μ := by
  have hm : AEStronglyMeasurable (spatialFourierWeight s u) μ :=
    ((continuous_japaneseBracket_rpow s).measurable.comp measurable_snd).aestronglyMeasurable.smul
      hu.aestronglyMeasurable
  have h := memLp_and_lpNorm_le_of_bound hm hu zero_le_one fun p ↦ by
    rw [norm_spatialFourierWeight]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
      (one_le_japaneseBracket p.2) hs) (norm_nonneg _)
  simpa only [one_mul] using h

/-- On a fixed bracket sublevel set the unweighted norm is controlled by
any fixed nonpositive Sobolev norm. -/
theorem lpNorm_spatial_cutoff_le {s R : ℝ} {u : T × Space → ℂ}
    (hs : s ≤ 0) (hR : 0 < R) (hu : MemLp u 2 μ) :
    lpNorm ({p : T × Space | japaneseBracket p.2 ≤ R}.indicator u) 2 μ ≤
      R ^ (-s) * lpNorm (spatialFourierWeight s u) 2 μ := by
  classical
  let S : Set (T × Space) := {p | japaneseBracket p.2 ≤ R}
  have hm := (hu.indicator (measurableSet_bracket_le R).nullMeasurableSet).aestronglyMeasurable
  apply (memLp_and_lpNorm_le_of_bound hm (memLp_spatialFourierWeight_of_nonpos hs hu).1
    (Real.rpow_nonneg hR.le _) ?_).2
  intro p
  by_cases hp : p ∈ S
  · change ‖S.indicator u p‖ ≤ _
    rw [Set.indicator_of_mem hp, norm_spatialFourierWeight, ← mul_assoc]
    have h := Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos p.2)
      (show japaneseBracket p.2 ≤ R from hp) hs
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hR.le (-s))
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero] at h'
    exact (one_mul ‖u p‖).symm.le.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
  · change ‖S.indicator u p‖ ≤ _
    rw [Set.indicator_of_notMem hp, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)

private theorem lpNorm_spatialFourierWeight_le_cutoff_add {s R : ℝ} {u : T × Space → ℂ}
    (hs : s ≤ 0) (hR : 0 < R) (hu : MemLp u 2 μ) :
    lpNorm (spatialFourierWeight s u) 2 μ ≤
      lpNorm ({p : T × Space | japaneseBracket p.2 ≤ R}.indicator u) 2 μ +
        R ^ s * lpNorm u 2 μ := by
  classical
  let S : Set (T × Space) := {p | japaneseBracket p.2 ≤ R}
  let v := spatialFourierWeight s u
  have hS : MeasurableSet S := measurableSet_bracket_le R
  have hv := (memLp_spatialFourierWeight_of_nonpos hs hu).1
  have hlow : lpNorm (S.indicator v) 2 μ ≤ lpNorm (S.indicator u) 2 μ := by
    have h := (memLp_spatialFourierWeight_of_nonpos hs (hu.indicator hS.nullMeasurableSet)).2
    have he : S.indicator v = spatialFourierWeight s (S.indicator u) := by
      funext p
      by_cases hp : p ∈ S <;> simp [v, spatialFourierWeight, hp]
    rwa [← he] at h
  have hhigh : lpNorm (Sᶜ.indicator v) 2 μ ≤ R ^ s * lpNorm u 2 μ := by
    apply (memLp_and_lpNorm_le_of_bound (hv.indicator hS.compl.nullMeasurableSet).aestronglyMeasurable hu
      (Real.rpow_nonneg hR.le _) ?_).2
    intro p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_notMem (show p ∉ Sᶜ from fun h ↦ h hp), norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)
    · rw [Set.indicator_of_mem (show p ∈ Sᶜ from hp), norm_spatialFourierWeight]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR
        (le_of_not_ge hp) hs) (norm_nonneg _)
  calc
    lpNorm v 2 μ = lpNorm (S.indicator v + Sᶜ.indicator v) 2 μ := by
      congr 1
      funext p
      by_cases hp : p ∈ S <;> simp [hp]
    _ ≤ lpNorm (S.indicator v) 2 μ + lpNorm (Sᶜ.indicator v) 2 μ :=
      lpNorm_add_le (hv.indicator hS.nullMeasurableSet) (by norm_num)
    _ ≤ _ := add_le_add hlow hhigh

private theorem tendsto_zero_of_nonneg_of_le_mul {a b : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ C * b n)
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) :=
  squeeze_zero ha hab (by simpa only [mul_zero] using tendsto_const_nhds.mul hb)

/-- For a bounded sequence in joint `L²`, escape of bounded spatial frequencies
is equivalent to strong convergence to zero in any fixed negative spatial Sobolev norm. -/
theorem free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    {u : ℕ → T × Space → ℂ} {s : ℝ} (hs : s < 0)
    (hu : ∀ n, MemLp (u n) 2 μ) (hB : ∃ B : ℝ, ∀ n, lpNorm (u n) 2 μ ≤ B) :
    free_of_bounded_frequencies μ u ↔
      Tendsto (fun n ↦ lpNorm (spatialFourierWeight s (u n)) 2 μ) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := hB
    have hRlim : Tendsto (fun R : ℝ ↦ R ^ s * B) atTop (𝓝 0) := by
      simpa only [neg_neg, zero_mul] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).mul tendsto_const_nhds
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le lpNorm_nonneg, ?_⟩
    intro ε hε
    obtain ⟨R, hR, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hRlim.eventually_lt_const (show 0 < ε / 2 by positivity))).exists
    filter_upwards [(h.2.2 R).eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn
    have hsplit := lpNorm_spatialFourierWeight_le_cutoff_add hs.le hR (hu n)
    have hbound := mul_le_mul_of_nonneg_left (hB n) (Real.rpow_nonneg hR.le s)
    linarith only [hsplit, hbound, hn, htail]
  · intro h
    refine ⟨hu, hB, fun R ↦ ?_⟩
    by_cases hR : 0 < R
    · exact tendsto_zero_of_nonneg_of_le_mul (fun _ ↦ lpNorm_nonneg)
        (fun n ↦ lpNorm_spatial_cutoff_le hs.le hR (hu n)) h
    · have he : {p : T × Space | japaneseBracket p.2 ≤ R} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          hR ((japaneseBracket_pos p.2).trans_le hp)
      simp only [he, Set.indicator_empty, lpNorm_fun_zero]
      exact tendsto_const_nhds

/-- Uniform order-zero estimates at orders zero and minus one preserve escape of
bounded spatial frequencies. -/
theorem free_of_bounded_frequencies_of_order_zero
    {u v : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u)
    (hv : ∀ n, MemLp (v n) 2 μ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀)
    (h₀ : ∀ n, lpNorm (v n) 2 μ ≤ C₀ * lpNorm (u n) 2 μ)
    (h₁ : ∀ n, lpNorm (spatialFourierWeight (-1) (v n)) 2 μ ≤
      C₁ * lpNorm (spatialFourierWeight (-1) (u n)) 2 μ) :
    free_of_bounded_frequencies μ v := by
  have hs : (-1 : ℝ) < 0 := neg_lt_zero.mpr zero_lt_one
  obtain ⟨B, hB⟩ := hu.2.1
  have hvB : ∃ B' : ℝ, ∀ n, lpNorm (v n) 2 μ ≤ B' :=
    ⟨C₀ * B, fun n ↦ (h₀ n).trans (mul_le_mul_of_nonneg_left (hB n) hC₀)⟩
  exact (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hs hv hvB).2
    (tendsto_zero_of_nonneg_of_le_mul (fun _ ↦ lpNorm_nonneg) h₁
      ((free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight hs hu.1 hu.2.1).1 hu))

/-- A uniform estimate from spatial `H⁻¹` to joint `L²` forces strong
vanishing on a sequence free of bounded frequencies. -/
private theorem tendsto_lpNorm_zero_of_order_neg_one
    {u v : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u) {C : ℝ}
    (h : ∀ n, lpNorm (v n) 2 μ ≤ C * lpNorm (spatialFourierWeight (-1) (u n)) 2 μ) :
    Tendsto (fun n ↦ lpNorm (v n) 2 μ) atTop (𝓝 0) :=
  tendsto_zero_of_nonneg_of_le_mul (fun _ ↦ lpNorm_nonneg) h
    ((free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
      (neg_lt_zero.mpr zero_lt_one) hu.1 hu.2.1).1 hu)


/-- The hard restriction to any measurable bounded spatial frequency set tends to zero. -/
theorem free_of_bounded_frequencies.tendsto_indicator
    {u : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u) {S : Set Space}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    Tendsto (fun n ↦ lpNorm ((Prod.snd ⁻¹' S).indicator (u n)) 2 μ) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hSb
  let A : Set (T × Space) := {p | japaneseBracket p.2 ≤ japaneseBracket (0 : Space) + R}
  have hA : MeasurableSet A := measurableSet_bracket_le _
  have hsub : Prod.snd ⁻¹' S ⊆ A := fun p hp ↦
    (by simpa only [zero_add] using japaneseBracket_add_le (0 : Space) p.2 :
      japaneseBracket p.2 ≤ japaneseBracket (0 : Space) + ‖p.2‖).trans
      (add_le_add_right (hR p.2 hp) _)
  refine tendsto_zero_of_nonneg_of_le_mul (C := 1) (fun _ ↦ lpNorm_nonneg) ?_ (hu.2.2 (japaneseBracket (0 : Space) + R))
  intro n
  apply (memLp_and_lpNorm_le_of_bound
    ((hu.1 n).indicator (hS.preimage measurable_snd).nullMeasurableSet).aestronglyMeasurable
    ((hu.1 n).indicator hA.nullMeasurableSet) zero_le_one ?_).2
  intro p
  by_cases hp : p ∈ Prod.snd ⁻¹' S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp), one_mul]
  · rw [Set.indicator_of_notMem hp, norm_zero]
    exact mul_nonneg zero_le_one (norm_nonneg _)

/-- The bracket cutoff definition is equivalent to testing every measurable bounded set
with the joint measure restricted to its time–frequency cylinder. -/
theorem free_of_bounded_frequencies_iff_tendsto_restrict
    {u : ℕ → T × Space → ℂ} (hu : ∀ n, MemLp (u n) 2 μ)
    (hB : ∃ B : ℝ, ∀ n, lpNorm (u n) 2 μ ≤ B) :
    free_of_bounded_frequencies μ u ↔
      ∀ S : Set Space, MeasurableSet S → Bornology.IsBounded S →
        Tendsto (fun n ↦ lpNorm (u n) 2 (μ.restrict (Prod.snd ⁻¹' S))) atTop (𝓝 0) := by
  constructor
  · intro h S hS hb
    simpa only [← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict (hS.preimage measurable_snd).nullMeasurableSet]
      using h.tendsto_indicator hS hb
  · intro h
    refine ⟨hu, hB, fun R ↦ ?_⟩
    let S : Set Space := {x | japaneseBracket x ≤ R}
    have hS : MeasurableSet S :=
      measurableSet_le lipschitzWith_japaneseBracket.continuous.measurable measurable_const
    have hb : Bornology.IsBounded S :=
      isBounded_iff_forall_norm_le.2 ⟨R, fun x hx ↦ (norm_le_japaneseBracket x).trans hx⟩
    change Tendsto (fun n ↦ lpNorm ((Prod.snd ⁻¹' S).indicator (u n)) 2 μ) atTop (𝓝 0)
    simpa only [← toReal_eLpNorm,
      eLpNorm_indicator_eq_eLpNorm_restrict (hS.preimage measurable_snd).nullMeasurableSet]
      using h S hS hb

/-- The order-minus-one vanishing estimate gives convergence in the joint `L²` space
for square-integrable output representatives. -/
theorem tendsto_toLp_zero_of_order_neg_one
    {u v : ℕ → T × Space → ℂ} (hu : free_of_bounded_frequencies μ u)
    (hv : ∀ n, MemLp (v n) 2 μ) {C : ℝ}
    (h : ∀ n, lpNorm (v n) 2 μ ≤ C * lpNorm (spatialFourierWeight (-1) (u n)) 2 μ) :
    Tendsto (fun n ↦ (hv n).toLp (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using tendsto_lpNorm_zero_of_order_neg_one hu h

section Weyl

variable {τ : Measure T} {ν : Measure Space} [SFinite ν]

/-- The Fourier-side Weyl shift operator acting at each time. -/
@[expose] noncomputable def timeWeylShiftIntegral (ν : Measure Space)
    (q : T × Space × Space → ℂ) (u : T × Space → ℂ) (p : T × Space) : ℂ :=
  weylShiftIntegral ν (fun z ξ ↦ q (p.1, z, ξ)) (fun ξ ↦ u (p.1, ξ)) p.2

/-- Measurable time-dependent amplitudes and inputs give a jointly measurable output. -/
theorem measurable_timeWeylShiftIntegral
    {q : T × Space × Space → ℂ} {u : T × Space → ℂ}
    (hq : Measurable q) (hu : Measurable u) :
    Measurable (timeWeylShiftIntegral ν q u) := by
  have hq' : Measurable (fun p : (T × Space) × Space ↦
      (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub
        (measurable_snd.fun_const_smul _)))
  have hu' : Measurable (fun p : (T × Space) × Space ↦ (p.1.1, p.1.2 - p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  exact ((hq.comp hq').mul (hu.comp hu')).stronglyMeasurable.integral_prod_right'.measurable

private theorem lpNorm_sq_eq_integral {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f m) :
    lpNorm f 2 m ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem memLp_two_of_integrable_norm_sq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f m)
    (hi : Integrable (fun x ↦ ‖f x‖ ^ 2) m) : MemLp f 2 m :=
  (integrable_norm_rpow_iff hf (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).1
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hi)

variable [SFinite τ]

private theorem memLp_prod_of_slice_bound
    {f g : T × Space → ℂ} {C : ℝ} (hf : MemLp f 2 (τ.prod volume))
    (hg : AEStronglyMeasurable g (τ.prod volume))
    (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂τ, MemLp (fun x ↦ g (t, x)) 2 volume ∧
      lpNorm (fun x ↦ g (t, x)) 2 volume ≤ C * lpNorm (fun x ↦ f (t, x)) 2 volume) :
    MemLp g 2 (τ.prod volume) ∧ lpNorm g 2 (τ.prod volume) ≤ C * lpNorm f 2 (τ.prod volume) := by
  have hfi := hf.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  have hgm : AEStronglyMeasurable (fun p ↦ ‖g p‖ ^ 2) (τ.prod volume) := hg.norm.pow 2
  have hslice : ∀ᵐ t ∂τ, (∫ x : Space, ‖g (t, x)‖ ^ 2) ≤
      C ^ 2 * ∫ x : Space, ‖f (t, x)‖ ^ 2 := by
    filter_upwards [h, hf.aestronglyMeasurable.prodMk_left] with t ht htf
    have hs := pow_le_pow_left₀ lpNorm_nonneg ht.2 2
    rw [mul_pow, lpNorm_sq_eq_integral ht.1.aestronglyMeasurable, lpNorm_sq_eq_integral htf] at hs
    exact hs
  have hmajor := hfi.integral_prod_left.const_mul (C ^ 2)
  have hinner : Integrable (fun t ↦ ∫ x : Space, ‖g (t, x)‖ ^ 2) τ :=
    hmajor.mono' hgm.integral_prod_right' (hslice.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact ht)
  have hgi : Integrable (fun p ↦ ‖g p‖ ^ 2) (τ.prod volume) := by
    refine (integrable_prod_iff hgm).2 ⟨h.mono fun t ht ↦
      ht.1.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num), ?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hinner
  refine ⟨memLp_two_of_integrable_norm_sq hg hgi, ?_⟩
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (mul_nonneg hC lpNorm_nonneg)
  rw [mul_pow, lpNorm_sq_eq_integral hg, lpNorm_sq_eq_integral hf.aestronglyMeasurable,
    integral_prod _ hgi, integral_prod _ hfi, ← integral_const_mul]
  exact integral_mono_ae hinner hmajor hslice

/-- The Weyl shift bound lifts from individual time slices to the time–frequency
product measure. The shift moment and its bound are uniform in time. -/
theorem memLp_timeWeylShiftIntegral
    {q : T × Space × Space → ℂ} {A : Space → ℝ} {u : T × Space → ℂ}
    (r j : ℝ) (hq : Measurable q) (hu : Measurable u)
    (hA : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q (t, z, x)‖ ≤ A z * japaneseBracket x ^ j)
    (hmoment : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (|r - j| + |j|)) ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫ z, A z * (2 * japaneseBracket z) ^ (|r - j| + |j|) ∂ν) ≤ C)
    (hmem : MemLp (spatialFourierWeight r u) 2 (τ.prod volume)) :
    MemLp (spatialFourierWeight (r - j) (timeWeylShiftIntegral ν q u)) 2 (τ.prod volume) ∧
      lpNorm (spatialFourierWeight (r - j) (timeWeylShiftIntegral ν q u)) 2 (τ.prod volume) ≤
        C * lpNorm (spatialFourierWeight r u) 2 (τ.prod volume) := by
  have hout : AEStronglyMeasurable
      (spatialFourierWeight (r - j) (timeWeylShiftIntegral ν q u)) (τ.prod volume) :=
    ((continuous_japaneseBracket_rpow (r - j)).measurable.comp measurable_snd).aestronglyMeasurable.smul
      (measurable_timeWeylShiftIntegral hq hu).aestronglyMeasurable
  apply memLp_prod_of_slice_bound hmem hout hC
  have hsq := hmem.integrable_norm_pow (show (2 : ℕ) ≠ 0 by norm_num)
  filter_upwards [hA, hmem.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae] with t ht htm hti
  have hqt : Measurable (Function.uncurry (fun z ξ ↦ q (t, z, ξ))) :=
    hq.comp (measurable_const.prodMk measurable_id)
  have := (memLp_weylShiftIntegral r j hqt ht hmoment
    (memLp_two_of_integrable_norm_sq htm hti)).2
  exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right hbound lpNorm_nonneg)⟩

/-- A sequence of order-zero time-dependent Weyl operators preserves escape of
bounded spatial frequencies under uniform zeroth and first shift moment bounds. -/
theorem free_of_bounded_frequencies_timeWeylShiftIntegral_order_zero
    {q : ℕ → T × Space × Space → ℂ} {A : ℕ → Space → ℝ} {u : ℕ → T × Space → ℂ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (humeas : ∀ n, Measurable (u n)) (hq : ∀ n, Measurable (q n))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q n (t, z, x)‖ ≤ A n z)
    (hm₀ : ∀ n, Integrable (A n) ν)
    (hm₁ : ∀ n, Integrable (fun z ↦ A n z * (2 * japaneseBracket z)) ν)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hbound₀ : ∀ n, (∫ z, A n z ∂ν) ≤ C₀)
    (hbound₁ : ∀ n, (∫ z, A n z * (2 * japaneseBracket z) ∂ν) ≤ C₁) :
    free_of_bounded_frequencies (τ.prod volume) (fun n ↦ timeWeylShiftIntegral ν (q n) (u n)) := by
  have hA' (n : ℕ) : ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x,
      ‖q n (t, z, x)‖ ≤ A n z * japaneseBracket x ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using hA n
  have h₀ (n : ℕ) := memLp_timeWeylShiftIntegral 0 0 (hq n) (humeas n) (hA' n)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hm₀ n) hC₀
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hbound₀ n)
    (by simpa only [spatialFourierWeight_zero] using hu.1 n)
  have h₁ (n : ℕ) := memLp_timeWeylShiftIntegral (-1) 0 (hq n) (humeas n) (hA' n)
    (by simpa only [sub_zero, abs_zero, add_zero, abs_neg, abs_one, Real.rpow_one] using hm₁ n) hC₁
    (by simpa only [sub_zero, abs_zero, add_zero, abs_neg, abs_one, Real.rpow_one] using hbound₁ n)
    (memLp_spatialFourierWeight_of_nonpos (neg_nonpos.mpr zero_le_one) (hu.1 n)).1
  refine free_of_bounded_frequencies_of_order_zero (C₁ := C₁) hu ?_ hC₀ ?_ ?_
  · intro n
    simpa only [sub_zero, spatialFourierWeight_zero] using (h₀ n).1
  · intro n
    simpa only [sub_zero, spatialFourierWeight_zero] using (h₀ n).2
  · intro n
    simpa only [sub_zero] using (h₁ n).2

/-- Order-minus-one time-dependent Weyl operators with a uniform first shift
moment take a sequence free of bounded spatial frequencies to zero strongly in joint `L²`. -/
theorem tendsto_timeWeylShiftIntegral_order_neg_one
    {q : ℕ → T × Space × Space → ℂ} {A : ℕ → Space → ℝ} {u : ℕ → T × Space → ℂ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (humeas : ∀ n, Measurable (u n)) (hq : ∀ n, Measurable (q n))
    (hA : ∀ n, ∀ᵐ t ∂τ, ∀ᵐ z ∂ν, ∀ x, ‖q n (t, z, x)‖ ≤ A n z * japaneseBracket x ^ (-1 : ℝ))
    (hm : ∀ n, Integrable (fun z ↦ A n z * (2 * japaneseBracket z)) ν)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ z, A n z * (2 * japaneseBracket z) ∂ν) ≤ C) :
    ∃ hv : ∀ n, MemLp (timeWeylShiftIntegral ν (q n) (u n)) 2 (τ.prod volume),
      Tendsto (fun n ↦ (hv n).toLp (timeWeylShiftIntegral ν (q n) (u n))) atTop (𝓝 0) := by
  have h (n : ℕ) := memLp_timeWeylShiftIntegral (-1) (-1) (hq n) (humeas n) (hA n)
    (by simpa only [sub_self, abs_zero, zero_add, abs_neg, abs_one, Real.rpow_one] using hm n) hC
    (by simpa only [sub_self, abs_zero, zero_add, abs_neg, abs_one, Real.rpow_one] using hbound n)
    (memLp_spatialFourierWeight_of_nonpos (neg_nonpos.mpr zero_le_one) (hu.1 n)).1
  have hv (n : ℕ) : MemLp (timeWeylShiftIntegral ν (q n) (u n)) 2 (τ.prod volume) := by
    simpa only [sub_self, spatialFourierWeight_zero] using (h n).1
  refine ⟨hv, tendsto_toLp_zero_of_order_neg_one (C := C) hu hv ?_⟩
  intro n
  simpa only [sub_self, spatialFourierWeight_zero] using (h n).2

end Weyl

end NLW
