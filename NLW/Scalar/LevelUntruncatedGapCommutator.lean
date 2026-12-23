module

public import NLW.Scalar.LevelGapTruncation
public import NLW.Scalar.LevelGapCommutator
public import NLW.Scalar.AtomicTail
public import NLW.Scalar.HighSignedGenerator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Time cancellation and midpoint expansions for level commutators -/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

local notation "ST" => ℝ × Space

private theorem hasDerivAt_levelHighTimeSlice {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ w (b, x)) (physicalLevelTimeDerivative w (a, x)) a := by
  have he : HasDerivAt (fun b : ℝ ↦ (b, x)) ((1 : ℝ), (0 : Space)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  exact (hw.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he

/-- In the commutator with the identity minus a spatial kernel action, the two
time derivatives on the test cancel. The two surviving terms are the first
and second time derivatives of the kernel. -/
theorem physical_level_high_kernel_time_time_commutator
    {k : ST × Space → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    let Q := fun f : ST → ℝ ↦ f - physicalLevelKernelTest k f
    let dt := physicalLevelTimeDerivative
    dt (dt (Q w)) (a, x) - Q (dt (dt w)) (a, x) =
      -(physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
          w (a, x) +
        2 * physicalLevelKernelTest (levelMidpointTimeDerivative k) (dt w) (a, x)) := by
  intro Q dt
  have hQ : ContDiff ℝ ∞ (Q w) := hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)
  have hQt : ContDiff ℝ ∞ (dt (Q w)) := (physicalLevelTimeDerivative_test hQ).1
  have he (t : ℝ) : dt (Q w) (t, x) =
      dt w (t, x) - deriv (fun s ↦ physicalLevelKernelTest k w (s, x)) t := by
    dsimp only [dt]
    rw [← (hasDerivAt_levelHighTimeSlice hQ t x).deriv]
    exact ((hasDerivAt_levelHighTimeSlice hw t x).sub
      (hasDerivAt_physicalLevelKernelTest_time hk hw hwc t x)).deriv.trans
      (congrArg (dt w (t, x) - ·)
        (hasDerivAt_physicalLevelKernelTest_time hk hw hwc t x).deriv.symm)
  dsimp only [dt] at he ⊢
  dsimp only [dt] at hQt
  have hsecond := ((hasDerivAt_levelHighTimeSlice (physicalLevelTimeDerivative_test hw).1 a x).sub
    (hasDerivAt_deriv_physicalLevelKernelTest_time hk hw hwc a x)).deriv
  change deriv (fun t ↦ physicalLevelTimeDerivative w (t, x) -
    deriv (fun s ↦ physicalLevelKernelTest k w (s, x)) t) a = _ at hsecond
  rw [← (hasDerivAt_levelHighTimeSlice hQt a x).deriv, funext he, hsecond]
  change _ - (dt (dt w) (a, x) - physicalLevelKernelTest k (dt (dt w)) (a, x)) = _
  ring

/-- Right composition with a frequency multiplier is the zero-shift case of the
Weyl cutoff product. When the multiplier is one on the principal amplitude,
the common-midpoint product is exactly that amplitude. -/
theorem weyl_pair_integral_comp_frequency_cutoff
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {v χ : Space → ℂ} {a : Space × Space → Space → ℂ} {B : Space × Space → ℝ} {D U : ℝ}
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable χ) (hv : Measurable v)
    (hB : Integrable B (μ.prod ν)) (haB : ∀ p y, ‖a p y‖ ≤ B p)
    (hχD : ∀ y, ‖χ y‖ ≤ D) (hvU : ∀ y, ‖v y‖ ≤ U)
    (hχone : ∀ p y, a p y ≠ 0 → χ y = 1) (x : Space) :
    weylPairIntegral μ ν a (χ * v) x =
      weylPairIntegral μ ν a v x +
        weylPairIntegral μ ν (weylPairCutoffProductRemainder a (fun _ ↦ χ) · 0) v x := by
  have hm : Measurable (Function.uncurry (fun _ : Space ↦ χ)) := hχ.comp measurable_snd
  have hcomp := weyl_pair_integral_comp_cutoff (τ := Measure.dirac 0) ha hm hv hB haB
    (fun _ ↦ hχD) hvU x
  have hmul : weylFourierOp (Measure.dirac 0) (fun _ ↦ χ) v = χ * v := by
    funext y
    rw [weylFourierOp, integral_dirac]
    simp only [smul_zero, sub_zero, Pi.mul_apply]
  rw [hmul] at hcomp
  dsimp only at hcomp
  have hmap (f : (Space × Space) × Space → ℂ) :
      (∫ r, f r ∂((μ.prod ν).prod (Measure.dirac 0))) = ∫ p, f (p, 0) ∂(μ.prod ν) := by
    rw [Measure.prod_dirac]
    exact (measurableEmbedding_prod_mk_right (0 : Space)).integral_map f
  rw [hmap, hmap] at hcomp
  simp only [add_zero] at hcomp
  rw [hcomp]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  let m := x - (1 / 2 : ℝ) • (p.1 + p.2)
  change a p m * χ m * v (x - (p.1 + p.2)) = a p m * v (x - (p.1 + p.2))
  by_cases hp : a p m = 0
  · rw [hp, zero_mul]
  · rw [hχone _ _ hp, mul_one]

/-- Right insertion of a spatially dependent Weyl multiplier into a pair
action. If the reconstructed multiplier symbol equals one on the support of
the reconstructed principal symbol, the common-midpoint product has the
original pairing. The remaining action is the explicit triple-shift defect. -/
theorem integral_weyl_pair_comp_cutoff_sub_defect
    {μ ν τ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {a : Space × Space → Space → ℂ} {χ : Space → Space → ℂ} {B : Space × Space → ℝ} {D : ℝ}
    (ha : Measurable (Function.uncurry a)) (hχ : Measurable (Function.uncurry χ))
    (hB : Integrable B (μ.prod ν))
    (haB : ∀ p y, ‖a p y‖ ≤ B p) (hχD : ∀ z y, ‖χ z y‖ ≤ D)
    (hχone : ∀ y η, weylPairShiftSymbol μ ν a y η ≠ 0 → weylShiftSymbol τ χ y η = 1)
    (v w : SchwartzMap Space ℂ) :
    let s := fun r : (Space × Space) × Space ↦ r.1.1 + r.1.2 + r.2
    let e := fun x ↦ ∫ r, weylPairCutoffProductRemainder a χ r.1 r.2
      (x - (1 / 2 : ℝ) • s r) * v (x - s r) ∂((μ.prod ν).prod τ)
    (∫ x, (weylPairIntegral μ ν a (weylFourierOp τ χ v) x - e x) * star (w x)) =
      ∫ x, weylPairIntegral μ ν a v x * star (w x) := by
  intro s e
  let r (p : Space × Space) := p.1 + p.2
  let A (p : (Space × Space) × Space) (η : Space) := a p.1 η * χ p.2 η
  have hr : Measurable r := measurable_fst.add measurable_snd
  have hs : Measurable s := (hr.comp measurable_fst).add measurable_snd
  have hAm : Measurable (Function.uncurry A) :=
    (ha.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hχ.comp (measurable_fst.snd.prodMk measurable_snd))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hχD 0 0)
  have hB₀ (p) : 0 ≤ B p := (norm_nonneg _).trans (haB p 0)
  have hAB (p : (Space × Space) × Space) (y : Space) : ‖A p y‖ ≤ B p.1 * D := by
    rw [show A p y = a p.1 y * χ p.2 y from rfl, norm_mul]
    exact mul_le_mul (haB _ _) (hχD _ _) (norm_nonneg _) (hB₀ _)
  have hAi : Integrable (fun p : (Space × Space) × Space ↦ B p.1 * D) ((μ.prod ν).prod τ) :=
    (hB.comp_fst (ν := τ)).mul_const _
  have hsection {P : Type} [MeasurableSpace P] {σ : Measure P}
      {b : P → Space → ℂ} {C : P → ℝ}
      (hb : Measurable (Function.uncurry b)) (hCi : Integrable C σ)
      (hbC : ∀ p y, ‖b p y‖ ≤ C p) (y : Space) : Integrable (fun p ↦ b p y) σ :=
    hCi.mono' (hb.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun p ↦ hbC p y)
  have hpair {P : Type} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
      {b : P → Space → ℂ} {t : P → Space} {C : P → ℝ}
      (hb : Measurable (Function.uncurry b)) (ht : Measurable t)
      (hCi : Integrable C σ) (hbC : ∀ p y, ‖b p y‖ ≤ C p) :
      Integrable (fun p : P × Space ↦ b p.1 (p.2 - (1 / 2 : ℝ) • t p.1) *
        (v (p.2 - t p.1) * star (w p.2))) (σ.prod volume) := by
    let N := SchwartzMap.seminorm ℝ 0 0 v
    refine ((hCi.mul_prod w.integrable.norm).const_mul N).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact ((hb.comp (measurable_fst.prodMk
        (measurable_snd.sub ((ht.comp measurable_fst).const_smul (1 / 2 : ℝ))))).aestronglyMeasurable.mul
        ((v.continuous.measurable.comp (measurable_snd.sub (ht.comp measurable_fst))).aestronglyMeasurable.mul
          (Complex.continuous_conj.comp_aestronglyMeasurable w.integrable.aestronglyMeasurable).comp_snd))
    · simp only [norm_mul, norm_star]
      have hn := (norm_nonneg _).trans (v.norm_le_seminorm ℝ (p.2 - t p.1))
      calc
        _ ≤ C p.1 * (N * ‖w p.2‖) := mul_le_mul (hbC _ _)
          (mul_le_mul_of_nonneg_right (v.norm_le_seminorm ℝ _) (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans (hbC p.1 0))
        _ = _ := by ring
  have hrec (η y : Space) :
      (∫ p, radianPhase y (s p) * A p η ∂((μ.prod ν).prod τ)) =
        ∫ p, radianPhase y (r p) * a p η ∂(μ.prod ν) := by
    have hh : (∫ p, radianPhase y (s p) * A p η ∂((μ.prod ν).prod τ)) =
        weylPairShiftSymbol μ ν a y η * weylShiftSymbol τ χ y η := by
      unfold weylPairShiftSymbol weylShiftSymbol
      rw [← integral_prod_mul]
      apply integral_congr_ae
      refine .of_forall fun p ↦ ?_
      simp only [s, A, radianPhase_add y (p.1.1 + p.1.2), mul_mul_mul_comm]
    rw [hh]
    change _ = weylPairShiftSymbol μ ν a y η
    by_cases hp : weylPairShiftSymbol μ ν a y η = 0
    · rw [hp, zero_mul]
    · rw [hχone _ _ hp, mul_one]
  have h := integral_weyl_pairing_eq_of_radian_symbols_eq hs hr
    (hsection hAm hAi hAB) (hsection ha hB haB) hrec v w
    (hpair hAm hs hAi hAB) (hpair ha hr hB haB)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  have hx := weyl_pair_integral_comp_cutoff (μ := μ) (ν := ν) (τ := τ)
    ha hχ v.continuous.measurable hB haB hχD
    (v.norm_le_seminorm ℝ) x
  change weylPairIntegral μ ν a (weylFourierOp τ χ v) x =
    (∫ p, A p (x - (1 / 2 : ℝ) • s p) * v (x - s p) ∂((μ.prod ν).prod τ)) + e x at hx
  simpa only [add_sub_cancel_right] using
    congrArg (fun u : ℂ ↦ (u - e x) * star (w x)) hx

/-- The exact pair amplitude cancels on either constant plateau. The
zero shift carries the plateau's scalar value. -/
theorem weyl_pair_commutator_amplitude_eq_zero_of_plateau
    {q f : Space → Space → ℂ} {p : Space × Space} {y : Space} {c : ℂ}
    (hplus : q p.1 (y + (1 / 2 : ℝ) • p.2) = if p.1 = 0 then c else 0)
    (hminus : q p.1 (y - (1 / 2 : ℝ) • p.2) = if p.1 = 0 then c else 0) :
    weylPairCommutatorAmplitude q f p y = 0 := by
  rw [weylPairCommutatorAmplitude, weylComposeAmplitude, weylComposeAmplitude, hplus, hminus]
  by_cases hp : p.1 = 0
  · simp only [hp, ite_true, smul_zero, add_zero, sub_zero, mul_comm c, sub_self]
  · simp only [hp, ite_false, zero_mul, mul_zero, sub_self]

/-- A short pair product cancels when either endpoint has a ball on which
the cutoff takes a spatially constant plateau value. -/
theorem weyl_pair_commutator_amplitude_eq_zero_of_flat_endpoints
    {q f : Space → Space → ℂ} {p : Space × Space} {y : Space} {ρ : ℝ}
    (hs : ‖p.1‖ + ‖p.2‖ ≤ ρ)
    (hflat : ∃ z c, (z = y - (1 / 2 : ℝ) • (p.1 + p.2) ∨
      z = y + (1 / 2 : ℝ) • (p.1 + p.2)) ∧
      ∀ t, ‖t - z‖ ≤ ρ → q p.1 t = if p.1 = 0 then c else 0) :
    weylPairCommutatorAmplitude q f p y = 0 := by
  obtain ⟨z, c, hz, hf⟩ := hflat
  have hnorm (v : Space) : ‖(1 / 2 : ℝ) • v‖ = (1 / 2 : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hyz : ‖y - z‖ ≤ (1 / 2 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
    have h := mul_le_mul_of_nonneg_left (norm_add_le p.1 p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rcases hz with rfl | rfl
    · rwa [sub_sub_cancel, hnorm]
    · rwa [sub_add_cancel_left, norm_neg, hnorm]
  have hoff (t : Space) (ht : ‖t - y‖ = (1 / 2 : ℝ) * ‖p.2‖) : ‖t - z‖ ≤ ρ := by
    have hb := norm_add_le (t - y) (y - z)
    rw [sub_add_sub_cancel, ht] at hb
    linarith [norm_nonneg p.1]
  exact weyl_pair_commutator_amplitude_eq_zero_of_plateau
    (hf _ (hoff _ (by rw [add_sub_cancel_left, hnorm])))
    (hf _ (hoff _ (by rw [sub_right_comm, sub_self, zero_sub, norm_neg, hnorm])))

private theorem norm_oddTaylor_remainder_le
    {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g) {M : ℝ}
    (hM : ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv (deriv (deriv g)) t‖ ≤ M) :
    ‖g 1 - g (-1) - (2 : ℝ) • deriv g 0‖ ≤ M / 3 := by
  let g₁ := deriv g
  let g₂ := deriv g₁
  let g₃ := deriv g₂
  have hg₁ : ContDiff ℝ 2 g₁ := hg.deriv'
  have hg₂ : ContDiff ℝ 1 g₂ := hg₁.deriv'
  have hd (f : ℝ → ℂ) (hf : Differentiable ℝ f) (t : ℝ) :
      HasDerivAt f (deriv f t) t := (hf t).hasDerivAt
  let r (t : ℝ) := g t - g (-t) - (2 * t) • g₁ 0
  let r₁ (t : ℝ) := g₁ t + g₁ (-t) - (2 : ℝ) • g₁ 0
  let r₂ (t : ℝ) := g₂ t - g₂ (-t)
  let r₃ (t : ℝ) := g₃ t + g₃ (-t)
  have hdneg (f : ℝ → ℂ) (hf : Differentiable ℝ f) (t : ℝ) :
      HasDerivAt (fun s ↦ f (-s)) (-deriv f (-t)) t := by
    simpa only [Function.comp_def, neg_one_smul] using
      (hd f hf (-t)).scomp t (hasDerivAt_neg' (x := t))
  have hr (t : ℝ) : HasDerivAt r (r₁ t) t := by
    have hl := (((hasDerivAt_id' t).const_mul (2 : ℝ)).smul_const (g₁ 0))
    have hh := ((hd g (hg.differentiable (by norm_num)) t).sub
      (hdneg g (hg.differentiable (by norm_num)) t)).sub hl
    change HasDerivAt r _ t at hh
    simpa only [r₁, g₁, sub_neg_eq_add, mul_one] using hh
  have hr₁ (t : ℝ) : HasDerivAt r₁ (r₂ t) t := by
    have hh := ((hd g₁ (hg₁.differentiable (by norm_num)) t).add
      (hdneg g₁ (hg₁.differentiable (by norm_num)) t)).sub_const ((2 : ℝ) • g₁ 0)
    change HasDerivAt r₁ _ t at hh
    simpa only [r₂, g₂, sub_eq_add_neg] using hh
  have hr₂ (t : ℝ) : HasDerivAt r₂ (r₃ t) t := by
    have hh := (hd g₂ (hg₂.differentiable (by norm_num)) t).sub
      (hdneg g₂ (hg₂.differentiable (by norm_num)) t)
    change HasDerivAt r₂ _ t at hh
    simpa only [r₃, g₃, sub_neg_eq_add] using hh
  have hb₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖r₂ t‖ ≤ (2 * M) * t := by
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := r₂) (fun s (_ : s ∈ Icc (0 : ℝ) 1) ↦ (hr₂ s).hasDerivWithinAt)
        (C := 2 * M) (fun s hs ↦ by
          refine (norm_add_le _ _).trans ?_
          have hs₁ : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.le⟩
          have hs₂ : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
          exact (add_le_add (hM s hs₁) (hM (-s) hs₂)).trans_eq (by ring)) t ht
    simpa only [r₂, neg_zero, sub_self, sub_zero] using hb
  have hquad (t : ℝ) : HasDerivAt (fun s : ℝ ↦ M * s ^ 2) (2 * M * t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul M using 1
    ring
  have hb₁ := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (f := r₁) (fun t _ ↦ (hr₁ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hr₁ t).hasDerivWithinAt)
    (by rw [show r₁ 0 = 0 by simp only [r₁, neg_zero, two_smul, sub_self], norm_zero]; simp)
    hquad (fun t ht ↦ hb₂ t (Ico_subset_Icc_self ht))
  have hcubic (t : ℝ) : HasDerivAt (fun s : ℝ ↦ M * s ^ 3 / 3) (M * t ^ 2) t := by
    convert (((hasDerivAt_id' t).pow 3).const_mul M).div_const 3 using 1
    ring
  have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (f := r) (fun t _ ↦ (hr t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hr t).hasDerivWithinAt) (by simp [r]) hcubic
    (fun t ht ↦ hb₁ (Ico_subset_Icc_self ht)) (right_mem_Icc.2 zero_le_one)
  simpa only [r, g₁, mul_one, one_pow] using hb

/-- Retaining the quadratic term gives a cubic error for the scalar Weyl
commutator: reversing the two shifts reverses the signed path, so the even
Taylor terms cancel. The bound uses the third derivative of the ordered
product along the midpoint path. -/
theorem norm_weyl_pair_commutator_sub_poisson_le_third
    {q f : Space → Space → ℂ} (p : Space × Space) (y : Space)
    (hq : ContDiff ℝ 3 (q p.1)) (hf : ContDiff ℝ 3 (f p.2))
    {M : ℝ}
    (hM : ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun s : ℝ ↦
        q p.1 (y + (s / 2) • p.2) * f p.2 (y - (s / 2) • p.1)))) t‖ ≤ M) :
    ‖weylPairCommutatorAmplitude q f p y -
      weylPairPoissonAmplitude q f p y / Complex.I‖ ≤ M / 3 := by
  let g (t : ℝ) := q p.1 (y + (t / 2) • p.2) * f p.2 (y - (t / 2) • p.1)
  have hl : ContDiff ℝ 3 (fun t : ℝ ↦ t / 2) := contDiff_id.div_const _
  have hg : ContDiff ℝ 3 g := (hq.comp (contDiff_const.add (hl.smul contDiff_const))).mul
    (hf.comp (contDiff_const.sub (hl.smul contDiff_const)))
  have hplus : HasDerivAt (fun t : ℝ ↦ y + (t / 2) • p.2) ((1 / 2 : ℝ) • p.2) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 2).smul_const p.2).const_add y)
  have hminus : HasDerivAt (fun t : ℝ ↦ y - (t / 2) • p.1) (-((1 / 2 : ℝ) • p.1)) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).div_const 2).smul_const p.1).const_sub y)
  have hqd := (hq.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hplus
  have hfd := (hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hminus
  simp only [zero_div, zero_smul, add_zero, sub_zero] at hqd hfd
  have hd : (2 : ℝ) • deriv g 0 = weylPairPoissonAmplitude q f p y / Complex.I := by
    have hh := (hqd.mul hfd).deriv
    change deriv g 0 = _ at hh
    rw [hh, weylPairPoissonAmplitude]
    simp only [map_neg, map_smul, Complex.real_smul, Function.comp_apply,
      zero_div, zero_smul, add_zero, sub_zero]
    push_cast
    field_simp [Complex.I_ne_zero]
    ring
  have hends : g 1 - g (-1) = weylPairCommutatorAmplitude q f p y := by
    simp only [g, weylPairCommutatorAmplitude, weylComposeAmplitude, neg_div, neg_smul,
      sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  simpa only [hd, hends] using norm_oddTaylor_remainder_le hg hM

/-- On compact Fourier tests, the remainder of the actual scalar Weyl
commutator has the third-order absolute shift majorant. The ordered Taylor
remainders are combined at a common midpoint before taking norms. -/
theorem weyl_fourier_commutator_third_order_remainder
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {q f : Space → Space → ℂ} {v : Space → ℂ} {j k : ℝ}
    (hq : WeylAmplitudeBounds q j) (hf : WeylAmplitudeBounds f k)
    (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3)
    (hμ : Integrable (weylPairMoment 0 (j + k - 2)) μ)
    (hν : Integrable (weylPairMoment 0 (j + k - 2)) ν)
    (hv : Continuous v) (hvc : HasCompactSupport v)
    (hq₃ : ∀ z, ContDiff ℝ 3 (q z)) (hf₃ : ∀ z, ContDiff ℝ 3 (f z))
    {M : Space × Space → ℝ} (hMi : Integrable M (μ.prod ν))
    (hM : ∀ p y, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖deriv (deriv (deriv (fun s : ℝ ↦
        q p.1 (y + (s / 2) • p.2) * f p.2 (y - (s / 2) • p.1)))) t‖ ≤ M p) :
    (∀ x : Space,
      weylFourierOp μ q (weylFourierOp ν f v) x - weylFourierOp ν f (weylFourierOp μ q v) x =
        weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x +
          weylCommutatorRemainder μ ν q f v x) ∧
    ∀ᵐ x ∂(volume : Measure Space), ‖weylCommutatorRemainder μ ν q f v x‖ ≤
      ∫ p : Space × Space, (M p / 3) * ‖v (x - (p.1 + p.2))‖ ∂(μ.prod ν) := by
  refine ⟨(weyl_fourier_commutator_expansion 0 hq hf hj hk hμ hν hv hvc).1, ?_⟩
  have hv₂ : MemLp (fun y ↦ japaneseBracket y ^ (0 : ℝ) • v y) 2 volume :=
    ((continuous_japaneseBracket_rpow _).smul hv).memLp_of_hasCompactSupport hvc.smul_left
  have ho : k + j - 2 = j + k - 2 := by rw [add_comm k j]
  have hi := (memLp_weyl_pair_remainder 0 hq hf hj hk hμ hν hv.measurable hv₂).1
  have hi' := (memLp_weyl_pair_remainder 0 hf hq hk hj
    (ho.symm ▸ hν) (ho.symm ▸ hμ) hv.measurable hv₂).1
  obtain ⟨C, hC⟩ := hv.bounded_above_of_compact_support hvc
  filter_upwards [hi, hi'] with x hx hy
  let m (p : Space × Space) := x - (1 / 2 : ℝ) • (p.1 + p.2)
  let y (p : Space × Space) := x - (p.1 + p.2)
  let K (p : Space × Space) := weylPairRemainderAmplitude f q p (m p) * v (y p)
  have hs : Integrable (fun p : Space × Space ↦ K p.swap) (μ.prod ν) := hy.swap
  have hdiff (p : Space × Space) :
      weylPairRemainderAmplitude q f p (m p) * v (y p) - K p.swap =
        (weylPairCommutatorAmplitude q f p (m p) -
          weylPairPoissonAmplitude q f p (m p) / Complex.I) * v (y p) := by
    simp only [K, m, y, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
    rw [← sub_mul, weyl_pair_commutator_amplitude_eq]
    ring
  have hMaj : Integrable (fun p : Space × Space ↦ (M p / 3) * ‖v (y p)‖) (μ.prod ν) :=
    (hMi.div_const 3).mul_bdd (hv.measurable.norm.comp
      (measurable_const.sub (measurable_fst.add measurable_snd))).aestronglyMeasurable
      (c := C) (.of_forall fun p ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC (y p))
  change ‖(∫ p, weylPairRemainderAmplitude q f p (m p) * v (y p) ∂(μ.prod ν)) -
    ∫ p, K p ∂(ν.prod μ)‖ ≤ _
  rw [← integral_prod_swap K, ← integral_sub hx hs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hx.sub hs).norm hMaj fun p ↦ ?_)
  change ‖weylPairRemainderAmplitude q f p (m p) * v (y p) - K p.swap‖ ≤
    (M p / 3) * ‖v (y p)‖
  rw [hdiff, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_weyl_pair_commutator_sub_poisson_le_third p (m p) (hq₃ _) (hf₃ _) (hM p (m p)))
    (norm_nonneg _)

/-- A smooth scalar cutoff can be one on the whole transition interval
while its support stays strictly inside the surrounding gap. -/
theorem exists_smooth_level_gap_cutoff
    {a l r b : ℝ} (hal : a < l) (hrb : r < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc l r, χ t = 1) ∧ tsupport χ ⊆ Ioo a b := by
  obtain ⟨c, hac, hcl⟩ := exists_between hal
  obtain ⟨d, hrd, hdb⟩ := exists_between hrb
  let χ (t : ℝ) := Real.smoothTransition ((t - c) / (l - c)) *
    Real.smoothTransition ((d - t) / (d - r))
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · intro t
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one |>.trans_eq (one_mul 1)⟩
  · intro t ht
    dsimp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hcl)).2
      (by simpa only [one_mul] using sub_le_sub_right ht.1 c)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hrd)).2
        (by simpa only [one_mul] using sub_le_sub_left ht.2 d)), one_mul]
  · refine (closure_minimal (t := Icc c d) ?_ isClosed_Icc).trans ?_
    · intro t ht
      change χ t ≠ 0 at ht
      refine ⟨le_of_not_gt (fun h ↦ ht ?_), le_of_not_gt (fun h ↦ ht ?_)⟩
      · dsimp only [χ]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hcl.le)), zero_mul]
      · dsimp only [χ]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hrd.le)), mul_zero]
    · exact fun t ht ↦ ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩

/-- A small-shift remainder that vanishes on both plateaux splits into an
annular action and a separated action. The first operator annihilates inputs
outside the annulus and has output supported in the annulus. The second
operator gains any available higher absolute shift moment. -/
theorem exists_weyl_pair_annular_remainder
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {a : Space × Space → Space → ℂ} {G : Set Space} {H ρ M : ℝ}
    (hH : 0 < H) (hρ : 0 < ρ) (hM : 0 ≤ M) (hG : MeasurableSet G)
    (ha : Measurable (Function.uncurry a))
    (hbound : ∀ p y, ‖a p y‖ ≤ H * M * (‖p.1‖ + ‖p.2‖) ^ 2)
    (hflat : ∀ (p : Space × Space) (y : Space), ‖p.1‖ + ‖p.2‖ ≤ ρ / H →
      (y - (1 / 2 : ℝ) • (p.1 + p.2) ∉ G ∨ y + (1 / 2 : ℝ) • (p.1 + p.2) ∉ G) →
      a p y = 0)
    (h₂ : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν)) :
    let L := Lp ℂ 2 (volume : Measure Space)
    ∃ R E : L →L[ℂ] L,
      ‖R‖ ≤ H * M * (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) ∧
      (∀ n : ℕ, Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ (2 + n)) (μ.prod ν) →
        ‖E‖ ≤ H * M * ((H / ρ) ^ n *
          (∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ (2 + n) ∂(μ.prod ν)))) ∧
      (∀ u : L, (R u + E u : L) =ᵐ[volume] weylPairIntegral μ ν a u) ∧
      (∀ u g : L, g =ᵐ[volume] G.indicator (⇑u) → R u = R g) ∧
      (∀ u : L, (R u : L) =ᵐ[volume] G.indicator (⇑(R u))) := by
  classical
  intro L
  let s (p : Space × Space) := ‖p.1‖ + ‖p.2‖
  let far := {p : Space × Space | ρ / H < s p}
  let localPair := {z : (Space × Space) × Space |
    z.2 - (1 / 2 : ℝ) • (z.1.1 + z.1.2) ∈ G ∧ z.2 + (1 / 2 : ℝ) • (z.1.1 + z.1.2) ∈ G}
  let r (p : Space × Space) (y : Space) := localPair.indicator (Function.uncurry a) (p, y)
  let e (p : Space × Space) (y : Space) := localPairᶜ.indicator (Function.uncurry a) (p, y)
  let B (p : Space × Space) := H * M * s p ^ 2
  have hs : Measurable s := measurable_fst.norm.add measurable_snd.norm
  have hfar : MeasurableSet far := measurableSet_lt measurable_const hs
  have hsh : Measurable (fun z : (Space × Space) × Space ↦
      (1 / 2 : ℝ) • (z.1.1 + z.1.2)) :=
    (measurable_const (a := (1 / 2 : ℝ))).smul
      ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst))
  have hloc : MeasurableSet localPair :=
    (measurable_snd.sub hsh hG).inter (measurable_snd.add hsh hG)
  have hBm : Measurable B := measurable_const.mul (hs.pow_const 2)
  have hBi : Integrable B (μ.prod ν) := h₂.const_mul _
  have hB₀ (p) : 0 ≤ B p := mul_nonneg (mul_nonneg hH.le hM) (sq_nonneg _)
  have hr : Measurable (Function.uncurry r) := ha.indicator hloc
  have he : Measurable (Function.uncurry e) := ha.indicator hloc.compl
  have hrB (p y) : ‖r p y‖ ≤ B p := by
    by_cases hy : (p, y) ∈ localPair
    · simpa only [r, indicator_of_mem hy, Function.uncurry] using hbound p y
    · simpa only [r, indicator_of_notMem hy, norm_zero] using hB₀ p
  have heB (p y) : ‖e p y‖ ≤ far.indicator B p := by
    by_cases hp : p ∈ far
    · rw [indicator_of_mem hp]
      by_cases hy : (p, y) ∈ localPair
      · simpa only [e, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy), norm_zero] using hB₀ p
      · simpa only [e, indicator_of_mem (show (p, y) ∈ localPairᶜ from hy),
          Function.uncurry] using hbound p y
    · rw [indicator_of_notMem hp]
      by_cases hy : (p, y) ∈ localPair
      · simp only [e, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy), norm_zero, le_refl]
      · have hz := hflat p y (le_of_not_gt hp) (not_and_or.mp hy)
        simp only [e, indicator_of_mem (show (p, y) ∈ localPairᶜ from hy),
          Function.uncurry, hz, norm_zero, le_refl]
  obtain ⟨R, hR, hRn⟩ := exists_weyl_pair_integral_clm hr hBm hBi hrB
  obtain ⟨E, hE, hEn⟩ := exists_weyl_pair_integral_clm he
    (hBm.indicator hfar) (hBi.indicator hfar) heB
  refine ⟨R, E, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [B, s, integral_const_mul] using hRn
  · intro n hn
    refine hEn.trans ?_
    rw [integral_indicator hfar]
    dsimp only [B]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weyl_level_gap_tail_moment_le hH hρ n h₂ hn)
      (mul_nonneg hH.le hM)
  · intro u
    have hA (p y) : r p y + e p y = a p y := by
      by_cases hy : (p, y) ∈ localPair
      · simp only [r, e, indicator_of_mem hy, indicator_of_notMem (show (p, y) ∉ localPairᶜ from not_not_intro hy),
          add_zero, Function.uncurry]
      · simp only [r, e, indicator_of_notMem hy,
          indicator_of_mem (show (p, y) ∈ localPairᶜ from hy), zero_add, Function.uncurry]
    let sh (p : Space × Space) := p.1 + p.2
    have hshm : Measurable sh := measurable_fst.add measurable_snd
    have hInt (b : Space × Space → Space → ℂ) (D : Space × Space → ℝ)
        (hb : Measurable (Function.uncurry b)) (hD : Measurable D)
        (hDi : Integrable D (μ.prod ν)) (hbD : ∀ p y, ‖b p y‖ ≤ D p) :
        ∀ᵐ x ∂(volume : Measure Space), Integrable (fun p ↦
          b p (x - (1 / 2 : ℝ) • sh p) * u (x - sh p)) (μ.prod ν) :=
      (memLp_integral_of_norm_le_parametric_shift (g := ⇑u)
        (K := fun x p ↦ b p (x - (1 / 2 : ℝ) • sh p) * u (x - sh p)) hshm
        ((hb.comp (measurable_snd.prodMk (measurable_fst.sub
          ((measurable_const (a := (1 / 2 : ℝ))).smul (hshm.comp measurable_snd))))).mul
          ((Lp.stronglyMeasurable u).measurable.comp
            (measurable_fst.sub (hshm.comp measurable_snd))))
        hD hDi (fun p ↦ (norm_nonneg _).trans (hbD p 0))
        (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
        (fun x p ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbD _ _) (norm_nonneg _))).1
    filter_upwards [hInt r B hr hBm hBi hrB,
      hInt e (far.indicator B) he (hBm.indicator hfar) (hBi.indicator hfar) heB,
      hR u, hE u, Lp.coeFn_add (R u) (E u)] with x hi hj hxR hxE hx
    rw [hx, Pi.add_apply, hxR, hxE, weylPairIntegral, weylPairIntegral, ← integral_add hi hj,
      weylPairIntegral]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by dsimp only; rw [← add_mul, hA]
  · intro u g hg
    apply Lp.ext
    have hh := weyl_pair_integral_congr_ae (μ := μ) (ν := ν) (a := r)
      (Lp.stronglyMeasurable g).measurable ((Lp.stronglyMeasurable u).measurable.indicator hG) hg
    filter_upwards [hR u, hR g, hh] with x hu hv hhx
    rw [hu, hv, hhx, weylPairIntegral, weylPairIntegral]
    apply integral_congr_ae
    refine .of_forall fun p ↦ ?_
    let y := x - (1 / 2 : ℝ) • (p.1 + p.2)
    have hin : y - (1 / 2 : ℝ) • (p.1 + p.2) = x - (p.1 + p.2) := by
      dsimp only [y]
      rw [sub_sub, ← add_smul]
      norm_num
    by_cases hp : (p, y) ∈ localPair
    · exact congrArg (r p y * ·) (indicator_of_mem (show x - (p.1 + p.2) ∈ G from hin ▸ hp.1) _).symm
    · simp only [show r p y = 0 from indicator_of_notMem hp _, zero_mul, y]
  · intro u
    filter_upwards [hR u] with x hx
    by_cases hGx : x ∈ G
    · rw [indicator_of_mem hGx]
    rw [indicator_of_notMem hGx, hx, weylPairIntegral]
    apply integral_eq_zero_of_ae
    refine .of_forall fun p ↦ ?_
    have hout : x - (1 / 2 : ℝ) • (p.1 + p.2) + (1 / 2 : ℝ) • (p.1 + p.2) = x :=
      sub_add_cancel _ _
    have hp : (p, x - (1 / 2 : ℝ) • (p.1 + p.2)) ∉ localPair :=
      fun h ↦ hGx (hout ▸ h.2)
    simp only [r, indicator_of_notMem hp, zero_mul, Pi.zero_apply]

/-- A product whose input and output cross separated radial regions is
bounded by the net-shift tail. Absolute moment hypotheses allow the power
to be chosen at each stage and include zero-shift atoms. -/
theorem weyl_measure_product_radial_cross_tail
    {ι : Type*} [Fintype ι] {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {H a b : ℝ} (hH : 0 < H) (hab : a < b) (x : Space)
    {d n : ℕ} (hm : ∀ i, Integrable (fun z ↦ japaneseBracket z ^ (d + n)) (μ i)) :
    (∫ z in {z : ι → Space | H * ‖x‖ ≤ a ∧ b ≤ H * ‖x - ∑ i, z i‖},
      (1 + totalShiftSize z) ^ d ∂(Measure.pi μ)) ≤
      (H / (b - a)) ^ n * (((Fintype.card ι : ℝ) + 1) ^ (d + n) *
        ∏ i, ∫ z, japaneseBracket z ^ (d + n) ∂(μ i)) := by
  refine le_trans ?_ (weyl_measure_product_sum_shift_tail (μ := μ) (sub_pos.mpr hab) hH hm)
  have hi := (weyl_measure_product_shift_moment (μ := μ)
    (fun i ↦ integrable_japaneseBracket_pow_of_le (hm i) (Nat.le_add_right d n))).1
  apply setIntegral_mono_set hi.integrableOn
    (.of_forall fun z ↦ pow_nonneg (add_nonneg zero_le_one (totalShiftSize_nonneg z)) _)
  refine .of_forall fun z hz ↦ ?_
  change H * ‖x‖ ≤ a ∧ b ≤ H * ‖x - ∑ i, z i‖ at hz
  change (b - a) / H ≤ ‖∑ i, z i‖
  apply (div_le_iff₀ hH).2
  have ht := mul_le_mul_of_nonneg_left (norm_sub_le x (∑ i, z i)) hH.le
  rw [mul_add] at ht
  linarith only [hz.1, hz.2, ht]

/-- A potential depending only on time commutes with the spatial cutoff.
This removes the fast scalar potential from the physical commutator. -/
theorem physical_level_high_kernel_commutator_add_time_potential
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V w : ST → ℝ)
    (k : ST × Space → ℝ) (U : ℝ → ℝ) (b : ℝ) (z : ST) :
    let Q := fun f : ST → ℝ ↦ f - physicalLevelKernelTest k f
    let P := physicalLevelOperator B g V b
    let P' := physicalLevelOperator B g (fun x ↦ V x + U x.1) b
    (Integrable (fun y ↦ k (z, y) * P w (z.1, y))) →
    Integrable (fun y ↦ k (z, y) * w (z.1, y)) →
    P' (Q w) z - Q (P' w) z = P (Q w) z - Q (P w) z := by
  intro Q P P' hP hw
  have hpot (f : ST → ℝ) (x : ST) : P' f x = P f x + U x.1 * f x := by
    simp only [P', P, physicalLevelOperator, scalarShiftedOperator,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ring
  have hkernel : physicalLevelKernelTest k (P' w) z =
      physicalLevelKernelTest k (P w) z + U z.1 * physicalLevelKernelTest k w z := by
    simp only [physicalLevelKernelTest, hpot, mul_add]
    simp_rw [mul_left_comm (k (z, _)) (U z.1)]
    rw [integral_add hP (hw.const_mul _), integral_const_mul]
  change P' (Q w) z - (P' w z - physicalLevelKernelTest k (P' w) z) =
    P (Q w) z - (P w z - physicalLevelKernelTest k (P w) z)
  rw [hpot, hpot, hkernel]
  change _ + U z.1 * (w z - physicalLevelKernelTest k w z) - _ = _
  ring

/-- The physical commutator on the pair consisting of the scaled displacement
and its transport derivative. The kernels come from the Cartesian
differential expansion and spatial integration by parts. The formula applies
to the untruncated high cutoff by taking the untruncated complementary low
kernel as `k`. -/
theorem physical_level_high_kernel_commutator_expand
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {k : ST × Space → ℝ} {H : ℝ → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) (hH : ∀ t, H t ≠ 0) (b : ℝ) (a : ℝ) (x : Space) :
    let P := physicalLevelOperator B g V b
    let Q := fun u : ST → ℝ ↦ u - physicalLevelKernelTest k u
    let dt := physicalLevelTimeDerivative
    let T := levelMidpointTimeDerivative
    let d := fun i (f : ST → ℝ) z ↦ fderiv ℝ f z (0, levelGapSpatialDirection i)
    let dx := fun i (f : Space → ℝ) y ↦ fderiv ℝ f y (levelGapSpatialDirection i)
    let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
    let S := fun u : ST → ℝ ↦ fun z ↦
      (∑ i, B i z * d i u z) + ((∑ i, d i (B i) z) / 2) * u z
    let Z₁ := fun z : ST ↦ (H z.1)⁻¹ * w z
    let Z₂ := fun z ↦ dt w z + S w z
    let U := fun z : ST ↦ H z.1 * Z₁ z
    let z := (a, x)
    let β := fun i (z : ST) ↦ 2 * B i z
    let γ := fun z ↦ 2 * c z
    let m := fun i j z ↦ B i z * B j z - g i j z
    let ℓ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) + 2 * c z * B i z -
      ∑ j, d j (g j i) z
    let W := fun z ↦ dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z
    let F₁ := fun u : ST → ℝ ↦ 2 * physicalLevelKernelTest (T k) u z +
      (∑ i, (β i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * u (a, y)) +
        ∫ y, dx i (fun y ↦ k (z, y) * β i (a, y)) y * u (a, y))) +
      ∫ y, (γ z - γ (a, y)) * k (z, y) * u (a, y)
    let F₀ := fun u : ST → ℝ ↦ physicalLevelKernelTest (T (T k)) u z +
      (∑ i, β i z * (∫ y, dx i (fun x ↦ T k ((a, x), y)) x * u (a, y))) +
      γ z * physicalLevelKernelTest (T k) u z +
      (∑ i, ∑ j, (m i j z * (∫ y, dx i (dx j (fun x ↦ k ((a, x), y))) x * u (a, y)) -
        ∫ y, dx j (dx i (fun y ↦ k (z, y) * m i j (a, y))) y * u (a, y))) +
      (∑ i, (ℓ i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * u (a, y)) +
        ∫ y, dx i (fun y ↦ k (z, y) * ℓ i (a, y)) y * u (a, y))) +
      ∫ y, (W z - W (a, y)) * k (z, y) * u (a, y)
    P (Q w) z - Q (P w) z = -(F₀ U + F₁ (Z₂ - S U)) := by
  intro P Q dt T d dx c S Z₁ Z₂ U z β γ m ℓ W F₁ F₀
  have hu : U = w := by
    funext z
    change H z.1 * ((H z.1)⁻¹ * w z) = w z
    rw [← mul_assoc, mul_inv_cancel₀ (hH z.1), one_mul]
  have hz₂ : Z₂ - S U = dt w := by
    rw [hu]
    change dt w + S w - S w = dt w
    exact add_sub_cancel_right _ _
  have hp := physicalLevelOperator_sub hB hg hV b hw
    (contDiff_physicalLevelKernelTest hk hw hwc)
  have hhigh : P (Q w) z - Q (P w) z =
      -(P (physicalLevelKernelTest k w) z - physicalLevelKernelTest k (P w) z) := by
    have hpz := congrFun hp z
    change P (Q w) z = P w z - P (physicalLevelKernelTest k w) z at hpz
    rw [hpz]
    change _ - (P w z - physicalLevelKernelTest k (P w) z) = _
    ring
  rw [hhigh, hz₂, hu]
  have h := physicalLevelOperator_kernel_commutator_integrals hB hg hV hw hwc hk b a x
  dsimp only [P, z, F₀, F₁, T, dx, β, γ, m, ℓ, W, c, dt, d] at h ⊢
  rw [h]
  simp only [Finset.sum_add_distrib]
  ring

end NLW
