module

public import NLW.Acoustic.VanishCloseRowsPhase
public import NLW.Acoustic.VanishCloseFixedRowsLimit

import NLW.Acoustic.VanishCloseFixedRowsCurves
import NLW.Acoustic.VanishCloseFixedRowsFields
import NLW.Acoustic.VanishCloseFixedRowsTime
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rows at fixed times for converging coefficients

Lemmas 8.8 and 8.9. Consider a sequence of tests `v_n` at scales `h_n → 0`, and coefficients whose
metric converges, with eight position derivatives, to a metric depending on the phase, uniformly on
the times at which the pair does not vanish. If the pair `(⟨ξ⟩ v̂, Π₁ (D v)^)` and the saturated
carrier norm of `D v` are bounded, then the rows at fixed times hold above every slot `a₀`, provided
the transition level `η` of the cutoff `Π₁` is small with respect to `a₀`.

* `exists_vanishCloseFixedTimeRows`: the rows.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "PairOp" => Pair →L[ℂ] Pair
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem fixedRows_scale_mem {h δ t : ℝ} (hh : 0 < h) (hδ : 0 < δ) (ht : 0 ≤ t) (hh₁ : h ≤ 1) :
    carrierScale h δ t ∈ Ioc (0 : ℝ) 1 ∧ carrierScale h δ t ≤ h := by
  have h₁ : carrierScale h δ t ≤ h := by
    change h * Real.exp (-δ * t) ≤ h
    refine mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr ?_)
    nlinarith
  exact ⟨⟨mul_pos hh (Real.exp_pos _), h₁.trans hh₁⟩, h₁⟩

/-- The norm on a set of times is at most the norm on all times. -/
private theorem fixedRows_lpNorm_restrict_le {f : ℝ → ℝ} (hf : MemLp f 2 volume) (s : Set ℝ) :
    lpNorm f 2 (volume.restrict s) ≤ lpNorm f 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Lemmas 8.8 and 8.9: the rows at fixed times for coefficients whose metric converges. The tests
are supported at slots in an interval `[a, b₁]` with `a₀ ≤ a` and `b₁ < 1`. The cutoff `Π₁` has its
transition at `η ≤ H ⟨ξ⟩ ≤ 2 η`, and `4 η ≤ a₀ / √β`. So the slots of the tests lie above the
transition: there the cutoff is one, and the terms with its derivatives are separated from the
tests. The bounds of the pair and of the saturated velocity are the ones of Lemma 8.2. -/
theorem exists_vanishCloseFixedTimeRows {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    {outer κ β r : ℝ} {B b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    (hB : FixedRowsFrame outer κ β B) (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : a₀ < 1) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) (hηc : 4 * η ≤ a₀ / Real.sqrt β)
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n t, phase n t ∈ weylPhaseTorus)
    (hpm : ∀ n, Measurable (phase n)) {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → CT → ℝ} (hco : FixedRowsCoefficients r b phase S D g)
    {v : ℕ → CT → ℂ} (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hc : ∀ n, HasCompactSupport (v n)) {τ : ℕ → ℝ}
    {K : ℝ} :
    let U (n : ℕ) := rowsPair (rowsBracketField (v n))
      (vanishClosePositiveTransport η (carrierScale (h n) δ) (D n) (v n))
    let W (n : ℕ) := rowsPair (rowsFirstRate δ (h n) (v n)) (rowsSecondRate η δ (h n) (D n) (g n)
      (fun t ↦ V (1 / (δ * carrierScale (h n) δ t))) (v n))
    (∀ n, ∀ t ∈ Icc 0 (τ n), t ∉ S n → U n t = 0) →
    (∀ n, MemLp (U n) 2 (volume.restrict (Ioc 0 (τ n))) ∧
      lpNorm (U n) 2 (volume.restrict (Ioc 0 (τ n))) ≤ K) →
    (∀ n, MemLp (W n) 2 (volume.restrict (Ioc 0 (τ n)))) →
    (∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTransport (D n) (v n)) z) 2 MST ≤ K) →
    ∀ {f ρ : (Carrier outer) → ℝ},
    (∀ x : Carrier outer, f x = 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) /
        Real.sqrt (vanishCloseQuad (B (x.val.1, x.val.2.1)) x.val.2.2.1))) →
    (∀ x : Carrier outer,
      ρ x = Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1)) →
    VanishCloseFixedTimeRows V hB.outer_pos B phase δ h U W τ f ρ a₀ := by
  intro U W hS hU hW hsat f ρ hf hρ φ a b₁ R ha₀a ha hb₁ hφ hφs hR hper hherm ε hε
  have hκ := hB.pos
  have hK₀ : 0 ≤ K := lpNorm_nonneg.trans (hU 0).2
  -- the slots
  let b₂ := max a₀ b₁
  have hb₂ : b₂ < 1 := max_lt ha₁ hb₁
  have hab₂ : a₀ ≤ b₂ := le_max_left _ _
  have hφs' (x : WeylTestAmbient) (hx : φ x ≠ 0) : x ∈ fixedRowsSlots a₀ b₂ :=
    ⟨ha₀a.trans (hφs x hx).1, (hφs x hx).2.trans (le_max_right _ _)⟩
  let c₂ := b₂ / (1 - b₂) / Real.sqrt κ
  have hc₂ : 0 ≤ c₂ := div_nonneg (div_nonneg (ha₀.le.trans hab₂) (by linarith)) (Real.sqrt_nonneg _)
  -- the profiles
  have hper' : Periodic (deriv R) (2 * Real.pi) := fun t ↦ by
    refine (deriv_comp_add_const (f := R) (2 * Real.pi) t).symm.trans ?_
    exact congrArg (fun f : ℝ → CMat ↦ deriv f t) (funext hper)
  have hR' : Continuous (deriv R) := hR.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀, hM⟩ := exists_fixedRows_profile_bound hR.continuous hper
  obtain ⟨M₁, hM₁, hM'⟩ := exists_fixedRows_profile_bound hR' hper'
  obtain ⟨V₁, hV₁⟩ := (hV.isBounded_of_continuous Real.two_pi_pos.ne' V.continuous).exists_norm_le
  have hV₁' (t : ℝ) : |V t| ≤ V₁ := hV₁ _ (mem_range_self t)
  have hV₁₀ : 0 ≤ V₁ := (abs_nonneg _).trans (hV₁' 0)
  -- the constants which do not depend on the smooth metric
  obtain ⟨L₀, happ⟩ := exists_fixedRows_approximation hB.le_one hb
  obtain ⟨C₀, hC₀, huni⟩ := exists_fixedRows_uniform hB hφ L₀
  obtain ⟨CF, hCF, hdef⟩ := fixedRowsSlicePotential_sub_amp (r + 1)
  obtain ⟨CD, hCD, hdrift⟩ := hco.drift_bound
  have hd₀ : 0 ≤ fixedRowsDefect c₂ := by
    have := fixedRowsMass_nonneg
    unfold fixedRowsDefect
    positivity
  -- the smooth metric
  obtain ⟨x₀, hx₀, hx₀κ, hx⟩ := exists_fixedRows_small ![1 / κ, 2 * Real.pi / κ / κ, CF * 2,
    4 * K * (4 * M₀ * (fixedRowsDefect c₂ * (C₀ * (CF * 2))))]
    (lt_min one_pos (half_pos hε)) (half_pos hκ)
  have hx₁ : x₀ / κ ≤ ε := by
    have h₁ := (hx 0).trans (min_le_right _ _)
    simp only [Matrix.cons_val] at h₁
    calc
      _ = 1 / κ * x₀ := by ring
      _ ≤ _ := by linarith
  have hx₂ : 2 * Real.pi * (x₀ / κ) / κ ≤ ε := by
    have h₁ := (hx 1).trans (min_le_right _ _)
    simp only [Matrix.cons_val] at h₁
    calc
      _ = 2 * Real.pi / κ / κ * x₀ := by ring
      _ ≤ _ := by linarith
  let ε' := CF * (2 * x₀)
  have hε' : ε' ≤ 1 := by
    have h₁ := (hx 2).trans (min_le_left _ _)
    simp only [Matrix.cons_val] at h₁
    calc
      _ = CF * 2 * x₀ := by ring
      _ ≤ _ := h₁
  let d := 4 * M₀ * (fixedRowsDefect c₂ * (C₀ * ε'))
  have hd : 0 ≤ d := by positivity
  have hdε : 4 * d * K ≤ ε / 2 := by
    have h₁ := (hx 3).trans (min_le_right _ _)
    simp only [Matrix.cons_val] at h₁
    calc
      _ = 4 * K * (4 * M₀ * (fixedRowsDefect c₂ * (C₀ * (CF * 2)))) * x₀ := by
        simp only [d, ε']
        ring
      _ ≤ _ := h₁
  obtain ⟨b', Cp, hb', hb'r, hb'j, hb'L⟩ := happ x₀ hx₀ hx₀κ
  have hsm : FixedRowsSmooth κ B b' φ := fixedRowsSmooth hκ hB.smooth hb'.smooth ha₀ hb₂ hφ hφs'
  refine ⟨fixedRowsFactor κ B b', fixedRowsRatio κ b', contDiff_fixedRowsFactor hκ hB.smooth hb'.smooth,
    contDiff_fixedRowsRatio hκ hb'.smooth, fixedRowsFactor_pos hκ, fun x ↦ (fixedRowsRatio_pos hκ b' x).ne',
    fun x ↦ ?_, ?_⟩
  · have hxp : x.val.1 ∈ weylPhaseTorus := x.property.1
    have hxd : ‖x.val.2.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property.2.2.1
    have hbb : ‖b' (x.val.1, x.val.2.1) - b (x.val.1, x.val.2.1)‖ ≤ x₀ := by
      have := hb'j _ hxp x.val.2.1 0 (Nat.zero_le _)
      rwa [norm_iteratedFDeriv_zero] at this
    rw [hf, hρ]
    exact ⟨(abs_fixedRowsFactor_sub_le hκ hB.le_one hxd (hB.lower _ hxp _ _) (hb.lower _ hxp _ _)
      (hb'.lower _ hxp _ _) hbb).trans hx₂, (abs_fixedRowsRatio_sub_le hκ hB.le_one hxd
        (hb.lower _ hxp _ _) (hb'.lower _ hxp _ _) hbb).trans hx₁⟩
  -- the constants of the smooth metric
  have hCD' : 0 ≤ 3 * (CD * (2 * Real.pi)) := by positivity
  obtain ⟨C₃, hbd⟩ := exists_fixedRowsBounded hB hsm
  obtain ⟨K₁, hK₁, htime⟩ := exists_fixedRows_time_bound hB hb' ha₀ le_rfl hab₂ hb₂ hφ hφs' hη
    (hη₁.trans (by norm_num)) hηc hCD' hV₁₀ hM₀
  have hsmall : Tendsto (fun n ↦ 6 * K * K₁ * h n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hh₀.const_mul (6 * K * K₁)
  filter_upwards [hco.metric_tendsto x₀ hx₀, hh₀.eventually (eventually_le_nhds one_pos),
    hsmall.eventually (eventually_le_nhds (half_pos hε))] with n hn₁ hn₂ hn₃
  intro Q T L H eval hQ hT hL
  let θ (t : ℝ) : ℝ := 1 / (δ * H t)
  let J₀ : Set ℝ := Ioc 0 (τ n)
  have hHt (t : ℝ) (ht : t ∈ Icc 0 (τ n)) : H t ∈ Ioc (0 : ℝ) 1 ∧ H t ≤ h n :=
    fixedRows_scale_mem (hh n) hδ ht.1 hn₂
  have hHp (t : ℝ) : 0 < H t := mul_pos (hh n) (Real.exp_pos _)
  have hHc : Continuous H :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hθc : Continuous θ :=
    continuous_const.div (continuous_const.mul hHc) fun t ↦ (mul_pos hδ (hHp t)).ne'
  have hBd (t : ℝ) (ht : t ∈ Icc 0 (τ n)) := hbd (H t) (hHt t ht).1 (phase n t) (hp n t)
  let E (M : ℝ → CMat) (t : ℝ) := fixedRowsWeightEntry hB.outer_pos κ B b' φ (phase n t) (H t) (M (θ t))
  let P (t : ℝ) := fixedRowsRowEntry hB.outer_pos κ B b' φ (phase n t) (H t) (R (θ t)) (V (θ t))
  let P' (t : ℝ) := fixedRowsColEntry hB.outer_pos κ B b' φ (phase n t) (H t) (R (θ t)) (V (θ t))
  -- the three operators
  have eQ (t : ℝ) (ht : t ∈ Icc 0 (τ n)) : Q t = slotCovMatrixOp (E R t) :=
    (hQ t).unique (represents_fixedRows_weight hB (hp n t) (hHp t).le hsm (hBd t ht) (R (θ t)))
  have eT (t : ℝ) (ht : t ∈ Icc 0 (τ n)) : T t = slotCovMatrixOp (E (deriv R) t) :=
    (hT t).unique (represents_fixedRows_weight hB (hp n t) (hHp t).le hsm (hBd t ht) (deriv R (θ t)))
  have eL (t : ℝ) (ht : t ∈ Icc 0 (τ n)) :
      L t = slotCovMatrixOp fun i j ↦ E (deriv R) t i j + P t i j + P' t i j := by
    have h₁ := (hL t).unique (represents_fixedRows_gap hB (hp n t) (hHp t).le hsm (hBd t ht) V ha₀ hb₂
      hφs' R (vanishCloseGapAngle δ (h n) t))
    rw [h₁, periodic_vanishCloseGapAngle hper, periodic_vanishCloseGapAngle hper',
      periodic_vanishCloseGapAngle hV]
  -- the curves
  have hrep (i : Fin 2) := rowsPair_ae_slices (g := g n) (δ := δ) hη hη₁ (hh n) (hco.drift_smooth n)
    (hco.metric_smooth n) (V.continuous.comp hθc) (hv n) (hc n) i
  have hent {M : ℝ → CMat} (hM : Continuous M) (i j : Fin 2) : Measurable fun t ↦ M (θ t) i j :=
    ((continuous_apply j).comp ((continuous_apply i).comp (hM.comp hθc))).measurable
  have hcur {M : ℝ → CMat} (hM : Continuous M) {m : ℝ} (hm : ∀ t i j, ‖M t i j‖ ≤ m)
      {f : Fin 2 → ST → ℂ} (hf : ∀ i, Measurable (f i)) {u : ℝ → Pair}
      (hu : ∀ t i, u t i =ᵐ[volume] fun x ↦ f i (t, x)) (hu₂ : MemLp u 2 (volume.restrict J₀)) :=
    memLp_fixedRows_entries (M := fun t ↦ M (θ t)) (V := fun t ↦ V (θ t)) measurableSet_Ioc
      hB.smooth.continuous hsm (hpm n) hHc.measurable (fun t ht ↦ hBd t (Ioc_subset_Icc_self ht))
      (hent hM) (fun t ↦ hm (θ t)) (V.continuous.comp hθc).measurable (fun t ↦ hV₁' (θ t)) hf hu hu₂
  obtain ⟨-, cP, cP'⟩ := hcur hR.continuous hM (fun i ↦ (hrep i).1) (fun t i ↦ ((hrep i).2.2 t).1)
    (hU n).1
  obtain ⟨cT, -, -⟩ := hcur hR' hM' (fun i ↦ (hrep i).1) (fun t i ↦ ((hrep i).2.2 t).1) (hU n).1
  obtain ⟨cQ, -, -⟩ := hcur hR.continuous hM (fun i ↦ (hrep i).2.1) (fun t i ↦ ((hrep i).2.2 t).2)
    (hW n)
  have hae {f f' : ℝ → Pair} (hf : MemLp f 2 (volume.restrict J₀)) (he : ∀ t ∈ J₀, f t = f' t) :
      MemLp f' 2 (volume.restrict J₀) :=
    hf.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono he)
  have mQ : MemLp (fun t ↦ Q t (W n t)) 2 (volume.restrict J₀) :=
    hae cQ fun t ht ↦ (congrArg (fun A : PairOp ↦ A (W n t)) (eQ t (Ioc_subset_Icc_self ht))).symm
  have mG : MemLp (fun t ↦ T t (U n t) + Q t (W n t) - L t (U n t)) 2 (volume.restrict J₀) := by
    refine hae ((cT.add cQ).sub ((cT.add cP).add cP')) fun t ht ↦ ?_
    have hs : slotCovMatrixOp (fun i j ↦ E (deriv R) t i j + P t i j + P' t i j) =
        slotCovMatrixOp (E (deriv R) t) + slotCovMatrixOp (P t) + slotCovMatrixOp (P' t) := by
      rw [← map_add, ← map_add]
      rfl
    rw [eQ t (Ioc_subset_Icc_self ht), eT t (Ioc_subset_Icc_self ht), eL t (Ioc_subset_Icc_self ht), hs]
    rfl
  -- the saturated velocity
  have hTv : IsTest (scalarTransport (D n) (v n)) := isTest_transport (hco.drift_smooth n) ⟨hv n, hc n⟩
  obtain ⟨hsl, hs₂, hsn⟩ := memLp_fixedRowsSaturated hHc.measurable hHp hTv.1 hTv.2
  let a₂ (t : ℝ) := fixedRowsSaturated H (scalarTransport (D n) (v n)) t
  have ha₂ (t : ℝ) : 0 ≤ a₂ t := lpNorm_nonneg
  have ha₂K : lpNorm a₂ 2 (volume.restrict J₀) ≤ K :=
    (fixedRows_lpNorm_restrict_le hs₂ J₀).trans (hsn.trans_le (hsat n))
  -- the error
  have hk : 0 ≤ K₁ * h n := mul_nonneg hK₁ (hh n).le
  let e₁ := 2 * (K₁ * h n + d + K₁ * h n)
  let e₂ := 2 * (K₁ * h n + d)
  have he₁ : 0 ≤ e₁ := by positivity
  have he₂ : 0 ≤ e₂ := by positivity
  have hUn : lpNorm (fun t ↦ ‖U n t‖) 2 (volume.restrict J₀) ≤ K :=
    (lpNorm_norm (hU n).1.aestronglyMeasurable 2).trans_le (hU n).2
  obtain ⟨he, heε⟩ := fixedRows_lpNorm_combination (hU n).1.norm (hs₂.restrict J₀) he₁ he₂ hUn ha₂K
  have hfin : (e₁ + e₂) * K ≤ ε := by
    calc
      _ = 6 * K * K₁ * h n + 4 * d * K := by simp only [e₁, e₂]; ring
      _ ≤ _ := by linarith
  obtain ⟨-, A₀, hA₀⟩ := exists_fixedRows_slice_decay (hv n) (hc n)
  obtain ⟨hYm, A₁, hA₁⟩ := exists_fixedRows_slice_decay hTv.1 hTv.2
  have hq (t : ℝ) (ht : t ∈ J₀) : |(inner ℂ (U n t) (T t (U n t) + Q t (W n t) - L t (U n t))).re +
      (inner ℂ (U n t) (Q t (W n t))).re| ≤ (e₁ * ‖U n t‖ + e₂ * a₂ t) * ‖U n t‖ := by
    have ht' := Ioc_subset_Icc_self ht
    by_cases hts : t ∈ S n
    · obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := hn₁ t hts
      have hsb : ContDiff ℝ 8 fun y ↦ b (phase n t, y) :=
        hb.smooth.comp (contDiff_const.prodMk contDiff_id)
      have hsb' : ContDiff ℝ 8 fun y ↦ b' (phase n t, y) :=
        (contDiff_infty.mp hb'.smooth 8).comp (contDiff_const.prodMk contDiff_id)
      have hjet (m : ℕ) (hm : m ≤ 8) (y : Space) :
          ‖iteratedFDeriv ℝ m (fun y ↦ G y - b' (phase n t, y)) y‖ ≤ 2 * x₀ := by
        have := fixedRows_jet_sub (hG₂.sub hsb) (hsb'.sub hsb) hm (hG₄ m hm y)
          (hb'j _ (hp n t) y m hm)
        simpa only [sub_sub_sub_cancel_right, ← two_mul] using this
      have hpot := hdef hG₁ hG₂ hsb' (fun y hy ↦ hG₃ y (by linarith)) (hb'r (phase n t)) hjet
      obtain ⟨hk₁, hk₂⟩ := fixedRowsSliceDrift_bounds hCD (hdrift n t hts)
      have hrep' (i : Fin 2) (x : Space) := fixedRowsPairField_eq (η := η) (δ := δ) (h := h n)
        (hco.drift_smooth n) (hco.drift_support n) (hco.metric_smooth n) (hco.metric_support n) (V ∘ θ)
        (hv n) (hc n) t i x
      have hmain := htime (H t) (hHt t ht').1 (phase n t) (hp n t)
        (huni b' hb'.smooth hb'L (H t) (hHt t ht').1 (phase n t) (hp n t)) hk₁ hk₂ hε' (hV₁' (θ t))
        hpot (hherm (θ t)) (hM (θ t)) (deriv R (θ t))
        ((exists_fixedRows_slice_decay (hv n) (hc n)).1 t) (hYm t)
        (A := max A₀ A₁) (fun x ↦ (hA₀ t x).2.trans (le_max_left _ _))
        (fun x ↦ (hA₁ t x).1.trans (le_max_right _ _)) (hsl t) (U := U n t) (v := W n t)
        (fun i ↦ ((hrep i).2.2 t).1.trans (.of_forall fun x ↦ (hrep' i x).1))
        (fun i ↦ ((hrep i).2.2 t).2.trans (.of_forall fun x ↦ (hrep' i x).2))
      rw [eT t ht', eQ t ht', eL t ht']
      refine hmain.trans ?_
      have hn₀ : 0 ≤ ‖U n t‖ := norm_nonneg _
      have hK₁h : K₁ * H t ≤ K₁ * h n := mul_le_mul_of_nonneg_left (hHt t ht').2 hK₁
      have hmono : (K₁ * H t + d) * (‖U n t‖ + a₂ t) + K₁ * H t * ‖U n t‖ ≤
          (K₁ * h n + d) * (‖U n t‖ + a₂ t) + K₁ * h n * ‖U n t‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hK₁h le_rfl) (add_nonneg hn₀ (ha₂ t)))
          (mul_le_mul_of_nonneg_right hK₁h hn₀)
      calc
        _ ≤ 2 * (((K₁ * h n + d) * (‖U n t‖ + a₂ t) + K₁ * h n * ‖U n t‖) * ‖U n t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hn₀) zero_le_two
        _ = _ := by simp only [e₁, e₂]; ring
    · rw [hS n t ht' hts, inner_zero_left, inner_zero_left, norm_zero, mul_zero, Complex.zero_re,
        add_zero, abs_zero]
  obtain ⟨w, hw₁, hw₂, hw₃, hw₄⟩ := exists_fixedRows_correction (Q := Q) (U := U n) (W := W n)
    (hU n).1 mG mQ (fun t ht ↦ by
      rw [eQ t ht]
      exact inner_fixedRows_weight (hBd t ht) (hherm (θ t)) (U n t) (W n t)) he hq
  have hcomm : (fun t ↦ T t (U n t) + w t + Q t (W n t) - L t (U n t)) =
      fun t ↦ w t + (T t (U n t) + Q t (W n t) - L t (U n t)) := funext fun t ↦ by abel
  refine ⟨w, hw₁, hw₂, ?_, ?_⟩
  · rw [hcomm]
    exact hw₃
  · rw [hcomm]
    exact hw₄.trans (heε.trans hfin)

end NLW
