module

public import NLW.Acoustic.GraphTrialEvaluatedJets
public import NLW.Acoustic.GraphTrialPhysicalDecay
public import NLW.Acoustic.GraphTrialUncutBounds

import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Actual clocked graph-trial source

The uncut source uses the same smoothed graph and wave as the spatial jet
estimates. The independent clocks can be centered before cancellation.
-/

public section

namespace NLW

open Set Filter Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "AP" => (ℝ × ST) × ℝ
local notation "Clock" E => (E × ℝ × ℝ) × ST

section ClockTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem clockResidual_translate (p : ℕ) (rate : E) (δ : ℝ)
    {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (g : ST → ℝ)
    (V : (Clock E) → ℝ) (q : Clock E) (c : Clock E) (hc : c.1.2.1 = 0)
    (hz : c.2 = 0) (hm : ∀ᶠ y in 𝓝 q.2, 0 ≤ physicalGraphMass g y) :
    graphTrialClockResidual p rate h δ g V (c + q) =
      graphTrialClockResidual p rate h' δ g (fun r ↦ V (c + r)) q := by
  let A := graphTrialAmplitude p g h δ
  let A' := graphTrialAmplitude p g h' δ
  let C := (h' / h) ^ (2 / ((p : ℝ) - 1))
  let U := fun r : Clock E ↦ A r.2 * V r
  let U' := fun r : Clock E ↦ A' r.2 * V (c + r)
  let D := graphTrialScaledDerivative rate δ g
  have hC : C ≠ 0 := (Real.rpow_pos_of_pos (div_pos hh' hh) _).ne'
  have hA : A =ᶠ[𝓝 q.2] fun y ↦ C * A' y := by
    filter_upwards [hm] with y hy
    change (physicalGraphMass g y / (h * Real.exp (-δ * y.1))) ^ _ =
      C * (physicalGraphMass g y / (h' * Real.exp (-δ * y.1))) ^ _
    dsimp only [C]
    rw [← Real.mul_rpow (div_nonneg hh'.le hh.le)
      (div_nonneg hy (mul_pos hh' (Real.exp_pos _)).le)]
    congr 1
    field_simp [hh.ne', hh'.ne', Real.exp_ne_zero]
  have ht (r : Clock E) : (c + r).2 = r.2 := by rw [Prod.snd_add, hz, zero_add]
  have hs (r : Clock E) : (c + r).1.2.1 = r.1.2.1 := by
    rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, hc, zero_add]
  have hvec (v : ST) (r : Clock E) :
      graphTrialScaledVector rate δ g v (c + r) = graphTrialScaledVector rate δ g v r := by
    simp only [graphTrialScaledVector, ht, hs]
  have hD (v : ST) (F : (Clock E) → ℝ) (r : Clock E) :
      D v F (c + r) = D v (fun s ↦ F (c + s)) r := by
    simp only [D, graphTrialScaledDerivative, fderiv_comp_add_left, hvec]
  have hDU (v : ST) {F F' : (Clock E) → ℝ}
      (he : (fun r ↦ F (c + r)) =ᶠ[𝓝 q] fun r ↦ C * F' r) :
      (fun r ↦ D v F (c + r)) =ᶠ[𝓝 q] fun r ↦ C * D v F' r := by
    filter_upwards [he.eventuallyEq_nhds] with r hr
    rw [hD]
    change fderiv ℝ (fun s ↦ F (c + s)) r (graphTrialScaledVector rate δ g v r) = _
    rw [hr.fderiv_eq, show (fun r ↦ C * F' r) = C • F' from rfl, fderiv_const_smul_field]
    rfl
  have hU : (fun r ↦ U (c + r)) =ᶠ[𝓝 q] fun r ↦ C * U' r := by
    filter_upwards [hA.comp_tendsto continuous_snd.continuousAt] with r hr
    change A r.2 = C * A' r.2 at hr
    simp only [U, U', ht, hr, mul_assoc]
  have he (v : ST) :
      D v (D v U) (c + q) +
          δ * (c + q).1.2.1 * (graphPhysicalVector g v (c + q).2).1 * D v U (c + q) =
        C * (D v (D v U') q +
          δ * q.1.2.1 * (graphPhysicalVector g v q.2).1 * D v U' q) := by
    rw [(hDU v (hDU v hU)).eq_of_nhds, (hDU v hU).eq_of_nhds, hs, ht]
    ring
  change graphWaveTrace _ / (physicalGraphMass g (c + q).2 ^ 2 * A (c + q).2) +
      V (c + q) ^ p = graphWaveTrace _ / (physicalGraphMass g q.2 ^ 2 * A' q.2) +
        V (c + q) ^ p
  rw [funext he, ht, hA.eq_of_nhds]
  rw [show (fun v : ST ↦ C * (D v (D v U') q +
    δ * q.1.2.1 * (graphPhysicalVector g v q.2).1 * D v U' q)) =
      C • (fun v ↦ D v (D v U') q +
        δ * q.1.2.1 * (graphPhysicalVector g v q.2).1 * D v U' q) from rfl,
    map_smul, smul_eq_mul, mul_left_comm (physicalGraphMass g q.2 ^ 2) C,
    mul_div_mul_left _ _ hC]

/-- Rebase an independent clock to the exponential scale and translate its
angles by constants. The normalized residual is invariant under this change. -/
theorem graphTrialIndependentResidual_eq_lifted
    {p : ℕ} (rate : E) {h δ H a θ : ℝ} (hh : 0 < h) (hH : 0 < H) (ha : 0 ≤ a)
    (η : E) (x : Space) (Ψ : (E × ℝ) × ST → ℝ) (V : (Clock E) → ℝ)
    (hV : ContDiffOn ℝ ∞ V {q | 0 < q.1.2.1}) :
    let q : Clock E := ((η, H, θ), (a, x))
    let g := graphTrialAnchoredGraph rate δ Ψ q
    let ψ := fun r : Point ↦ Ψ ((η + (r.1.1 - a) • rate, r.2), r.1)
    let v := fun t (r : Point) ↦ V ((η + (r.1.1 - a) • rate, r.2, t), r.1)
    ContDiffOn ℝ ∞ ψ (univ ×ˢ Ioi 0) →
    0 < phaseGraphSlope 1 g (a, x) → 0 < physicalGraphRadicand g (a, x) →
    graphTrialIndependentResidual p rate h δ Ψ V q =
      graphTrialResidual p δ ψ v θ ((a, x), H) := by
  dsimp only
  intro hψ hw hr
  let q : Clock E := ((η, H, θ), (a, x))
  let g := graphTrialAnchoredGraph rate δ Ψ q
  let ψ := fun r : Point ↦ Ψ ((η + (r.1.1 - a) • rate, r.2), r.1)
  let h' := H * Real.exp (δ * a)
  have hh' : 0 < h' := mul_pos hH (Real.exp_pos _)
  have hscale (y : ℝ) : acousticScale h' δ y = H * Real.exp (-δ * (y - a)) := by
    simp only [h', acousticScale, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hg : g = ψ ∘ graphTrialClockRestriction h' δ := by
    funext y
    change Ψ ((η + (y.1 - a) • rate, H * Real.exp (-δ * (y.1 - a))), y) =
      Ψ ((η + (y.1 - a) • rate, acousticScale h' δ y.1), y)
    rw [hscale]
  have hgc : ContDiff ℝ ∞ g := by
    rw [hg, contDiff_iff_contDiffAt]
    intro y
    have hy : graphTrialClockRestriction h' δ y ∈ (univ : Set ST) ×ˢ Ioi (0 : ℝ) :=
      ⟨mem_univ _, mul_pos hh' (Real.exp_pos _)⟩
    exact (hψ.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hy)).comp y
      (contDiffAt_id.prodMk (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_fst).exp))
  have hpatch : graphTrialPatched h' δ g ψ = g := by
    funext y
    rw [graphTrialPatched]
    have hz : ψ ∘ graphTrialClockRestriction h' δ - g = 0 := by
      funext z
      exact sub_eq_zero.mpr (congrFun hg z).symm
    rw [hz]
    simp [trialGraphPerturbation]
  let c : Clock E := ((η - a • rate, 0, θ - acousticFastPhase h' δ a), 0)
  let q' := graphTrialClock rate h' δ (a, x)
  have hq : c + q' = q := by
    have hHa : acousticScale h' δ a = H := by simp [hscale]
    simp [c, q', q, graphTrialClock, hHa, sub_add_cancel]
  have hmass : ∀ᶠ y in 𝓝 q'.2, 0 ≤ physicalGraphMass g y := by
    have hw' : 0 < phaseGraphSlope 1 g (a, x) := hw
    have hr' : 0 < physicalGraphRadicand g (a, x) := hr
    change ∀ᶠ y in 𝓝 (a, x), 0 ≤ physicalGraphMass g y
    filter_upwards [((contDiffAt_physicalGraphMass_sigma p hgc.contDiffAt hr' hw').1.continuousAt
      (Ioi_mem_nhds (show 0 < physicalGraphMass g (a, x) from
        mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr') hw'))))] with y hy
    exact hy.le
  let V' : (Clock E) → ℝ := fun r ↦ V (c + r)
  have hV' : ContDiffOn ℝ ∞ V' {q | 0 < q.1.2.1} :=
    hV.comp (f := fun r : Clock E ↦ c + r) (contDiff_const.add contDiff_id).contDiffOn
      (fun r hr ↦ by simpa [c] using hr)
  have hpb := graphTrialResidual_eq_clockResidual (p := p) rate hh' hgc hψ ha hV'
    (by rwa [hpatch]) (by rwa [hpatch])
  rw [hpatch] at hpb
  change graphTrialClockResidual p rate h δ g V q = _
  rw [← hq, clockResidual_translate p rate δ hh hh' g V q' c rfl rfl hmass, ← hpb]
  have hscale₀ : graphTrialClockRestriction h' δ (a, x) = ((a, x), H) := by
    change ((a, x), acousticScale h' δ a) = ((a, x), H)
    simp [hscale]
  rw [hscale₀]
  have hphase (t : ℝ) :
      (fun r : Point ↦ V' (graphTrialProfileOrbit rate t r)) =
        fun r ↦ V ((η + (r.1.1 - a) • rate, r.2,
          t + (θ - acousticFastPhase h' δ a)), r.1) := by
    funext r
    simp only [V', graphTrialProfileOrbit, c, Prod.mk_add_mk, zero_add]
    rw [sub_smul]
    have ht : θ - acousticFastPhase h' δ a + t = t + (θ - acousticFastPhase h' δ a) :=
      add_comm _ _
    have hη : η - a • rate + r.1.1 • rate = η + (r.1.1 • rate - a • rate) := by abel
    rw [ht, hη]
  change graphTrialResidual p δ ψ (fun t r ↦ V' (graphTrialProfileOrbit rate t r))
    (acousticFastPhase h' δ a) ((a, x), H) = _
  rw [funext hphase]
  let v := fun t (r : Point) ↦ V ((η + (r.1.1 - a) • rate, r.2, t), r.1)
  let t₀ := acousticFastPhase h' δ a
  let shift := θ - t₀
  change graphTrialResidual p δ ψ (fun t ↦ v (t + shift)) t₀ ((a, x), H) =
    graphTrialResidual p δ ψ v θ ((a, x), H)
  have ht : t₀ + shift = θ := by dsimp only [shift]; ring
  have hd (r : Point) : (fun t ↦ deriv (fun u ↦ v (u + shift) r) t) =
      fun t ↦ deriv (fun u ↦ v u r) (t + shift) :=
    funext (fun t ↦ deriv_comp_add_const (fun u ↦ v u r) shift t)
  have hdd : deriv (fun t ↦ deriv (fun u ↦ v u ((a, x), H)) (t + shift)) t₀ =
      deriv (fun t ↦ deriv (fun u ↦ v u ((a, x), H)) t) (t₀ + shift) :=
    deriv_comp_add_const (fun t ↦ deriv (fun u ↦ v u ((a, x), H)) t) shift t₀
  unfold graphTrialResidual
  simp only [hd, hdd, ht]

end ClockTransport

section PolynomialJets

variable {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem coefficient_selfComparison {x : I → Y} {n : ℕ} {f : Y → ℝ}
    (hf : ContDiff ℝ n f) (hb : ∀ k ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ B) :
    TrialJetComparison x (fun _ ↦ 0) n (fun _ ↦ f) (fun _ ↦ f) := by
  classical
  choose B hB using hb
  let C := ∑ k : Fin (n + 1), B k (Nat.le_of_lt_succ k.isLt)
  have hn (k : Fin (n + 1)) : 0 ≤ B k (Nat.le_of_lt_succ k.isLt) :=
    (norm_nonneg _).trans (hB _ _ 0)
  refine ⟨fun _ ↦ hf.contDiffAt, fun _ ↦ hf.contDiffAt, ⟨C, Finset.sum_nonneg (fun k _ ↦ hn k), ?_⟩⟩
  intro i k hk
  let j : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hC : B k hk ≤ C := Finset.single_le_sum (fun l _ ↦ hn l) (Finset.mem_univ j)
  exact ⟨(hB k hk _).trans hC, (hB k hk _).trans hC, by simp⟩

private theorem trialPolynomial_selfComparison {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (f : ι → Y → ℝ) {n : ℕ} (x : I → X × ℝ) (c : I → Y) (L : X →L[ℝ] Y)
    (hH : ∀ i, (x i).2 ∈ Icc (0 : ℝ) 1)
    (hf : ∀ l ∈ s, ContDiff ℝ n (f l))
    (hb : ∀ l ∈ s, ∀ k ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (f l) y‖ ≤ B) :
    TrialJetComparison x (fun _ ↦ 0) n
      (fun i r ↦ trialUnsmoothedSum s d f r.2 (L r.1 + c i))
      (fun i r ↦ trialUnsmoothedSum s d f r.2 (L r.1 + c i)) := by
  have hzero (i : I) : (0 : ℝ) ≤ 0 := le_rfl
  have hscale : TrialJetComparison (fun i ↦ (x i).2) (fun _ ↦ 0) n
      (fun _ ↦ id) (fun _ ↦ id) :=
    TrialJetComparison.coordinate hzero zero_le_one fun i ↦ by
      rw [Real.norm_of_nonneg (hH i).1]
      exact (hH i).2
  have hproj : TrialJetComparison x (fun _ ↦ 0) n (fun _ r ↦ r.2) (fun _ r ↦ r.2) := by
    simpa only [show (ContinuousLinearMap.snd ℝ X ℝ : X × ℝ → ℝ) = Prod.snd from rfl,
      add_zero, id_eq] using hscale.comp_affine hzero
      (ContinuousLinearMap.snd ℝ X ℝ) (fun _ ↦ 0) (z := x) (fun i ↦ by simp)
  unfold trialUnsmoothedSum
  apply TrialJetComparison.sum s hzero
  intro l hl
  have hc := coefficient_selfComparison (x := fun i ↦ L (x i).1 + c i) (hf l hl) (hb l hl)
  exact (hproj.pow hzero (d l)).mul
    (hc.comp_affine hzero (L.comp (ContinuousLinearMap.fst ℝ X ℝ)) c (fun _ ↦ rfl)) hzero

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
private theorem trialLogDerivative_iterate_polynomial {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → Y → ℝ) (j : ℕ) (H : ℝ) (y : Y) :
    (trialLogDerivative^[j] (fun t ↦ trialUnsmoothedSum s d f t y)) H =
      ∑ l ∈ s, ((d l : ℝ) ^ j * H ^ d l) * f l y := by
  induction j generalizing H with
  | zero => simp [trialUnsmoothedSum]
  | succ j ih =>
    have hd := HasDerivAt.fun_sum (u := s) fun l _ ↦
      ((((hasDerivAt_id' H).pow (d l)).const_mul ((d l : ℝ) ^ j)).mul_const (f l y))
    have hd' := hd.deriv
    simp only [Pi.pow_apply, mul_one] at hd'
    rw [Function.iterate_succ_apply', trialLogDerivative, funext ih, hd', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    cases d l with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

private theorem trialPolynomial_log_bounds {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (f : ι → Y → ℝ) (n : ℕ) (hf : ∀ l ∈ s, ContDiff ℝ n (f l))
    (hb : ∀ l ∈ s, ∀ k ≤ n, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (f l) y‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ j m, j + m ≤ n → ∀ H ∈ Icc (0 : ℝ) 1, ∀ y : Y,
      ‖iteratedFDeriv ℝ m (fun r ↦ (trialLogDerivative^[j]
        (fun t ↦ trialUnsmoothedSum s d f t r)) H) y‖ ≤ C := by
  let K := Icc (0 : ℝ) 1 × Fin (n + 1) × Y
  let α (l : ι) (i : K) := (d l : ℝ) ^ (i.2.1 : ℕ) * (i.1 : ℝ) ^ d l
  have hzero (i : K) : (0 : ℝ) ≤ 0 := le_rfl
  have hcomp : TrialJetComparison (fun i : K ↦ i.2.2) (fun _ ↦ 0) n
      (fun i r ↦ ∑ l ∈ s, α l i * f l r) (fun i r ↦ ∑ l ∈ s, α l i * f l r) := by
    apply TrialJetComparison.sum s hzero
    intro l hl
    have hα (i : K) : ‖α l i‖ ≤ (max 1 (d l : ℝ)) ^ n := by
      have hd : 0 ≤ (d l : ℝ) := Nat.cast_nonneg _
      have hH := i.1.property
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hd _) (pow_nonneg hH.1 _))]
      calc
        _ ≤ (d l : ℝ) ^ (i.2.1 : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hH.1 hH.2) (pow_nonneg hd _)
        _ ≤ (max 1 (d l : ℝ)) ^ (i.2.1 : ℕ) := by
          rw [mul_one]
          exact pow_le_pow_left₀ hd (le_max_right _ _) _
        _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ i.2.1.isLt)
    exact (TrialJetComparison.const hzero (α l) (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
      hα).mul (coefficient_selfComparison (hf l hl) (hb l hl)) hzero
  obtain ⟨C, hC, hCb⟩ := hcomp.bounds
  refine ⟨C, hC, fun j m hjm H hH y ↦ ?_⟩
  simp_rw [trialLogDerivative_iterate_polynomial]
  let i : K := (⟨H, hH⟩, ⟨j, Nat.lt_succ_of_le (by omega)⟩, y)
  exact (hCb i m (by omega)).1

private theorem trialUnsmoothedSum_profile_eq {W : Type*}
    (P : W → ℝ) (wave : ℕ → W → ℝ) (H : ℝ) (y : W) :
    trialUnsmoothedSum (insert 0 (Finset.Icc 2 200)) id (trialGraphCoefficient P wave) H y =
      P y + trialUnsmoothedSum (Finset.Icc 2 200) id wave H y := by
  rw [trialUnsmoothedSum, Finset.sum_insert (by decide)]
  simp only [id_eq, pow_zero, one_mul]
  change P y + (∑ l ∈ Finset.Icc 2 200, H ^ l * trialGraphCoefficient P wave l y) =
    P y + ∑ l ∈ Finset.Icc 2 200, H ^ l * wave l y
  congr 1

end PolynomialJets

section Actual

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The profile chart on a centered slow orbit, with the fast angle independent. -/
@[expose] noncomputable def graphTrialCenteredProfileArgument (rate : E)
    (Q : (E × ℝ) × ST →L[ℝ] W) : ℝ × ST →L[ℝ] W :=
  let S := ContinuousLinearMap.snd ℝ ℝ ST
  Q.comp ((((ContinuousLinearMap.fst ℝ E ST).comp (graphTrialSlowArgument rate)).comp S).prod
    (ContinuousLinearMap.fst ℝ ℝ ST) |>.prod S)

private theorem smoothedProfile_contDiffOn (Q : (E × ℝ) × ST →L[ℝ] W)
    {P : W → ℝ} {wave : ℕ → W → ℝ} (hP : ContDiff ℝ ∞ P)
    (hw : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i)) :
    ContDiffOn ℝ ∞ (graphTrialSmoothedProfile Q P wave) {q | 0 < q.1.2.1} :=
  fun q hq ↦ (contDiffAt_graphTrialSmoothedProfile_of_pos Q hP hw (q := q) hq).contDiffWithinAt

/-- Centering the slow orbit at an independent clock leaves the normalized
residual and its scale unchanged. -/
theorem graphTrialIndependentSmoothedResidual_eq_centered
    {p : ℕ} (rate : E) {h δ H a θ : ℝ} (hh : 0 < h) (hH : 0 < H) (ha : 0 ≤ a)
    (η : E) (x : Space) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : Continuous base) (hc : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i))
    (hP : ContDiff ℝ ∞ P) (hv : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i)) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let q : Clock E := ((η, H, θ), (a, x))
    let g := graphTrialAnchoredGraph rate δ Ψ q
    let gs := trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate))
      (L (η, (a, 0))) (trialSmoothedGraph base corr)
    let vs := trialProfileCoefficientOrbit (graphTrialCenteredProfileArgument rate Q)
      (Q ((η, 0), (a, 0))) (trialSmoothedWave P wave)
    0 < phaseGraphSlope 1 g (a, x) → 0 < physicalGraphRadicand g (a, x) →
    (∀ᶠ r in 𝓝 ((0, x), H), 0 < graphTrialMassSq δ gs r) →
    graphTrialIndependentResidual p rate h δ Ψ V q =
      graphTrialResidual p δ gs vs θ ((0, x), H) := by
  dsimp only
  intro hs hr hm
  let Ψ := graphTrialIndependentSmoothedGraph L base corr
  let V := graphTrialSmoothedProfile Q P wave
  let ψ := fun r : Point ↦ Ψ ((η + (r.1.1 - a) • rate, r.2), r.1)
  let v := fun t (r : Point) ↦ V ((η + (r.1.1 - a) • rate, r.2, t), r.1)
  let gs := trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate))
    (L (η, (a, 0))) (trialSmoothedGraph base corr)
  let vs := trialProfileCoefficientOrbit (graphTrialCenteredProfileArgument rate Q)
    (Q ((η, 0), (a, 0))) (trialSmoothedWave P wave)
  have hgcoeff : ∀ i ∈ insert 0 (Finset.Icc 2 199), Continuous (trialGraphCoefficient base corr i) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [trialGraphCoefficient] using hbase
    · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa [trialGraphCoefficient, hn] using hc i hi
  have hψ : ContDiffOn ℝ ∞ ψ (univ ×ˢ Ioi 0) := by
    let F : Point → ℝ × G := fun r ↦ (r.2, L (η + (r.1.1 - a) • rate, r.1))
    have hF : ContDiff ℝ ∞ F := contDiff_snd.prodMk
      (L.contDiff.comp ((contDiff_const.add ((contDiff_fst.fst.sub contDiff_const).smul
        contDiff_const)).prodMk contDiff_fst))
    exact (contDiffOn_trialSmoothedSum _ _ _ hgcoeff).comp (f := F) hF.contDiffOn
      (fun _ hr ↦ ⟨hr.2, mem_univ _⟩)
  have hgs : ψ ∘ trialGraphTimeShift a = gs := by
    funext r
    have htq : trialGraphTimeShift a r = ((r.1.1 + a, r.1.2), r.2) := by
      rcases r with ⟨⟨t, y⟩, H₀⟩
      simp [trialGraphTimeShift]
    simp only [Function.comp_apply, htq]
    have ht : r.1.1 + a - a = r.1.1 := by ring
    change trialSmoothedGraph base corr r.2 (L (η + (r.1.1 + a - a) • rate,
      (r.1.1 + a, r.1.2))) = trialSmoothedGraph base corr r.2
        (L (r.1.1 • rate, r.1) + L (η, (a, 0)))
    rw [ht, ← map_add]
    rcases r with ⟨⟨t, y⟩, H₀⟩
    simp only [Prod.mk_add_mk, add_zero, add_comm η]
  have hvs (t : ℝ) : v t ∘ trialGraphTimeShift a = vs t := by
    funext r
    have htq : trialGraphTimeShift a r = ((r.1.1 + a, r.1.2), r.2) := by
      rcases r with ⟨⟨t, y⟩, H₀⟩
      simp [trialGraphTimeShift]
    simp only [Function.comp_apply, htq]
    have ht : r.1.1 + a - a = r.1.1 := by ring
    change trialSmoothedWave P wave r.2 (Q ((η + (r.1.1 + a - a) • rate, t),
      (r.1.1 + a, r.1.2))) = trialSmoothedWave P wave r.2
        (Q ((r.1.1 • rate, t), r.1) + Q ((η, 0), (a, 0)))
    rw [ht, ← map_add]
    rcases r with ⟨⟨a₀, y⟩, H₀⟩
    simp only [Prod.mk_add_mk, add_zero, add_comm η]
  have hq : trialGraphTimeShift a ((0, x), H) = ((a, x), H) := by
    simp [trialGraphTimeShift]
  calc
    _ = graphTrialResidual p δ ψ v θ ((a, x), H) :=
      graphTrialIndependentResidual_eq_lifted rate hh hH ha η x Ψ V
        (smoothedProfile_contDiffOn Q hP hv) hψ hs hr
    _ = graphTrialResidual p δ gs vs θ ((0, x), H) := by
      rw [← hq, graphTrialResidual_timeShift p a δ ψ v θ _
        (by rwa [hgs]), hgs]
      simp only [hvs]

/-- The graph and wave on the actual exponential clock satisfy the uncut
source and binomial bounds. The finite correction equations enter at degree
200. Smoothing uses 1101 coefficient derivatives and the Taylor remainder
uses joint orders 304 for the graph and 303 for the profile. -/
theorem exists_graph_trial_actual_source_uncut_bounds
    {p : ℕ} (hp : 1 < p) (rate : E) {h δ t₀ R b ε μ w m : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hε : 0 < ε) (hμ : 0 < μ) (hw : 0 < w) (hm : 0 < m)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hscale : sourceScheduleScale h δ t₀ ≤ min 1 b)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k base x‖ ≤ B)
    (hfC : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr i))
    (hfB : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ x, ‖iteratedFDeriv ℝ k (corr i) x‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hPB : ∀ k : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k P x‖ ≤ B)
    (hvC : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave i))
    (hvB : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ x, ‖iteratedFDeriv ℝ k (wave i) x‖ ≤ B)
    (hP : ∀ q, P (Q q) = graph.P q.1.2)
    (hψeq : graph.ψ = fun z ↦ graphTrialIndependentSmoothedGraph L base corr
      ((z.1 • rate, acousticScale h δ z.1), z))
    (hVeq : graph.V = graphTrialSmoothedProfile Q P wave ∘ graphTrialClock rate h δ)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - ⟪g, z.2⟫)
    (hws : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      graph.wMin ≤ phaseGraphSlope 1 graph.ψ z ∧ phaseGraphSlope 1 graph.ψ z ≤ graph.wMax)
    {s : Set ST} (hs : IsOpen s) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ M)
    (hball : ∀ x ∈ ball (0 : Space) R, (0, x) ∈ s)
    (P' : ℝ → ℝ) (hP' : ∀ θ, HasDerivAt graph.P (P' θ) θ)
    (hOsc : ∀ θ, HasDerivAt P' (-(graph.P θ ^ p)) θ) :
    let H := sourceScheduleScale h δ
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let E₀ := graphTrialIndependentResidual p rate h δ Ψ V
    let R₀ := graphCorrectionTrialSource p graph.ψ h δ graph.V
    let C₀ := graphPhysicalBinomial p graph.ψ graph.V
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    let ψ (i : E × Ioi t₀ × ℝ) := trialGraphCoefficientOrbit Lg (L (i.1, (i.2.1, 0))) Χ
    let gs (i : E × Ioi t₀ × ℝ) :=
      trialGraphCoefficientOrbit Lg (L (i.1, (i.2.1, 0))) (trialSmoothedGraph base corr)
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    (∀ (η : E) (a : Ioi t₀) z, z ∈ s →
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
        (fun q : Point ↦ graphTrialCenteredBase Lg (L (η, (a, 0))) base q.1) (z, 0) = 0) →
    (∀ (η : E) (a : Ioi t₀) θ z, z ∈ s →
      let B := graphTrialCenteredBase Lg (L (η, (a, 0))) base
      let f := graphTrialCenteredGraphCoeffs Lg (L (η, (a, 0))) corr
      let U := graphTrialCenteredWaveCoeffs Lv (Q ((η, 0), (a, 0))) graph.P wave
      let T := graphTrialActualFormalData p δ B
      ∀ m, 2 ≤ m → m ≤ 200 →
        graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U m) +
          (T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
            T.lowerResidualCoeff p f U m)) = 0) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    ∃ (B K J₀ : ℕ → ℝ) (U₀ : ℕ → ℕ → ℝ),
      (∀ j, 0 ≤ B j) ∧ (∀ j, 0 ≤ K j) ∧ (∀ j, 0 ≤ J₀ j) ∧ (∀ l j, 0 ≤ U₀ l j) ∧
      ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R) ∧
      (∀ a > t₀, ∀ x ∈ ball (0 : Space) R, ‖R₀ (a, x)‖ ≤ B 0 * H a ^ (199 : ℕ)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ K j) ∧
      (∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ J₀ j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U₀ l j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ j ≤ 100, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ B j * H a ^ (199 : ℕ)) ∧
      (∀ l j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U₀ l j * H a ^ (-(j : ℝ) / 2)) ∧
      (∀ (l : Fin (p + 1)), 2 ≤ l.val → ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ graphScalarPower p graph.ψ h δ graph.V l (a, y)) x‖ ≤
          U₀ l.val j * H a ^ (-2 - (j : ℝ) / 2)) ∧
      (∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
        R₀ z = -(H z.1 ^ 2)⁻¹ *
          (physicalGraphSigma p graph.ψ z ^ (1 / 2 : ℝ) * E₀ (graphTrialClock rate h δ z))) ∧
      (∀ (l : Fin (p + 1)), 2 ≤ l.val → ∀ z : ST,
        graphScalarPower p graph.ψ h δ graph.V l z = -(H z.1 ^ 2)⁻¹ * C₀ l.val z) ∧
      (∀ a > t₀, ∀ x ∈ closedBall (0 : Space) graph.r,
        graphSourceExtend t₀ χ R₀ a x = R₀ (a, x) ∧
          ∀ l, graphSourceExtend t₀ χ (C₀ l) a x = C₀ l (a, x)) := by
  dsimp only
  intro hws₀ hm₀ hslope hmass hbaseEq hCorrection hss hms
  have hscale₁ (a : ℝ) (ha : t₀ < a) : sourceScheduleScale h δ a ≤ 1 := by
    refine le_trans ?_ (hscale.trans (min_le_left _ _))
    change h * Real.exp (-δ * a) ≤ h * Real.exp (-δ * t₀)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
  have hgraphC : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (1101 : ℕ) (trialGraphCoefficient base corr i) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [trialGraphCoefficient] using hbC
    · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa [trialGraphCoefficient, hn] using hfC i hi
  have hgraphB : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ k ≤ 1101, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr i) x‖ ≤ B := by
    intro i hi k hk
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [trialGraphCoefficient] using hbB k hk
    · have hn : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simpa [trialGraphCoefficient, hn] using hfB i hi k hk
  obtain ⟨hψ, ⟨hψlow, hglow, hwlow⟩, hψall, hgall, hwall⟩ :=
    graph_trial_evaluated_graph_jets (R := R) rate hh hscale₁ L
      (fun i hi ↦ (hgraphC i hi).of_le (by decide))
      (fun i hi k hk ↦ hgraphB i hi k (hk.trans (by decide)))
  obtain ⟨C, hC₀⟩ := hPB 0
  have hC : 0 ≤ C := (norm_nonneg _).trans (hC₀ 0)
  have hP₀ (θ : ℝ) : |graph.P θ| ≤ C := by
    have h := hC₀ (Q ((0, θ), (0, 0)))
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hP] using h
  obtain ⟨hVlow, _, hVall, _⟩ :=
    graph_trial_evaluated_profile_jets (R := R) rate hh hscale₁ Q hP hC hP₀
      (fun i hi ↦ (hvC i hi).of_le (by decide))
      (fun i hi k hk ↦ hvB i hi k (hk.trans (by decide)))
  have hlow : GraphTrialSpatialJets graph R (fun _ ↦ 1) 100 :=
    by
    constructor
    · rw [hψeq]; exact hψlow.spatial
    · rw [hψeq]; exact hglow
    · rw [hψeq]; exact hwlow
    · rw [hVeq]; exact hVlow
  have hall : GraphTrialSpatialJets graph R (fun a ↦ sourceScheduleScale h δ a ^ (-1 / 2 : ℝ)) ⊤ :=
    by
    constructor
    · rw [hψeq]; exact hψall.spatial
    · rw [hψeq]; exact hgall
    · rw [hψeq]; exact hwall
    · rw [hVeq]; exact hVall
  obtain ⟨hEsmooth, D, hD, hDbd⟩ :=
    exists_graphTrialIndependentSmoothedResidual_spatial_bounds hp rate hh
      (zero_lt_one.trans (graph.radius_gt_one.trans hrR)).le hb₁ hw hm L Q
      (hbC.of_le (by decide)) (fun k hk ↦ hbB k (hk.trans (by decide)))
      (fun i hi ↦ (hfC i hi).of_le (by decide))
      (fun i hi k hk ↦ hfB i hi k (hk.trans (by decide))) hPC hPB
      (fun i hi ↦ (hvC i hi).of_le (by decide))
      (fun i hi k hk ↦ hvB i hi k (hk.trans (by decide))) hws₀ hm₀
  let I := E × Ioi t₀ × ℝ
  let K := I × s × Icc (0 : ℝ) b
  let xg : K → Point := fun i ↦ (i.2.1, i.2.2)
  let xv : K → AP := fun i ↦ ((i.1.2.2, i.2.1), i.2.2)
  let Lg := L.comp (graphTrialSlowArgument rate)
  let Lv := graphTrialCenteredProfileArgument rate Q
  let cg := fun (i : I) ↦ L (i.1, (i.2.1, 0))
  let cv := fun (i : I) ↦ Q ((i.1, 0), (i.2.1, 0))
  have hkH (i : K) : (i.2.2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨i.2.2.property.1, i.2.2.property.2.trans hb₁⟩
  have hgJ := trialPolynomial_selfComparison (insert 0 (Finset.Icc 2 199)) id
    (trialGraphCoefficient base corr) (n := 304) xg (fun i ↦ cg i.1) Lg hkH
    (fun l hl ↦ (hgraphC l hl).of_le (by decide))
    (fun l hl k hk ↦ hgraphB l hl k (hk.trans (by decide)))
  obtain ⟨Bg, hBg, hBgJ⟩ := hgJ.bounds
  have hgraph := fun (i : I) (z : ST) (hz : z ∈ s) (H : ℝ) (hH : H ∈ Icc 0 b) ↦
    And.intro (hgJ.smooth_left (i, ⟨z, hz⟩, ⟨H, hH⟩))
      (fun k hk ↦ (hBgJ (i, ⟨z, hz⟩, ⟨H, hH⟩) k hk).1)
  have hvJ := trialPolynomial_selfComparison (Finset.Icc 2 200) id wave
    (n := 303) xv (fun i ↦ cv i.1) Lv hkH (fun l hl ↦ (hvC l hl).of_le (by decide))
    (fun l hl k hk ↦ hvB l hl k (hk.trans (by decide)))
  have hPJ := coefficient_selfComparison (n := 303) (x := fun i : K ↦ Lv (xv i).1 + cv i.1)
    (hPC.of_le (by simp)) (fun k _ ↦ hPB k)
  have hPVJ := (hPJ.comp_affine (z := xv) (fun _ ↦ le_rfl) (Lv.comp (ContinuousLinearMap.fst ℝ (ℝ × ST) ℝ))
    (fun i ↦ cv i.1) (fun _ ↦ rfl)).add hvJ
  obtain ⟨Bv, hBv, hBvJ⟩ := hPVJ.bounds
  have hprofile := fun (i : I) (z : ST) (hz : z ∈ s) (H : ℝ) (hH : H ∈ Icc 0 b) ↦
    And.intro (hPVJ.smooth_left (i, ⟨z, hz⟩, ⟨H, hH⟩))
      (fun k hk ↦ (hBvJ (i, ⟨z, hz⟩, ⟨H, hH⟩) k hk).1)
  obtain ⟨Ag, hAg, hglog⟩ := trialPolynomial_log_bounds
    (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr) 103
    (fun l hl ↦ (hgraphC l hl).of_le (by decide))
    (fun l hl k hk ↦ hgraphB l hl k (hk.trans (by decide)))
  have hprofileC : ∀ l ∈ insert 0 (Finset.Icc 2 200),
      ContDiff ℝ (102 : ℕ) (trialGraphCoefficient P wave l) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa [trialGraphCoefficient] using hPC.of_le (show (102 : ℕ∞ω) ≤ ∞ by simp)
    · have hn : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
      simpa [trialGraphCoefficient, hn] using (hvC l hl).of_le (show (102 : ℕ∞ω) ≤ 1101 by decide)
  have hprofileB : ∀ l ∈ insert 0 (Finset.Icc 2 200), ∀ k ≤ 102, ∃ B : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ k (trialGraphCoefficient P wave l) y‖ ≤ B := by
    intro l hl k hk
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa [trialGraphCoefficient] using hPB k
    · have hn : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
      simpa [trialGraphCoefficient, hn] using hvB l hl k (hk.trans (by decide))
  obtain ⟨Av, hAv, hvlog⟩ := trialPolynomial_log_bounds
    (insert 0 (Finset.Icc 2 200)) id (trialGraphCoefficient P wave) 102 hprofileC hprofileB
  simp only [trialUnsmoothedSum_profile_eq] at hvlog
  have hPcentered (i : I) (t : ℝ) (x : ST) : P (Lv (t, x) + cv i) = graph.P t := by
    change P (Q ((x.1 • rate, t), x) + Q ((i.1, 0), (i.2.1, 0))) = graph.P t
    rw [← map_add]
    simpa only [Prod.fst_add, Prod.snd_add, add_zero] using
      hP (((x.1 • rate, t), x) + ((i.1, (0 : ℝ)), ((i.2.1 : ℝ), (0 : Space))))
  obtain ⟨B, hB, hBbd⟩ := exists_centered_graphTrialActualSmoothedResidual_spatial_decay
    p δ (fun i : I ↦ i.2.2) Lg Lv cg cv base corr P wave hPcentered hP' hOsc
    hbC hbB hfC hfB hPC hvC hvB hs hb hb₁ hM hε hμ hx
    (fun i z hz ↦ hbaseEq i.1 i.2.1 z hz) (fun i z hz ↦ hCorrection i.1 i.2.1 i.2.2 z hz)
    ⟨Bg, hBg, hgraph⟩ ⟨Bv, hBv, hprofile⟩ hslope hmass
    Ag Av hAg hAv
    (fun i y _ H hH j k hjk ↦ hglog j k hjk H ⟨hH.1.le, hH.2.trans hb₁⟩ _)
    (fun i y _ H hH j k hjk ↦ hvlog j k hjk H ⟨hH.1.le, hH.2.trans hb₁⟩ _)
    hss hms
  refine exists_graph_trial_uncut_bounds hp rate hh hδ graph hrR hscale _ _ hψeq hVeq
    (by rw [hψeq]; exact hψ.contDiffOn)
    (fun z _ ↦ contDiffAt_graphTrialSmoothedProfile_of_pos Q hPC
      (fun i hi ↦ (hvC i hi).continuous) (q := graphTrialClock rate h δ z)
      (mul_pos hh (Real.exp_pos _)))
    hgap hws hlow hall (A := fun _ ↦ B) (fun _ ↦ hB) hD hEsmooth ?_ hDbd
  intro a ha s₀ hs₀ η θ n hn x hx₀
  let i : E × Ioi t₀ × ℝ := (η, ⟨a, ha⟩, θ)
  have he : (fun y ↦ graphTrialIndependentResidual p rate h δ
      (graphTrialIndependentSmoothedGraph L base corr) (graphTrialSmoothedProfile Q P wave)
      ((η, s₀, θ), (a, y))) =ᶠ[𝓝 x] fun y ↦ graphTrialResidual p δ
        (trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate))
          (L (η, (a, 0))) (trialSmoothedGraph base corr))
        (trialProfileCoefficientOrbit (graphTrialCenteredProfileArgument rate Q)
          (Q ((η, 0), (a, 0))) (trialSmoothedWave P wave)) θ ((0, y), s₀) := by
    filter_upwards [isOpen_ball.mem_nhds hx₀] with y hy
    exact graphTrialIndependentSmoothedResidual_eq_centered rate hh hs₀.1 (ht₀.trans ha.le)
      η y L Q hbC.continuous (fun k hk ↦ (hfC k hk).continuous)
      hPC (fun k hk ↦ (hvC k hk).continuous)
      (hw.trans_le (hws₀ _ ⟨ha, hs₀, hy⟩)) (hm.trans_le (hm₀ _ ⟨ha, hs₀, hy⟩))
      ((hms i y (hball y hy) s₀ hs₀).mono fun _ hr ↦ hμ.trans_le hr.1)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hBbd i x (hball x hx₀) s₀ hs₀ n hn

end Actual

end NLW
