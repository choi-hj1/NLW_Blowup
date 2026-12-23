module

public import NLW.Acoustic.GraphTrialMovingSurfaceTest
public import NLW.Acoustic.GraphTrialJoinResidualJets
import NLW.Acoustic.GraphTrialUniformMetric
import all NLW.Acoustic.GraphTrialResidualGrowth
import all NLW.Acoustic.GraphTrialInverseNormalization
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # Pointwise estimates for the moving graph trial

The fixed-angle graph variation and the evaluation along the physical clock
use different estimates. A forward Taylor estimate along the evaluated
clock spends cancellation orders to control the fast derivatives.
-/

public section

namespace NLW

open Set Filter
open scoped ContDiff Topology

private theorem norm_deriv_le_of_forward_values {f : ℝ → ℝ} {a d B D : ℝ}
    (hd : 0 < d) (hf : ContDiffOn ℝ 2 f (Icc a (a + d)))
    (ha : ContDiffAt ℝ 1 f a)
    (hB : ∀ r ∈ Icc a (a + d), ‖f r‖ ≤ B)
    (hD : ∀ r ∈ Icc a (a + d), ‖iteratedDerivWithin 2 f (Icc a (a + d)) r‖ ≤ D) :
    ‖deriv f a‖ ≤ (2 * B) / d + D * d := by
  let s := Icc a (a + d)
  have hab : a < a + d := lt_add_of_pos_right a hd
  have hleft : a ∈ s := ⟨le_rfl, hab.le⟩
  have hright : a + d ∈ s := ⟨hab.le, le_rfl⟩
  have ht := taylor_mean_remainder_bound (n := 1) hf hright hD
  have hderiv : iteratedDerivWithin 1 f s a = deriv f a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) ha hleft, iteratedDeriv_one]
  have hjet : taylorWithinEval f 1 s a (a + d) = f a + d * deriv f a := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, zero_add,
      inv_one, pow_one, one_mul, add_sub_cancel_left, smul_eq_mul, hderiv]
  rw [hjet] at ht
  have ht' : ‖f (a + d) - (f a + d * deriv f a)‖ ≤ D * d ^ 2 := by
    simpa only [add_sub_cancel_left, Nat.factorial_one, Nat.cast_one, div_one] using ht
  have he : d * deriv f a = (f (a + d) - f a) -
      (f (a + d) - (f a + d * deriv f a)) := by ring
  have hn : ‖d * deriv f a‖ ≤ 2 * B + D * d ^ 2 := by
    rw [he]
    calc
      _ ≤ (‖f (a + d)‖ + ‖f a‖) +
          ‖f (a + d) - (f a + d * deriv f a)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (B + B) + D * d ^ 2 := add_le_add (add_le_add (hB _ hright) (hB _ hleft)) ht'
      _ = _ := by ring
  rw [norm_mul, Real.norm_of_nonneg hd.le] at hn
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ 2 * B + D * d ^ 2 := hn
    _ = _ := by field_simp [hd.ne']

/-- A value bound through order six and a second derivative costing three scale
powers give a second-order bound for the evaluated time derivative. The
forward interval has length `H ^ 5` and can start at any admissible time. -/
theorem norm_deriv_evaluated_residual_le {f : ℝ → ℝ} {a H B D : ℝ}
    (hH : 0 < H) (hf : ContDiffOn ℝ 2 f (Icc a (a + H ^ 5)))
    (ha : ContDiffAt ℝ 1 f a)
    (hB : ∀ r ∈ Icc a (a + H ^ 5), ‖f r‖ ≤ B * H ^ 7)
    (hD : ∀ r ∈ Icc a (a + H ^ 5),
      ‖iteratedDerivWithin 2 f (Icc a (a + H ^ 5)) r‖ ≤ D / H ^ 3) :
    ‖deriv f a‖ ≤ (2 * B + D) * H ^ 2 := by
  refine (norm_deriv_le_of_forward_values (pow_pos hH 5) hf ha hB hD).trans_eq ?_
  field_simp [hH.ne']

/-- The two terms arising from evaluation along the physical clock and from
the prefactor are first order after dividing by `H ^ 2`. The inverse phase
velocity has its own factor of `H`, even after the residual has been evaluated. -/
theorem norm_evaluated_moving_surface_error_le {H C D B J b da R R' : ℝ}
    (hH : 0 < H)
    (hR : ‖R‖ ≤ C * H ^ 3) (hR' : ‖R'‖ ≤ D * H ^ 2)
    (hb : ‖b‖ ≤ B * J) (ha : ‖da‖ ≤ H * (B * J)) :
    ‖(b * R + da * R') / H ^ 2‖ ≤ (B * (C + D)) * H * J := by
  have hBJ : 0 ≤ B * J := (norm_nonneg b).trans hb
  rw [norm_div, Real.norm_of_nonneg (pow_nonneg hH.le 2), div_le_iff₀ (pow_pos hH 2)]
  calc
    _ ≤ ‖b‖ * ‖R‖ + ‖da‖ * ‖R'‖ := by simpa only [norm_mul] using norm_add_le (b * R) (da * R')
    _ ≤ (B * J) * (C * H ^ 3) + (H * (B * J)) * (D * H ^ 2) :=
      add_le_add (mul_le_mul hb hR (norm_nonneg _) hBJ)
        (mul_le_mul ha hR' (norm_nonneg _) (mul_nonneg hH.le hBJ))
    _ = _ := by ring


local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Clock" E => (E × ℝ × ℝ) × ST

/-- The actual residual retains its cancellation order upon evaluation of
both clocks. The bound holds throughout the cylinder, with a single
constant for every time slice of the support. -/
theorem graphTrialIndependentResidual_value_le_at_clock
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (rate : E) {h δ b r C : ℝ} (hh : 0 < h)
    (Ψ : (E × ℝ) × ST → ℝ) (V : (Clock E) → ℝ)
    (hbound : ∀ a ≥ 0, ∀ H ∈ Ioc (0 : ℝ) b, ∀ η : E, ∀ θ : ℝ,
      ∀ x ∈ Metric.ball (0 : Space) r,
        ‖graphTrialIndependentResidual p rate h δ Ψ V ((η, H, θ), (a, x))‖ ≤ C * H ^ 201)
    {z : ST} (ha : 0 ≤ z.1) (hx : z.2 ∈ Metric.ball (0 : Space) r)
    (hs : acousticScale h δ z.1 ≤ b) :
    ‖graphTrialIndependentResidual p rate h δ Ψ V (graphTrialClock rate h δ z)‖ ≤
      C * acousticScale h δ z.1 ^ 201 :=
  hbound z.1 ha _ ⟨mul_pos hh (Real.exp_pos _), hs⟩ (z.1 • rate) _ z.2 hx

private theorem norm_deriv_scaled_residual_le
    {f : ℝ → ℝ} {h δ a b C D : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) (hb : b ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : acousticScale h δ a ≤ b)
    (hreg : ∀ u ≥ a, ContDiffAt ℝ 2 f u)
    (hrough : ∀ u ≥ a, ‖iteratedDeriv 2 f u‖ ≤ D / acousticScale h δ u ^ 3)
    (hvalue : ∀ u ≥ a, ‖f u‖ ≤ C * acousticScale h δ u ^ 201) :
    ‖deriv f a‖ ≤ (2 * C + D * Real.exp (3 * δ)) * acousticScale h δ a ^ 2 := by
  let H := acousticScale h δ a
  let s := Icc a (a + H ^ 5)
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := hs.trans hb
  have hab : a < a + H ^ 5 := lt_add_of_pos_right _ (pow_pos hH _)
  have hupper (u : ℝ) (hu : a ≤ u) : acousticScale h δ u ≤ H := by
    apply mul_le_mul_of_nonneg_left _ hh.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hδ))
  refine norm_deriv_evaluated_residual_le hH
    (fun u hu ↦ (hreg u hu.1).contDiffWithinAt)
    ((hreg a le_rfl).of_le (by norm_num)) ?_ ?_
  · intro u hu
    have hlimit := hupper u hu.1
    refine (hvalue u hu.1).trans ?_
    refine mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (mul_pos hh (Real.exp_pos _)).le hlimit _).trans ?_) hC
    exact pow_le_pow_of_le_one hH.le hH₁ (by decide : 7 ≤ 201)
  · intro u hu
    have hregu := hreg u hu.1
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hregu hu]
    refine (hrough u hu.1).trans ?_
    have hu₁ : u ≤ a + 1 := hu.2.trans
      (add_le_add_right (pow_le_one₀ hH.le hH₁) a)
    have hlow : H * Real.exp (-δ) ≤ acousticScale h δ u := by
      unfold H acousticScale
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply Real.exp_le_exp.mpr
      calc
        -δ * a + -δ = -δ * (a + 1) := by ring
        _ ≤ -δ * u := mul_le_mul_of_nonpos_left hu₁ (neg_nonpos.mpr hδ)
    have hpos : 0 < H * Real.exp (-δ) := mul_pos hH (Real.exp_pos _)
    calc
      _ ≤ D / (H * Real.exp (-δ)) ^ 3 :=
        div_le_div_of_nonneg_left hD (pow_pos hpos _)
          (pow_le_pow_left₀ hpos.le hlow _)
      _ = _ := by
        rw [mul_pow, div_mul_eq_div_div, ← Real.exp_natCast_mul, Nat.cast_ofNat,
          show (3 : ℝ) * -δ = -(3 * δ) by ring, Real.exp_neg, div_inv_eq_mul]
        ring


section JointResidual

open MeasureTheory

open private InputJets inputJets_graph inputJets_waveQuotient inputJets_logResidual
  logClock logResidual logResidual_eq scaleWeight_ge_one scaleWeight_pow
  from NLW.Acoustic.GraphTrialResidualGrowth

open private InputJets.affine InputJets.of_eventuallyEq InputJets.affineMap
  InputJets.const InputJets.mul InputJets.add InputJets.realComp
  from NLW.Acoustic.GraphTrialResidualGrowth

local notation "Log" E => ℝ × (E × ℝ × ST)

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

private theorem smoothed_trial_log_residual_jets
    {p : ℕ} (hp : 1 < p) (rate : E) {δ t₀ R b w m : ℝ}
    (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    InputJets (fun i : Ω ↦ i.val.1.2.1 ^ (-1 / 2 : ℝ))
      (fun i : Ω ↦ (0, i.val.1.1, i.val.1.2.2, i.val.2)) 0
      (fun i : Ω ↦ logResidual p rate i.val.2.1 δ i.val.1.2.1
        (graphTrialAnchoredGraph rate δ Ψ i.val) (V ∘ logClock i.val.1.2.1)) := by
  intro Ψ V Ω hs hr
  let I := ↥Ω
  let H : I → ℝ := fun i ↦ i.val.1.2.1
  let q : I → Log E := fun i ↦ (0, i.val.1.1, i.val.1.2.2, i.val.2)
  let z : I → ST := fun i ↦ i.val.2
  let a : I → ℝ := fun i ↦ (z i).1
  let ρ : I → ℝ := fun i ↦ H i ^ (-1 / 2 : ℝ)
  let g : I → ST → ℝ := fun i ↦ graphTrialAnchoredGraph rate δ Ψ i.val
  have hH (i : I) : H i ∈ Ioc (0 : ℝ) 1 := ⟨i.property.2.1.1, i.property.2.1.2.trans hb⟩
  have hρ i := scaleWeight_ge_one (hH i)
  let Lg : ST →L[ℝ] ℝ × G :=
    ((-δ) • ContinuousLinearMap.fst ℝ ℝ Space).prod (L.comp (graphTrialSlowArgument rate))
  let bg : I → ℝ × G := fun i ↦
    (Real.log (H i) + δ * a i, L (i.val.1.1 - a i • rate, 0))
  have hg0 : InputJets ρ (fun i ↦ bg i + Lg (z i)) 3
      (fun _ r ↦ trialSmoothedGraph base corr (Real.exp r.1) r.2) := by
    have he (i : I) : (bg i + Lg (z i)).1 = Real.log (H i) := by
      change Real.log (H i) + δ * a i + -δ * a i = _
      ring
    convert inputJets_graph hH 3 (y := fun i ↦ (bg i + Lg (z i)).2) (base := base) (corr := corr)
      (fun j hj ↦ ?_) (fun j hj k hk ↦ ?_) using 1
    · exact funext fun i ↦ Prod.ext (he i) rfl
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbase
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorr j hj
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbaseBd k hk
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorrBd j hj k hk
  have hg : InputJets ρ z 3 g := by
    apply hg0.affine.of_eventuallyEq
    intro i
    filter_upwards with y
    have he₁ : Real.log (H i) + δ * a i + -δ * y.1 =
        Real.log (H i) + -δ * (y.1 - a i) := by ring
    have he₂ : i.val.1.1 - a i • rate + y.1 • rate =
        i.val.1.1 + (y.1 - a i) • rate := by rw [sub_smul]; abel
    have heL : (bg i + Lg y).2 = L (i.val.1.1 + (y.1 - a i) • rate, y) := by
      change L (i.val.1.1 - a i • rate, 0) + L (y.1 • rate, y) = _
      rw [← map_add, Prod.mk_add_mk, zero_add, he₂]
    change trialSmoothedGraph base corr (H i * Real.exp (-δ * (y.1 - a i))) _ =
      trialSmoothedGraph base corr (Real.exp (Real.log (H i) + δ * a i + -δ * y.1)) (bg i + Lg y).2
    rw [he₁, Real.exp_add, Real.exp_log (hH i).1, heL]
  let Larg : (Log E) →L[ℝ] W :=
    let S := ContinuousLinearMap.snd ℝ ℝ (E × ℝ × ST)
    let T := (ContinuousLinearMap.snd ℝ E (ℝ × ST)).comp S
    Q.comp ((((ContinuousLinearMap.fst ℝ E (ℝ × ST)).comp S).prod
      ((ContinuousLinearMap.fst ℝ ℝ ST).comp T)).prod ((ContinuousLinearMap.snd ℝ ℝ ST).comp T))
  let Lv : (Log E) →L[ℝ] ℝ × W := (ContinuousLinearMap.fst ℝ ℝ (E × ℝ × ST)).prod Larg
  let bv : I → ℝ × W := fun i ↦ (Real.log (H i), 0)
  have hQ0 : InputJets ρ (fun i ↦ bv i + Lv (q i)) 2
      (fun _ r ↦ trialSmoothedWaveQuotient wave (Real.exp r.1) r.2) := by
    have he (i : I) : (bv i + Lv (q i)).1 = Real.log (H i) := by
      change Real.log (H i) + 0 = _
      rw [add_zero]
    convert inputJets_waveQuotient hH 2 (y := fun i ↦ (bv i + Lv (q i)).2) hwave hwaveBd using 1
    exact funext fun i ↦ Prod.ext (he i) rfl
  have hQ : InputJets ρ q 2 (fun i r ↦
      trialSmoothedWaveQuotient wave (H i * Real.exp r.1) (Larg r)) := by
    apply hQ0.affine.of_eventuallyEq
    intro i
    filter_upwards with r
    change trialSmoothedWaveQuotient wave _ _ =
      trialSmoothedWaveQuotient wave (Real.exp (Real.log (H i) + r.1)) (0 + Larg r)
    rw [Real.exp_add, Real.exp_log (hH i).1, zero_add]
  have hP0 : InputJets ρ (fun i ↦ (0 : W) + Larg (q i)) 2 (fun _ ↦ P) := by
    refine ⟨fun _ ↦ hP.contDiffAt, fun n ↦ ?_⟩
    obtain ⟨B, hB⟩ := hPBd n
    refine ⟨max 0 B, le_max_left _ _, fun i ↦ (hB _).trans ?_⟩
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) (one_le_pow₀ (hρ i)))
  have hPlead : InputJets ρ q 2 (fun _ r ↦ P (Larg r)) := by
    simpa only [zero_add] using hP0.affine
  have hLambda : InputJets ρ q 2 (fun _ r ↦ r.1) := by
    apply (InputJets.affineMap (x := q) (k := 2) hρ
      (ContinuousLinearMap.fst ℝ ℝ (E × ℝ × ST)) (fun _ ↦ 0) (B := 0) le_rfl
      (fun i ↦ by change ‖(0 : ℝ) + 0‖ ≤ 0; simp)).of_eventuallyEq
    intro i
    filter_upwards with y
    change y.1 = 0 + y.1
    rw [zero_add]
  have hscale : InputJets ρ q 2 (fun i r ↦ H i * Real.exp r.1) :=
    (InputJets.const zero_le_one (fun i ↦ by simpa only [Real.norm_of_nonneg (hH i).1.le]
      using (hH i).2) (fun i ↦ zero_le_one.trans (hρ i))).mul
      (hLambda.realComp hρ Real.contDiff_exp) hρ
  have hprofile : InputJets ρ q 2 (fun i ↦ V ∘ logClock (H i)) := by
    apply (hPlead.add ((hscale.mul hscale hρ).mul hQ hρ) hρ).of_eventuallyEq
    intro i
    filter_upwards with r
    let s := H i * Real.exp r.1
    have hs : s ≠ 0 := (mul_pos (hH i).1 (Real.exp_pos _)).ne'
    have he := (div_eq_iff (pow_ne_zero 2 hs)).mp
      (trialSmoothedWave_sub_div P wave (mul_pos (hH i).1 (Real.exp_pos _)) (Larg r))
    change trialSmoothedWave P wave s (Larg r) =
      P (Larg r) + s * s * trialSmoothedWaveQuotient wave s (Larg r)
    rw [pow_two] at he
    linarith only [he]
  exact inputJets_logResidual hρ hH (q := q) (fun _ ↦ rfl) hg hprofile hR
    (fun i ↦ le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using i.property.2.2))
    hw hm (fun i ↦ hs i.val i.property) (fun i ↦ hr i.val i.property) hp rate δ

private theorem norm_iteratedDeriv_two_comp_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Y → ℝ} {u v : ℝ → Y} {a : ℝ} {w : Y}
    (hF : ContDiffAt ℝ 2 F (u a)) (hu : ∀ s, HasDerivAt u (v s) s)
    (hv : HasDerivAt v w a) :
    ‖iteratedDeriv 2 (F ∘ u) a‖ ≤
      ‖iteratedFDeriv ℝ 2 F (u a)‖ * ‖v a‖ ^ 2 + ‖fderiv ℝ F (u a)‖ * ‖w‖ := by
  have hDF : ContDiffAt ℝ 1 (fderiv ℝ F) (u a) :=
    hF.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)
  have hd := (hDF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt a (hu a)
  have he : deriv (F ∘ u) =ᶠ[𝓝 a] fun s ↦ fderiv ℝ F (u s) (v s) := by
    have hNear : ∀ᶠ y in 𝓝 (u a), ContDiffAt ℝ 1 F y :=
      (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    filter_upwards [(hu a).continuousAt.eventually hNear] with s hs
    exact ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hu s)).deriv
  have hder := (hd.clm_apply hv).deriv
  change deriv (fun s ↦ fderiv ℝ F (u s) (v s)) a = _ at hder
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    he.deriv_eq, hder]
  refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_opNorm _ _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) (u a) (v a)‖ * ‖v a‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ F) (u a)‖ * ‖v a‖) * ‖v a‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, pow_two, mul_assoc]

private theorem hasDerivAt_inverse_acousticScale {h δ : ℝ} (u : ℝ) :
    HasDerivAt (fun t ↦ (acousticScale h δ t)⁻¹) (δ * (acousticScale h δ u)⁻¹) u := by
  have he (t : ℝ) : (acousticScale h δ t)⁻¹ = Real.exp (δ * t) / h := by
    rw [acousticScale, neg_mul, Real.exp_neg, mul_inv_rev, inv_inv, div_eq_mul_inv]
  simp_rw [he]
  convert (((hasDerivAt_id' u).const_mul δ).exp.div_const h) using 1
  ring

private theorem norm_second_evaluated_clock_comp_le
    (rate : E) {h δ a B : ℝ} (hh : 0 < h) (hs : acousticScale h δ a ≤ 1)
    (x : Space) {F : (Log E) → ℝ}
    (hF : ContDiffAt ℝ 2 F ((0, a • rate, acousticFastPhase h δ a, (a, x)) : Log E))
    (h₁ : ‖fderiv ℝ F (0, a • rate, acousticFastPhase h δ a, (a, x))‖ ≤
      B / acousticScale h δ a)
    (h₂ : ‖iteratedFDeriv ℝ 2 F (0, a • rate, acousticFastPhase h δ a, (a, x))‖ ≤
      B / acousticScale h δ a) :
    let c (u : ℝ) : Log E := (-δ * (u - a), u • rate, acousticFastPhase h δ u, (u, x))
    ‖iteratedDeriv 2 (F ∘ c) a‖ ≤ B *
      ((1 + ‖δ‖ + ‖rate‖) ^ 2 + ‖δ‖) / acousticScale h δ a ^ 3 := by
  intro c
  let H := acousticScale h δ a
  let K := 1 + ‖δ‖ + ‖rate‖
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hHi : 1 ≤ H⁻¹ := (one_le_inv₀ hH).mpr hs
  have hK : 1 ≤ K := by dsimp only [K]; exact
    (le_add_of_nonneg_right (norm_nonneg δ)).trans (le_add_of_nonneg_right (norm_nonneg rate))
  have hca : c a = (0, a • rate, acousticFastPhase h δ a, (a, x)) := by
    simp only [c, sub_self, mul_zero]
  let v (u : ℝ) : Log E := (-δ, rate, (acousticScale h δ u)⁻¹, (1, 0))
  let w : Log E := (0, 0, δ * H⁻¹, (0, 0))
  have hc (u : ℝ) : HasDerivAt c (v u) u := by
    simpa only [one_smul, mul_one] using
      ((((hasDerivAt_id' u).sub_const a).const_mul (-δ)).prodMk
        (((hasDerivAt_id' u).smul_const rate).prodMk
          ((hasDerivAt_acoustic_fast_phase hh u).prodMk
            ((hasDerivAt_id' u).prodMk (hasDerivAt_const u x)))))
  have hv : HasDerivAt v w a :=
    (hasDerivAt_const a (-δ)).prodMk ((hasDerivAt_const a rate).prodMk
      ((hasDerivAt_inverse_acousticScale a).prodMk (hasDerivAt_const a ((1, 0) : ST))))
  have hvb : ‖v a‖ ≤ K / H := by
    have hKH : 1 ≤ K / H := by
      rw [div_eq_mul_inv]
      exact hK.trans (le_mul_of_one_le_right (zero_le_one.trans hK) hHi)
    have hKK : K ≤ K / H := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right (zero_le_one.trans hK) hHi
    simp only [v, norm_prod_le_iff, norm_neg, norm_one, norm_zero]
    have hδ : ‖δ‖ ≤ K := by dsimp [K]; linarith only [norm_nonneg rate]
    have hrate : ‖rate‖ ≤ K := le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg δ))
    refine ⟨hδ.trans hKK, hrate.trans hKK, ?_, hKH, zero_le_one.trans hKH⟩
    rw [Real.norm_of_nonneg (inv_pos.mpr hH).le, div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_pos.mpr hH).le hK
  have hwb : ‖w‖ ≤ ‖δ‖ / H ^ 2 := by
    have hnon := div_nonneg (norm_nonneg δ) (pow_nonneg hH.le 2)
    simp only [w, norm_prod_le_iff, norm_zero, norm_mul, Real.norm_of_nonneg (inv_pos.mpr hH).le]
    refine ⟨hnon, hnon, ?_, hnon, hnon⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hHi (by decide : (2 : ℕ) ≠ 0)) (norm_nonneg δ)
  have hn := norm_iteratedDeriv_two_comp_le (show ContDiffAt ℝ 2 F (c a) from hca.symm ▸ hF) hc hv
  rw [hca] at hn
  have hBH := (norm_nonneg _).trans h₁
  refine hn.trans ((add_le_add
    (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hvb 2) (pow_nonneg (norm_nonneg _) _) hBH)
    (mul_le_mul h₁ hwb (norm_nonneg _) hBH)).trans_eq ?_)
  change B / H * (K / H) ^ 2 + B / H * (‖δ‖ / H ^ 2) = B * (K ^ 2 + ‖δ‖) / H ^ 3
  field_simp [hH.ne']


/-- The actual smoothed residual has a second time derivative costing at
most three inverse scale powers. The two fast clock derivatives account
for two powers, and the rough second joint jet accounts for the third.
The coefficient is chosen before the initial scale. -/
theorem exists_graphTrialSmoothedResidual_evaluated_time_bounds
    {p : ℕ} (hp : 1 < p) (rate : E) {δ t₀ R b w m : ℝ}
    (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    ∃ D ≥ (0 : ℝ), ∀ h > 0, ∀ a > t₀, ∀ x ∈ Metric.ball (0 : Space) R,
      acousticScale h δ a ≤ b →
      let f u := graphTrialIndependentResidual p rate h δ Ψ V (graphTrialClock rate h δ (u, x))
      ContDiffAt ℝ ∞ f a ∧ ‖iteratedDeriv 2 f a‖ ≤ D / acousticScale h δ a ^ 3 := by
  intro Ψ V Ω hs hr
  obtain ⟨hsm, hB⟩ := smoothed_trial_log_residual_jets hp rate hR hb hw hm L Q hbase
    hbaseBd hcorr hcorrBd hP hPBd hwave hwaveBd hs hr
  obtain ⟨B₁, hB₁, h₁⟩ := hB 1
  obtain ⟨B₂, hB₂, h₂⟩ := hB 2
  let B := B₁ + B₂
  refine ⟨B * ((1 + ‖δ‖ + ‖rate‖) ^ 2 + ‖δ‖), by dsimp [B]; positivity, ?_⟩
  intro h hh a ha x hx hscl
  let H := acousticScale h δ a
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := hscl.trans hb
  let i : Ω := ⟨graphTrialClock rate h δ (a, x), ha, ⟨hH, hscl⟩, hx⟩
  let q : Log E := (0, a • rate, acousticFastPhase h δ a, (a, x))
  let g := graphTrialAnchoredGraph rate δ Ψ i.val
  let F := logResidual p rate a δ H g (V ∘ logClock H)
  let c (u : ℝ) : Log E := (-δ * (u - a), u • rate, acousticFastPhase h δ u, (u, x))
  let f u := graphTrialIndependentResidual p rate h δ Ψ V (graphTrialClock rate h δ (u, x))
  have hF : ContDiffAt ℝ ∞ F q := hsm i
  have hc : ContDiffAt ℝ ∞ c a := by
    have hfast : ContDiff ℝ ∞ (acousticFastPhase h δ) := by
      change ContDiff ℝ ∞ (fun u ↦ acousticFastPhase h δ u)
      by_cases he : δ = 0
      · simp only [acousticFastPhase, ite_eq_left he]
        exact contDiff_id.div_const h
      · simp only [acousticFastPhase, ite_eq_right he]
        exact (contDiff_id.const_smul δ).exp.div_const (δ * h)
    exact ((contDiffAt_id.sub contDiffAt_const).const_smul (-δ)).prodMk
      ((contDiffAt_id.smul contDiffAt_const).prodMk
        (hfast.contDiffAt.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
  have hca : c a = q := by simp only [c, q, sub_self, mul_zero]
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = graphTrialAnchoredGraph rate δ Ψ (graphTrialClock rate h δ (a, x)) from rfl,
      graphTrialAnchoredGraph_at_clock]
    apply (exists_graph_trial_uniform_joint_bounds rate δ L 3 (base := base) (corr := corr) ?_ ?_).1 h hh
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbase
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorr j hj
    · intro j hj k hk
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [trialGraphCoefficient, ite_true] using hbaseBd k hk
      · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hn] using hcorrBd j hj k hk
  have hsw : 0 < phaseGraphSlope 1 g (a, x) := hw.trans_le (hs i.val i.property)
  have hmr : 0 < physicalGraphRadicand g (a, x) := hm.trans_le (hr i.val i.property)
  have he : f =ᶠ[𝓝 a] F ∘ c := by
    have hnear : Tendsto (fun u : ℝ ↦ (u, x)) (𝓝 a) (𝓝 (a, x)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [
      hnear.eventually ((contDiffAt_physical_graph_slope hg.contDiffAt).continuousAt.eventually
        (lt_mem_nhds hsw)),
      hnear.eventually ((contDiffAt_physicalGraphRadicand hg.contDiffAt).continuousAt.eventually
        (lt_mem_nhds hmr))] with u hu hr'
    have hg' : graphTrialAnchoredGraph rate δ Ψ (graphTrialClock rate h δ (u, x)) = g := by
      change _ = graphTrialAnchoredGraph rate δ Ψ (graphTrialClock rate h δ (a, x))
      rw [graphTrialAnchoredGraph_at_clock, graphTrialAnchoredGraph_at_clock]
    have hclock : logClock H (c u) = graphTrialClock rate h δ (u, x) := by
      change ((u • rate, H * Real.exp (-δ * (u - a)), acousticFastPhase h δ u), (u, x)) =
        ((u • rate, acousticScale h δ u, acousticFastPhase h δ u), (u, x))
      have hscale : H * Real.exp (-δ * (u - a)) = acousticScale h δ u := by
        simp only [H, acousticScale, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hscale]
    have hv := contDiffAt_graphTrialSmoothedProfile_of_pos Q hP
      (fun j hj ↦ (hwave j hj).continuous) (q := graphTrialClock rate h δ (u, x))
      (show 0 < acousticScale h δ u from mul_pos hh (Real.exp_pos _))
    have hid := logResidual_eq p rate a δ H hh
      (g := g) (q := c u) hg.contDiffAt hu hr' (hclock.symm ▸ hv)
    rw [hclock] at hid
    change graphTrialClockResidual p rate h δ _ V _ = logResidual p rate a δ H g (V ∘ logClock H) (c u)
    rw [hg', hid]
  refine ⟨((show ContDiffAt ℝ ∞ F (c a) from hca.symm ▸ hF).comp a hc).congr_of_eventuallyEq he, ?_⟩
  rw [he.iteratedDeriv_eq]
  apply norm_second_evaluated_clock_comp_le rate hh hH₁ x (hF.of_le (by simp))
  · have h := h₁ i
    change ‖iteratedFDeriv ℝ 1 F q‖ ≤ B₁ * (H ^ (-1 / 2 : ℝ)) ^ 1 at h
    rw [norm_iteratedFDeriv_one, pow_one] at h
    refine h.trans ?_
    have hpw : H ^ (-1 / 2 : ℝ) ≤ H⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
    exact (mul_le_mul (le_add_of_nonneg_right hB₂) hpw (Real.rpow_nonneg hH.le _) (add_nonneg hB₁ hB₂)).trans_eq
      (div_eq_mul_inv B H).symm
  · have h := h₂ i
    change ‖iteratedFDeriv ℝ 2 F q‖ ≤ B₂ * (H ^ (-1 / 2 : ℝ)) ^ 2 at h
    rw [scaleWeight_pow hH, show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₁)
      (inv_pos.mpr hH).le)).trans_eq (div_eq_mul_inv B H).symm

/-- The independent residual is invariant under changing the positive clock
normalization. Its scale and angle are supplied by the independent clock. -/
theorem graphTrialIndependentResidual_eq_of_pos_normalization
    {p : ℕ} (rate : E) {h h' δ : ℝ} (hh : 0 < h) (hh' : 0 < h')
    {Ψ : (E × ℝ) × ST → ℝ} {V : (Clock E) → ℝ} {q : Clock E}
    (hg : ContDiffAt ℝ ∞ (graphTrialAnchoredGraph rate δ Ψ q) q.2)
    (hs : 0 < phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2)
    (hr : 0 < physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2)
    (hV : ContDiffAt ℝ ∞ V q) :
    graphTrialIndependentResidual p rate h δ Ψ V q =
      graphTrialIndependentResidual p rate h' δ Ψ V q := by
  let s : Log E := (0, q.1.1, q.1.2.2, q.2)
  have he : logClock q.1.2.1 s = q := by
    rcases q with ⟨⟨η, H, θ⟩, z⟩
    simp only [logClock, s, Real.exp_zero, mul_one]
  have h := logResidual_eq p rate q.2.1 δ q.1.2.1 hh (q := s) hg hs hr (he.symm ▸ hV)
  have h' := logResidual_eq p rate q.2.1 δ q.1.2.1 hh' (q := s) hg hs hr (he.symm ▸ hV)
  rw [he] at h h'
  exact h.symm.trans h'

/-- The compact spatial cylinder has uniform evaluated residual bounds in
value and in the time derivative used by the moving-surface calculation.
The cancellation bound is used at clock normalization one, so both output
constants are independent of the positive starting scale and of duration. -/
theorem exists_graphTrialSmoothedResidual_evaluated_motion_bounds
    {p : ℕ} (hp : 1 < p) (rate : E) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      ∀ h > 0, ∀ a > t₀, 0 ≤ a → ∀ x ∈ Metric.ball (0 : Space) R,
        acousticScale h δ a ≤ b →
        let f u := graphTrialIndependentResidual p rate h δ Ψ V (graphTrialClock rate h δ (u, x))
        ‖f a‖ ≤ C * acousticScale h δ a ^ 201 ∧
        ‖deriv f a‖ ≤ D * acousticScale h δ a ^ 2 := by
  intro Ψ V Ω hs hr hcancel
  obtain ⟨C, hC, hCbd⟩ := hcancel
  obtain ⟨D, hD, hrough⟩ :=
    exists_graphTrialSmoothedResidual_evaluated_time_bounds hp rate hR hb hw hm L Q
      hbase hbaseBd hcorr hcorrBd hP hPBd hwave hwaveBd hs hr
  refine ⟨C, 2 * C + D * Real.exp (3 * δ), hC, by positivity, ?_⟩
  intro h hh a hat ha x hx hscale f
  have hscale_mono (u : ℝ) (hu : a ≤ u) : acousticScale h δ u ≤ acousticScale h δ a := by
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hδ))) hh.le
  have hcoeff (j : ℕ) (hj : j ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr j) ∧
        ∀ k ≤ 3, ∃ C, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr j) y‖ ≤ C := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [trialGraphCoefficient, ite_true] using And.intro hbase hbaseBd
    · have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hj₀] using And.intro (hcorr j hj) (hcorrBd j hj)
  have hGraph := (exists_graph_trial_uniform_joint_bounds rate δ L 3
    (fun j hj ↦ (hcoeff j hj).1) (fun j hj ↦ (hcoeff j hj).2)).1
  have hvalue (u : ℝ) (hu : a ≤ u) : ‖f u‖ ≤ C * acousticScale h δ u ^ 201 := by
    let q := graphTrialClock rate h δ (u, x)
    have hq : q ∈ Ω :=
      ⟨hat.trans_le hu, ⟨mul_pos hh (Real.exp_pos _), (hscale_mono u hu).trans hscale⟩, hx⟩
    have hg : ContDiffAt ℝ ∞ (graphTrialAnchoredGraph rate δ Ψ q) q.2 := by
      change ContDiffAt ℝ ∞ _ (u, x)
      rw [show q = graphTrialClock rate h δ (u, x) from rfl, graphTrialAnchoredGraph_at_clock]
      exact (hGraph h hh).contDiffAt
    have hv := contDiffAt_graphTrialSmoothedProfile_of_pos Q hP
      (fun j hj ↦ (hwave j hj).continuous) (q := q) hq.2.1.1
    change ‖graphTrialIndependentResidual p rate h δ Ψ V q‖ ≤ _
    rw [graphTrialIndependentResidual_eq_of_pos_normalization rate hh zero_lt_one hg
      (hw.trans_le (hs q hq)) (hm.trans_le (hr q hq)) hv]
    exact hCbd q hq (ha.trans hu)
  refine ⟨hvalue a le_rfl, ?_⟩
  exact norm_deriv_scaled_residual_le hh hδ hb hC hD hscale
    (fun u hu ↦ ((hrough h hh u (hat.trans_le hu) x hx
      ((hscale_mono u hu).trans hscale)).1.of_le (by simp)))
    (fun u hu ↦ (hrough h hh u (hat.trans_le hu) x hx ((hscale_mono u hu).trans hscale)).2)
    hvalue

private theorem inputJets_self_trialJetComparison
    {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : I → X} {ρ w : I → ℝ} {n : ℕ} {F : I → X → Y}
    (hw : ∀ i, 0 ≤ w i) (hF : InputJets ρ x n F) :
    TrialJetComparison x w n F F := by
  classical
  choose C hC hbound using hF.2
  let B := ∑ k ∈ Finset.range (n + 1), C k
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hC k
  refine ⟨fun i ↦ (hF.1 i).of_le (by simp), fun i ↦ (hF.1 i).of_le (by simp), B, hB, ?_⟩
  intro i k hk
  have hn : ‖iteratedFDeriv ℝ k (F i) (x i)‖ ≤ B := by
    refine (hbound k i).trans ?_
    rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
    exact Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact ⟨hn, hn, by simp only [sub_self, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; exact mul_nonneg hB (hw i)⟩

/-- The actual smoothed profile has bounded normalized slow jets. After
subtracting the oscillator derivative, the fast derivative is exactly
quadratic in the anchor scale and its quotient has bounded slow jets. -/
theorem graphTrialSmoothedProfile_normalized_angle_jets
    {I : Type*} (y : I → Space) (H θ : I → ℝ) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, H i ∈ Ioc 0 1)
    {R : ℝ} (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R)
    (Lv : ℝ × ST →L[ℝ] W) (cv : I → W)
    (P : W → ℝ) (wave : ℕ → W → ℝ) {P₀ : ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀) {B : ℝ} (hB : 0 ≤ B) (hP₀b : ∀ t, ‖P₀ t‖ ≤ B)
    (hP : ∀ i t z, P (Lv (t, z) + cv i) = P₀ t)
    (hV : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hVB : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (wave i) x‖ ≤ B) :
    let x (i : I) : Point := ((0, y i), 1)
    let V (i : I) (t : ℝ) (q : Point) := trialSmoothedWave P wave (H i * q.2) (Lv (t, q.1) + cv i)
    let U (i : I) (q : Point) := (deriv (fun t ↦ V i t q) (θ i) - deriv P₀ (θ i)) / H i ^ 2
    TrialJetComparison x w 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)) ∧
    TrialJetComparison x w 1 U U ∧
    ∀ i q, deriv (fun t ↦ V i t q) (θ i) = deriv P₀ (θ i) + H i ^ 2 * U i q := by
  intro x V U
  let A (i : I) : ℝ × ST := (θ i, (0, y i))
  let F (i : I) (q : (ℝ × ST) × ℝ) :=
    trialSmoothedWaveQuotient wave (H i * q.2) (Lv q.1 + cv i)
  have hQ0 := inputJets_waveQuotient (H := H) (y := fun i ↦ Lv (A i) + cv i) hH 2 hV hVB
  have hQ := trialJetComparison_comp_normalizedScale hw A (fun i ↦ Real.log (H i)) Lv cv
    (inputJets_self_trialJetComparison hw hQ0)
  have hQ' : TrialJetComparison (fun i ↦ (A i, 1)) w 2 F F := by
    have he (i : I) :
        (fun q : (ℝ × ST) × ℝ ↦ trialSmoothedWaveQuotient wave
          (Real.exp (Real.log (H i) + Real.log q.2)) (Lv q.1 + cv i)) =ᶠ[𝓝 (A i, 1)] F i := by
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds zero_lt_one)] with q hq
      simp only [F, Real.exp_add, Real.exp_log (hH i).1, Real.exp_log hq]
    exact hQ.congr he he
  obtain ⟨hQval, hQangle, _⟩ := trialJetComparison_profileAngleSlices x θ hw (n := 0) hQ'
  have hx (i : I) : ‖x i‖ ≤ max R 1 := by
    simp only [x, norm_prod_le_iff, norm_zero, norm_one]
    exact ⟨⟨hR.trans (le_max_left _ _), (hy i).trans (le_max_left _ _)⟩, le_max_right _ _⟩
  have hz := (TrialJetComparison.coordinate (x := x) (n := 2) hw
    (zero_le_one.trans (le_max_right R 1)) hx).snd.pow hw 2
  have hHsq : TrialJetComparison x w 2 (fun i _ ↦ H i ^ 2) (fun i _ ↦ H i ^ 2) :=
    TrialJetComparison.const hw (fun i ↦ H i ^ 2) zero_le_one
      (fun i ↦ by rw [Real.norm_of_nonneg (pow_nonneg (hH i).1.le _)]; exact pow_le_one₀ (hH i).1.le (hH i).2)
  have hlead : TrialJetComparison x w 2 (fun i _ ↦ P₀ (θ i)) (fun i _ ↦ P₀ (θ i)) :=
    TrialJetComparison.const hw (P₀ ∘ θ) hB (fun i ↦ hP₀b (θ i))
  have hpos (i : I) : ∀ᶠ q : Point in 𝓝 (x i), 0 < q.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds zero_lt_one)
  have hsplit (i : I) (q : Point) (hq : 0 < q.2) (t : ℝ) :
      V i t q = P₀ t + (H i * q.2) ^ 2 * F i ((t, q.1), q.2) := by
    have hpos := mul_pos (hH i).1 hq
    have h := (div_eq_iff (pow_ne_zero 2 hpos.ne')).mp
      (trialSmoothedWave_sub_div P wave hpos (Lv (t, q.1) + cv i))
    rw [hP i t q.1] at h
    change V i t q - P₀ t = _ at h
    change V i t q = P₀ t + (H i * q.2) ^ 2 * _
    linarith only [h]
  have hsplit_deriv (i : I) (q : Point) (hq : 0 < q.2) :
      U i q = q.2 ^ 2 * deriv (fun t ↦ F i ((t, q.1), q.2)) (θ i) := by
    let L := fun t : ℝ ↦ (H i * q.2, Lv (t, q.1) + cv i)
    have hD : DifferentiableAt ℝ (fun t ↦ F i ((t, q.1), q.2)) (θ i) := by
      have hF := contDiffOn_trialSmoothedSum (Finset.Icc 2 200) (fun j ↦ j - 2) wave
        (fun j hj ↦ (hV j hj).continuous)
      have hL : ContDiffAt ℝ 1 L (θ i) :=
        contDiffAt_const.prodMk ((Lv.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk contDiffAt_const)).add
          contDiffAt_const)
      have hmem : L (θ i) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set W) :=
        ⟨mul_pos (hH i).1 hq, mem_univ _⟩
      exact (((hF.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).of_le (by simp) :
        ContDiffAt ℝ 1 _ (L (θ i))).comp (θ i) hL).differentiableAt one_ne_zero
    dsimp only [U]
    rw [funext (hsplit i q hq), deriv_fun_add (hP₀ (θ i)) (hD.const_mul _),
      deriv_const_mul_field, add_sub_cancel_left, mul_pow]
    field_simp [(hH i).1.ne']
  constructor
  · apply (hlead.add ((hHsq.mul hz hw).mul hQval hw)).congr <;>
      intro i <;> filter_upwards [hpos i] with q hq <;>
      simpa only [mul_pow, Pi.add_apply, id_eq, mul_assoc] using (hsplit i q hq (θ i)).symm
  · refine ⟨((hz.of_le (by decide)).mul hQangle hw).congr ?_ ?_, ?_⟩
    · intro i
      exact (hpos i).mono fun q hq ↦ (hsplit_deriv i q hq).symm
    · intro i
      exact (hpos i).mono fun q hq ↦ (hsplit_deriv i q hq).symm
    · intro i q
      dsimp only [U]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (hH i).1.ne'), add_sub_cancel]


/-- At an independent anchor the actual smoothed residual is the frozen
profile residual in centered time and unit scale coordinates. The
argument of the angular derivative remains independent of the scale. -/
theorem graphTrialIndependentSmoothedResidual_eq_centered_rescaled
    {p : ℕ} (rate : E) {h δ a θ : ℝ} (hh : 0 < h) {H : ℝˣ} (hH : 0 < (H : ℝ))
    (ha : 0 ≤ a) (η : E) (y : Space)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {wave : ℕ → W → ℝ}
    (hbase : Continuous base) (hc : ∀ i ∈ Finset.Icc 2 199, Continuous (corr i))
    (hP : ContDiff ℝ ∞ P) (hv : ∀ i ∈ Finset.Icc 2 200, Continuous (wave i)) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let q : Clock E := ((η, H, θ), (a, y))
    let g := graphTrialAnchoredGraph rate δ Ψ q
    let ψ := trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate))
      (L (η, (a, 0))) (trialSmoothedGraph base corr)
    let U := trialProfileCoefficientOrbit (graphTrialCenteredProfileArgument rate Q)
      (Q ((η, 0), (a, 0))) (trialSmoothedWave P wave)
    0 < phaseGraphSlope 1 g (a, y) → 0 < physicalGraphRadicand g (a, y) →
    (∀ᶠ r in 𝓝 ((0, y), (H : ℝ)), 0 < graphTrialMassSq δ ψ r) →
    graphTrialIndependentResidual p rate h δ Ψ V q =
      graphTrialRescaledResidual p δ H
        (fun r ↦ ψ (r.1, (H : ℝ) * r.2)) (fun t r ↦ U t (r.1, (H : ℝ) * r.2))
        θ ((0, y), 1) := by
  intro Ψ V q g ψ U hs hr hm
  have he := graphTrialIndependentSmoothedResidual_eq_centered (p := p) (θ := θ)
    rate hh hH ha η y L Q hbase hc hP hv hs hr hm
  change graphTrialIndependentResidual p rate h δ Ψ V q =
    graphTrialResidual p δ ψ U θ ((0, y), (H : ℝ)) at he
  rw [he]
  simpa only [mul_one] using
    graphTrialResidual_comp_scale p δ H ψ U θ ((0, y), 1)

end JointResidual


/-- Uniform Lipschitz bound for the acoustic coefficient in the graph jets.
An affine angle probe isolates the acoustic slot of the residual at angle
zero. This works at a corrected graph with nonzero acoustic residual. -/
theorem exists_graphTrialAcoustic_difference_bound
    {I : Type*} {x : I → Point} {w : I → ℝ} {ψ χ : I → Point → ℝ}
    (p : ℕ) (δ : ℝ) (hw : ∀ i, 0 ≤ w i) (hψ : TrialJetComparison x w 3 ψ χ)
    (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i) ∧ ε ≤ graphTrialSlope δ (χ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i) ∧ μ ≤ graphTrialMassSq δ (χ i) (x i)) :
    let α := 2 / ((p : ℝ) - 1)
    ∃ C ≥ (0 : ℝ), ∀ i,
      ‖graphTrialAcoustic α δ (ψ i) (x i) - graphTrialAcoustic α δ (χ i) (x i)‖ ≤ C * w i := by
  intro α
  let V (_ : I) (t : ℝ) (_ : Point) := t
  have hconst (n : ℕ) (a : ℝ) : TrialJetComparison x w n (fun _ _ ↦ a) (fun _ _ ↦ a) :=
    TrialJetComparison.const hw (fun _ ↦ a) (norm_nonneg a) (fun _ ↦ le_rfl)
  have hV₁ : ∀ i q t, deriv (fun η ↦ V i η q) t = 1 := fun _ _ t ↦ (hasDerivAt_id' t).deriv
  have hV₂ : ∀ i q, deriv (fun η ↦ deriv (fun ξ ↦ V i ξ q) η) 0 = 0 := by
    intro i q
    simp only [hV₁, deriv_const]
  have h := trialJetComparison_graphTrialRescaledResidual (n := 0) p δ
    (fun _ ↦ 1) (fun _ ↦ norm_one.le) hψ hw hR hx hε hμ hs hm
    (U := V) (W := V) (fun _ ↦ 0) (hconst 2 0)
    (by simpa only [hV₁] using hconst 1 1) (by simpa only [hV₂] using hconst 0 0)
  obtain ⟨C, hC, hB⟩ := h.bounds
  have hslow (g : Point → ℝ) (q : Point) : graphTrialSlowWave α δ g (fun _ ↦ 0) q = 0 := by
    have hzero (v : Point → Point) : acousticFieldDeriv v (fun _ : Point ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      funext q
      simp only [acousticFieldDeriv, fderiv_fun_const, _root_.zero_apply]
    simp only [graphTrialSlowWave, mul_zero, graphTrialWave, hzero,
      graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_const_zero, sub_zero, zero_div]
  have hprobe (i : I) (g : Point → ℝ) :
      graphTrialRescaledResidual p δ 1 g (V i) 0 (x i) =
        (0 : ℝ) ^ p + graphTrialAcoustic α δ g (x i) := by
    have hdr : graphTrialLiftedDrift δ g (fun _ ↦ 1) (x i) = 0 := by
      simpa only [deriv_id'] using graphTrialLiftedDrift_angle_deriv δ g id 0 (x i)
    have hV₀ : V i 0 = fun _ ↦ 0 := rfl
    simp only [graphTrialRescaledResidual, hscale i, hV₀, hdr, hslow,
      zero_add, mul_zero, one_mul, mul_one, add_zero, α, hV₁, deriv_const]
  exact ⟨C, hC, fun i ↦ by
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply, hprobe, add_sub_add_left_eq_sub]
      using (hB i 0 le_rfl).2.2⟩

/-- The fixed-angle estimate with the leading oscillator derivative in place
of the derivative of the full waveform. Its quadratic correction is bounded
using the Lipschitz estimate for the acoustic coefficient. -/
theorem exists_graph_trial_fixed_angle_oscillator_remainder_bound {I : Type*}
    {x : I → Point} {w H θ g : I → ℝ} {ψ χ U : I → Point → ℝ}
    {V : I → ℝ → Point → ℝ} (p : ℕ) (δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hH : ∀ i, H i ∈ Ioc 0 1)
    (hψ : TrialJetComparison x w 3 ψ χ) (hU : TrialJetComparison x w 1 U U)
    (hV : TrialJetComparison x w 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)))
    (hθ : ∀ i q, deriv (fun η ↦ V i η q) (θ i) = g i + H i ^ 2 * U i q)
    (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i) ∧ ε ≤ graphTrialSlope δ (χ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i) ∧ μ ≤ graphTrialMassSq δ (χ i) (x i)) :
    let α := 2 / ((p : ℝ) - 1)
    ∃ C ≥ (0 : ℝ), ∀ i,
      ‖(graphTrialRescaledResidual p δ (H i) (ψ i) (V i) (θ i) (x i) -
          graphTrialRescaledResidual p δ (H i) (χ i) (V i) (θ i) (x i)) / H i ^ 2 -
        (g i / H i) * (graphTrialAcoustic α δ (ψ i) (x i) -
          graphTrialAcoustic α δ (χ i) (x i))‖ ≤ C * w i := by
  intro α
  obtain ⟨A, hA, hAb⟩ := exists_graphTrialAcoustic_difference_bound p δ hw hψ hscale hR hx hε hμ hs hm
  obtain ⟨B, hB, hBb⟩ := hU.bounds
  obtain ⟨D, hD, hDb⟩ := exists_graph_trial_fixed_angle_remainder_bound
    p δ hw hH hψ hU hV hθ hscale hR hx hε hμ hs hm
  refine ⟨D + B * A, add_nonneg hD (mul_nonneg hB hA), fun i ↦ ?_⟩
  let M := graphTrialAcoustic α δ (ψ i) (x i) - graphTrialAcoustic α δ (χ i) (x i)
  let S := graphTrialRescaledResidual p δ (H i) (ψ i) (V i) (θ i) (x i) -
    graphTrialRescaledResidual p δ (H i) (χ i) (V i) (θ i) (x i)
  change ‖S / H i ^ 2 - g i / H i * M‖ ≤ _
  have he : S / H i ^ 2 - g i / H i * M =
      (S - H i * deriv (fun η ↦ V i η (x i)) (θ i) * M) / H i ^ 2 +
        H i * U i (x i) * M := by
    rw [hθ]
    field_simp [(hH i).1.ne']
    ring
  rw [he, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add (hDb i) ?_
  have hu : ‖U i (x i)‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using (hBb i 0 (by decide)).1
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hH i).1.le]
  calc
    _ ≤ (1 * B) * (A * w i) :=
      mul_le_mul (mul_le_mul (hH i).2 hu (norm_nonneg _) zero_le_one)
        (hAb i) (norm_nonneg _) (mul_nonneg zero_le_one hB)
    _ = _ := by ring

private theorem continuousAt_affine_graph_margins {ψ φ : Point → ℝ} {x : Point}
    (δ H : ℝ) (hψ : DifferentiableAt ℝ ψ x) (hφ : DifferentiableAt ℝ φ x)
    (hs : graphTrialSlope δ ψ x ≠ 0) :
    let Ψ (τ : ℝ) := ψ + (τ * H) • φ
    ContinuousAt (fun τ ↦ graphTrialSlope δ (Ψ τ) x) 0 ∧
    ContinuousAt (fun τ ↦ graphTrialMassSq δ (Ψ τ) x) 0 := by
  intro Ψ
  have hΨ : Ψ 0 = ψ := by simp only [Ψ, zero_mul, zero_smul, add_zero]
  have hD (τ : ℝ) : fderiv ℝ (Ψ τ) x = fderiv ℝ ψ x + (τ * H) • fderiv ℝ φ x := by
    rw [show Ψ τ = _ from rfl, fderiv_add hψ (hφ.const_smul _), fderiv_const_smul_field]
    rfl
  have hDc : ContinuousAt (fun τ ↦ fderiv ℝ (Ψ τ) x) 0 := by
    simp_rw [hD]
    exact continuousAt_const.add ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)
  have hVal : ContinuousAt (fun τ ↦ Ψ τ x) 0 := by
    change ContinuousAt (fun τ : ℝ ↦ ψ x + (τ * H) * φ x) 0
    exact continuousAt_const.add ((continuousAt_id.mul continuousAt_const).mul continuousAt_const)
  have hSlope : ContinuousAt (fun τ ↦ graphTrialSlope δ (Ψ τ) x) 0 :=
    continuousAt_const.add (hDc.clm_apply continuousAt_const)
  refine ⟨hSlope, ?_⟩
  have hv (v : ST) : ContinuousAt (fun τ ↦ (graphTrialVector δ (Ψ τ) v x).1.1) 0 := by
    let T (τ : ℝ) := Real.exp (-(x.1.1 + Ψ τ x))
    have hT : ContinuousAt T 0 := (continuousAt_const.add hVal).neg.rexp
    change ContinuousAt (fun τ ↦
      (v.1 - fderiv ℝ (Ψ τ) x ((0, v.2 + v.1 • x.1.2), 0)) /
      (T τ * graphTrialSlope δ (Ψ τ) x)) 0
    apply (continuousAt_const.sub (hDc.clm_apply continuousAt_const)).div (hT.mul hSlope)
    change T 0 * graphTrialSlope δ (Ψ 0) x ≠ 0
    rw [hΨ]
    exact mul_ne_zero (Real.exp_ne_zero _) hs
  change ContinuousAt (fun τ ↦ graphWaveTrace (fun v ↦ (graphTrialVector δ (Ψ τ) v x).1.1 ^ 2)) 0
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum (s : Finset (Fin 3)) : ContinuousAt (fun τ ↦ ∑ j ∈ s,
      (graphTrialVector δ (Ψ τ) (0, EuclideanSpace.basisFun (Fin 3) ℝ j) x).1.1 ^ 2) 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hv (0, EuclideanSpace.basisFun (Fin 3) ℝ j)).pow 2).add ih
  exact ((hv (1, 0)).pow 2).sub (hsum Finset.univ)

private theorem trialJetComparison_self_reindex {I J X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : I → X} {n : ℕ}
    {f : I → X → ℝ} {v : J → ℝ} (b : J → I) (hv : ∀ j, 0 ≤ v j)
    (hf : TrialJetComparison x (fun _ ↦ 0) n f f) :
    TrialJetComparison (x ∘ b) v n (f ∘ b) (f ∘ b) := by
  obtain ⟨C, hC, h⟩ := hf.bounds
  refine ⟨fun j ↦ hf.smooth_left (b j), fun j ↦ hf.smooth_right (b j), C, hC, fun j k hk ↦ ?_⟩
  exact ⟨(h (b j) k hk).1, (h (b j) k hk).2.1,
    ((h (b j) k hk).2.2.trans_eq (mul_zero C)).trans (mul_nonneg hC (hv j))⟩

/-- The fixed-angle differential of the normalized residual has an
order-one-scale error after subtracting the full acoustic differential.
The test appears through its jets of order at most three, with no bound
on the size of the test needed to choose the constant. -/
theorem exists_graph_trial_fixed_angle_differential_bound {I : Type*}
    {x : I → Point} {H θ g : I → ℝ} {ψ U : I → Point → ℝ}
    {V : I → ℝ → Point → ℝ} (p : ℕ) (δ : ℝ)
    (hH : ∀ i, H i ∈ Ioc 0 1)
    (hψ : TrialJetComparison x (fun _ ↦ 0) 3 ψ ψ)
    (hU : TrialJetComparison x (fun _ ↦ 0) 1 U U)
    (hV : TrialJetComparison x (fun _ ↦ 0) 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)))
    (hθ : ∀ i q, deriv (fun η ↦ V i η q) (θ i) = g i + H i ^ 2 * U i q)
    (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i)) :
    let α := 2 / ((p : ℝ) - 1)
    ∃ C ≥ (0 : ℝ), ∀ i (φ : Point → ℝ), ContDiffAt ℝ 3 φ (x i) →
      let Ψ τ := ψ i + (τ * H i) • φ
      let r τ := graphTrialRescaledResidual p δ (H i) (Ψ τ) (V i) (θ i) (x i) / H i ^ 2
      let b τ := graphTrialAcoustic α δ (Ψ τ) (x i)
      DifferentiableAt ℝ r 0 → DifferentiableAt ℝ b 0 →
      ‖deriv r 0 - (g i / H i) * deriv b 0‖ ≤
        C * H i * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (x i)‖ := by
  intro α
  let J (i : I) (φ : Point → ℝ) := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (x i)‖
  let Ψ (i : I) (φ : Point → ℝ) (τ : ℝ) := ψ i + (τ * H i) • φ
  let S := {j : I × (Point → ℝ) × ℝ |
    ContDiffAt ℝ 3 j.2.1 (x j.1) ∧
    ‖j.2.2‖ * H j.1 * J j.1 j.2.1 ≤ 1 ∧
    ε / 2 ≤ graphTrialSlope δ (Ψ j.1 j.2.1 j.2.2) (x j.1) ∧
    μ / 2 ≤ graphTrialMassSq δ (Ψ j.1 j.2.1 j.2.2) (x j.1)}
  let π (j : S) := j.val.1
  let χ (j : S) := Ψ (π j) j.val.2.1 j.val.2.2
  let w (j : S) := ‖j.val.2.2‖ * H (π j) * J (π j) j.val.2.1
  have hJ (i : I) (φ : Point → ℝ) : 0 ≤ J i φ :=
    Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hw (j : S) : 0 ≤ w j :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hH (π j)).1.le) (hJ _ _)
  have hcmp : TrialJetComparison (x ∘ π) w 3 χ (ψ ∘ π) := by
    obtain ⟨D, hD, hDb⟩ := hψ.bounds
    refine ⟨?_, fun j ↦ hψ.smooth_right (π j), D + 1, by positivity, ?_⟩
    · intro j
      change ContDiffAt ℝ (3 : ℕ) (ψ (π j) + (j.val.2.2 * H (π j)) • j.val.2.1) (x (π j))
      exact (hψ.smooth_left (π j)).add (j.property.1.const_smul (j.val.2.2 * H (π j)))
    intro j k hk
    have hf : ContDiffAt ℝ k j.val.2.1 (x (π j)) := j.property.1.of_le (Nat.cast_le.mpr hk)
    have hg := (hψ.smooth_left (π j)).of_le (Nat.cast_le.mpr hk)
    have htest : ‖iteratedFDeriv ℝ k (j.val.2.1) (x (π j))‖ ≤ J (π j) j.val.2.1 :=
      Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l j.val.2.1 (x (π j))‖)
        (fun l _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have hd : ‖iteratedFDeriv ℝ k ((j.val.2.2 * H (π j)) • j.val.2.1) (x (π j))‖ ≤ w j := by
      rw [iteratedFDeriv_const_smul_apply hf, norm_smul, norm_mul,
        Real.norm_of_nonneg (hH (π j)).1.le]
      exact mul_le_mul_of_nonneg_left htest (mul_nonneg (norm_nonneg _) (hH (π j)).1.le)
    refine ⟨?_, (hDb (π j) k hk).1.trans (le_add_of_nonneg_right zero_le_one), ?_⟩
    · change ‖iteratedFDeriv ℝ k (ψ (π j) + (j.val.2.2 * H (π j)) • j.val.2.1) (x (π j))‖ ≤ _
      have hconst : ContDiffAt ℝ k ((j.val.2.2 * H (π j)) • j.val.2.1) (x (π j)) :=
        hf.const_smul (j.val.2.2 * H (π j))
      rw [iteratedFDeriv_add_apply hg hconst]
      exact (norm_add_le _ _).trans (add_le_add (hDb (π j) k hk).1 (hd.trans j.property.2.1))
    · change ‖iteratedFDeriv ℝ k (ψ (π j) + (j.val.2.2 * H (π j)) • j.val.2.1 - ψ (π j))
          (x (π j))‖ ≤ _
      rw [add_sub_cancel_left]
      exact hd.trans (le_mul_of_one_le_left (hw j) (le_add_of_nonneg_left hD))
  obtain ⟨C, hC, hfinite⟩ := exists_graph_trial_fixed_angle_oscillator_remainder_bound
    (H := H ∘ π) (θ := θ ∘ π) (g := g ∘ π) (V := V ∘ π) p δ hw
    (fun j ↦ hH (π j)) hcmp (trialJetComparison_self_reindex π hw hU)
    (trialJetComparison_self_reindex π hw hV) (fun j q ↦ hθ (π j) q)
    (fun j ↦ hscale (π j)) hR (fun j ↦ hx (π j)) (half_pos hε) (half_pos hμ)
    (fun j ↦ ⟨j.property.2.2.1, (half_le_self hε.le).trans (hs (π j))⟩)
    (fun j ↦ ⟨j.property.2.2.2, (half_le_self hμ.le).trans (hm (π j))⟩)
  refine ⟨C, hC, ?_⟩
  intro i φ hφ Ψ₀ r b hr hb
  let K := C * H i * J i φ
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC (hH i).1.le) (hJ i φ)
  apply norm_moving_surface_derivative_remainder_le hr.hasDerivAt hb.hasDerivAt hK
  have hp₀ : Ψ i φ 0 = ψ i := by simp only [Ψ, zero_mul, zero_smul, add_zero]
  obtain ⟨hCs, hCm⟩ := continuousAt_affine_graph_margins δ (H i)
    ((hψ.smooth_left i).differentiableAt (by simp)) (hφ.differentiableAt (by simp))
    (ne_of_gt (hε.trans_le (hs i)))
  have hw₀ : ContinuousAt (fun τ : ℝ ↦ ‖τ‖ * H i * J i φ) 0 :=
    (continuous_norm.continuousAt.mul continuousAt_const).mul continuousAt_const
  have hws : ∀ᶠ τ : ℝ in 𝓝 0, ‖τ‖ * H i * J i φ ≤ 1 := by
    apply (hw₀.eventually (gt_mem_nhds ?_)).mono fun _ h ↦ h.le
    simp only [norm_zero, zero_mul, zero_lt_one]
  have hss : ∀ᶠ τ : ℝ in 𝓝 0, ε / 2 ≤ graphTrialSlope δ (Ψ i φ τ) (x i) := by
    apply (hCs.eventually (lt_mem_nhds ?_)).mono fun _ h ↦ h.le
    change ε / 2 < graphTrialSlope δ (Ψ i φ 0) (x i)
    rw [hp₀]
    exact (half_lt_self hε).trans_le (hs i)
  have hms : ∀ᶠ τ : ℝ in 𝓝 0, μ / 2 ≤ graphTrialMassSq δ (Ψ i φ τ) (x i) := by
    apply (hCm.eventually (lt_mem_nhds ?_)).mono fun _ h ↦ h.le
    change μ / 2 < graphTrialMassSq δ (Ψ i φ 0) (x i)
    rw [hp₀]
    exact (half_lt_self hμ).trans_le (hm i)
  filter_upwards [hws, hss, hms] with τ hτ hτs hτm
  let j : S := ⟨(i, φ, τ), hφ, hτ, hτs, hτm⟩
  have he := hfinite j
  change ‖r τ - r 0 - g i / H i * (b τ - b 0)‖ ≤ K * ‖τ‖
  change ‖(graphTrialRescaledResidual p δ (H i) (Ψ i φ τ) (V i) (θ i) (x i) -
    graphTrialRescaledResidual p δ (H i) (ψ i) (V i) (θ i) (x i)) / H i ^ 2 -
      g i / H i * (graphTrialAcoustic α δ (Ψ i φ τ) (x i) -
        graphTrialAcoustic α δ (ψ i) (x i))‖ ≤ C * (‖τ‖ * H i * J i φ) at he
  dsimp only [r, b]
  change ‖graphTrialRescaledResidual p δ (H i) (Ψ i φ τ) (V i) (θ i) (x i) / H i ^ 2 -
    graphTrialRescaledResidual p δ (H i) (Ψ i φ 0) (V i) (θ i) (x i) / H i ^ 2 -
      g i / H i * (graphTrialAcoustic α δ (Ψ i φ τ) (x i) -
        graphTrialAcoustic α δ (Ψ i φ 0) (x i))‖ ≤ _
  rw [hp₀, ← sub_div]
  exact he.trans_eq (by dsimp only [K]; ring)

private theorem contDiffAt_trialSlice_fderiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × X → Y} {t : ℝ × X} (hF : ContDiffAt ℝ ∞ F t) :
    ContDiffAt ℝ ∞ (fun r : ℝ × X ↦ fderiv ℝ (fun q ↦ F (r.1, q)) r.2) t := by
  let L := (ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip
    (ContinuousLinearMap.inr ℝ ℝ X)
  apply (L.contDiff.contDiffAt.comp t (hF.fderiv_right (by simp))).congr_of_eventuallyEq
  filter_upwards [(hF.of_le (by simp) : ContDiffAt ℝ 1 F t).eventually (by simp)] with r hr
  exact ((hr.differentiableAt one_ne_zero).hasFDerivAt.comp r.2
    ((hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id r.2))).fderiv

private theorem contDiffAt_trialSlice_field
    {F : ℝ × Point → ℝ} {t : ℝ × Point} {d : ℝ × Point → Point}
    (hF : ContDiffAt ℝ ∞ F t) (hd : ContDiffAt ℝ ∞ d t) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Point ↦
      acousticFieldDeriv (fun q ↦ d (r.1, q)) (fun q ↦ F (r.1, q)) r.2) t :=
  (contDiffAt_trialSlice_fderiv hF).clm_apply hd

private theorem contDiffAt_trialTrace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ST → ℝ} {x : Y} (hf : ∀ v, ContDiffAt ℝ ∞ (fun y ↦ f y v) x) :
    ContDiffAt ℝ ∞ (fun y ↦ graphWaveTrace (f y)) x := by
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk]
  exact (hf (1, 0)).sub (ContDiffAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦
    hf (0, EuclideanSpace.basisFun (Fin 3) ℝ j))

private theorem contDiffAt_trialSlice_vector {Ψ : ℝ × Point → ℝ} {t : ℝ × Point}
    {δ : ℝ} (hΨ : ContDiffAt ℝ ∞ Ψ t)
    (hs : graphTrialSlope δ (fun q ↦ Ψ (t.1, q)) t.2 ≠ 0) (v : ST) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Point ↦ graphTrialVector δ (fun q ↦ Ψ (r.1, q)) v r.2) t := by
  let f (r : ℝ × Point) := fderiv ℝ (fun q ↦ Ψ (r.1, q)) r.2
  let w (r : ℝ × Point) : Space := v.2 + v.1 • r.2.1.2
  let T (r : ℝ × Point) := Real.exp (-(r.2.1.1 + Ψ r))
  let S (r : ℝ × Point) := graphTrialSlope δ (fun q ↦ Ψ (r.1, q)) r.2
  let a (r : ℝ × Point) := (v.1 - f r ((0, w r), 0)) / (T r * S r)
  have hf := contDiffAt_trialSlice_fderiv hΨ
  have hw : ContDiffAt ℝ ∞ w t := contDiffAt_const.add (contDiffAt_snd.fst.snd.const_smul _)
  have ht : ContDiffAt ℝ ∞ T t := (contDiffAt_snd.fst.fst.add hΨ).neg.exp
  have hS : ContDiffAt ℝ ∞ S t := by
    have hc : ContDiffAt ℝ ∞ (fun r : ℝ × Point ↦ (((1 : ℝ), (0 : Space)), -δ * r.2.2)) t :=
      (contDiffAt_const.prodMk contDiffAt_const).prodMk (contDiffAt_snd.snd.const_smul (-δ))
    apply ((contDiffAt_const (c := (1 : ℝ))).add
      (hf.clm_apply hc)).congr_of_eventuallyEq
    filter_upwards with r
    simp only [S, graphTrialSlope, trialClockField, acousticFieldDeriv, mul_one, neg_mul]
  have ha : ContDiffAt ℝ ∞ a t :=
    (contDiffAt_const.sub (hf.clm_apply ((contDiffAt_const.prodMk hw).prodMk contDiffAt_const))).div
      (ht.mul hS) (mul_ne_zero (Real.exp_ne_zero _) hs)
  exact (ha.prodMk ((ht.inv (Real.exp_ne_zero _)).smul hw)).prodMk
    ((ha.const_smul (-δ)).mul contDiffAt_snd.snd)

/-- Joint smoothness of the independent-angle graph residual in a smooth
one-parameter graph family. The wave is held fixed as a function of the
inverse coordinates while the family moves. -/
theorem contDiffAt_graphTrialRescaledResidual_graph_family
    {p : ℕ} {δ H θ : ℝ} {Ψ : ℝ × Point → ℝ} {V : ℝ → Point → ℝ}
    {t : ℝ × Point} (hΨ : ContDiffAt ℝ ∞ Ψ t)
    (hs : graphTrialSlope δ (fun q ↦ Ψ (t.1, q)) t.2 ≠ 0)
    (hm : 0 < graphTrialMassSq δ (fun q ↦ Ψ (t.1, q)) t.2)
    (hV : ContDiffAt ℝ ∞ (V θ) t.2)
    (hV₁ : ContDiffAt ℝ ∞ (fun q ↦ deriv (fun η ↦ V η q) θ) t.2)
    (hV₂ : ContDiffAt ℝ ∞ (fun q ↦ deriv (fun η ↦ deriv (fun ξ ↦ V ξ q) η) θ) t.2) :
    ContDiffAt ℝ ∞ (fun r : ℝ × Point ↦
      graphTrialRescaledResidual p δ H (fun q ↦ Ψ (r.1, q)) V θ r.2) t := by
  let α := 2 / ((p : ℝ) - 1)
  let d (v : ST) (r : ℝ × Point) := graphTrialVector δ (fun q ↦ Ψ (r.1, q)) v r.2
  let D (v : ST) (F : ℝ × Point → ℝ) (r : ℝ × Point) :=
    acousticFieldDeriv (fun q ↦ d v (r.1, q)) (fun q ↦ F (r.1, q)) r.2
  let M (r : ℝ × Point) := graphTrialMassSq δ (fun q ↦ Ψ (r.1, q)) r.2
  let A (r : ℝ × Point) := graphTrialRegularAmplitude α δ (fun q ↦ Ψ (r.1, q)) r.2
  have hd (v : ST) : ContDiffAt ℝ ∞ (d v) t := contDiffAt_trialSlice_vector hΨ hs v
  have hD (v : ST) {F : ℝ × Point → ℝ} (hF : ContDiffAt ℝ ∞ F t) :
      ContDiffAt ℝ ∞ (D v F) t := contDiffAt_trialSlice_field hF (hd v)
  have hM : ContDiffAt ℝ ∞ M t :=
    contDiffAt_trialTrace (fun v ↦ ((hd v).fst.fst).pow 2)
  have hlog := hM.log hm.ne'
  have hA : ContDiffAt ℝ ∞ A t :=
    (contDiffAt_const.mul ((hlog.div_const 2).add (contDiffAt_const.mul contDiffAt_snd.fst.fst))).exp
  have hpair {F : ℝ × Point → ℝ} (hF : ContDiffAt ℝ ∞ F t) :
      ContDiffAt ℝ ∞ (fun r ↦ graphWaveTrace (fun v ↦ (d v r).1.1 * D v F r)) t :=
    contDiffAt_trialTrace (fun v ↦ ((hd v).fst.fst).mul (hD v hF))
  have hwave {F : ℝ × Point → ℝ} (hF : ContDiffAt ℝ ∞ F t) :
      ContDiffAt ℝ ∞ (fun r ↦ graphWaveTrace (fun v ↦ D v (D v F) r)) t :=
    contDiffAt_trialTrace (fun v ↦ hD v (hD v hF))
  have hslow := hV.comp t contDiffAt_snd
  have hfast := hV₁.comp t contDiffAt_snd
  have hfast₂ := hV₂.comp t contDiffAt_snd
  have hδ := (contDiffAt_const.mul contDiffAt_snd.snd : ContDiffAt ℝ ∞
    (fun r : ℝ × Point ↦ H * r.2.2) t)
  have hAc :=
    (((hwave (contDiffAt_snd.fst.fst : ContDiffAt ℝ ∞ (fun r : ℝ × Point ↦ r.2.1.1) t)).add
      ((contDiffAt_const (c := α)).mul (hpair hlog))).div hM hm.ne').add
      (contDiffAt_const (c := (1 + 2 * α) * δ))
  have hDr := (hpair hfast).div hM hm.ne'
  have hW := (hwave (hA.mul hslow)).div (hM.mul hA)
    (mul_ne_zero hm.ne' (Real.exp_ne_zero _))
  exact ((hfast₂.add (hslow.pow p)).add
    (hδ.mul (((contDiffAt_const (c := (2 : ℝ))).mul hDr).add (hAc.mul hfast)))).add (hδ.mul (hδ.mul hW))

section Prefactor

open scoped RealInnerProductSpace

local notation "GradientJet" => Space × (ST →L[ℝ] ℝ)

private noncomputable def jetSpatialGradient : (ST →L[ℝ] ℝ) →L[ℝ] Space :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Space ST ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space))

private noncomputable def jetRadicand (q : GradientJet) : ℝ :=
  (1 - ⟪jetSpatialGradient q.2, q.1⟫) ^ 2 - ‖jetSpatialGradient q.2‖ ^ 2

private noncomputable def jetSlope (q : GradientJet) : ℝ := 1 + q.2 (1, 0)

private noncomputable def logJetMass (q : GradientJet) : ℝ :=
  Real.log (jetRadicand q) / 2 - Real.log (jetSlope q)

private theorem contDiff_jetRadicand : ContDiff ℝ ∞ jetRadicand :=
  ((contDiff_const.sub ((jetSpatialGradient.contDiff.comp contDiff_snd).inner ℝ contDiff_fst)).pow 2).sub
    (show ContDiff ℝ ∞ (fun q : GradientJet ↦ ‖jetSpatialGradient q.2‖ ^ 2) from
      (jetSpatialGradient.contDiff.comp contDiff_snd).norm_sq ℝ)

private theorem contDiff_jetSlope : ContDiff ℝ ∞ jetSlope :=
  contDiff_const.add (contDiff_snd.clm_apply contDiff_const)

private theorem jetRadicand_eq_physical {ψ : ST → ℝ} {z : ST} (hψ : DifferentiableAt ℝ ψ z) :
    jetRadicand (z.2, fderiv ℝ ψ z) = physicalGraphRadicand ψ z := by
  have he : fderiv ℝ (fun x ↦ ψ (z.1, x)) z.2 =
      (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    (hψ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  unfold jetRadicand physicalGraphRadicand
  rw [show gradient (fun x ↦ ψ (z.1, x)) z.2 = jetSpatialGradient (fderiv ℝ ψ z) by
    rw [gradient, he]; rfl]

private theorem jetSlope_eq_physical (ψ : ST → ℝ) (z : ST) :
    jetSlope (z.2, fderiv ℝ ψ z) = phaseGraphSlope 1 ψ z := by
  simp only [jetSlope, phaseGraphSlope, one_mul]

private theorem contDiffAt_logJetMass {q : GradientJet} (hs : 0 < jetSlope q) (hr : 0 < jetRadicand q) :
    ContDiffAt ℝ ∞ logJetMass q :=
  ((contDiff_jetRadicand.contDiffAt.log hr.ne').div_const 2).sub (contDiff_jetSlope.contDiffAt.log hs.ne')

private theorem exists_logJetMass_fderiv_bound {R D ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ B ≥ (0 : ℝ), ∀ q : GradientJet, ‖q.1‖ ≤ R → ‖q.2‖ ≤ D →
      ε ≤ jetSlope q → μ ≤ jetRadicand q → ‖fderiv ℝ logJetMass q‖ ≤ B := by
  let s := {q : GradientJet | ε ≤ jetSlope q ∧ μ ≤ jetRadicand q}
  let K := Metric.closedBall (0 : GradientJet) (max R D) ∩ s
  have hClosed : IsClosed s :=
    (isClosed_le continuous_const contDiff_jetSlope.continuous).inter
      (isClosed_le continuous_const contDiff_jetRadicand.continuous)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hClosed
  have hc : ContinuousOn (fun q ↦ ‖fderiv ℝ logJetMass q‖) K := by
    intro q hq
    exact (((contDiffAt_logJetMass (hε.trans_le hq.2.1) (hμ.trans_le hq.2.2)).fderiv_right
      (m := 0) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  refine ⟨max 0 B, le_max_left _ _, fun q hx hd hs hr ↦ ?_⟩
  have hmem : q ∈ K := by
    refine ⟨?_, hs, hr⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    exact ⟨hx.trans (le_max_left _ _), hd.trans (le_max_right _ _)⟩
  exact (hB (mem_image_of_mem _ hmem)).trans (le_max_right _ _)

/-- Along the moving inverse phase the relative derivative of the physical
residual prefactor is bounded by the scale times the first test jets.
The graph mass is handled in logarithmic form so the coefficient is
uniform in the initial scale and the absolute graph time. -/
theorem exists_moving_surface_prefactor_relative_bound
    {R D ε μ : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hμ : 0 < μ) (δ β : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {h : ℝ}, 0 < h → ∀ {a : ℝ → ℝ} {ψ χ : ST → ℝ} {y : Space},
      ‖y‖ ≤ R → ContDiffAt ℝ 2 ψ (a 0, y) → ContDiffAt ℝ 2 χ (a 0, y) →
      ‖fderiv ℝ ψ (a 0, y)‖ ≤ D → ‖fderiv ℝ (fderiv ℝ ψ) (a 0, y)‖ ≤ D →
      ε ≤ phaseGraphSlope 1 ψ (a 0, y) → μ ≤ physicalGraphRadicand ψ (a 0, y) →
      HasDerivAt a (-(acousticScale h δ (a 0) * χ (a 0, y)) / phaseGraphSlope 1 ψ (a 0, y)) 0 →
      let H := acousticScale h δ (a 0)
      let m τ := physicalGraphMass (ψ + (τ * H) • χ) (a τ, y)
      let Q τ := (m τ / acousticScale h δ (a τ)) ^ β
      ∃ b, HasDerivAt Q (Q 0 * b) 0 ∧
        ‖b‖ ≤ C * H * (‖χ (a 0, y)‖ + ‖fderiv ℝ χ (a 0, y)‖) := by
  obtain ⟨B, hB, hBbd⟩ := exists_logJetMass_fderiv_bound (R := R) (D := D) hε hμ
  refine ⟨‖β‖ * ((‖1 + δ‖ + D + B * D) / ε + 1 + B), by positivity, ?_⟩
  intro h hh a ψ χ y hy hψ hχ hψ₁ hψ₂ hSlope hRad ha H m Q
  let z := (a 0, y)
  let da := -(H * χ z) / phaseGraphSlope 1 ψ z
  let z' : ST := (da, 0)
  let q τ := (y, fderiv ℝ (ψ + (τ * H) • χ) (a τ, y))
  let J := ‖χ z‖ + ‖fderiv ℝ χ z‖
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hJ : 0 ≤ J := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw : 0 < phaseGraphSlope 1 ψ z := hε.trans_le hSlope
  have hda : ‖da‖ ≤ H * J / ε := by
    dsimp only [da]
    rw [norm_div, norm_neg, norm_mul, Real.norm_of_nonneg hH.le, Real.norm_of_nonneg hw.le]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hH.le) hw.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hH.le hJ) hε hSlope)
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hz : ‖z'‖ = ‖da‖ := by simp only [z', Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hpath : HasDerivAt (fun τ ↦ (a τ, y)) z' 0 := ha.prodMk (hasDerivAt_const 0 y)
  have hf₀ := (hψ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hf₁ := ((hψ.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hc₀ := (hχ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hc₁ := ((hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hpath
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const H
  let d := fderiv ℝ (fderiv ℝ ψ) z z' + H • fderiv ℝ χ z
  have hq : HasDerivAt q ((0 : Space), d) 0 := by
    refine (hasDerivAt_const 0 y).prodMk ?_
    have htmp := hf₁.add (ht.smul hc₁)
    simp only [one_mul, zero_mul, zero_smul, zero_add, Function.comp_apply] at htmp
    apply htmp.congr_of_eventuallyEq
    have hnearψ := hpath.continuousAt.eventually
      ((hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
    have hnearχ := hpath.continuousAt.eventually ((hχ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
    filter_upwards [hnearψ, hnearχ] with τ hψτ hχτ
    have hχ' := hχτ.differentiableAt one_ne_zero
    change fderiv ℝ (ψ + (τ * H) • χ) (a τ, y) = _
    rw [fderiv_add (hψτ.differentiableAt one_ne_zero) (hχ'.const_smul _), fderiv_const_smul_field]
    rfl
  have hq₀ : q 0 = (z.2, fderiv ℝ ψ z) := by simp only [q, zero_mul, zero_smul, add_zero, z]
  have hs₀ : ε ≤ jetSlope (q 0) := by rwa [hq₀, jetSlope_eq_physical ψ z]
  have hm₀ : μ ≤ jetRadicand (q 0) := by
    rwa [hq₀, jetRadicand_eq_physical (hψ.differentiableAt (by norm_num))]
  have hlog := ((contDiffAt_logJetMass (hε.trans_le hs₀) (hμ.trans_le hm₀)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hq
  let b := β * ((1 + δ) * da + (fderiv ℝ ψ z z' + H * χ z) +
    fderiv ℝ logJetMass (q 0) (0, d))
  have he : (fun τ ↦ Real.exp (β * ((1 + δ) * a τ +
        (ψ + (τ * H) • χ) (a τ, y) + logJetMass (q τ) - Real.log h))) =ᶠ[𝓝 0] Q := by
    have hnearψ := hpath.continuousAt.eventually
      ((hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp))
    have hnearχ := hpath.continuousAt.eventually (hχ.eventually (by simp))
    filter_upwards [hnearψ, hnearχ,
      hq.continuousAt.eventually (contDiff_jetSlope.continuous.continuousAt.eventually (lt_mem_nhds (hε.trans_le hs₀))),
      hq.continuousAt.eventually (contDiff_jetRadicand.continuous.continuousAt.eventually (lt_mem_nhds (hμ.trans_le hm₀)))]
      with τ hψτ hχτ hsτ hmτ
    let Ψ := ψ + (τ * H) • χ
    have hd : DifferentiableAt ℝ Ψ (a τ, y) :=
      (hψτ.differentiableAt one_ne_zero).add ((hχτ.differentiableAt (by norm_num)).const_smul _)
    have hsτ' : 0 < phaseGraphSlope 1 Ψ (a τ, y) := by
      rwa [show q τ = (y, fderiv ℝ Ψ (a τ, y)) from rfl, jetSlope_eq_physical Ψ (a τ, y)] at hsτ
    have hrτ' : 0 < physicalGraphRadicand Ψ (a τ, y) := by
      rwa [show q τ = (y, fderiv ℝ Ψ (a τ, y)) from rfl, jetRadicand_eq_physical hd] at hmτ
    change Real.exp _ = (physicalGraphMass Ψ (a τ, y) / acousticScale h δ (a τ)) ^ β
    unfold acousticScale
    rw [physicalGraphMass, Real.rpow_def_of_pos
      (div_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hrτ') hsτ'))
        (mul_pos hh (Real.exp_pos _))), Real.log_div (mul_ne_zero (Real.exp_ne_zero _)
        (div_ne_zero (Real.sqrt_pos.2 hrτ').ne' hsτ'.ne')) (mul_ne_zero hh.ne' (Real.exp_ne_zero _)),
      Real.log_mul (Real.exp_ne_zero _) (div_ne_zero (Real.sqrt_pos.2 hrτ').ne' hsτ'.ne'),
      Real.log_div (Real.sqrt_pos.2 hrτ').ne' hsτ'.ne', Real.log_exp,
      Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt hrτ'.le,
      logJetMass, show q τ = (y, fderiv ℝ Ψ (a τ, y)) from rfl,
      jetRadicand_eq_physical hd, jetSlope_eq_physical Ψ (a τ, y)]
    congr 1
    ring
  have hscalar := hf₀.add (ht.mul hc₀)
  have hwhole := (((((ha.const_mul (1 + δ)).add hscalar).add hlog).sub_const
    (Real.log h)).const_mul β).exp
  have hder : HasDerivAt Q (Q 0 * b) 0 := by
    apply (hwhole.congr_of_eventuallyEq he.symm).congr_deriv
    simp only [one_mul, zero_mul, add_zero, Function.comp_apply]
    rw [← he.eq_of_nhds]
    rfl
  refine ⟨b, hder, ?_⟩
  have hdb : ‖d‖ ≤ D * ‖da‖ + H * ‖fderiv ℝ χ z‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← hz]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hψ₂ (norm_nonneg _))
    · rw [norm_smul, Real.norm_of_nonneg hH.le]
  have hbG : ‖fderiv ℝ logJetMass (q 0)‖ ≤ B := by
    apply hBbd _ ?_ ?_ hs₀ hm₀ <;> rw [hq₀] <;> assumption
  have heG : ‖fderiv ℝ logJetMass (q 0) (0, d)‖ ≤ B * (D * ‖da‖ + H * ‖fderiv ℝ χ z‖) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul hbG hdb (norm_nonneg _) hB
  have heψ : ‖fderiv ℝ ψ z z'‖ ≤ D * ‖da‖ := by
    rw [← hz]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hψ₁ (norm_nonneg _))
  dsimp only [b]
  rw [norm_mul, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖1 + δ‖ * ‖da‖ + (D * ‖da‖ + H * ‖χ z‖) +
        B * (D * ‖da‖ + H * ‖fderiv ℝ χ z‖) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (by rw [norm_mul]) ((norm_add_le _ _).trans
          (add_le_add heψ (by rw [norm_mul, Real.norm_of_nonneg hH.le]))))) heG)
    _ ≤ ‖1 + δ‖ * (H * J / ε) + (D * (H * J / ε) + H * J) +
        B * (D * (H * J / ε) + H * J) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hda (norm_nonneg _))
        (add_le_add (mul_le_mul_of_nonneg_left hda hD) (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (norm_nonneg _)) hH.le)))
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hda hD)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hH.le)) hB)
    _ = ((‖1 + δ‖ + D + B * D) / ε + 1 + B) * (H * J) := by ring

end Prefactor

/-- The moving evaluation and prefactor contribute a first-order error
to the fixed-coordinate derivative. This applies to the residual with
both physical clocks already evaluated in its second argument. -/
theorem norm_normalized_evaluated_moving_surface_sub_fixed_le
    {R : ℝ × ℝ → ℝ} {a Q : ℝ → ℝ} {H C D B J b da : ℝ}
    (hH : 0 < H) (hQ₀ : Q 0 ≠ 0)
    (hR : DifferentiableAt ℝ R (0, a 0)) (ha : HasDerivAt a da 0)
    (hQ : HasDerivAt Q (Q 0 * b) 0)
    (hvalue : ‖R (0, a 0)‖ ≤ C * H ^ 3)
    (htime : ‖deriv (fun s ↦ R (0, s)) (a 0)‖ ≤ D * H ^ 2)
    (hb : ‖b‖ ≤ B * J) (hda : ‖da‖ ≤ H * (B * J)) :
    ‖deriv (fun τ ↦ Q τ * R (τ, a τ)) 0 / (Q 0 * H ^ 2) -
        deriv (fun τ ↦ R (τ, a 0) / H ^ 2) 0‖ ≤ (B * (C + D)) * H * J := by
  have hs := (hR.hasFDerivAt.comp_hasDerivAt (a 0)
    ((hasDerivAt_const (a 0) (0 : ℝ)).prodMk (hasDerivAt_id' (a 0)))).deriv
  have ht := hR.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (a 0)))
  have hd := hasDerivAt_movingSurfaceResidual_product hR ha hQ
  have he : fderiv ℝ R (0, a 0) (0, da) =
      da * deriv (fun s ↦ R (0, s)) (a 0) := by
    change deriv (fun s ↦ R (0, s)) (a 0) = _ at hs
    rw [hs, show ((0, da) : ℝ × ℝ) = da • ((0, 1) : ℝ × ℝ) by simp, map_smul, smul_eq_mul]
  have ht' := (ht.div_const (H ^ 2)).deriv
  change deriv (fun τ ↦ R (τ, a 0) / H ^ 2) 0 = _ at ht'
  rw [hd.deriv, ht', he]
  calc
    _ = ‖(b * R (0, a 0) + da * deriv (fun s ↦ R (0, s)) (a 0)) / H ^ 2‖ := by
      congr 1
      field_simp [hQ₀, hH.ne']
      ring
    _ ≤ _ := norm_evaluated_moving_surface_error_le hH hvalue htime hb hda

/-- Pointwise first-order remainder for a prefactored residual variation.
The fixed-phase slice is the rescaled graph residual, and the other slice
follows the evaluated phase clock. The bounds needed on this evaluated
slice are its residual value and its time derivative. -/
theorem exists_graph_trial_evaluated_differential_remainder_bound {I : Type*}
    {x : I → Point} {H θ g : I → ℝ} {ψ U : I → Point → ℝ}
    {V : I → ℝ → Point → ℝ} (p : ℕ) (δ : ℝ)
    (hH : ∀ i, H i ∈ Ioc 0 1)
    (hψ : TrialJetComparison x (fun _ ↦ 0) 3 ψ ψ)
    (hU : TrialJetComparison x (fun _ ↦ 0) 1 U U)
    (hV : TrialJetComparison x (fun _ ↦ 0) 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)))
    (hθ : ∀ i q, deriv (fun η ↦ V i η q) (θ i) = g i + H i ^ 2 * U i q)
    (hscale : ∀ i, (x i).2 = 1)
    {R ε μ : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hs : ∀ i, ε ≤ graphTrialSlope δ (ψ i) (x i))
    (hm : ∀ i, μ ≤ graphTrialMassSq δ (ψ i) (x i))
    {A D B : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    let α := 2 / ((p : ℝ) - 1)
    ∃ C ≥ (0 : ℝ), ∀ i (φ : Point → ℝ), ContDiffAt ℝ 3 φ (x i) →
      let Ψ τ := ψ i + (τ * H i) • φ
      let J := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (x i)‖
      ∀ {F : ℝ × ℝ → ℝ} {a Q : ℝ → ℝ} {da db b : ℝ},
        (fun τ ↦ F (τ, a 0)) =ᶠ[𝓝 0]
          (fun τ ↦ graphTrialRescaledResidual p δ (H i) (Ψ τ) (V i) (θ i) (x i)) →
        HasDerivAt (fun τ ↦ graphTrialAcoustic α δ (Ψ τ) (x i)) (H i * db) 0 →
        DifferentiableAt ℝ F (0, a 0) → HasDerivAt a da 0 → Q 0 ≠ 0 →
        HasDerivAt Q (Q 0 * b) 0 →
        ‖F (0, a 0)‖ ≤ A * H i ^ 3 →
        ‖deriv (fun u ↦ F (0, u)) (a 0)‖ ≤ D * H i ^ 2 →
        ‖da‖ ≤ H i * (B * J) → ‖b‖ ≤ B * J →
        ‖deriv (fun τ ↦ Q τ * F (τ, a τ)) 0 / (Q 0 * H i ^ 2) - g i * db‖ ≤
          C * H i * J := by
  intro α
  obtain ⟨C, hC, hfixed⟩ := exists_graph_trial_fixed_angle_differential_bound p δ
    hH hψ hU hV hθ hscale hR hx hε hμ hs hm
  refine ⟨B * (A + D) + C, by positivity, ?_⟩
  intro i φ hφ Ψ J F a Q da db b he hb₁ hF ha hQ₀ hQ hvalue htime hda hb
  let r τ := graphTrialRescaledResidual p δ (H i) (Ψ τ) (V i) (θ i) (x i) / H i ^ 2
  have hr₀ := (hF.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (a 0)))).div_const (H i ^ 2)
  have hre : r =ᶠ[𝓝 0] fun τ ↦ F (τ, a 0) / H i ^ 2 :=
    he.symm.mono fun τ hτ ↦ congrArg (· / H i ^ 2) hτ
  have hr : DifferentiableAt ℝ r 0 := (hr₀.congr_of_eventuallyEq hre).differentiableAt
  have h := hfixed i φ hφ hr hb₁.differentiableAt
  change ‖deriv r 0 - (g i / H i) *
    deriv (fun τ ↦ graphTrialAcoustic α δ (Ψ τ) (x i)) 0‖ ≤ C * H i * J at h
  rw [hb₁.deriv] at h
  have hcancel : g i / H i * (H i * db) = g i * db := by
    field_simp [(hH i).1.ne']
  rw [hcancel] at h
  have heval := norm_normalized_evaluated_moving_surface_sub_fixed_le (hH i).1 hQ₀ hF ha hQ
    hvalue htime hb hda
  rw [← hre.deriv_eq] at heval
  let T := deriv (fun τ ↦ Q τ * F (τ, a τ)) 0 / (Q 0 * H i ^ 2)
  change ‖T - g i * db‖ ≤ _
  rw [show T - g i * db = (T - deriv r 0) + (deriv r 0 - g i * db) by ring]
  exact ((norm_add_le _ _).trans (add_le_add heval h)).trans_eq (by ring)

/-- The physical wave pulls back through a local inverse graph germ.
Only the graph equation in a neighborhood of the evaluation point
enters the two Cartesian differentiations. -/
theorem waveOperator_physicalGraphPullback_eq_of_local_inverse
    {ψ A U : ST → ℝ} {p : ST} (ht : p.1 < 0) (hA : ContDiffAt ℝ ∞ A p) :
    let X := physicalGraphCoordinates A
    let z := X p
    ContDiffAt ℝ ∞ ψ z → ContDiffAt ℝ ∞ U z →
    phaseGraphSlope 1 ψ z ≠ 0 →
    (∀ᶠ q in 𝓝 p, A q + ψ (X q) = (physicalToSimilarity q).1) →
    waveOperator (Function.curry (U ∘ X)) p.1 p.2 = graphWaveOperator ψ U z := by
  intro X z hψ hU hw hgraph
  have hX : ContDiffAt ℝ ∞ X p := hA.prodMk
    ((contDiffAt_fst.neg.inv (neg_pos.mpr ht).ne').smul contDiffAt_snd)
  have hnearψ := (hψ.of_le (by simp) : ContDiffAt ℝ 1 ψ z).eventually (by simp)
  have hnearA := (hA.of_le (by simp) : ContDiffAt ℝ 1 A p).eventually (by simp)
  have hnearU := (hU.of_le (by simp) : ContDiffAt ℝ 1 U z).eventually (by simp)
  have hnearw := (contDiffAt_physical_graph_slope hψ).continuousAt.eventually_ne hw
  have hX' (v : ST) : (fun q ↦ fderiv ℝ X q v) =ᶠ[𝓝 p] fun q ↦ graphPhysicalVector ψ v (X q) := by
    filter_upwards [hnearA, hX.continuousAt.eventually hnearψ, hX.continuousAt.eventually hnearw,
      continuous_fst.continuousAt.eventually (gt_mem_nhds ht),
      eventually_eventually_nhds.mpr hgraph] with q hAq hψq hwq htq hq
    have htq' := (neg_pos.mpr htq).ne'
    have hneg : DifferentiableAt ℝ (fun r : ST ↦ -r.1) q := differentiableAt_fst.neg
    have hy : DifferentiableAt ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q :=
      (hneg.inv htq').smul differentiableAt_snd
    have hd := (hAq.differentiableAt (by simp)).hasFDerivAt.prodMk hy.hasFDerivAt
    change HasFDerivAt X _ q at hd
    have hT : Real.exp (-((X q).1 + ψ (X q))) = -q.1 := by
      change Real.exp (-(A q + ψ (X q))) = _
      rw [hq.self_of_nhds]
      simpa only [physicalToSimilarity, neg_neg] using Real.exp_log (neg_pos.mpr htq)
    have hsim : DifferentiableAt ℝ (physicalToSimilarity (E := Space)) q :=
      ((hneg.log htq').neg).prodMk hy
    have hspace : fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v =
        (-q.1)⁻¹ • (v.2 + v.1 • (X q).2) := by
      rw [show fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v =
          (fderiv ℝ physicalToSimilarity q v).2 from
        DFunLike.congr_fun hsim.hasFDerivAt.snd.fderiv v,
        fderiv_physicalToSimilarity_apply htq]
      rfl
    rw [hd.fderiv]
    change (fderiv ℝ A q v, fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v) = _
    rw [hspace, fderiv_physical_graph_phase_apply htq (hAq.differentiableAt (by simp))
      (hψq.differentiableAt (by simp)) hwq hq]
    unfold graphPhysicalVector
    rw [hT]
    rfl
  have first (v : ST) :
      (fun q ↦ fderiv ℝ (U ∘ X) q v) =ᶠ[𝓝 p] graphPhysicalDerivative ψ v U ∘ X := by
    filter_upwards [hX' v, (hX.of_le (by simp) : ContDiffAt ℝ 1 X p).eventually (by simp),
      hX.continuousAt.eventually hnearU] with q he hXq hUq
    rw [fderiv_comp q (hUq.differentiableAt (by simp)) (hXq.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, he]
    rfl
  have second (v : ST) :
      fderiv ℝ (fun q ↦ fderiv ℝ (U ∘ X) q v) p v =
        graphPhysicalDerivative ψ v (graphPhysicalDerivative ψ v U) z := by
    rw [(first v).fderiv_eq, fderiv_comp p
      ((contDiffAt_graphPhysicalDerivative hψ hU hw v).differentiableAt (by simp))
      (hX.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, (hX' v).eq_of_nhds]
    rfl
  have hUC : ContDiffAt ℝ 2 (Function.uncurry (Function.curry (U ∘ X))) (p.1, p.2) :=
    (hU.comp p hX).of_le (by simp)
  rw [waveOperator_eq_directional_trace hUC]
  change graphWaveTrace (fun v ↦ fderiv ℝ (fun q ↦ fderiv ℝ (U ∘ X) q v) p v) = _
  simp_rw [second]
  rfl

/-- The prefactored graph-clock residual equals the physical scalar residual
on the local inverse chart. Both the graph and waveform can therefore be
taken from one member of the moving family when differentiating at a fixed
physical point. -/
theorem scalar_wave_eq_prefactored_graphTrialClockResidual_of_local_inverse
    {p : ℕ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ A : ST → ℝ} {v : (Clock E) → ℝ}
    {s : ST} (ht : s.1 < 0) (hA : ContDiffAt ℝ ∞ A s)
    {Ω : Set ST} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (hw : ∀ z ∈ Ω, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ω, 0 < physicalGraphRadicand ψ z)
    (hv : ∀ z ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ z)) :
    let X := physicalGraphCoordinates A
    let z := X s
    let U (q : ST) := graphTrialAmplitude p ψ h δ q * v (graphTrialClock rate h δ q)
    z ∈ Ω → (∀ᶠ q in 𝓝 s, A q + ψ (X q) = (physicalToSimilarity q).1) →
    waveOperator (Function.curry (U ∘ X)) s.1 s.2 + U z ^ p =
      (physicalGraphMass ψ z / acousticScale h δ z.1) ^ (2 + 2 / ((p : ℝ) - 1)) *
        graphTrialClockResidual p rate h δ ψ v (graphTrialClock rate h δ z) := by
  intro X z U hz he
  have hhz : 0 < acousticScale h δ z.1 := mul_pos hh (Real.exp_pos _)
  have hmz : 0 < physicalGraphMass ψ z :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hm z hz)) (hw z hz))
  have hψz := hψ.contDiffAt (hΩ.mem_nhds hz)
  have hScale : ContDiffAt ℝ ∞ (fun q : ST ↦ acousticScale h δ q.1) z :=
    contDiffAt_const.mul (contDiffAt_fst.const_smul (-δ)).exp
  have hAmp : ContDiffAt ℝ ∞ (graphTrialAmplitude p ψ h δ) z :=
    (((contDiffAt_physicalGraphMass_sigma p hψz (hm z hz) (hw z hz)).1).div
      hScale hhz.ne').rpow_const_of_ne (div_pos hmz hhz).ne'
  have hFast : ContDiffAt ℝ ∞ (fun q : ST ↦ acousticFastPhase h δ q.1) z := by
    change ContDiffAt ℝ ∞ (fun q : ST ↦ if δ = 0 then q.1 / h else
      Real.exp (δ * q.1) / (δ * h)) z
    by_cases hd : δ = 0
    · simp only [ite_eq_left hd]
      exact contDiffAt_fst.div_const h
    · simp only [ite_eq_right hd]
      exact (contDiffAt_fst.const_smul δ).exp.div_const (δ * h)
  have hClock : ContDiffAt ℝ ∞ (graphTrialClock rate h δ) z :=
    ((contDiffAt_fst.smul contDiffAt_const).prodMk (hScale.prodMk hFast)).prodMk contDiffAt_id
  have hU : ContDiffAt ℝ ∞ U z := hAmp.mul ((hv z hz).comp z hClock)
  have hWave := waveOperator_physicalGraphPullback_eq_of_local_inverse ht hA hψz hU (hw z hz).ne' he
  change waveOperator (Function.curry (U ∘ X)) s.1 s.2 = graphWaveOperator ψ U z at hWave
  rw [hWave]
  have hSource := graphCorrectionTrialSource_eq_clockResidual hp rate hh hΩ hψ hm hw hv hz
  let H := acousticScale h δ z.1
  let m := physicalGraphMass ψ z
  let A₀ := graphTrialAmplitude p ψ h δ z
  let S := physicalGraphSigma p ψ z ^ (1 / 2 : ℝ)
  let W := graphWaveOperator ψ U z + U z ^ p
  let F := graphTrialClockResidual p rate h δ ψ v (graphTrialClock rate h δ z)
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (div_pos hmz hhz) _
  have hS : 0 < S := by
    apply Real.rpow_pos_of_pos
    unfold physicalGraphSigma trialDensitySigma
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
      (div_pos (Real.sqrt_pos.2 (hm z hz)) (hw z hz)) _)) (hw z hz)
  change -(S * (H ^ 2)⁻¹ * (H ^ 2 / (m ^ 2 * A₀) * W)) = -(H ^ 2)⁻¹ * (S * F) at hSource
  have hfactor : (m / H) ^ (2 + 2 / ((p : ℝ) - 1)) = m ^ 2 * A₀ / H ^ 2 := by
    rw [Real.rpow_add (div_pos hmz hhz), Real.rpow_two, div_pow, div_mul_eq_mul_div]
    rfl
  change W = (m / H) ^ (2 + 2 / ((p : ℝ) - 1)) * F
  rw [hfactor]
  have hcancel (S H m A W F : ℝ) (hs : S ≠ 0) (hh : H ≠ 0) (hm : m ≠ 0) (ha : A ≠ 0)
      (he : -(S * (H ^ 2)⁻¹ * (H ^ 2 / (m ^ 2 * A) * W)) = -(H ^ 2)⁻¹ * (S * F)) :
      W = m ^ 2 * A / H ^ 2 * F := by
    field_simp [hs, hh, hm, ha] at he ⊢
    linear_combination -he
  exact hcancel S H m A₀ W F hS.ne' hhz.ne' hmz.ne' hA₀.ne' hSource

/-- Differentiating the prefactored clock residual along an inverse graph
family gives the Cartesian linearized wave at the fixed physical point.
The wave and potential are evaluated at the unperturbed trial. -/
theorem hasDerivAt_prefactored_graphTrialClockResidual_of_local_inverse
    {p : ℕ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ A : ℝ → ST → ℝ} {v : (Clock E) → ℝ}
    {s : ST} (ht : s.1 < 0) {Ω : Set ST} (hΩ : IsOpen Ω)
    (hv : ∀ q ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q)) :
    let X τ := physicalGraphCoordinates (A τ)
    let z τ := X τ s
    let W τ (q : ST) := graphTrialAmplitude p (ψ τ) h δ q * v (graphTrialClock rate h δ q)
    let u (r : ℝ × ST) := W r.1 (X r.1 r.2)
    let d t x := fderiv ℝ u (0, (t, x)) (1, 0)
    let Q τ := (physicalGraphMass (ψ τ) (z τ) / acousticScale h δ (z τ).1) ^ (2 + 2 / ((p : ℝ) - 1))
    let F τ := graphTrialClockResidual p rate h δ (ψ τ) v (graphTrialClock rate h δ (z τ))
    (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (A τ) s ∧
      ContDiffOn ℝ ∞ (ψ τ) Ω ∧ z τ ∈ Ω ∧
      (∀ q ∈ Ω, 0 < phaseGraphSlope 1 (ψ τ) q) ∧
      (∀ q ∈ Ω, 0 < physicalGraphRadicand (ψ τ) q) ∧
      (∀ᶠ q in 𝓝 s, A τ q + ψ τ (X τ q) = (physicalToSimilarity q).1)) →
    ContDiffAt ℝ 3 u (0, s) →
    HasDerivAt (fun τ ↦ Q τ * F τ)
      (waveOperator d s.1 s.2 + (p : ℝ) * u (0, s) ^ (p - 1) * d s.1 s.2) 0 := by
  intro X z W u d Q F hnear hu
  have hd := hasDerivAt_scalar_wave_moving_surface_linearization (p := p)
    (t := s.1) (x := s.2) hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [hnear] with τ ⟨hA, hψ, hz, hs, hm, he⟩
  have hw := scalar_wave_eq_prefactored_graphTrialClockResidual_of_local_inverse
    hp rate hh ht hA hΩ hψ hs hm hv hz he
  exact hw.symm

/-- At a phase point, the clock residual of a smooth graph is the
independent-angle residual of its centered lift. This applies separately
to every graph in the affine moving family. -/
theorem graphTrialClockResidual_eq_centered_rescaled
    {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (y : Space)
    {ψ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {v : (Clock E) → ℝ} (hv : ContDiffOn ℝ ∞ v {q | 0 < q.1.2.1})
    (hw : 0 < phaseGraphSlope 1 ψ (a, y)) (hr : 0 < physicalGraphRadicand ψ (a, y)) :
    let H : ℝˣ := Units.mk0 (acousticScale h δ a) (mul_pos hh (Real.exp_pos _)).ne'
    let χ (q : Point) := ψ (q.1.1 + a, q.1.2)
    let W (θ : ℝ) (q : Point) := v (((q.1.1 + a) • rate, (H : ℝ) * q.2, θ), (q.1.1 + a, q.1.2))
    (∀ᶠ r in 𝓝 ((0, y), (H : ℝ)), 0 < graphTrialMassSq δ χ r) →
    graphTrialClockResidual p rate h δ ψ v (graphTrialClock rate h δ (a, y)) =
      graphTrialRescaledResidual p δ H χ W (acousticFastPhase h δ a) ((0, y), 1) := by
  intro H χ W hm
  let Ψ (q : Point) := ψ q.1
  let U (θ : ℝ) (q : Point) := v (graphTrialProfileOrbit rate θ q)
  have hpatch : graphTrialPatched h δ ψ Ψ = ψ := by
    have he : Ψ ∘ graphTrialClockRestriction h δ = ψ := rfl
    funext z
    simp only [graphTrialPatched, he, sub_self, trialGraphPerturbation, Pi.zero_apply, smul_zero, ite_self, add_zero]
  have hpull := graphTrialResidual_eq_clockResidual (p := p) rate hh hψ
    (ψ := Ψ) (hψ.comp contDiff_fst).contDiffOn ha hv (hpatch.symm ▸ hw) (hpatch.symm ▸ hr)
  rw [hpatch] at hpull
  have ht : Ψ ∘ trialGraphTimeShift a = χ := by
    funext q
    rcases q with ⟨⟨t, x⟩, k⟩
    simp only [Function.comp_apply, Ψ, χ, trialGraphTimeShift, Prod.mk_add_mk, add_zero]
  have hc : graphTrialClockRestriction h δ (a, y) = trialGraphTimeShift a ((0, y), (H : ℝ)) := by
    simp only [graphTrialClockRestriction, trialGraphTimeShift, Prod.mk_add_mk, zero_add, add_zero, H]
    rfl
  rw [← hpull, hc, graphTrialResidual_timeShift p a δ Ψ U
    (acousticFastPhase h δ a) ((0, y), (H : ℝ)) (ht.symm ▸ hm), ht]
  have hres := graphTrialResidual_comp_scale p δ H χ (fun θ ↦ U θ ∘ trialGraphTimeShift a)
    (acousticFastPhase h δ a) ((0, y), 1)
  rw [mul_one] at hres
  refine hres.trans ?_
  congr 1
  funext θ q
  rcases q with ⟨⟨t, x⟩, k⟩
  simp only [Function.comp_apply, U, W, graphTrialProfileOrbit, trialGraphTimeShift,
    Prod.mk_add_mk, add_zero]

section LiftedAcoustic

open private graphTrialVector_fst_of_lift fderiv_lift_at clockJet_of_independent clockJet_mass
  from NLW.Acoustic.GraphTrialInverseNormalization

/-- For a graph with its slow scale already evaluated, the acoustic
coefficient is independent of the unused lifted scale coordinate. -/
theorem graphTrialAcoustic_lift_eq_zeroScale {ψ : ST → ℝ} {z : ST} {α δ : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hw : 0 < phaseGraphSlope 1 ψ z)
    (hr : 0 < physicalGraphRadicand ψ z) (H : ℝ) :
    graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) (z, H) =
      graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) (z, 0) := by
  let Ψ : Point → ℝ := fun q ↦ ψ q.1
  let M (u : ST) := graphWaveTrace (fun v ↦ (graphPhysicalVector ψ v u).1 ^ 2)
  have hl (q : Point) (v : ST) : (graphTrialVector δ Ψ v q).1 =
      graphPhysicalVector ψ v q.1 := graphTrialVector_fst_of_lift (hψ.differentiable (by simp) q.1) δ v
  have he : graphTrialMassSq δ Ψ = M ∘ Prod.fst := by
    funext q
    unfold graphTrialMassSq M
    simp_rw [hl]
    rfl
  have hM : ContDiffAt ℝ ∞ M z :=
    contDiffAt_trialTrace fun v ↦ ((contDiffAt_graphPhysicalVector hψ.contDiffAt hw.ne' v).fst).pow 2
  have hm : 0 < M z := by
    have hh := graphTrialMassSq_clockRestriction (h := 0) (δ := δ) (z := z)
      ((hψ.comp contDiff_fst).differentiable (by simp) _) (ψ := Ψ)
      (show 0 ≤ physicalGraphRadicand ψ z from hr.le)
    rw [he] at hh
    change M z = physicalGraphMass ψ z ^ 2 at hh
    rw [hh]
    exact pow_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hw)) _
  have hd {F : ST → ℝ} {q : Point} (hF : DifferentiableAt ℝ F q.1) (v : ST) :
      acousticFieldDeriv (graphTrialVector δ Ψ v) (F ∘ Prod.fst) q =
        graphPhysicalDerivative ψ v F q.1 := by
    change fderiv ℝ (fun r : Point ↦ F r.1) q (graphTrialVector δ Ψ v q) = _
    rw [fderiv_lift_at hF, hl, graphPhysicalDerivative]
  have hW (K : ℝ) : graphTrialWave δ Ψ (fun q : Point ↦ q.1.1) (z, K) =
      graphWaveOperator ψ Prod.fst z := by
    have heq (v : ST) : acousticFieldDeriv (graphTrialVector δ Ψ v)
        (fun q : Point ↦ q.1.1) = graphPhysicalDerivative ψ v Prod.fst ∘ Prod.fst :=
      funext fun q ↦ hd differentiableAt_fst v
    unfold graphTrialWave graphWaveOperator
    simp_rw [heq]
    exact congrArg graphWaveTrace (funext fun v ↦
      hd (q := (z, K)) ((contDiffAt_graphPhysicalDerivative hψ.contDiffAt
        contDiffAt_fst hw.ne' v).differentiableAt (by simp)) v)
  have hPair (K : ℝ) :
      graphTrialPhasePair δ Ψ (fun q ↦ Real.log (graphTrialMassSq δ Ψ q)) (z, K) =
        graphWaveTrace (fun v ↦ (graphPhysicalVector ψ v z).1 *
          graphPhysicalDerivative ψ v (Real.log ∘ M) z) := by
    unfold graphTrialPhasePair
    rw [he]
    exact congrArg graphWaveTrace (funext fun v ↦ by
      rw [hl]
      congr 1
      exact hd (q := (z, K)) ((hM.log hm.ne').differentiableAt (by simp)) v)
  change graphTrialAcoustic α δ Ψ (z, H) = graphTrialAcoustic α δ Ψ (z, 0)
  unfold graphTrialAcoustic
  rw [hW, hW, hPair, hPair, he]
  rfl

/-- The fixed-angle acoustic contribution at unit lifted scale is the full
shifted differential at a smooth corrected graph. Its graph variation is
the physical exponential scale times the test. -/
theorem hasDerivAt_graphTrialAcoustic_lift_moving_surface {α δ h : ℝ} {z : ST}
    {ψ φ : ST → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hw : 0 < phaseGraphSlope 1 ψ z) (hr : 0 < physicalGraphRadicand ψ z) :
    HasDerivAt (fun τ : ℝ ↦ graphTrialAcoustic α δ
      (fun q : Point ↦ ψ q.1 + τ * (acousticScale h δ q.1.1 * φ q.1)) (z, 1))
      (acousticScale h δ z.1 * graphTrialShiftedPhaseLinearization α δ δ ψ φ z) 0 := by
  let rate := fun i : Fin 4 ↦ (spacetimeBasisDirection i).1
  let Ψ : Point → ℝ := fun q ↦ ψ q.1
  have hc := clockJet_of_independent δ (hψ.contDiffAt.of_le (by simp) : ContDiffAt ℝ 2 ψ z)
  have hs : 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 := by
    rw [← hc]
    unfold trialClockJet trialChartDirection
    simp only [spacetimeBasisDirection_zero, trialClockField, acousticFieldDeriv, mul_zero, mul_one]
    rw [fderiv_lift_at ((hψ.differentiable (by simp)) z)]
    simpa only [phaseGraphSlope, one_mul] using hw.ne'
  have hm : let j := trialDegreeJet δ rate trialChartDirection 0 ψ z
      trialAcousticMassSq (z, j.1, j.2.1) ≠ 0 := by
    dsimp only
    rw [← hc, clockJet_mass]
    have h := graphTrialMassSq_clockRestriction (h := 0) (δ := δ) (z := z)
      (ψ := Ψ) ((hψ.comp contDiff_fst).differentiable (by simp) _) hr.le
    rw [show graphTrialClockRestriction 0 δ z = (z, 0) by
      simp only [graphTrialClockRestriction, zero_mul]] at h
    change graphTrialMassSq δ Ψ (z, 0) = physicalGraphMass ψ z ^ 2 at h
    rw [h]
    exact pow_ne_zero _ (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hw)).ne'
  have hd := hasDerivAt_graphTrialAcoustic_moving_surface (h := h) (α := α)
    (hψ.contDiffAt.of_le (by simp)) (hφ.contDiffAt.of_le (by simp)) hs hm
  let J (τ : ℝ) (u : ST) := ψ u + τ * (acousticScale h δ u.1 * φ u)
  have hJ (τ : ℝ) : ContDiff ℝ ∞ (J τ) :=
    hψ.add (contDiff_const.mul ((contDiff_const.mul (contDiff_fst.const_smul (-δ)).exp).mul hφ))
  have hJ₀ : J 0 = ψ := by funext u; simp only [J, zero_mul, add_zero]
  have hdψ : ContinuousAt (fun τ ↦ fderiv ℝ (J τ) z) 0 := by
    let B (u : ST) := acousticScale h δ u.1 * φ u
    have hB : DifferentiableAt ℝ B z :=
      ((contDiff_const.mul (contDiff_fst.const_smul (-δ)).exp).mul hφ :
        ContDiff ℝ ∞ B).differentiable (by simp) z
    have he (τ : ℝ) : fderiv ℝ (J τ) z = fderiv ℝ ψ z + τ • fderiv ℝ B z := by
      change fderiv ℝ (ψ + τ • B) z = _
      rw [fderiv_add (hψ.differentiable (by simp) z) (hB.const_smul _), fderiv_const_smul_field]
      rfl
    simp_rw [he]
    exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hsC : ContinuousAt (fun τ ↦ jetSlope (z.2, fderiv ℝ (J τ) z)) 0 :=
    contDiff_jetSlope.continuous.continuousAt.comp (continuousAt_const.prodMk hdψ)
  have hrC : ContinuousAt (fun τ ↦ jetRadicand (z.2, fderiv ℝ (J τ) z)) 0 :=
    contDiff_jetRadicand.continuous.continuousAt.comp (continuousAt_const.prodMk hdψ)
  have hs₀ : 0 < jetSlope (z.2, fderiv ℝ (J 0) z) := by rwa [hJ₀, jetSlope_eq_physical ψ z]
  have hr₀ : 0 < jetRadicand (z.2, fderiv ℝ (J 0) z) := by
    rwa [hJ₀, jetRadicand_eq_physical (hψ.differentiable (by simp) z)]
  apply hd.congr_of_eventuallyEq
  filter_upwards [hsC.eventually (lt_mem_nhds hs₀), hrC.eventually (lt_mem_nhds hr₀)] with τ hws hrs
  exact graphTrialAcoustic_lift_eq_zeroScale (hJ τ)
    ((jetSlope_eq_physical (J τ) z) ▸ hws)
    ((jetRadicand_eq_physical ((hJ τ).differentiable (by simp) z)) ▸ hrs) 1

end LiftedAcoustic

/-- The normalized graph-clock residual is jointly smooth in an independent
graph parameter and the clock state on the positive-mass region. -/
theorem contDiffAt_graphTrialClockResidual_graph_family {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h)
    {Ψ : ℝ × ST → ℝ} {V : (Clock E) → ℝ} {τ : ℝ} {q : Clock E}
    (hΨ : ContDiffAt ℝ ∞ Ψ (τ, q.2)) (hV : ContDiffAt ℝ ∞ V q)
    (hs : 0 < phaseGraphSlope 1 (fun z ↦ Ψ (τ, z)) q.2)
    (hr : 0 < physicalGraphRadicand (fun z ↦ Ψ (τ, z)) q.2) :
    ContDiffAt ℝ ∞ (fun r : ℝ × (Clock E) ↦
      graphTrialClockResidual p rate h δ (fun z ↦ Ψ (r.1, z)) V r.2) (τ, q) := by
  let t := (τ, q)
  let g (r : ℝ × (Clock E)) := fun z : ST ↦ Ψ (r.1, z)
  let z (r : ℝ × (Clock E)) := r.2.2
  let f (r : ℝ × (Clock E)) := fderiv ℝ (g r) (z r)
  let H (r : ℝ × (Clock E)) := r.2.1.2.1
  let S (r : ℝ × (Clock E)) := phaseGraphSlope 1 (g r) (z r)
  let R (r : ℝ × (Clock E)) := physicalGraphRadicand (g r) (z r)
  let T (r : ℝ × (Clock E)) := Real.exp (-((z r).1 + g r (z r)))
  let M (r : ℝ × (Clock E)) := physicalGraphMass (g r) (z r)
  let A (r : ℝ × (Clock E)) := graphTrialAmplitude p (g r) h δ (z r)
  have hz : ContDiffAt ℝ ∞ z t := contDiffAt_snd.snd
  have hp : ContDiffAt ℝ ∞ (fun r : ℝ × (Clock E) ↦ (r.1, z r)) t :=
    contDiffAt_fst.prodMk hz
  have hf : ContDiffAt ℝ ∞ f t := by
    have hg := (contDiffAt_trialSlice_fderiv hΨ).comp t hp
    exact hg
  have hΨ' : ContDiffAt ℝ ∞ (fun r ↦ g r (z r)) t := hΨ.comp t hp
  have hS : ContDiffAt ℝ ∞ S t := by
    simpa only [S, phaseGraphSlope, one_mul, f] using
      ((contDiffAt_const (c := (1 : ℝ))).add (hf.clm_apply (contDiffAt_const (c := ((1, 0) : ST)))) )
  have hR : ContDiffAt ℝ ∞ R t := by
    apply (contDiff_jetRadicand.contDiffAt.comp t (hz.snd.prodMk hf)).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually ((hΨ.of_le (by simp) :
      ContDiffAt ℝ 1 Ψ (τ, q.2)).eventually (by simp))] with r hΨr
    exact (jetRadicand_eq_physical ((hΨr.comp (z r)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero)).symm
  have hT : ContDiffAt ℝ ∞ T t := (hz.fst.add hΨ').neg.exp
  have hM : ContDiffAt ℝ ∞ M t :=
    ((hz.fst.add hΨ').exp).mul ((hR.sqrt hr.ne').div hS hs.ne')
  have hm : 0 < M t :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hr) hs)
  have hh' : 0 < acousticScale h δ (z t).1 := mul_pos hh (Real.exp_pos _)
  have hA : ContDiffAt ℝ ∞ A t :=
    (hM.div (contDiffAt_const.mul (hz.fst.const_smul (-δ)).exp) hh'.ne').rpow_const_of_ne (div_pos hm hh').ne'
  have hv (v : ST) : ContDiffAt ℝ ∞ (fun r ↦ graphPhysicalVector (g r) v (z r)) t := by
    let w (r : ℝ × (Clock E)) := v.2 + v.1 • (z r).2
    have hW : ContDiffAt ℝ ∞ w t := contDiffAt_const.add (hz.snd.const_smul _)
    have hnum : ContDiffAt ℝ ∞ (fun r ↦ v.1 - f r (0, w r)) t :=
      contDiffAt_const.sub (hf.clm_apply (contDiffAt_const.prodMk hW))
    exact (hnum.div (hT.mul hS) (mul_ne_zero (Real.exp_ne_zero _) hs.ne')).prodMk
      ((hT.inv (Real.exp_ne_zero _)).smul hW)
  have hH : ContDiffAt ℝ ∞ H t := contDiffAt_snd.fst.snd.fst
  let d (v : ST) (r : ℝ × (Clock E)) := graphTrialScaledVector rate δ (g r) v r.2
  have hd (v : ST) : ContDiffAt ℝ ∞ (d v) t := by
    have hv₁ := (hv v).fst
    exact ((hH.smul (hv₁.smul contDiffAt_const)).prodMk
      ((hH.mul ((contDiffAt_const.mul hH).mul hv₁)).prodMk hv₁)).prodMk (hH.smul (hv v))
  let D (v : ST) (F : ℝ × (Clock E) → ℝ) (r : ℝ × (Clock E)) :=
    fderiv ℝ (fun u : Clock E ↦ F (r.1, u)) r.2 (d v r)
  have hD (v : ST) {F : ℝ × (Clock E) → ℝ} (hF : ContDiffAt ℝ ∞ F t) :
      ContDiffAt ℝ ∞ (D v F) t := (contDiffAt_trialSlice_fderiv hF).clm_apply (hd v)
  have hProfile : ContDiffAt ℝ ∞ (fun r : ℝ × (Clock E) ↦ V r.2) t := hV.comp t contDiffAt_snd
  have hU := hA.mul hProfile
  have hterm (v : ST) : ContDiffAt ℝ ∞ (fun r ↦
      D v (D v (fun u ↦ A u * V u.2)) r +
      δ * H r * (graphPhysicalVector (g r) v (z r)).1 * D v (fun u ↦ A u * V u.2) r) t :=
    (hD v (hD v hU)).add ((((contDiffAt_const (c := δ)).mul hH).mul ((hv v).fst)).mul (hD v hU))
  exact ((contDiffAt_trialTrace hterm).div ((hM.pow 2).mul hA)
    (mul_ne_zero (pow_ne_zero _ hm.ne') (Real.rpow_pos_of_pos (div_pos hm hh') _).ne')).add
      (hProfile.pow p)

private theorem graphTrialMassSq_lift {ψ : ST → ℝ} {z : ST} {δ H : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hr : 0 ≤ physicalGraphRadicand ψ z) :
    graphTrialMassSq δ (fun r : Point ↦ ψ r.1) (z, H) = physicalGraphMass ψ z ^ 2 := by
  let Ψ : Point → ℝ := fun r ↦ ψ r.1
  let h := H * Real.exp (δ * z.1)
  have he : graphTrialClockRestriction h δ z = (z, H) := by
    simp only [graphTrialClockRestriction, h, mul_assoc, ← Real.exp_add,
      show δ * z.1 + -δ * z.1 = 0 by ring, Real.exp_zero, mul_one]
  have h := graphTrialMassSq_clockRestriction (h := h) (δ := δ) (ψ := Ψ) (z := z)
    ((hψ.comp contDiff_fst).differentiable (by simp) _) hr
  rw [he] at h
  exact h

/-- The pointwise remainder of the prefactored moving-surface residual for
the evaluated clock. The test is expressed in time centered at the phase
point and includes the exponential factor of the graph displacement.
The leading term is the full shifted acoustic differential, with the
exponential removed from its test. All constants are uniform in the
initial scales and center times of the family. -/
theorem exists_graph_trial_clock_moving_surface_remainder
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (rate : E) (δ : ℝ) (h a : I → ℝ) (y : I → Space)
    (ψ : I → ST → ℝ) (v : I → (Clock E) → ℝ)
    (hh : ∀ i, 0 < h i) (ha : ∀ i, 0 ≤ a i)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) {q | 0 < q.1.2.1})
    {R N ε μ εc μc A D : ℝ}
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hε : 0 < ε) (hμ : 0 < μ)
    (hεc : 0 < εc) (hμc : 0 < μc) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hy : ∀ i, ‖y i‖ ≤ R)
    (hψ₁ : ∀ i, ‖fderiv ℝ (ψ i) (a i, y i)‖ ≤ N)
    (hψ₂ : ∀ i, ‖fderiv ℝ (fderiv ℝ (ψ i)) (a i, y i)‖ ≤ N)
    (hs : ∀ i, ε ≤ phaseGraphSlope 1 (ψ i) (a i, y i))
    (hm : ∀ i, μ ≤ physicalGraphRadicand (ψ i) (a i, y i))
    (g : I → ℝ) (U : I → Point → ℝ) :
    let H i := acousticScale (h i) δ (a i)
    let θ i := acousticFastPhase (h i) δ (a i)
    let x (i : I) : Point := ((0, y i), 1)
    let ψc (i : I) (z : ST) := ψ i (z.1 + a i, z.2)
    let Ψ (i : I) (r : Point) := ψc i r.1
    let V (i : I) (θ : ℝ) (r : Point) :=
      v i (((r.1.1 + a i) • rate, H i * r.2, θ), (r.1.1 + a i, r.1.2))
    let F₀ i u := graphTrialClockResidual p rate (h i) δ (ψ i) (v i)
      (graphTrialClock rate (h i) δ (u, y i))
    (∀ i, H i ≤ 1) →
    TrialJetComparison x (fun _ ↦ 0) 3 Ψ Ψ →
    TrialJetComparison x (fun _ ↦ 0) 1 U U →
    TrialJetComparison x (fun _ ↦ 0) 2 (fun i ↦ V i (θ i)) (fun i ↦ V i (θ i)) →
    (∀ i r, deriv (fun t ↦ V i t r) (θ i) = g i + H i ^ 2 * U i r) →
    (∀ i, εc ≤ graphTrialSlope δ (Ψ i) (x i)) →
    (∀ i, μc ≤ graphTrialMassSq δ (Ψ i) (x i)) →
    (∀ i, ‖F₀ i (a i)‖ ≤ A * H i ^ 3) →
    (∀ i, ‖deriv (F₀ i) (a i)‖ ≤ D * H i ^ 2) →
    ∃ C ≥ (0 : ℝ), ∀ i (φ : ST → ℝ), ContDiff ℝ ∞ φ →
      ∀ u : ℝ → ℝ, u 0 = a i →
        HasDerivAt u (-(H i * φ (0, y i)) / phaseGraphSlope 1 (ψ i) (a i, y i)) 0 →
      let ψτ (τ : ℝ) (z : ST) := ψ i z + τ * H i * φ (z.1 - a i, z.2)
      let Q τ := (physicalGraphMass (ψτ τ) (u τ, y i) / acousticScale (h i) δ (u τ)) ^
        (2 + 2 / ((p : ℝ) - 1))
      let F τ := graphTrialClockResidual p rate (h i) δ (ψτ τ) (v i)
        (graphTrialClock rate (h i) δ (u τ, y i))
      let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ δ
        (ψc i) (fun z ↦ Real.exp (δ * z.1) * φ z) (0, y i)
      ‖deriv (fun τ ↦ Q τ * F τ) 0 / (Q 0 * H i ^ 2) - g i * L‖ ≤
        C * H i * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k (fun r : Point ↦ φ r.1) (x i)‖ := by
  intro H θ x ψc Ψ V F₀ hH₁ hΨ hU hV hθ hsc hmc hvalue htime
  have hH (i : I) : H i ∈ Ioc 0 1 := ⟨mul_pos (hh i) (Real.exp_pos _), hH₁ i⟩
  obtain ⟨Bq, hBq, hprefactor⟩ := exists_moving_surface_prefactor_relative_bound
    (R := R) (D := N) hN hε hμ δ (2 + 2 / ((p : ℝ) - 1))
  let B := max Bq ε⁻¹
  have hB : 0 ≤ B := hBq.trans (le_max_left _ _)
  obtain ⟨C, hC, hpoint⟩ := exists_graph_trial_evaluated_differential_remainder_bound
    (ψ := Ψ) (V := V) (x := x) (θ := θ) (g := g) (H := H) p δ hH hΨ hU hV hθ
    (fun _ ↦ rfl) (zero_le_one.trans (le_max_right R 1))
    (fun i ↦ by
      simp only [x, norm_prod_le_iff, norm_zero, norm_one]
      exact ⟨⟨hR.trans (le_max_left _ _), (hy i).trans (le_max_left _ _)⟩, le_max_right _ _⟩)
    hεc hμc hsc hmc (A := A) (D := D) (B := B) hA hD hB
  refine ⟨C, hC, ?_⟩
  intro i φ hφ u hu hu' ψτ Q F L
  let z := (a i, y i)
  let χ (q : ST) := φ (q.1 - a i, q.2)
  let lift (r : Point) := φ r.1
  let J := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k lift (x i)‖
  let B₀ (τ : ℝ × ℝ) := graphTrialClockResidual p rate (h i) δ (ψτ τ.1) (v i)
    (graphTrialClock rate (h i) δ (τ.2, y i))
  let da := -(H i * φ (0, y i)) / phaseGraphSlope 1 (ψ i) z
  have hzχ : χ z = φ (0, y i) := by simp only [χ, z, sub_self]
  have hχ : ContDiff ℝ ∞ χ := hφ.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hLift : ContDiffAt ℝ 3 lift (x i) := (hφ.comp contDiff_fst).contDiffAt.of_le (by simp)
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hχb : ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ J := by
    have hχ' : fderiv ℝ χ z = fderiv ℝ φ (0, y i) := by
      have he : χ = fun q ↦ φ (q + (-a i, 0)) := by
        funext q
        rcases q with ⟨t, x⟩
        simp only [χ, Prod.mk_add_mk, add_zero, sub_eq_add_neg]
      rw [he, fderiv_comp_add_right]
      simp only [z, Prod.mk_add_mk, add_neg_cancel, add_zero]
    have hnorm : ‖fderiv ℝ φ (0, y i)‖ ≤ ‖fderiv ℝ lift (x i)‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro w
      calc
        _ = ‖fderiv ℝ lift (x i) (w, 0)‖ := by
          rw [show lift = fun r : Point ↦ φ r.1 from rfl, fderiv_lift_at (hφ.differentiable (by simp) _)]
        _ ≤ _ := by
          have hw := ContinuousLinearMap.le_opNorm (fderiv ℝ lift (x i)) (w, 0)
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg w)] at hw
          exact hw
    have hsum : ‖iteratedFDeriv ℝ 0 lift (x i)‖ + ‖iteratedFDeriv ℝ 1 lift (x i)‖ ≤ J := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range 4 := by decide
      simpa only [Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)), Finset.sum_singleton] using
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ ‖iteratedFDeriv ℝ k lift (x i)‖)
          hsub (fun j _ _ ↦ norm_nonneg _))
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at hsum
    rw [hχ', hzχ]
    exact (add_le_add_right hnorm _).trans hsum
  have hda : ‖da‖ ≤ H i * (B * J) := by
    dsimp only [da]
    rw [norm_div, norm_neg, norm_mul, Real.norm_of_nonneg (hH i).1.le,
      Real.norm_of_nonneg (hε.trans_le (hs i)).le]
    have h := (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ χ z))).trans hχb
    rw [hzχ] at h
    refine (div_le_div_of_nonneg_left (mul_nonneg (hH i).1.le (norm_nonneg _)) hε (hs i)).trans ?_
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul h (le_max_right _ _)
      (inv_pos.mpr hε).le hJ).trans_eq (mul_comm J B)) (hH i).1.le
  have hψτ (τ : ℝ) : ContDiff ℝ ∞ (ψτ τ) := (hψ i).add (hχ.const_smul (τ * H i))
  have hψτ₀ : ψτ 0 = ψ i := by funext q; simp only [ψτ, zero_mul, add_zero]
  have huχ : HasDerivAt u (-(acousticScale (h i) δ (u 0) * χ (u 0, y i)) /
      phaseGraphSlope 1 (ψ i) (u 0, y i)) 0 := by rwa [hu, hzχ]
  obtain ⟨b, hbder, hb⟩ := hprefactor (hh i) (hy i)
    ((hψ i).contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) (hχ.contDiffAt.of_le (by simp))
    (by simpa only [hu] using hψ₁ i) (by simpa only [hu] using hψ₂ i)
    (by simpa only [hu] using hs i) (by simpa only [hu] using hm i) huχ
  have hbder' : HasDerivAt Q (Q 0 * b) 0 := by
    have heq : Q = fun τ ↦ (physicalGraphMass
        (ψ i + (τ * acousticScale (h i) δ (u 0)) • χ) (u τ, y i) /
        acousticScale (h i) δ (u τ)) ^ (2 + 2 / ((p : ℝ) - 1)) := by
      funext τ
      have hτ : ψτ τ = ψ i + (τ * acousticScale (h i) δ (a i)) • χ := by
        funext q
        rfl
      simp only [Q, hτ, hu]
    rw [heq]
    exact hbder
  have hb' : ‖b‖ ≤ B * J := by
    have h₀ : ‖b‖ ≤ Bq * H i * (‖χ z‖ + ‖fderiv ℝ χ z‖) := by
      simpa only [hu] using hb
    exact h₀.trans ((mul_le_mul (mul_le_mul (le_max_left _ _) (hH₁ i) (hH i).1.le hB)
      hχb (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hB zero_le_one)).trans_eq
        (by rw [mul_one]))
  have hQ₀ : Q 0 ≠ 0 := by
    simp only [Q, hu, hψτ₀]
    exact (Real.rpow_pos_of_pos (div_pos
      (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hμ.trans_le (hm i))) (hε.trans_le (hs i))))
      (hH i).1) _).ne'
  have hcenter (τ : ℝ) :
      (fun r : Point ↦ ψτ τ (r.1.1 + a i, r.1.2)) = Ψ i + (τ * H i) • lift := by
    funext r
    simp only [ψτ, Ψ, ψc, lift, add_sub_cancel_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hCenterSmooth : ContDiff ℝ ∞ (ψc i) := (hψ i).comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hCenterJet : fderiv ℝ (ψc i) (0, y i) = fderiv ℝ (ψ i) z := by
    have he : ψc i = fun q ↦ ψ i (q + (a i, 0)) := by
      funext q
      rcases q with ⟨s, x⟩
      simp only [ψc, Prod.mk_add_mk, add_zero]
    rw [he, fderiv_comp_add_right]
    simp only [z, Prod.mk_add_mk, add_zero, zero_add]
  have hsCenter : 0 < phaseGraphSlope 1 (ψc i) (0, y i) := by
    rw [phaseGraphSlope, hCenterJet, ← phaseGraphSlope]
    exact hε.trans_le (hs i)
  have hrCenter : 0 < physicalGraphRadicand (ψc i) (0, y i) := by
    rw [← jetRadicand_eq_physical (hCenterSmooth.differentiable (by simp) (0, y i)), hCenterJet,
      jetRadicand_eq_physical ((hψ i).differentiable (by simp) z)]
    exact hμ.trans_le (hm i)
  have hAc : HasDerivAt (fun τ ↦ graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (Ψ i + (τ * H i) • lift) (x i)) (H i * L) 0 := by
    have hφexp : ContDiff ℝ ∞ (fun q : ST ↦ Real.exp (δ * q.1) * φ q) :=
      (contDiff_fst.const_smul δ).exp.mul hφ
    have hd := hasDerivAt_graphTrialAcoustic_lift_moving_surface (h := H i) (δ := δ)
      (α := 2 / ((p : ℝ) - 1))
      hCenterSmooth hφexp hsCenter hrCenter
    have hzH : acousticScale (H i) δ 0 = H i := by simp only [acousticScale, mul_zero, Real.exp_zero, mul_one]
    rw [hzH] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with τ
    congr 1
    funext r
    simp only [Ψ, lift, acousticScale, neg_mul, Real.exp_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [Real.exp_ne_zero (δ * r.1.1)]
  have hfamily : ContDiff ℝ ∞ (fun r : ℝ × ST ↦ ψτ r.1 r.2) :=
    ((hψ i).comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).mul (hχ.comp contDiff_snd))
  have hjoint : ContDiffAt ℝ ∞ B₀ (0, a i) := by
    let c (r : ℝ × ℝ) := (r.1, graphTrialClock rate (h i) δ (r.2, y i))
    have hfast : ContDiff ℝ ∞ (acousticFastPhase (h i) δ) := by
      change ContDiff ℝ ∞ (fun u ↦ acousticFastPhase (h i) δ u)
      by_cases hδ : δ = 0
      · simp only [acousticFastPhase, ite_eq_left hδ]
        exact contDiff_id.div_const (h i)
      · simp only [acousticFastPhase, ite_eq_right hδ]
        exact (contDiff_id.const_smul δ).exp.div_const (δ * h i)
    have hc : ContDiffAt ℝ ∞ c (0, a i) :=
      contDiffAt_fst.prodMk (((contDiffAt_snd.smul contDiffAt_const).prodMk
        ((contDiffAt_const.mul (contDiffAt_snd.const_smul (-δ)).exp).prodMk
          (hfast.contDiffAt.comp _ contDiffAt_snd))).prodMk
        (contDiffAt_snd.prodMk contDiffAt_const))
    have ho : IsOpen {q : Clock E | 0 < q.1.2.1} :=
      isOpen_lt continuous_const continuous_fst.snd.fst
    have hmem : graphTrialClock rate (h i) δ z ∈ {q : Clock E | 0 < q.1.2.1} := (hH i).1
    have hvc := (hv i).contDiffAt (ho.mem_nhds hmem)
    have hs' : 0 < phaseGraphSlope 1 (ψτ 0) z := by
      rw [hψτ₀]
      exact hε.trans_le (hs i)
    have hm' : 0 < physicalGraphRadicand (ψτ 0) z := by
      rw [hψτ₀]
      exact hμ.trans_le (hm i)
    have hj := contDiffAt_graphTrialClockResidual_graph_family (p := p) rate (δ := δ) (hh i)
      (Ψ := fun r ↦ ψτ r.1 r.2) (τ := 0) (q := graphTrialClock rate (h i) δ z)
      hfamily.contDiffAt hvc hs' hm'
    have hc' := hj.comp (x := (0, a i)) (f := c) hc
    exact hc'
  have he : (fun τ ↦ B₀ (τ, u 0)) =ᶠ[𝓝 0] fun τ ↦
      graphTrialRescaledResidual p δ (H i) (Ψ i + (τ * H i) • lift) (V i) (θ i) (x i) := by
    let f τ := fderiv ℝ (ψτ τ) z
    have hf : ContinuousAt f 0 :=
      ((contDiffAt_trialSlice_fderiv hfamily.contDiffAt).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
    have hjet : ContinuousAt (fun τ ↦ (y i, f τ)) 0 := continuousAt_const.prodMk hf
    have hSlope : 0 < jetSlope (y i, f 0) := by
      change 0 < jetSlope (z.2, fderiv ℝ (ψτ 0) z)
      rw [hψτ₀, jetSlope_eq_physical]
      exact hε.trans_le (hs i)
    have hRad : 0 < jetRadicand (y i, f 0) := by
      change 0 < jetRadicand (z.2, fderiv ℝ (ψτ 0) z)
      rw [hψτ₀, jetRadicand_eq_physical ((hψ i).differentiable (by simp) z)]
      exact hμ.trans_le (hm i)
    filter_upwards [hjet.eventually (contDiff_jetSlope.continuous.continuousAt.eventually (lt_mem_nhds hSlope)),
      hjet.eventually (contDiff_jetRadicand.continuous.continuousAt.eventually (lt_mem_nhds hRad))] with τ hsτ hrτ
    have hs' := (jetSlope_eq_physical (ψτ τ) z) ▸ hsτ
    have hr' := (jetRadicand_eq_physical ((hψτ τ).differentiable (by simp) z)) ▸ hrτ
    let ψτc (q : ST) := ψτ τ (q.1 + a i, q.2)
    have hsmooth : ContDiff ℝ ∞ ψτc :=
      (hψτ τ).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
    have hj : fderiv ℝ ψτc (0, y i) = fderiv ℝ (ψτ τ) z := by
      have he : ψτc = fun q ↦ ψτ τ (q + (a i, 0)) := by
        funext q
        rcases q with ⟨s, x⟩
        simp only [ψτc, Prod.mk_add_mk, add_zero]
      rw [he, fderiv_comp_add_right]
      simp only [z, Prod.mk_add_mk, zero_add, add_zero]
    have hrad : 0 < physicalGraphRadicand ψτc (0, y i) := by
      rw [← jetRadicand_eq_physical (hsmooth.differentiable (by simp) _), hj,
        jetRadicand_eq_physical ((hψτ τ).differentiable (by simp) z)]
      exact hr'
    have hsw : 0 < phaseGraphSlope 1 ψτc (0, y i) := by
      rw [phaseGraphSlope, hj, ← phaseGraphSlope]
      exact hs'
    have hm' : ∀ᶠ r : Point in 𝓝 ((0, y i), H i), 0 < graphTrialMassSq δ (fun q ↦ ψτc q.1) r := by
      filter_upwards [continuous_fst.continuousAt.eventually
        ((contDiffAt_physicalGraphRadicand hsmooth.contDiffAt).continuousAt.eventually (lt_mem_nhds hrad)),
        continuous_fst.continuousAt.eventually
        ((contDiffAt_physical_graph_slope hsmooth.contDiffAt).continuousAt.eventually (lt_mem_nhds hsw))]
        with r hrr hsr
      rw [graphTrialMassSq_lift hsmooth hrr.le]
      exact pow_pos (mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hrr) hsr)) _
    have heq := graphTrialClockResidual_eq_centered_rescaled (p := p) rate (hh i) (ha i) (y i)
      (hψτ τ) (hv i) hs' hr' hm'
    rw [hu]
    change graphTrialClockResidual p rate (h i) δ (ψτ τ) (v i)
      (graphTrialClock rate (h i) δ z) = _
    rw [← hcenter]
    exact heq
  have hbase : (fun w ↦ B₀ (0, w)) = F₀ i := by funext w; simp only [B₀, F₀, hψτ₀]
  have hval : ‖B₀ (0, u 0)‖ ≤ A * H i ^ 3 := by
    change ‖(fun w ↦ B₀ (0, w)) (u 0)‖ ≤ _
    rw [hbase, hu]
    exact hvalue i
  have htime' : ‖deriv (fun w ↦ B₀ (0, w)) (u 0)‖ ≤ D * H i ^ 2 := by
    rw [hbase, hu]
    exact htime i
  exact hpoint i lift hLift he hAc ((show ContDiffAt ℝ ∞ B₀ (0, u 0) from hu.symm ▸ hjoint).differentiableAt (by simp)) hu' hQ₀
    hbder' hval htime' hda hb'


private theorem exists_centered_weighted_test_jet_bound (δ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → ∀ y : Space,
      (∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k
        (fun r : Point ↦ Real.exp (-δ * r.1.1) * φ r.1) ((0, y), 1)‖) ≤
      C * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (0, y)‖ := by
  let L : Point →L[ℝ] ℝ := (-δ) • ((ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.fst ℝ ST ℝ))
  let G (k : ℕ) := ‖iteratedFDeriv ℝ k Real.exp 0‖ * ‖L‖ ^ k
  let B (k : ℕ) := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * G j
  have hG (k : ℕ) : 0 ≤ G k := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hB (k : ℕ) : 0 ≤ B k := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hG j)
  refine ⟨∑ k ∈ Finset.range 4, B k, Finset.sum_nonneg fun k _ ↦ hB k, ?_⟩
  intro φ hφ y
  let x : Point := ((0, y), 1)
  let T := ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (0, y)‖
  let f := Real.exp ∘ L
  let P := ContinuousLinearMap.fst ℝ ST ℝ
  have hF : ContDiff ℝ ∞ f := Real.contDiff_exp.comp L.contDiff
  have hl : L x = 0 := by simp [L, x]
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    rw [one_mul]
    exact norm_fst_le r
  have hW : ∀ k, ‖iteratedFDeriv ℝ k f x‖ ≤ G k := by
    intro k
    rw [show f = Real.exp ∘ L from rfl,
      L.iteratedFDeriv_comp_right (Real.contDiff_exp (n := ∞)) x (by simp), hl]
    exact ((iteratedFDeriv ℝ k Real.exp 0).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans_eq
      (by simp only [G, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have htest (k : ℕ) (hk : k ≤ 3) : ‖iteratedFDeriv ℝ k (φ ∘ P) x‖ ≤ T := by
    rw [P.iteratedFDeriv_comp_right hφ x (by simp)]
    have he : P x = (0, y) := rfl
    rw [he]
    apply ((iteratedFDeriv ℝ k φ (0, y)).norm_compContinuousLinearMap_le (fun _ ↦ P)).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans
      (Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j φ (0, y)‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  change (∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k (fun r ↦ f r * (φ ∘ P) r) x‖) ≤ _ * T
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  refine (norm_iteratedFDeriv_mul_le hF (hφ.comp P.contDiff) x (by simp)).trans ?_
  unfold B
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : k - j ≤ 3 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hW j) (Nat.cast_nonneg _)) (htest _ hj')
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hG j))

section SmoothedTrial

open MeasureTheory

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- Uniform pointwise moving-surface remainder for the smoothed graph trial.
The sole residual input is the degree-200 independent cancellation at
normalization one. The estimate uses the actual corrected acoustic
linearization and the initial-scale constant is uniform on the cylinder. -/
theorem exists_graph_trial_smoothed_moving_surface_remainder
    {p : ℕ} (hp : 1 < p) (rate : E) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C ≥ (0 : ℝ), ∀ h > 0, ∀ a > t₀, 0 ≤ a → ∀ y ∈ Metric.ball (0 : Space) R,
      acousticScale h δ a ≤ b →
      let H := acousticScale h δ a
      let ψ (z : ST) := Ψ ((z.1 • rate, acousticScale h δ z.1), z)
      ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ →
        ∀ u : ℝ → ℝ, u 0 = a →
        HasDerivAt u (-(H * φ (0, y)) / phaseGraphSlope 1 ψ (a, y)) 0 →
        let ψτ (τ : ℝ) (z : ST) := ψ z + τ * (acousticScale h δ z.1 * φ (z.1 - a, z.2))
        let F τ := graphTrialClockResidual p rate h δ (ψτ τ) V (graphTrialClock rate h δ (u τ, y))
        let M τ := (physicalGraphMass (ψτ τ) (u τ, y) / acousticScale h δ (u τ)) ^
          (2 + 2 / ((p : ℝ) - 1))
        let B := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ δ
          (fun z : ST ↦ ψ (z.1 + a, z.2)) φ (0, y)
        ‖deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * H ^ 2) -
          deriv P₀ (acousticFastPhase h δ a) * B‖ ≤
          C * H * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k φ (0, y)‖ := by
  intro Ψ V Ω hs hr hcancel
  obtain ⟨A, D, hA, hD, hAD⟩ := exists_graphTrialSmoothedResidual_evaluated_motion_bounds
    hp rate hδ hR hb hw hm L Q hbase hbaseBd hcorr hcorrBd hP hPBd hwave hwaveBd hs hr hcancel
  let I := {j : ℝ × ST | 0 < j.1 ∧ t₀ < j.2.1 ∧ 0 ≤ j.2.1 ∧
    j.2.2 ∈ Metric.ball 0 R ∧ acousticScale j.1 δ j.2.1 ≤ b}
  let h (i : I) := i.val.1
  let a (i : I) := i.val.2.1
  let y (i : I) := i.val.2.2
  let H (i : I) := acousticScale (h i) δ (a i)
  let θ (i : I) := acousticFastPhase (h i) δ (a i)
  let x (i : I) : Point := ((0, y i), 1)
  let ψ (i : I) (z : ST) := Ψ ((z.1 • rate, acousticScale (h i) δ z.1), z)
  let ψc (i : I) (z : ST) := ψ i (z.1 + a i, z.2)
  have hH (i : I) : H i ∈ Ioc 0 1 := ⟨mul_pos i.property.1 (Real.exp_pos _), i.property.2.2.2.2.trans hb⟩
  have hy (i : I) : ‖y i‖ ≤ R := (mem_ball_zero_iff.mp i.property.2.2.2.1).le
  have hcoef (j : ℕ) (hj : j ∈ insert 0 (Finset.Icc 2 199)) :
      ContDiff ℝ (3 : ℕ) (trialGraphCoefficient base corr j) ∧
        ∀ k ≤ 3, ∃ C, ∀ y, ‖iteratedFDeriv ℝ k (trialGraphCoefficient base corr j) y‖ ≤ C := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [trialGraphCoefficient, ite_true] using And.intro hbase hbaseBd
    · have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simpa only [trialGraphCoefficient, ite_eq_right hj₀] using And.intro (hcorr j hj) (hcorrBd j hj)
  obtain ⟨hSmooth, hBounds⟩ := exists_graph_trial_uniform_joint_bounds rate δ L 3
    (fun j hj ↦ (hcoef j hj).1) (fun j hj ↦ (hcoef j hj).2)
  have hψ (i : I) : ContDiff ℝ ∞ (ψ i) := hSmooth _ i.property.1
  have hjet (k : ℕ) (hk : k ≤ 3) :
      ∃ B ≥ (0 : ℝ), ∀ i : I, ‖iteratedFDeriv ℝ k (ψ i) (a i, y i)‖ ≤ B := by
    obtain ⟨B, hB, h⟩ := hBounds k hk
    exact ⟨B, hB, fun i ↦ h _ i.property.1 (a i, y i) (hH i).2⟩
  have hbasecomparison : TrialJetComparison (fun i : I ↦ (a i, y i)) (fun _ ↦ 0) 3 ψ ψ := by
    classical
    let bounds (k : ℕ) := if hk : k ≤ 3 then Classical.choose (hjet k hk) else 0
    have hbounds (k : ℕ) (hk : k ≤ 3) :
        0 ≤ bounds k ∧ ∀ i : I, ‖iteratedFDeriv ℝ k (ψ i) (a i, y i)‖ ≤ bounds k := by
      simp only [bounds, dite_eq_left hk]
      exact Classical.choose_spec (hjet k hk)
    have hbound0 (j : ℕ) (hj : j ∈ Finset.range 4) : 0 ≤ bounds j :=
      (hbounds j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1
    let B := ∑ k ∈ Finset.range 4, bounds k
    refine ⟨fun i ↦ (hψ i).contDiffAt.of_le (by simp), fun i ↦ (hψ i).contDiffAt.of_le (by simp),
      B, Finset.sum_nonneg hbound0, ?_⟩
    intro i k hk
    have he := ((hbounds k hk).2 i).trans
      (Finset.single_le_sum hbound0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact ⟨he, he, by simp only [sub_self, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]⟩
  have hΨc : TrialJetComparison x (fun _ ↦ 0) 3
      (fun i r ↦ ψc i r.1) (fun i r ↦ ψc i r.1) := by
    let F := ContinuousLinearMap.fst ℝ ST ℝ
    have hc (i : I) : F (x i) + (a i, 0) = (a i, y i) := by
      change ((0 : ℝ), y i) + (a i, 0) = (a i, y i)
      rw [Prod.mk_add_mk, zero_add, add_zero]
    have h := hbasecomparison.comp_affine (z := x) (fun _ ↦ le_rfl) F (fun i ↦ (a i, 0)) hc
    have he (i : I) : (fun r ↦ ψ i (F r + (a i, 0))) =ᶠ[𝓝 (x i)] fun r ↦ ψc i r.1 := by
      filter_upwards with r
      rcases r with ⟨⟨t, y⟩, s⟩
      change ψ i ((t, y) + (a i, 0)) = ψ i (t + a i, y)
      rw [Prod.mk_add_mk, add_zero]
    exact h.congr he he
  obtain ⟨N, hN, hNB⟩ := hbasecomparison.bounds
  have hn₀ (i : I) : ‖ψ i (a i, y i)‖ ≤ N := by
    simpa only [norm_iteratedFDeriv_zero] using (hNB i 0 (by decide)).1
  have hn₁ (i : I) : ‖fderiv ℝ (ψ i) (a i, y i)‖ ≤ N := by
    simpa only [norm_iteratedFDeriv_one] using (hNB i 1 (by decide)).1
  have hn₂ (i : I) : ‖fderiv ℝ (fderiv ℝ (ψ i)) (a i, y i)‖ ≤ N := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hNB i 2 (by decide)).1
  have hgraph (i : I) :
      w ≤ phaseGraphSlope 1 (ψ i) (a i, y i) ∧ m ≤ physicalGraphRadicand (ψ i) (a i, y i) := by
    let q := graphTrialClock rate (h i) δ (a i, y i)
    have hq : q ∈ Ω := ⟨i.property.2.1, ⟨(hH i).1, i.property.2.2.2.2⟩, i.property.2.2.2.1⟩
    rw [show ψ i = graphTrialAnchoredGraph rate δ Ψ q from
      (graphTrialAnchoredGraph_at_clock rate (h i) δ Ψ (a i, y i)).symm]
    exact ⟨hs q hq, hr q hq⟩
  have hψc (i : I) : ContDiff ℝ ∞ (ψc i) :=
    (hψ i).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
  have hcenterJet (i : I) : fderiv ℝ (ψc i) (0, y i) = fderiv ℝ (ψ i) (a i, y i) := by
    have he : ψc i = fun q ↦ ψ i (q + (a i, 0)) := by
      funext q
      rcases q with ⟨t, x⟩
      simp only [ψc, Prod.mk_add_mk, add_zero]
    rw [he, fderiv_comp_add_right]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
  have hcenterSlope (i : I) : phaseGraphSlope 1 (ψc i) (0, y i) = phaseGraphSlope 1 (ψ i) (a i, y i) := by
    simp only [phaseGraphSlope, hcenterJet]
  have hcenterRad (i : I) : physicalGraphRadicand (ψc i) (0, y i) = physicalGraphRadicand (ψ i) (a i, y i) := by
    rw [← jetRadicand_eq_physical ((hψc i).differentiable (by simp) _), hcenterJet]
    exact jetRadicand_eq_physical ((hψ i).differentiable (by simp) (a i, y i))
  have hsc (i : I) : w ≤ graphTrialSlope δ (fun r : Point ↦ ψc i r.1) (x i) := by
    unfold graphTrialSlope acousticFieldDeriv trialClockField
    rw [fderiv_lift_at ((hψc i).differentiable (by simp) _)]
    change w ≤ 1 + fderiv ℝ (ψc i) (0, y i) (1, 0)
    rw [← one_mul (fderiv ℝ (ψc i) (0, y i) (1, 0)), ← phaseGraphSlope, hcenterSlope]
    exact (hgraph i).1
  let M := Real.exp (-N) * (Real.sqrt m / (1 + N))
  have hM : 0 < M := mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 hm) (by positivity))
  have hmc (i : I) : M ^ 2 ≤ graphTrialMassSq δ (fun r : Point ↦ ψc i r.1) (x i) := by
    have hrad : 0 ≤ physicalGraphRadicand (ψc i) (0, y i) := by rw [hcenterRad]; exact hm.le.trans (hgraph i).2
    rw [show x i = ((0, y i), 1) from rfl, graphTrialMassSq_lift (hψc i) hrad]
    apply pow_le_pow_left₀ hM.le _ 2
    have hw' := hw.trans_le (hgraph i).1
    have hwu : phaseGraphSlope 1 (ψ i) (a i, y i) ≤ 1 + N := by
      unfold phaseGraphSlope
      rw [one_mul]
      apply add_le_add_right
      have hh := ContinuousLinearMap.le_opNorm (fderiv ℝ (ψ i) (a i, y i)) ((1, 0) : ST)
      rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at hh
      exact (le_abs_self _).trans (hh.trans (hn₁ i))
    unfold physicalGraphMass
    simp only [ψc, zero_add, hcenterSlope, hcenterRad]
    apply mul_le_mul (Real.exp_le_exp.mpr ((abs_le.mp (hn₀ i)).1)) _
      (div_nonneg (Real.sqrt_nonneg _) (by positivity)) (Real.exp_pos _).le
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hw' hwu).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hgraph i).2) hw'.le)
  let Lv := graphTrialCenteredProfileArgument rate Q
  let c (i : I) := Q (((a i) • rate, 0), (a i, 0))
  have hchart (i : I) (t : ℝ) (z : ST) :
      Lv (t, z) + c i = Q (((z.1 + a i) • rate, t), (z.1 + a i, z.2)) := by
    change Q ((z.1 • rate, t), z) + Q ((a i • rate, 0), (a i, 0)) = _
    rw [← map_add]
    rcases z with ⟨s, x⟩
    simp only [Prod.mk_add_mk, add_zero, add_smul]
  obtain ⟨B, hB⟩ := hPBd 0
  have hosc (t : ℝ) : ‖P₀ t‖ ≤ max 0 B := by
    have h := hB (Q (((0 : E), t), (0 : ST)))
    rw [norm_iteratedFDeriv_zero, hPchart] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨hWave, hQuot, hAngle⟩ := graphTrialSmoothedProfile_normalized_angle_jets
    y H θ (fun _ : I ↦ (show (0 : ℝ) ≤ 0 from le_rfl)) hH hR hy Lv c P wave hP₀
    (le_max_left _ _) hosc (fun i t z ↦ by rw [hchart, hPchart]) hwave hwaveBd
  let W (i : I) (t : ℝ) (r : Point) := V (((r.1.1 + a i) • rate, H i * r.2, t), (r.1.1 + a i, r.1.2))
  let U (i : I) (r : Point) := (deriv (fun t ↦ W i t r) (θ i) - deriv P₀ (θ i)) / H i ^ 2
  have hW (i : I) (t : ℝ) (r : Point) :
      trialSmoothedWave P wave (H i * r.2) (Lv (t, r.1) + c i) = W i t r := by
    rw [hchart]
    rfl
  simp_rw [hW] at hWave hQuot hAngle
  have hV : ContDiffOn ℝ ∞ V {q | 0 < q.1.2.1} := by
    intro q hq
    exact (contDiffAt_graphTrialSmoothedProfile_of_pos Q hP (fun j hj ↦ (hwave j hj).continuous) hq).contDiffWithinAt
  let F (i : I) (u : ℝ) := graphTrialClockResidual p rate (h i) δ (ψ i) V (graphTrialClock rate (h i) δ (u, y i))
  have hF (i : I) : ‖F i (a i)‖ ≤ A * H i ^ 3 ∧ ‖deriv (F i) (a i)‖ ≤ D * H i ^ 2 := by
    have h₀ : (fun u ↦ graphTrialIndependentResidual p rate (h i) δ Ψ V
        (graphTrialClock rate (h i) δ (u, y i))) = F i := by
      funext u
      unfold graphTrialIndependentResidual F
      rw [graphTrialAnchoredGraph_at_clock]
    have hEval := hAD (h i) i.property.1 (a i) i.property.2.1 i.property.2.2.1
      (y i) i.property.2.2.2.1 i.property.2.2.2.2
    change ‖(fun u ↦ graphTrialIndependentResidual p rate (h i) δ Ψ V
        (graphTrialClock rate (h i) δ (u, y i))) (a i)‖ ≤ A * H i ^ 201 ∧
      ‖deriv (fun u ↦ graphTrialIndependentResidual p rate (h i) δ Ψ V
        (graphTrialClock rate (h i) δ (u, y i))) (a i)‖ ≤ D * H i ^ 2 at hEval
    rw [h₀] at hEval
    exact ⟨hEval.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hH i).1.le (hH i).2 (by decide)) hA), hEval.2⟩
  obtain ⟨C, hC, hResult⟩ := exists_graph_trial_clock_moving_surface_remainder p rate δ h a y ψ
    (fun _ ↦ V) (fun i ↦ i.property.1) (fun i ↦ i.property.2.2.1) hψ (fun _ ↦ hV)
    hR hN hw hm hw (pow_pos hM 2) hA hD hy hn₁ hn₂ (fun i ↦ (hgraph i).1) (fun i ↦ (hgraph i).2)
    (fun i ↦ deriv P₀ (θ i)) U (fun i ↦ (hH i).2) hΨc hQuot hWave hAngle hsc hmc
    (fun i ↦ (hF i).1) (fun i ↦ (hF i).2)
  obtain ⟨B, hB, hweighted⟩ := exists_centered_weighted_test_jet_bound δ
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro h' hh' a' ha' ha₀ y' hy' hscale H' ψ' φ hφ u hu hu' ψτ F' M' B'
  let i : I := ⟨(h', a', y'), hh', ha', ha₀, hy', hscale⟩
  let φ₁ (q : ST) := Real.exp (-δ * q.1) * φ q
  have hφ₁ : ContDiff ℝ ∞ φ₁ := (contDiff_fst.const_smul (-δ)).exp.mul hφ
  have hu₁ : HasDerivAt u (-(H i * φ₁ (0, y i)) / phaseGraphSlope 1 (ψ i) (a i, y i)) 0 := by
    simpa only [φ₁, mul_zero, Real.exp_zero, one_mul] using hu'
  have hest := hResult i φ₁ hφ₁ u hu hu₁
  have he : (fun z : ST ↦ Real.exp (δ * z.1) * φ₁ z) = φ := by
    funext z
    simp only [φ₁, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  have hψτ : (fun τ (z : ST) ↦ ψ i z + τ * H i * φ₁ (z.1 - a i, z.2)) = ψτ := by
    funext τ z
    have hScale : H' * Real.exp (-δ * (z.1 - a')) = acousticScale h' δ z.1 := by
      change acousticScale h' δ a' * Real.exp (-δ * (z.1 - a')) = _
      simp only [acousticScale, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    change ψ' z + τ * H' * (Real.exp (-δ * (z.1 - a')) * φ (z.1 - a', z.2)) =
      ψ' z + τ * (acousticScale h' δ z.1 * φ (z.1 - a', z.2))
    rw [mul_assoc τ, ← mul_assoc H', hScale]
  dsimp only at hest
  simp_rw [he] at hest
  change ‖deriv (fun τ ↦ (physicalGraphMass
      ((fun τ (q : ST) ↦ ψ i q + τ * H i * φ₁ (q.1 - a i, q.2)) τ) (u τ, y i) /
      acousticScale (h i) δ (u τ)) ^ (2 + 2 / ((p : ℝ) - 1)) *
      graphTrialClockResidual p rate (h i) δ
        ((fun τ (q : ST) ↦ ψ i q + τ * H i * φ₁ (q.1 - a i, q.2)) τ) V
        (graphTrialClock rate (h i) δ (u τ, y i))) 0 /
      ((physicalGraphMass ((fun τ (q : ST) ↦ ψ i q + τ * H i * φ₁ (q.1 - a i, q.2)) 0) (u 0, y i) /
        acousticScale (h i) δ (u 0)) ^ (2 + 2 / ((p : ℝ) - 1)) * H i ^ 2) -
      deriv P₀ (θ i) * B'‖ ≤ C * H i * ∑ k ∈ Finset.range 4,
        ‖iteratedFDeriv ℝ k (fun r : Point ↦ φ₁ r.1) ((0, y'), 1)‖ at hest
  rw [hψτ] at hest
  refine hest.trans ((mul_le_mul_of_nonneg_left (hweighted φ hφ y') (mul_nonneg hC (hH i).1.le)).trans_eq ?_)
  change C * H' * (B * _) = _
  ring

/-- Read the degree-200 cancellation of the joined trial at the positive
normalization one. This supplies the independent residual value premise
of the evaluated moving-surface remainder. -/
theorem exists_graph_trial_join_residual_value_at_one
    {p : ℕ} (hp : 1 < p) (rate : E) (δ : ℝ)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    {P₀ v : ℝ → ℝ} (hP : ∀ q, P (Q q) = P₀ q.1.2)
    (hP₀ : ∀ t, HasDerivAt P₀ (v t) t) (hv : ∀ t, HasDerivAt v (-(P₀ t ^ p)) t)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (corr l) y‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hPB : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ y, ‖iteratedFDeriv ℝ k (wave l) y‖ ≤ B)
    {r ε w M : ℝ} (hr : 0 < r) (hε : 0 < ε) (hw : 0 < w)
    (hbase : ∀ (η : E) (a : ℝ) x, x ∈ Metric.ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (L (η, (a, y)))) x
       ‖u‖ + ε ≤ 1 - inner ℝ u x) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - a) • rate, q))) (a, x) ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (L (η + (q.1 - a) • rate, q))) (a, x) ≤ M) :
    let S : Set ST := Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : Space) r
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    (∀ (η : E) (a θ : ℝ) z, z ∈ S →
      let cg := L (η, (a, 0))
      let cv := Q ((η, 0), (a, 0))
      let B := graphTrialCenteredBase Lg cg base
      let f := graphTrialCenteredGraphCoeffs Lg cg corr
      let U := graphTrialCenteredWaveCoeffs Lv cv P₀ wave
      let T := graphTrialActualFormalData p δ B
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 ∧
      ∀ n, 2 ≤ n → n ≤ 200 →
        graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
          (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
            T.lowerResidualCoeff p f U n)) = 0) →
    ∃ b, 0 < b ∧ b ≤ 1 ∧ ∃ C ≥ (0 : ℝ), ∀ q : Clock E,
      0 ≤ q.2.1 → q.1.2.1 ∈ Ioc 0 b → q.2.2 ∈ Metric.ball 0 r →
      ‖graphTrialIndependentResidual p rate 1 δ (graphTrialIndependentSmoothedGraph L base corr)
        (graphTrialSmoothedProfile Q P wave) q‖ ≤ C * q.1.2.1 ^ 201 := by
  intro S Lg Lv hEq
  obtain ⟨b, hb, hb₁, h⟩ := exists_graph_trial_join_residual_jets hp rate δ L Q base corr P wave
    hP hP₀ hv hbC hbB hfC hfB hPC hPB hvC hvB hr hε hw hbase hEq
  obtain ⟨B, _, hB, _, _, hBbd, _⟩ := h 1 zero_lt_one
  refine ⟨b, hb, hb₁, B 0, hB 0, ?_⟩
  intro q ha hH hx
  have h := hBbd q.2.1 ha q.1.2.1 hH q.1.1 q.1.2.2 0 (by decide) q.2.2 hx
  simpa only [norm_iteratedFDeriv_zero, Prod.mk.eta] using h

end SmoothedTrial

/-- The normalization used in the pointwise remainder is the physical
mass square times the unperturbed trial amplitude. Thus the derivative
of the prefactored graph-clock residual gives the normalized Cartesian
linearized wave appearing in the moving-surface test. -/
theorem normalized_linearized_wave_eq_deriv_prefactored_graphTrialClockResidual
    {p : ℕ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rate : E) {h δ : ℝ} (hh : 0 < h) {ψ A : ℝ → ST → ℝ} {v : (Clock E) → ℝ}
    {s : ST} (ht : s.1 < 0) {Ω : Set ST} (hΩ : IsOpen Ω)
    (hv : ∀ q ∈ Ω, ContDiffAt ℝ ∞ v (graphTrialClock rate h δ q)) :
    let X τ := physicalGraphCoordinates (A τ)
    let z τ := X τ s
    let W τ (q : ST) := graphTrialAmplitude p (ψ τ) h δ q * v (graphTrialClock rate h δ q)
    let u (r : ℝ × ST) := W r.1 (X r.1 r.2)
    let d t x := fderiv ℝ u (0, (t, x)) (1, 0)
    let H := acousticScale h δ (z 0).1
    let M τ := (physicalGraphMass (ψ τ) (z τ) / acousticScale h δ (z τ).1) ^ (2 + 2 / ((p : ℝ) - 1))
    let F τ := graphTrialClockResidual p rate h δ (ψ τ) v (graphTrialClock rate h δ (z τ))
    (∀ᶠ τ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (A τ) s ∧
      ContDiffOn ℝ ∞ (ψ τ) Ω ∧ z τ ∈ Ω ∧
      (∀ q ∈ Ω, 0 < phaseGraphSlope 1 (ψ τ) q) ∧
      (∀ q ∈ Ω, 0 < physicalGraphRadicand (ψ τ) q) ∧
      (∀ᶠ q in 𝓝 s, A τ q + ψ τ (X τ q) = (physicalToSimilarity q).1)) →
    ContDiffAt ℝ 3 u (0, s) →
    (waveOperator d s.1 s.2 + (p : ℝ) * u (0, s) ^ (p - 1) * d s.1 s.2) /
        (physicalGraphMass (ψ 0) (z 0) ^ 2 * graphTrialAmplitude p (ψ 0) h δ (z 0)) =
      deriv (fun τ ↦ M τ * F τ) 0 / (M 0 * H ^ 2) := by
  intro X z W u d H M F hnear hu
  have hd := hasDerivAt_prefactored_graphTrialClockResidual_of_local_inverse hp rate hh ht hΩ hv hnear hu
  have hD : deriv (fun τ ↦ M τ * F τ) 0 =
      waveOperator d s.1 s.2 + (p : ℝ) * u (0, s) ^ (p - 1) * d s.1 s.2 := hd.deriv
  obtain ⟨_, _, hz, hw, hm, _⟩ := hnear.self_of_nhds
  have hm₀ : 0 < physicalGraphMass (ψ 0) (z 0) :=
    mul_pos (Real.exp_pos _) (div_pos (Real.sqrt_pos.2 (hm _ hz)) (hw _ hz))
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have he : M 0 * H ^ 2 =
      physicalGraphMass (ψ 0) (z 0) ^ 2 * graphTrialAmplitude p (ψ 0) h δ (z 0) := by
    let m := physicalGraphMass (ψ 0) (z 0)
    change (m / H) ^ (2 + 2 / ((p : ℝ) - 1)) * H ^ 2 =
      m ^ 2 * (m / H) ^ (2 / ((p : ℝ) - 1))
    rw [Real.rpow_add (div_pos hm₀ hH), Real.rpow_two, div_pow, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (pow_ne_zero 2 hH.ne')]
  rw [hD, he]

end NLW
