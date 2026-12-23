module

public import NLW.Scalar.NarrowWindowQuantization
public import Mathlib.Analysis.Calculus.Deriv.Basic

import NLW.Scalar.NarrowPhysicalPair
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-! # Physical-time differentiation of the narrow-window Weyl pairing -/

public section

namespace NLW

noncomputable section

open Filter MeasureTheory Set WithLp
open scoped ContDiff ComplexConjugate FourierTransform InnerProductSpace Matrix.Norms.Elementwise Topology

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Op" => PairL² →L[ℂ] PairL²

private def entryPair (μ : Measure Space) (q : Space → Space → ℂ) (u v : L²) : ℂ :=
  ∫ x, conj (v x) * weylFourierOp μ q u x

private theorem entryPair_integrable {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : ∀ l m, ‖q l m‖ ≤ A l)
    (hAi : Integrable A μ) (u v : L²) :
    Integrable (fun x ↦ conj (v x) * weylFourierOp μ q u x) := by
  have h := (memLp_weylFourierOp_of_norm_le hq (.of_forall hA) hAi (Lp.memLp u)).2.1
  apply (L2.integrable_inner (𝕜 := ℂ) v (h.toLp _)).congr
  filter_upwards [h.coeFn_toLp] with x hx
  rw [RCLike.inner_apply', hx]

private theorem norm_entryPair_le {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : ∀ l m, ‖q l m‖ ≤ A l)
    (hAi : Integrable A μ) (u v : L²) :
    ‖entryPair μ q u v‖ ≤ ‖v‖ * ((∫ l, A l ∂μ) * ‖u‖) := by
  obtain ⟨_, hm, hn⟩ := memLp_weylFourierOp_of_norm_le hq (.of_forall hA) hAi (Lp.memLp u)
  have he : entryPair μ q u v = ⟪v, hm.toLp _⟫_ℂ := by
    rw [entryPair, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [RCLike.inner_apply', hx]
  rw [he]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Lp.norm_toLp, toReal_eLpNorm, Lp.norm_def u, toReal_eLpNorm]
  exact hn

private theorem entryPair_sub_smul {μ : Measure Space}
    {p q : Space → Space → ℂ} {A B : Space → ℝ}
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))
    (hA : ∀ l m, ‖p l m‖ ≤ A l) (hB : ∀ l m, ‖q l m‖ ≤ B l)
    (hAi : Integrable A μ) (hBi : Integrable B μ) (u v : L²) (c : ℂ) :
    entryPair μ (fun l m ↦ p l m - c * q l m) u v =
      entryPair μ p u v - c * entryPair μ q u v := by
  have hi := (memLp_weylFourierOp_of_norm_le hp (.of_forall hA) hAi (Lp.memLp u)).1
  have hj := (memLp_weylFourierOp_of_norm_le hq (.of_forall hB) hBi (Lp.memLp u)).1
  unfold entryPair
  rw [← integral_const_mul, ← integral_sub (entryPair_integrable hp hA hAi u v)
    ((entryPair_integrable hq hB hBi u v).const_mul c)]
  apply integral_congr_ae
  filter_upwards [hi, hj] with x hx hy
  simp only [weylFourierOp, sub_mul, mul_assoc c, integral_sub hx (hy.const_mul c),
    integral_const_mul]
  ring

/-- The actual compact spatial Fourier density in fixed Fourier coordinates. -/
@[expose] def narrowWindowTimeDensity (y₀ : Space) (H : ℝ)
    (q : Space → Space → MatC) (i j : Fin 2) (l m : Space) : ℂ :=
  windowMatrixSpatialFourier (fun y z ↦ q y z - q y₀ z) ((2 * Real.pi * H) • m) i j l

/-- The zero-shift coefficient in fixed Fourier coordinates. -/
@[expose] def narrowWindowTimeExterior (y₀ : Space) (H : ℝ)
    (q : Space → Space → MatC) (i j : Fin 2) (_l m : Space) : ℂ :=
  q y₀ ((2 * Real.pi * H) • m) i j

private theorem narrowWindow_pair_eq_entryPair {y₀ : Space} {H : ℝ}
    {q : Space → Space → MatC} {A B : Space → ℝ}
    (hD : ∀ i j, Measurable (Function.uncurry (narrowWindowTimeDensity y₀ H q i j)))
    (hE : ∀ i j, Measurable (Function.uncurry (narrowWindowTimeExterior y₀ H q i j)))
    (hA : ∀ i j l m, ‖narrowWindowTimeDensity y₀ H q i j l m‖ ≤ A l)
    (hB : ∀ i j l m, ‖narrowWindowTimeExterior y₀ H q i j l m‖ ≤ B l)
    (hAi : Integrable A V) (hBi : Integrable B (Measure.dirac (0 : Space))) (u v : PairL²) :
    narrowWindowWeylPairing y₀ H q u v =
      ∑ i, ∑ j, (entryPair V (narrowWindowTimeDensity y₀ H q i j) (𝓕 (u j)) (𝓕 (v i)) +
        entryPair (Measure.dirac 0) (narrowWindowTimeExterior y₀ H q i j) (𝓕 (u j)) (𝓕 (v i))) := by
  unfold narrowWindowWeylPairing windowMatrixWeylPairing
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [windowMatrixWeylFourierRow, Finset.sum_apply, Pi.add_apply, Finset.mul_sum, mul_add]
  have hi (j : Fin 2) := entryPair_integrable (hD i j) (hA i j) hAi (𝓕 (u j)) (𝓕 (v i))
  have hj (j : Fin 2) := entryPair_integrable (hE i j) (hB i j) hBi (𝓕 (u j)) (𝓕 (v i))
  let F (j : Fin 2) (ξ : Space) := conj ((𝓕 (v i) : L²) ξ) *
      weylFourierOp V (narrowWindowTimeDensity y₀ H q i j) (𝓕 (u j) : L²) ξ +
        conj ((𝓕 (v i) : L²) ξ) * weylFourierOp (Measure.dirac 0)
          (narrowWindowTimeExterior y₀ H q i j) (𝓕 (u j) : L²) ξ
  change (∫ ξ, ∑ j, F j ξ) = _
  calc
    _ = ∑ j, ∫ ξ, F j ξ := integral_finsetSum _ fun j _ ↦ (hi j).add (hj j)
    _ = _ := Finset.sum_congr rfl fun j _ ↦ integral_add (hi j) (hj j)


private theorem norm_time_taylor_le {f g k : ℝ → ℂ} {a r t C : ℝ}
    (hr : 0 < r) (ht : t ∈ Metric.ball a r)
    (hf : ∀ s ∈ Metric.ball a r, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Metric.ball a r, HasDerivAt g (k s) s)
    (hk : ∀ s ∈ Metric.ball a r, ‖k s‖ ≤ C) :
    ‖f t - f a - (t - a) • g a‖ ≤ C * ‖t - a‖ ^ 2 := by
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hb := convex_ball a r
  have hfirst (s : ℝ) (hs : s ∈ Metric.ball a r) :
      ‖g s - g a‖ ≤ C * ‖s - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg x hx).hasDerivWithinAt) hk hb ha hs
  let I := Metric.closedBall a (‖t - a‖)
  have hIn : I ⊆ Metric.ball a r := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
    exact hs.trans_lt ht
  have hC := (norm_nonneg _).trans (hk a ha)
  have hderiv (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun x ↦ f x - (x - a) • g a) (g s - g a) I s := by
    have hlin := (((hasDerivAt_id s).sub_const a).smul_const (g a))
    have hsub := ((hf s (hIn hs)).sub hlin).hasDerivWithinAt (s := I)
    change HasDerivWithinAt (fun x ↦ f x - (x - a) • g a) (g s - 1 • g a) I s at hsub
    rwa [one_smul] at hsub
  have hTaylor := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := a) (y := t) hderiv
    (fun s hs ↦ (hfirst s (hIn hs)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [I, Metric.mem_closedBall, dist_eq_norm] using hs) hC))
    (convex_closedBall a _) (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp only [I, Metric.mem_closedBall, dist_eq_norm, le_refl])
  simpa only [sub_self, zero_smul, sub_zero, mul_assoc, pow_two, sub_right_comm] using hTaylor

private theorem norm_entryPair_time_error_le {μ : Measure Space}
    {q q' q'' : ℝ → Space → Space → ℂ} {a t r : ℝ} {A B C : Space → ℝ}
    (hr : 0 < r) (ht : t ∈ Metric.ball a r)
    (hm : ∀ s ∈ Metric.ball a r, Measurable (Function.uncurry (q s)))
    (hm' : Measurable (Function.uncurry (q' a)))
    (hA : ∀ s ∈ Metric.ball a r, ∀ l m, ‖q s l m‖ ≤ A l)
    (hB : ∀ l m, ‖q' a l m‖ ≤ B l)
    (hC : ∀ s ∈ Metric.ball a r, ∀ l m, ‖q'' s l m‖ ≤ C l)
    (hAi : Integrable A μ) (hBi : Integrable B μ) (hCi : Integrable C μ)
    (hd : ∀ s ∈ Metric.ball a r, ∀ l m, HasDerivAt (fun x ↦ q x l m) (q' s l m) s)
    (hd' : ∀ s ∈ Metric.ball a r, ∀ l m, HasDerivAt (fun x ↦ q' x l m) (q'' s l m) s)
    (u v : L²) :
    ‖entryPair μ (q t) u v - entryPair μ (q a) u v - (t - a) • entryPair μ (q' a) u v‖ ≤
      ‖v‖ * (((∫ l, C l ∂μ) * ‖t - a‖ ^ 2) * ‖u‖) := by
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  let d : Space → Space → ℂ := fun l m ↦ q t l m - 1 * q a l m
  have hdm : Measurable (Function.uncurry d) := (hm t ht).sub (measurable_const.mul (hm a ha))
  have hdb (l m : Space) : ‖d l m‖ ≤ A l + A l := by
    dsimp only [d]
    rw [one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hA t ht l m) (hA a ha l m))
  change ‖entryPair μ (q t) u v - entryPair μ (q a) u v -
    ((t - a : ℝ) : ℂ) * entryPair μ (q' a) u v‖ ≤ _
  rw [← one_mul (entryPair μ (q a) u v),
    ← entryPair_sub_smul (hm t ht) (hm a ha) (hA t ht) (hA a ha) hAi hAi,
    ← entryPair_sub_smul hdm hm' hdb hB (hAi.add hAi) hBi]
  have h := norm_entryPair_le
    (q := fun l m ↦ d l m - ((t - a : ℝ) : ℂ) * q' a l m)
    (hdm.sub (measurable_const.mul hm'))
    (A := fun l ↦ C l * ‖t - a‖ ^ 2)
    (fun l m ↦ by
      simpa only [d, one_mul, Complex.real_smul] using
        norm_time_taylor_le hr ht (fun s hs ↦ hd s hs l m) (fun s hs ↦ hd' s hs l m)
          (fun s hs ↦ hC s hs l m))
    (hCi.mul_const _) u v
  rwa [integral_mul_const] at h

/-- The spatial Fourier transform differentiates along a compactly supported
coefficient curve, at each fixed spatial Fourier shift. -/
theorem hasDerivAt_compact_spatial_fourier_time {K : Set Space} (hK : IsCompact K)
    {f : ℝ → Space → ℂ} {g : Space → ℂ} {a : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hs : ∀ t y, y ∉ K → f t y = 0)
    (hg : ∀ y, HasDerivAt (fun t ↦ f t y) (g y) a)
    (l : Space) :
    HasDerivAt (fun t ↦ 𝓕 (f t) l) (𝓕 g l) a := by
  let k (y : Space) : ℂ := Complex.exp (↑(-2 * Real.pi * inner ℝ y l) * Complex.I)
  let F (t : ℝ) (y : Space) := k y • f t y
  have hk : ContDiff ℝ 1 k := by
    have hinner : ContDiff ℝ 1 (fun y : Space ↦ inner ℝ y l) := ((innerSL ℝ).flip l).contDiff
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)).mul contDiff_const)
  have hF : ContDiff ℝ 1 (Function.uncurry F) := (hk.comp contDiff_snd).smul hf
  have hD (y : Space) : HasDerivAt (fun t ↦ F t y) (k y • g y) a := (hg y).const_smul (k y)
  have h := (hasFDerivAt_integral_of_contDiffOn (μ := V) (f := F) (x₀ := a)
    univ_mem hK hK.measure_ne_top (Subset.rfl) hF.contDiffOn).hasDerivAt
  have hDC : Continuous (fun y : Space ↦ fderiv ℝ (fun t ↦ F t y) a) := by
    have hswap : ContDiff ℝ 1 (fun p : Space × ℝ ↦ F p.2 p.1) :=
      hF.comp (contDiff_snd.prodMk contDiff_fst)
    exact Continuous.fderiv (f := fun y t ↦ F t y) hswap continuous_const le_rfl
  rw [ContinuousLinearMap.integral_apply (hDC.continuousOn.integrableOn_compact hK)] at h
  have hval (y : Space) : fderiv ℝ (fun t ↦ F t y) a 1 = k y • g y := by
    rw [(hD y).hasFDerivAt.fderiv]
    simp
  simp_rw [hval] at h
  have hint (t : ℝ) : (∫ y in K, F t y) = ∫ y, F t y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp only [F, hs t y hy, smul_zero]
  have hzero (y : Space) (hy : y ∉ K) : g y = 0 :=
    (hg y).unique (by simpa only [hs _ y hy] using hasDerivAt_const a (0 : ℂ))
  have hIg : (∫ y in K, k y • g y) = ∫ y, k y • g y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by rw [hzero y hy, smul_zero]
  rw [funext hint] at h
  rw [hIg] at h
  simpa only [Real.fourier_eq', F, k] using h



/-- The compact density and the exterior coefficient, in that order when
the Boolean index is true or false. -/
@[expose] def narrowWindowTimeAmplitude (y₀ : Space) (H : ℝ) (q : Space → Space → MatC)
    (compactPart : Bool) (i j : Fin 2) : Space → Space → ℂ :=
  if compactPart then narrowWindowTimeDensity y₀ H q i j
  else narrowWindowTimeExterior y₀ H q i j

/-- The measure corresponding to the compact density or the exterior atom. -/
@[expose] def narrowWindowTimeMeasure (compactPart : Bool) : Measure Space :=
  if compactPart then V else Measure.dirac 0

/-- Shift majorants for a family of physical-time slices. The same integrable
majorants apply throughout the indicated time set and over all midpoints. -/
structure NarrowWindowTimeEnvelope (y₀ : Space) (H : ℝ → ℝ)
    (q : ℝ → Space → Space → MatC) (s : Set ℝ) where
  bound : Bool → Space → ℝ
  integrable_bound : ∀ b, Integrable (bound b) (narrowWindowTimeMeasure b)
  measurable_amplitude : ∀ t ∈ s, ∀ b i j,
    Measurable (Function.uncurry (narrowWindowTimeAmplitude y₀ (H t) (q t) b i j))
  norm_amplitude_le : ∀ t ∈ s, ∀ b i j l m,
    ‖narrowWindowTimeAmplitude y₀ (H t) (q t) b i j l m‖ ≤ bound b l

private theorem narrowWindow_pair_eq_sum_timeEntries
    {y₀ : Space} {H : ℝ → ℝ} {q : ℝ → Space → Space → MatC} {s : Set ℝ}
    (h : NarrowWindowTimeEnvelope y₀ H q s) {t : ℝ} (ht : t ∈ s) (u v : PairL²) :
    narrowWindowWeylPairing y₀ (H t) (q t) u v =
      ∑ i, ∑ j, ∑ b : Bool, entryPair (narrowWindowTimeMeasure b)
        (narrowWindowTimeAmplitude y₀ (H t) (q t) b i j) (𝓕 (u j)) (𝓕 (v i)) := by
  rw [narrowWindow_pair_eq_entryPair
    (fun i j ↦ h.measurable_amplitude t ht true i j)
    (fun i j ↦ h.measurable_amplitude t ht false i j)
    (fun i j ↦ h.norm_amplitude_le t ht true i j)
    (fun i j ↦ h.norm_amplitude_le t ht false i j)
    (h.integrable_bound true) (h.integrable_bound false)]
  simp only [Fintype.sum_bool, narrowWindowTimeMeasure, narrowWindowTimeAmplitude,
    Bool.false_eq_true, ite_false, ite_true, add_comm]

/-- Quadratic Taylor control of the actual Weyl representatives. The time
derivatives here are scalar coefficient derivatives at fixed unscaled midpoint.
The conclusion is a derivative in operator norm. -/
theorem hasDerivAt_narrowWindow_weyl_of_amplitude
    {y₀ : Space} {H : ℝ → ℝ} {q q' q'' : ℝ → Space → Space → MatC}
    {W : ℝ → Op} {W' : Op} {a r : ℝ} (hr : 0 < r)
    (hq : NarrowWindowTimeEnvelope y₀ H q (Metric.ball a r))
    (hq' : NarrowWindowTimeEnvelope y₀ H q' {a})
    (hq'' : NarrowWindowTimeEnvelope y₀ H q'' (Metric.ball a r))
    (hrep : ∀ t ∈ Metric.ball a r, ∀ u v,
      ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v)
    (hrep' : ∀ u v, ⟪v, W' u⟫_ℂ = narrowWindowWeylPairing y₀ (H a) (q' a) u v)
    (hd : ∀ t ∈ Metric.ball a r, ∀ b i j l m,
      HasDerivAt (fun x ↦ narrowWindowTimeAmplitude y₀ (H x) (q x) b i j l m)
        (narrowWindowTimeAmplitude y₀ (H t) (q' t) b i j l m) t)
    (hd' : ∀ t ∈ Metric.ball a r, ∀ b i j l m,
      HasDerivAt (fun x ↦ narrowWindowTimeAmplitude y₀ (H x) (q' x) b i j l m)
        (narrowWindowTimeAmplitude y₀ (H t) (q'' t) b i j l m) t) :
    HasDerivAt W W' a := by
  let M (b : Bool) := ∫ l, hq''.bound b l ∂narrowWindowTimeMeasure b
  let C := ∑ _i : Fin 2, ∑ _j : Fin 2, ∑ b, M b
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hM (b : Bool) : 0 ≤ M b :=
    integral_nonneg fun l ↦ (norm_nonneg _).trans (hq''.norm_amplitude_le a ha b 0 0 l 0)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun b _ ↦ hM b
  have herr (t : ℝ) (ht : t ∈ Metric.ball a r) :
      ‖W t - W a - (t - a) • W'‖ ≤ C * ‖t - a‖ ^ 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg hC (sq_nonneg _))
    intro u v hu hv
    rw [← inner_re_symm]
    apply (Complex.re_le_norm _).trans
    change ‖⟪v, W t u - W a u - (t - a) • W' u⟫_ℂ‖ ≤ _
    simp only [inner_sub_right, inner_smul_right_eq_smul, hrep t ht, hrep a ha, hrep']
    rw [narrowWindow_pair_eq_sum_timeEntries hq ht, narrowWindow_pair_eq_sum_timeEntries hq ha,
      narrowWindow_pair_eq_sum_timeEntries hq' (mem_singleton a)]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, C, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    have he := norm_entryPair_time_error_le hr ht
      (fun s hs ↦ hq.measurable_amplitude s hs b i j)
      (hq'.measurable_amplitude a (mem_singleton a) b i j)
      (fun s hs ↦ hq.norm_amplitude_le s hs b i j)
      (hq'.norm_amplitude_le a (mem_singleton a) b i j)
      (fun s hs ↦ hq''.norm_amplitude_le s hs b i j)
      (hq.integrable_bound b) (hq'.integrable_bound b) (hq''.integrable_bound b)
      (fun s hs ↦ hd s hs b i j) (fun s hs ↦ hd' s hs b i j) (𝓕 (u j)) (𝓕 (v i))
    rw [Lp.norm_fourier_eq, Lp.norm_fourier_eq] at he
    refine he.trans ?_
    have hu' : ‖u j‖ ≤ 1 := (PiLp.norm_apply_le u j).trans_eq hu
    have hv' : ‖v i‖ ≤ 1 := (PiLp.norm_apply_le v i).trans_eq hv
    calc
      _ ≤ 1 * ((M b * ‖t - a‖ ^ 2) * 1) :=
        mul_le_mul hv' (mul_le_mul_of_nonneg_left hu' (mul_nonneg (hM b) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg (hM b) (sq_nonneg _)) (norm_nonneg _)) zero_le_one
      _ = _ := by simp only [mul_one, one_mul]
  apply HasDerivAt.of_isLittleO
  have hsmall : (fun t : ℝ ↦ ‖t - a‖ ^ (2 : ℕ)) =o[𝓝 a] fun t ↦ t - a :=
    (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < (2 : ℕ))).comp_tendsto
      (tendsto_sub_nhds_zero_iff.mpr tendsto_id)
  refine Asymptotics.IsBigO.trans_isLittleO (?_ : _ =O[𝓝 a] _) hsmall
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact herr t ht



/-- A uniform slice jet bound on a time set gives a common shift envelope for
the compact Fourier density and for the exterior value. -/
def narrowWindowTimeEnvelopeOfJets {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H : ℝ → ℝ} {q : ℝ → Space → Space → MatC} {s : Set ℝ}
    (hne : s.Nonempty) {L : ℝ}
    (hq : ∀ t ∈ s, ∀ i j, ContDiff ℝ 10 (fun p : Space × Space ↦ q t p.1 p.2 i j))
    (hJ : ∀ t ∈ s, ∀ n ≤ 10, ∀ p i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ q t v.1 v.2 i j) p‖ ≤ L)
    (he : ∀ t ∈ s, ∀ y ∉ K, ∀ z, q t y z = q t y₀ z) :
    NarrowWindowTimeEnvelope y₀ H q s := by
  let A (l : Space) := 4112 * (9 * (volume.real K * (2 * L))) * japaneseBracket l ^ (-8 : ℤ)
  have hAi : Integrable A V := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨B, hB, hi, _, _⟩ := narrowWindow_fourier_reconstruction hK (hq t ht)
      (hJ t ht) (he t ht)
    exact hi.congr (.of_forall hB)
  refine ⟨fun b l ↦ if b then A l else L, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact integrable_dirac eNorm_lt_top
    · exact hAi
  · intro t ht b i j
    cases b
    · have hscale : Continuous (fun m : Space ↦ (2 * Real.pi * H t) • m) :=
        continuous_const_smul (2 * Real.pi * H t)
      have hc : Continuous (fun m : Space ↦ q t y₀ ((2 * Real.pi * H t) • m) i j) :=
        (hq t ht i j).continuous.comp (continuous_const.prodMk hscale)
      exact hc.measurable.comp measurable_snd
    · have hcont : Continuous (fun p : Space × Space ↦
          (q t p.1 p.2 - q t y₀ p.2) i j) :=
        (hq t ht i j).continuous.sub ((hq t ht i j).continuous.comp
          (continuous_const.prodMk continuous_snd))
      have hs (z : Space) : tsupport (fun y ↦ (q t y z - q t y₀ z) i j) ⊆ K := by
        apply closure_minimal _ hK.isClosed
        intro y hy
        by_contra hyK
        apply hy
        change (q t y z - q t y₀ z) i j = 0
        rw [he t ht y hyK z, sub_self, Matrix.zero_apply]
      exact (continuous_window_spatial_fourier_of_compact_support
        (a := fun y z ↦ (q t y z - q t y₀ z) i j) hK hcont hs).measurable.comp
        (measurable_fst.prodMk (measurable_snd.const_smul (2 * Real.pi * H t)))
  · intro t ht b i j l m
    cases b
    · change ‖q t y₀ ((2 * Real.pi * H t) • m) i j‖ ≤ L
      simpa only [norm_iteratedFDeriv_zero] using hJ t ht 0 (by decide)
        (y₀, (2 * Real.pi * H t) • m) i j
    · obtain ⟨B, hB, _, hbound, _⟩ := narrowWindow_fourier_reconstruction hK (hq t ht)
        (hJ t ht) (he t ht)
      exact (hbound ((2 * Real.pi * H t) • m) i j l).trans_eq (hB l)

/-- The pointwise physical-time derivative of the rescaled symbol passes through
the actual compact spatial Fourier integral, as well as through the exterior
coefficient. The midpoint is held fixed in unscaled Fourier coordinates. -/
theorem hasDerivAt_narrowWindow_timeAmplitude {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H : ℝ → ℝ} {q : ℝ → Space → Space → MatC}
    {qa : Space → Space → MatC} {a : ℝ}
    (hreg : ∀ m i j, ContDiff ℝ 1 (fun p : ℝ × Space ↦
      q p.1 p.2 ((2 * Real.pi * H p.1) • m) i j))
    (he : ∀ t y, y ∉ K → ∀ z, q t y z = q t y₀ z)
    (hd : ∀ y m i j, HasDerivAt (fun t ↦ q t y ((2 * Real.pi * H t) • m) i j)
      (qa y ((2 * Real.pi * H a) • m) i j) a)
    (b : Bool) (i j : Fin 2) (l m : Space) :
    HasDerivAt (fun t ↦ narrowWindowTimeAmplitude y₀ (H t) (q t) b i j l m)
      (narrowWindowTimeAmplitude y₀ (H a) qa b i j l m) a := by
  cases b
  · exact hd y₀ m i j
  · let f (t : ℝ) (y : Space) := (q t y ((2 * Real.pi * H t) • m) -
        q t y₀ ((2 * Real.pi * H t) • m)) i j
    let g (y : Space) := (qa y ((2 * Real.pi * H a) • m) - qa y₀ ((2 * Real.pi * H a) • m)) i j
    have hf : ContDiff ℝ 1 (Function.uncurry f) :=
      (hreg m i j).sub ((hreg m i j).comp (contDiff_fst.prodMk contDiff_const))
    exact hasDerivAt_compact_spatial_fourier_time hK hf
      (fun t y hy ↦ by simp only [f, he t y hy, sub_self, Matrix.zero_apply])
      (fun y ↦ (hd y m i j).sub (hd y₀ m i j)) l

/-- Chain rule for an entry along the angular midpoint (2π H m). The last
term is the covector velocity at fixed unscaled physical frequency. -/
theorem hasDerivAt_narrowWindow_fixed_frequency
    {H : ℝ → ℝ} {q : ℝ → Space → ℂ} {a H' : ℝ} {m : Space}
    {D : ℝ × Space →L[ℝ] ℂ}
    (hH : HasDerivAt H H' a)
    (hq : HasFDerivAt (Function.uncurry q) D (a, (2 * Real.pi * H a) • m)) :
    HasDerivAt (fun t ↦ q t ((2 * Real.pi * H t) • m))
      (D (1, 0) + D (0, (2 * Real.pi * H') • m)) a := by
  have hm := ((hH.const_mul (2 * Real.pi)).smul_const m)
  have hpath := (hasDerivAt_id a).prodMk hm
  have h := hq.comp_hasDerivAt a hpath
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add] using h

/-- Physical-time differentiation for the actual Weyl representatives. The
coefficient derivatives are taken along the moving frequency before spatial
Fourier transformation. The first and second coefficient rates are represented
by symbols at the same instantaneous scale. -/
theorem hasDerivAt_narrowWindow_weyl {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H : ℝ → ℝ} {q q' q'' : ℝ → Space → Space → MatC}
    {W : ℝ → Op} {W' : Op} {a r : ℝ} (hr : 0 < r)
    (hq : NarrowWindowTimeEnvelope y₀ H q (Metric.ball a r))
    (hq' : NarrowWindowTimeEnvelope y₀ H q' {a})
    (hq'' : NarrowWindowTimeEnvelope y₀ H q'' (Metric.ball a r))
    (hrep : ∀ t ∈ Metric.ball a r, ∀ u v,
      ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v)
    (hrep' : ∀ u v, ⟪v, W' u⟫_ℂ = narrowWindowWeylPairing y₀ (H a) (q' a) u v)
    (hreg : ∀ m i j, ContDiff ℝ 1 (fun p : ℝ × Space ↦
      q p.1 p.2 ((2 * Real.pi * H p.1) • m) i j))
    (hreg' : ∀ m i j, ContDiff ℝ 1 (fun p : ℝ × Space ↦
      q' p.1 p.2 ((2 * Real.pi * H p.1) • m) i j))
    (he : ∀ t y, y ∉ K → ∀ z, q t y z = q t y₀ z)
    (he' : ∀ t y, y ∉ K → ∀ z, q' t y z = q' t y₀ z)
    (hd : ∀ t ∈ Metric.ball a r, ∀ y m i j,
      HasDerivAt (fun x ↦ q x y ((2 * Real.pi * H x) • m) i j)
        (q' t y ((2 * Real.pi * H t) • m) i j) t)
    (hd' : ∀ t ∈ Metric.ball a r, ∀ y m i j,
      HasDerivAt (fun x ↦ q' x y ((2 * Real.pi * H x) • m) i j)
        (q'' t y ((2 * Real.pi * H t) • m) i j) t) :
    HasDerivAt W W' a :=
  hasDerivAt_narrowWindow_weyl_of_amplitude hr hq hq' hq'' hrep hrep'
    (fun t ht ↦ hasDerivAt_narrowWindow_timeAmplitude hK hreg he (hd t ht))
    (fun t ht ↦ hasDerivAt_narrowWindow_timeAmplitude hK hreg' he' (hd' t ht))

/-- Product rule along differentiable physical fields, including the scale
prefactor. The derivative of the operator may be supplied by the actual
coefficient differentiation theorem above. -/
theorem hasDerivAt_narrowWindow_weighted_pairing
    {y₀ : Space} {H : ℝ → ℝ} {q : ℝ → Space → Space → MatC}
    {W : ℝ → Op} {W' : Op} {U Z : ℝ → PairL²} {U' Z' : PairL²} {a H' : ℝ}
    (hrep : ∀ᶠ t in 𝓝 a, ∀ u v, ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v)
    (hH : HasDerivAt H H' a) (hW : HasDerivAt W W' a)
    (hU : HasDerivAt U U' a) (hZ : HasDerivAt Z Z' a) :
    HasDerivAt (fun t ↦ H t • narrowWindowWeylPairing y₀ (H t) (q t) (U t) (Z t))
      (H' • ⟪Z a, W a (U a)⟫_ℂ + H a •
        (⟪Z a, W' (U a) + W a U'⟫_ℂ + ⟪Z', W a (U a)⟫_ℂ)) a := by
  let restrict := (ContinuousLinearMap.restrictScalarsIsometry ℂ PairL² PairL² ℝ ℝ).toContinuousLinearMap
  have hWr : HasDerivAt (fun t ↦ (W t).restrictScalars ℝ) (W'.restrictScalars ℝ) a :=
    restrict.hasFDerivAt.comp_hasDerivAt a hW
  have hApp : HasDerivAt (fun t ↦ W t (U t)) (W' (U a) + W a U') a := hWr.clm_apply hU
  have h := (hH.smul (hZ.inner ℂ hApp)).congr_deriv (add_comm _ _)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hrep] with t ht
  change H t • narrowWindowWeylPairing y₀ (H t) (q t) (U t) (Z t) =
    H t • ⟪Z t, W t (U t)⟫_ℂ
  rw [ht]



/-- Quantizing the fast and slow rates separately gives a representative of their
sum with the inverse scale on the fast rate. -/
theorem narrowWindow_fast_slow_representative {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H Lf Ls : ℝ} {fast slow : Space → Space → MatC}
    {T R : Op}
    (hf : ∀ i j, ContDiff ℝ 10 (fun p : Space × Space ↦ fast p.1 p.2 i j))
    (hs : ∀ i j, ContDiff ℝ 10 (fun p : Space × Space ↦ slow p.1 p.2 i j))
    (hJf : ∀ n ≤ 10, ∀ p i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ fast v.1 v.2 i j) p‖ ≤ Lf)
    (hJs : ∀ n ≤ 10, ∀ p i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ slow v.1 v.2 i j) p‖ ≤ Ls)
    (hef : ∀ y ∉ K, ∀ z, fast y z = fast y₀ z)
    (hes : ∀ y ∉ K, ∀ z, slow y z = slow y₀ z)
    (hT : ∀ u v, ⟪v, T u⟫_ℂ = narrowWindowWeylPairing y₀ H fast u v)
    (hR : ∀ u v, ⟪v, R u⟫_ℂ = narrowWindowWeylPairing y₀ H slow u v)
    (u v : PairL²) :
    ⟪v, (H⁻¹ • T + R) u⟫_ℂ =
      narrowWindowWeylPairing y₀ H (fun y z ↦ H⁻¹ • fast y z + slow y z) u v := by
  have hsym : (fun y z ↦ H⁻¹ • fast y z + slow y z) =
      (fun y z ↦ slow y z - (-((H⁻¹ : ℝ) : ℂ)) • fast y z) := by
    funext y z
    rw [neg_smul, sub_neg_eq_add, add_comm]
    rfl
  rw [hsym, narrowWindowWeylPairing_sub_smul hK hs hf hJs hJf hes hef]
  change ⟪v, H⁻¹ • T u + R u⟫_ℂ = _
  rw [inner_add_right, inner_smul_right_eq_smul, hT, hR, Complex.real_smul,
    neg_mul, sub_neg_eq_add, add_comm]

/-- The scale law (H'=-δH) converts the moving midpoint velocity to a radial
term in the scaled covector. A fixed-covector slow rate therefore acquires this
term when used for physical-time differentiation. -/
theorem hasDerivAt_narrowWindow_fixed_frequency_fast_slow
    {H : ℝ → ℝ} {q : ℝ → Space → ℂ} {a δ : ℝ} {m : Space} {fast slow : ℂ}
    {D : ℝ × Space →L[ℝ] ℂ}
    (hH : HasDerivAt H (-δ * H a) a)
    (hq : HasFDerivAt (Function.uncurry q) D (a, (2 * Real.pi * H a) • m))
    (hrate : D (1, 0) = (H a)⁻¹ • fast + slow) :
    HasDerivAt (fun t ↦ q t ((2 * Real.pi * H t) • m))
      ((H a)⁻¹ • fast + (slow + D (0, (-δ) • ((2 * Real.pi * H a) • m)))) a := by
  have hvel : (2 * Real.pi * (-δ * H a)) • m = (-δ) • ((2 * Real.pi * H a) • m) := by
    rw [smul_smul]
    congr 1
    ring
  simpa only [hvel, hrate, add_assoc] using hasDerivAt_narrowWindow_fixed_frequency hH hq

/-- The metric Hill symbol gives the fast narrow-gap test and the slow test at
the same physical midpoint. The slow metric rate is one half of the metric
derivative minus the scale rate times the metric. -/
theorem hasDerivAt_narrowWindow_metric_symbol_fixed_midpoint
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₀ : ℕ)
    {χ ψ : ℝ → ℝ} {S : ℕ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {H θ : ℝ → ℝ} {b : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {a δ : ℝ} {y m : Space} {b' : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : 0 < H a) (hH₁ : H a < 1)
    (hdH : HasDerivAt H (-δ * H a) a) (hdθ : HasDerivAt θ (H a)⁻¹ a)
    (hb : ∀ i j, HasDerivAt (fun t ↦ b t y i j) (b' i j) a)
    (hpos : ∀ z : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ j, b a y i j * z i * z j)
    (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (hψsupp : ∀ v, narrowWindowB ≤ v → ψ v = 0)
    (hS : ∀ j, DifferentiableAt ℝ (Function.uncurry (S j))
      (narrowGapFrequency (b a) (H a) y (WithLp.ofLp ((2 * Real.pi * H a) • m)), θ a))
    (i j : Fin 2) :
    let z := WithLp.ofLp ((2 * Real.pi * H a) • m)
    let k := narrowGapFrequency (b a) (H a) y z
    let τ := (1 / 2 : ℝ) • b' - δ • b a y
    HasDerivAt (fun t ↦ narrowWindowMetricSymbol (b t) (H t)
      (fun v ↦ narrowGapS hn hα J₀ w χ ψ S (H t) v (θ t)) y ((2 * Real.pi * H t) • m) i j)
      ((H a)⁻¹ • (narrowGapS hn hα J₀ w χ ψ (fun k v x ↦ deriv (S k v) x)
          (H a) k (θ a) i j : ℂ) +
        (narrowGapSlowS hn hα J₀ w χ ψ S δ (H a) k
          (k * narrowGapQuadraticLogRate (fun t ↦ b t y) (fun _ ↦ τ) δ (H a) a z)
          (θ a) i j : ℂ)) a := by
  dsimp only
  let ξ : Fin 3 → ℝ := (2 * Real.pi) • m.ofLp
  have hz (t : ℝ) : H t • ξ = ((2 * Real.pi * H t) • m).ofLp := by
    dsimp only [ξ]
    rw [WithLp.ofLp_smul, smul_smul, mul_comm (H t)]
  have h := hasDerivAt_narrowGapS_fixed_frequency hn hα J₀ w
    (b := fun t ↦ b t y) (ξ := ξ) hH hH₁ hdH hdθ hb hpos hχ hψ hψsupp
    (by simpa only [hz, narrowGapFrequency] using hS)
  let P : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj i
  let Q : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let E := Complex.ofRealCLM.comp (Q.comp P)
  have hE := E.hasFDerivAt.comp_hasDerivAt a h
  change HasDerivAt (fun t ↦ E _) (E _) a at hE
  have hEval (M : Matrix (Fin 2) (Fin 2) ℝ) : E M = (M i j : ℂ) := rfl
  simpa only [hEval, narrowWindowMetricSymbol, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul,
    smul_eq_mul, hz, narrowGapFrequency] using hE



/-- The operator derivative in the fast-plus-slow form used in the physical
energy identity. The two rate operators represent the frozen fast and slow
symbols. The time derivative of the operator follows from the coefficient rates. -/
theorem hasDerivAt_narrowWindow_weyl_fast_slow {K : Set Space} (hK : IsCompact K)
    {y₀ : Space} {H : ℝ → ℝ} {q q' q'' : ℝ → Space → Space → MatC}
    {W : ℝ → Op} {T R : Op} {a r Lf Ls : ℝ} {fast slow : Space → Space → MatC}
    (hr : 0 < r)
    (hq : NarrowWindowTimeEnvelope y₀ H q (Metric.ball a r))
    (hq' : NarrowWindowTimeEnvelope y₀ H q' {a})
    (hq'' : NarrowWindowTimeEnvelope y₀ H q'' (Metric.ball a r))
    (hrep : ∀ t ∈ Metric.ball a r, ∀ u v,
      ⟪v, W t u⟫_ℂ = narrowWindowWeylPairing y₀ (H t) (q t) u v)
    (hT : ∀ u v, ⟪v, T u⟫_ℂ = narrowWindowWeylPairing y₀ (H a) fast u v)
    (hR : ∀ u v, ⟪v, R u⟫_ℂ = narrowWindowWeylPairing y₀ (H a) slow u v)
    (hfast : ∀ i j, ContDiff ℝ 10 (fun p : Space × Space ↦ fast p.1 p.2 i j))
    (hslow : ∀ i j, ContDiff ℝ 10 (fun p : Space × Space ↦ slow p.1 p.2 i j))
    (hJf : ∀ n ≤ 10, ∀ p i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ fast v.1 v.2 i j) p‖ ≤ Lf)
    (hJs : ∀ n ≤ 10, ∀ p i j,
      ‖iteratedFDeriv ℝ n (fun v : Space × Space ↦ slow v.1 v.2 i j) p‖ ≤ Ls)
    (hef : ∀ y ∉ K, ∀ z, fast y z = fast y₀ z)
    (hes : ∀ y ∉ K, ∀ z, slow y z = slow y₀ z)
    (hsplit : q' a = fun y z ↦ (H a)⁻¹ • fast y z + slow y z)
    (hreg : ∀ m i j, ContDiff ℝ 1 (fun p : ℝ × Space ↦
      q p.1 p.2 ((2 * Real.pi * H p.1) • m) i j))
    (hreg' : ∀ m i j, ContDiff ℝ 1 (fun p : ℝ × Space ↦
      q' p.1 p.2 ((2 * Real.pi * H p.1) • m) i j))
    (he : ∀ t y, y ∉ K → ∀ z, q t y z = q t y₀ z)
    (he' : ∀ t y, y ∉ K → ∀ z, q' t y z = q' t y₀ z)
    (hd : ∀ t ∈ Metric.ball a r, ∀ y m i j,
      HasDerivAt (fun x ↦ q x y ((2 * Real.pi * H x) • m) i j)
        (q' t y ((2 * Real.pi * H t) • m) i j) t)
    (hd' : ∀ t ∈ Metric.ball a r, ∀ y m i j,
      HasDerivAt (fun x ↦ q' x y ((2 * Real.pi * H x) • m) i j)
        (q'' t y ((2 * Real.pi * H t) • m) i j) t) :
    HasDerivAt W ((H a)⁻¹ • T + R) a := by
  refine hasDerivAt_narrowWindow_weyl hK hr hq hq' hq'' hrep ?_ hreg hreg' he he' hd hd'
  rw [hsplit]
  exact narrowWindow_fast_slow_representative hK hfast hslow hJf hJs hef hes hT hR

end

end NLW
