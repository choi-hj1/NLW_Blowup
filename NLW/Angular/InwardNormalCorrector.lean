module

public import NLW.Angular.TiltExpansion
public import NLW.Angular.LayerFastDecay
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import NLW.Angular.InwardTraceMixed
public import NLW.Angular.Mean

import NLW.Angular.LabelComposition
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Normal correction of the inward graph tilt

The chart tilt uses the inward velocity evaluated at the graph radius.
The normalized formulas keep that trace and its reciprocal exact.
The temporal Fourier primitive acts on the angularly centered coefficients.
-/

public section

open Set
open scoped ContDiff BigOperators

namespace NLW

/-- Exact normalized tilt on the uncorrected graph. The coefficient of the
trace remainder can depend on epsilon. -/
theorem inward_graph_tilt_div_sq_eq {ε Q c q u : ℝ} (g : ℝ × ℝ) (hε : ε ≠ 0)
    (hU : 1 + ε * q + ε ^ 2 * u ≠ 0) :
    graphTilt ε (1 + ε ^ 2 * (Q + c)) (1 + ε * q + ε ^ 2 * u)
      (ε ^ 2 * q) (ε ^ 2 • g) / ε ^ 2 =
      Q + c + (u - q * (q + ε * u)) / (1 + ε * q + ε ^ 2 * u) + planarNormSq g / 4 := by
  simpa only [mul_zero, add_zero, sub_zero, smul_zero] using
    graph_tilt_div_sq_eq Q c 0 q 0 u g 0 hε hU

/-- The exact error after subtracting the temporal effect of a cubic graph
displacement. Here `g` is the angular derivative of the quadratic profile
and `k` is that of the correction. -/
theorem inward_graph_tilt_shift_eq {ε B U V d : ℝ} (H dH : ℝ) (g k : ℝ × ℝ)
    (hε : ε ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) :
    graphTilt ε (B + ε ^ 3 * H) V (d + ε ^ 3 * dH) (ε ^ 2 • (g + ε • k)) -
        graphTilt ε B U d (ε ^ 2 • g) + ε ^ 2 * dH =
      ε ^ 3 * (H + planarDot g k / 2 + ε * planarNormSq k / 4) +
        (V - U) / (U * V) := by
  have hangular (w : ℝ × ℝ) :
      planarNormSq (ε ^ 2 • w) / (4 * ε ^ 2) = ε ^ 2 * planarNormSq w / 4 := by
    rw [planar_norm_sq_smul]
    field_simp [hε]
  have htime : (d + ε ^ 3 * dH) / ε = d / ε + ε ^ 2 * dH := by
    field_simp [hε]
  have hrecip : 1 / U - 1 / V = (V - U) / (U * V) := by
    field_simp [hU, hV]
  unfold graphTilt
  rw [hangular, hangular, htime]
  calc
    _ = ε ^ 3 * (H + planarDot g k / 2 + ε * planarNormSq k / 4) +
        (1 / U - 1 / V) := by
      have hgk :
          planarNormSq (g + ε • k) =
            (g.1 + ε * k.1) ^ 2 + (g.2 + ε * k.2) ^ 2 := rfl
      rw [hgk]
      simp only [planarDot, planarNormSq]
      ring
    _ = _ := by rw [hrecip]

/-- A bound for the radial derivative along the segment controls the velocity
difference from an actual cubic displacement of the graph. -/
theorem abs_inward_trace_cubic_shift_le {ε B H M : ℝ} {R : ℝ → ℝ}
    (hε : 0 < ε) (hR : Differentiable ℝ R)
    (hM : ∀ r ∈ Set.uIcc B (B + ε ^ 3 * H), |deriv R r| ≤ M) :
    |R (B + ε ^ 3 * H) - R B| ≤ ε ^ 3 * (M * |H|) := by
  have hle := (convex_uIcc B (B + ε ^ 3 * H)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hR x)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM x hx)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_mul,
    abs_of_pos (pow_pos hε 3)] at hle
  exact hle.trans_eq (by ring)

/-- Translating a phase at fixed spatial position multiplies each coefficient
by a unit character. The temporal inverse commutes with that multiplier. -/
theorem lattice_temporal_primitive_translate (P d : ℕ) (φ : ℝ × ℝ)
    (f : WaveLattice → ℂ) :
    latticeTemporalPrimitive P (fun q ↦ f q * latticeChar d φ 0 q) =
      fun q ↦ latticeTemporalPrimitive P f q * latticeChar d φ 0 q := by
  funext q
  simp only [latticeTemporalPrimitive, div_eq_mul_inv]
  ring

/-- The Fourier reconstruction of a translated temporal primitive is the
translation of its reconstruction. The shift can be chosen separately at
every slow point. -/
theorem lattice_reconstruct_temporal_primitive_translate (P d : ℕ)
    (φ θ : ℝ × ℝ) (x : ℝ) (f : WaveLattice → ℂ) :
    latticeReconstruct d
        (latticeTemporalPrimitive P (fun q ↦ f q * latticeChar d φ 0 q)) θ x =
      latticeReconstruct d (latticeTemporalPrimitive P f) (θ + φ) x := by
  rw [lattice_temporal_primitive_translate]
  unfold latticeReconstruct latticeSeries
  apply tsum_congr
  intro q
  rw [mul_assoc]
  congr 1
  simp only [latticeChar, Prod.fst_add, Prod.snd_add, mul_zero, sub_zero,
    ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  apply congrArg Complex.exp
  apply congrArg (fun z : ℂ ↦ z * Complex.I)
  apply congrArg Complex.ofReal
  ring

/-- The temporal inverse of a centered source loses one lattice weight.
This pointwise jet estimate applies on any slow region. -/
theorem inward_corrector_jet_bound {a : ℝ} (f : SlowProfile a) (P n k : ℕ)
    (z : profileDomain a) :
    (SlowProfile.fastTemporalInverse P (f - SlowProfile.angularMean f)).jetSeminorm n k z ≤
      (P : ℝ) * f.jetSeminorm n (k + 1) z :=
  SlowProfile.jetSeminorm_fastTemporalInverse_sub_angularMean_le P f n k z

/-- The actual graph trace retains an order-two remainder after the quadratic
displacement from one. This is a consequence of the endpoint trace and
the radial derivative bound throughout the intervening segment. -/
theorem abs_inward_quadratic_trace_remainder_le {ε A q K M : ℝ} {R : ℝ → ℝ}
    (hε : 0 < ε) (hR : Differentiable ℝ R)
    (htrace : |R 1 - (1 + ε * q)| ≤ K * ε ^ 2)
    (hderiv : ∀ r ∈ Set.uIcc 1 (1 + ε ^ 2 * A), |deriv R r| ≤ M) :
    |(R (1 + ε ^ 2 * A) - (1 + ε * q)) / ε ^ 2| ≤ K + M * |A| := by
  have hshift := (convex_uIcc (1 : ℝ) (1 + ε ^ 2 * A)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hR x)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hderiv x hx)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (sq_nonneg ε)] at hshift
  rw [abs_div, abs_of_nonneg (sq_nonneg ε)]
  apply (div_le_iff₀ (pow_pos hε 2)).2
  calc
    _ = |(R (1 + ε ^ 2 * A) - R 1) + (R 1 - (1 + ε * q))| := by congr 1; ring
    _ ≤ |R (1 + ε ^ 2 * A) - R 1| + |R 1 - (1 + ε * q)| := abs_add_le _ _
    _ ≤ _ := (add_le_add hshift htrace).trans_eq (by ring)

/-- The cubic graph shift has a cubic tilt error after removing its temporal
derivative. Both reciprocal denominators are evaluated on their respective
graphs with the same inward velocity. -/
theorem abs_inward_graph_tilt_shift_error_le {ε B d H dH M : ℝ}
    (g k : ℝ × ℝ) {R : ℝ → ℝ}
    (hε : 0 < ε) (hR : Differentiable ℝ R)
    (hM : ∀ r ∈ Set.uIcc B (B + ε ^ 3 * H), |deriv R r| ≤ M)
    (hU : 1 / 2 ≤ R B) (hV : 1 / 2 ≤ R (B + ε ^ 3 * H)) :
    |graphTilt ε (B + ε ^ 3 * H) (R (B + ε ^ 3 * H))
        (d + ε ^ 3 * dH) (ε ^ 2 • (g + ε • k)) -
      graphTilt ε B (R B) d (ε ^ 2 • g) + ε ^ 2 * dH| ≤
      ε ^ 3 * (|H + planarDot g k / 2 + ε * planarNormSq k / 4| + 4 * (M * |H|)) := by
  have hUpos : 0 < R B := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hU
  have hVpos : 0 < R (B + ε ^ 3 * H) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hV
  have hprod : (1 / 4 : ℝ) ≤ R B * R (B + ε ^ 3 * H) := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hU hV (by norm_num) hUpos.le
  have hshift := abs_inward_trace_cubic_shift_le hε hR hM
  rw [inward_graph_tilt_shift_eq H dH g k hε.ne' hUpos.ne' hVpos.ne']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (pow_pos hε 3), abs_div,
    abs_of_pos (mul_pos hUpos hVpos)]
  have hquot :
      |R (B + ε ^ 3 * H) - R B| / (R B * R (B + ε ^ 3 * H)) ≤
        4 * (ε ^ 3 * (M * |H|)) := by
    calc
      _ ≤ |R (B + ε ^ 3 * H) - R B| / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hprod
      _ ≤ (ε ^ 3 * (M * |H|)) / (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_right hshift (by norm_num)
      _ = _ := by ring
  exact (add_le_add le_rfl hquot).trans_eq (by ring)

/-- The normalized temporal inverse of a rapid real source, viewed as a real
function of the lifted torus angles. -/
@[expose] noncomputable def inwardTemporalCorrector (P d : ℕ)
    (f : ProfilePoint → WaveLattice → ℂ) (z : ProfilePoint) (θ : ℝ × ℝ) : ℝ :=
  (layerFastInverse P d f z θ 0).re

/-- The real angular mean agrees with the complex mean after real embedding. -/
theorem angular_mean_complex_ofReal (f : ℝ × ℝ → ℝ) :
    angularMeanComplex (fun θ ↦ (f θ : ℂ)) = (angularMean f : ℂ) := by
  unfold angularMeanComplex angularMean
  simp_rw [intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_pow]

/-- A conjugate-symmetric source gives a real primitive with zero mean. Along
the temporal flow its derivative recovers the centered source. -/
theorem inward_temporal_corrector_spec {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f)
    {P : ℕ} (hP : 0 < P) (d : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (hsym : LatticeConjSymmetric (f z)) :
    (∀ θ, (inwardTemporalCorrector P d f z θ : ℂ) = layerFastInverse P d f z θ 0) ∧
    angularMean (inwardTemporalCorrector P d f z) = 0 ∧
    ∀ θ, HasDerivAt (fun t : ℝ ↦ inwardTemporalCorrector P d f z
      (θ + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))))
      ((latticeReconstruct d (f z) θ 0 -
        angularMeanComplex (fun α ↦ latticeReconstruct d (f z) α 0)).re) 0 := by
  have hreal (θ : ℝ × ℝ) : (inwardTemporalCorrector P d f z θ : ℂ) =
      layerFastInverse P d f z θ 0 := by
    apply Complex.ext
    · simp only [inwardTemporalCorrector, Complex.ofReal_re]
    · rw [Complex.ofReal_im, im_layer_fast_inverse_eq_zero P d hsym θ 0]
  refine ⟨hreal, ?_, fun θ ↦ ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← angular_mean_complex_ofReal]
    simp_rw [hreal]
    exact angular_mean_layer_fast_inverse hf P d hz 0
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_layer_fast_inverse hf hP d hz θ 0)

/-- On a prescribed exterior, subtracting an angularly constant background
before estimating the source suffices for estimates of every power in the
same exterior for the primitive. -/
theorem inward_corrector_exterior_jet_bound {ι : Type*} {a ε : ι → ℝ}
    (E : ∀ i, Set (profileDomain (a i))) (f b : ∀ i, SlowProfile (a i))
    (hb : ∀ i, SlowProfile.angularMean (b i) = b i) (P : ℕ)
    (h : ∀ n k A : ℕ, ∃ C ≥ 0, ∀ i, ∀ z ∈ E i,
      (f i - b i).jetSeminorm n k z ≤ C * ε i ^ A) :
    ∀ n k A : ℕ, ∃ C ≥ 0, ∀ i, ∀ z ∈ E i,
      (SlowProfile.fastTemporalInverse P (f i - SlowProfile.angularMean (f i))).jetSeminorm
        n k z ≤ C * ε i ^ A := by
  intro n k A
  obtain ⟨C, hC, hbound⟩ := h n (k + 1) A
  refine ⟨(P : ℝ) * C, mul_nonneg (Nat.cast_nonneg P) hC, fun i z hz ↦ ?_⟩
  have hzero : SlowProfile.fastTemporalInverse P (b i) = 0 := by
    rw [← SlowProfile.fastTemporalInverse_sub_angularMean, hb, sub_self, map_zero]
  have heq : SlowProfile.fastTemporalInverse P (f i - b i) =
      SlowProfile.fastTemporalInverse P (f i) := by rw [map_sub, hzero, sub_zero]
  rw [SlowProfile.fastTemporalInverse_sub_angularMean, ← heq]
  exact (SlowProfile.jetSeminorm_fastTemporalInverse_le P (f i - b i) n k z).trans
    ((mul_le_mul_of_nonneg_left (hbound i z hz) (Nat.cast_nonneg P)).trans_eq (by ring))

/-- Smooth postcomposition on a common compact range preserves bounds for
every fixed order of the profile jets. -/
private theorem exists_uniform_comp_jet_bound {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} (hK : IsCompact K) {G : F → ℝ} {F₀ : ι → E → F}
    (hG : ∀ p ∈ K, ContDiffAt ℝ ∞ G p)
    (hF : ∀ i, ContDiff ℝ ∞ (F₀ i)) (hmem : ∀ i x, F₀ i x ∈ K)
    (hbound : ∀ n : ℕ, ∃ C ≥ 0, ∀ i x, ‖iteratedFDeriv ℝ n (F₀ i) x‖ ≤ C)
    (n : ℕ) : ∃ C ≥ 0, ∀ i x, ‖iteratedFDeriv ℝ n (G ∘ F₀ i) x‖ ≤ C := by
  have houter (j : ℕ) :
      ∃ C ≥ 0, ∀ p ∈ K, ‖iteratedFDeriv ℝ j G p‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j G) K :=
      fun p hp ↦ ((hG p hp).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max C 0, le_max_right _ _, fun p hp ↦ (hC p hp).trans (le_max_left _ _)⟩
  choose U hU hUbound using houter
  choose V hV hVbound using hbound
  refine ⟨∑ c : OrderedFinpartition n, U c.length * ∏ j : Fin c.length, V (c.partSize j),
    Finset.sum_nonneg (fun c _ ↦ mul_nonneg (hU _) (Finset.prod_nonneg fun j _ ↦ hV _)),
    fun i x ↦ ?_⟩
  have hx := norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
    (n := n) (((hG _ (hmem i x)).of_le (by simp)).contDiffWithinAt (s := univ))
    (((hF i).contDiffAt.of_le (by simp)).contDiffWithinAt (s := univ))
    uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ x) (mapsTo_univ (F₀ i) univ)
  simp only [iteratedFDerivWithin_univ] at hx
  exact hx.trans (Finset.sum_le_sum fun c _ ↦
    mul_le_mul (hUbound _ _ (hmem i x))
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hVbound _ i x))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hU _))

/-- Uniform jets of the normalized actual tilt from jets of the quadratic
height, incident wave, normalized velocity remainder and angular slope.
The reciprocal is kept exact at every epsilon. -/
theorem exists_uniform_inward_graph_tilt_jets {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ι → ℝ)
    (A q u : ι → E → ℝ) (g : ι → E → ℝ × ℝ)
    (hε : ∀ i, ε i ≠ 0)
    (hpos : ∀ i x, 1 / 2 ≤ 1 + ε i * q i x + ε i ^ 2 * u i x)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (fun x ↦ (ε i, A i x, q i x, u i x, g i x)))
    (hjets : ∀ n : ℕ, ∃ C ≥ 0, ∀ i x,
      ‖iteratedFDeriv ℝ n (fun z ↦ (ε i, A i z, q i z, u i z, g i z)) x‖ ≤ C)
    (n : ℕ) : ∃ C ≥ 0, ∀ i x,
      ‖iteratedFDeriv ℝ n (fun z ↦
        graphTilt (ε i) (1 + ε i ^ 2 * A i z) (1 + ε i * q i z + ε i ^ 2 * u i z)
          (ε i ^ 2 * q i z) (ε i ^ 2 • g i z) / ε i ^ 2) x‖ ≤ C := by
  let F i (x : E) := (ε i, A i x, q i x, u i x, g i x)
  let denom (p : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
    1 + p.1 * p.2.2.1 + p.1 ^ 2 * p.2.2.2.1
  let G (p : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
    p.2.1 + (p.2.2.2.1 - p.2.2.1 * (p.2.2.1 + p.1 * p.2.2.2.1)) / denom p +
      planarNormSq p.2.2.2.2 / 4
  obtain ⟨B, _, hB⟩ := hjets 0
  let K := Metric.closedBall (0 : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) B ∩
    {p | 1 / 2 ≤ denom p}
  have hd : ContDiff ℝ ∞ denom := by unfold denom; fun_prop
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hd.continuous)
  have hm (i : ι) (x : E) : F i x ∈ K := by
    refine ⟨?_, hpos i x⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [norm_iteratedFDeriv_zero] using hB i x
  have hG (p) (hp : p ∈ K) : ContDiffAt ℝ ∞ G p := by
    have hdenom : denom p ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hp.2).ne'
    dsimp only [G, planarNormSq]
    exact (contDiffAt_snd.fst.add ((by fun_prop : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ) ↦
        p.2.2.2.1 - p.2.2.1 * (p.2.2.1 + p.1 * p.2.2.2.1)) p).div hd.contDiffAt hdenom)).add
      (by fun_prop)
  obtain ⟨C, hC, hcomp⟩ := exists_uniform_comp_jet_bound hK hG hsmooth hm hjets n
  refine ⟨C, hC, fun i x ↦ ?_⟩
  have heq : (fun z ↦ graphTilt (ε i) (1 + ε i ^ 2 * A i z)
      (1 + ε i * q i z + ε i ^ 2 * u i z) (ε i ^ 2 * q i z) (ε i ^ 2 • g i z) / ε i ^ 2) =
      G ∘ F i := by
    funext z
    have hU := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos i z)).ne'
    simpa only [G, F, denom, Function.comp_apply, add_zero] using
      inward_graph_tilt_div_sq_eq (Q := A i z) (c := 0) (g i z) (hε i) hU
  rw [heq]
  exact hcomp i x

/-- The normalized change in the radial trace is a fixed-interval average
of the radial derivative on the segment joining the two graph radii. -/
theorem inward_trace_sub_div_eq_integral {b δ A : ℝ} {R : ℝ → ℝ}
    (hδ : δ ≠ 0) (hR : ContDiff ℝ ∞ R) :
    (R (b + δ * A) - R b) / δ =
      ∫ t in (0 : ℝ)..1, A * deriv R (b + t * (δ * A)) := by
  let path (t : ℝ) := b + t * (δ * A)
  have hp (t : ℝ) : HasDerivAt path (δ * A) t := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (δ * A)).const_add b
  have hd (t : ℝ) : HasDerivAt (R ∘ path)
      (deriv R (path t) * (δ * A)) t :=
    ((hR.differentiable (by simp) (path t)).hasDerivAt.comp t (hp t))
  have hg : Continuous (fun t ↦ deriv R (path t) * (δ * A)) :=
    ((hR.continuous_deriv (by simp)).comp
      (by unfold path; fun_prop)).mul continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (hg.intervalIntegrable 0 1)
  change (∫ t in (0 : ℝ)..1, deriv R (b + t * (δ * A)) * (δ * A)) =
    R (b + 1 * (δ * A)) - R (b + 0 * (δ * A)) at hi
  simp only [one_mul, zero_mul, add_zero] at hi
  apply (div_eq_iff hδ).2
  rw [← hi, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- A quadratic graph displacement allows the endpoint trace remainder and
the averaged radial contribution to be differentiated at the same scale.
This estimate uses only the jets of the endpoint remainder and of the
rescaled segment integrand. -/
theorem norm_iteratedFDeriv_inward_trace_remainder_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε K M : ℝ} (hε : ε ≠ 0) (A q : E → ℝ) (R : ℝ × E → ℝ)
    (hR : ContDiff ℝ ∞ R)
    (hA : ContDiff ℝ ∞ A) (hq : ContDiff ℝ ∞ q) (n : ℕ) (x : E)
    (hK : ‖iteratedFDeriv ℝ n (fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2) x‖ ≤ K)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun z ↦ A z *
      deriv (fun r ↦ R (r, z)) (1 + t * (ε ^ 2 * A z))) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n
      (fun z ↦ (R (1 + ε ^ 2 * A z, z) - (1 + ε * q z)) / ε ^ 2) x‖ ≤ K + M := by
  let F (z : E) (t : ℝ) := A z * deriv (fun r ↦ R (r, z)) (1 + t * (ε ^ 2 * A z))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hd (x : ℝ × E) : deriv (fun r ↦ R (r, x.2)) x.1 =
        inwardTraceDirectional (1, 0) R x := by
      have hl : HasDerivAt (fun r : ℝ ↦ (r, x.2)) ((1 : ℝ), (0 : E)) x.1 :=
        (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
      exact (((hR.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.1 hl)).deriv
    have hs : ContDiff ℝ ∞ (inwardTraceDirectional (1, 0) R) :=
      contDiff_inwardTraceDirectional hR (1, 0)
    change ContDiff ℝ ∞ (fun p : E × ℝ ↦ A p.1 *
      deriv (fun r ↦ R (r, p.1)) (1 + p.2 * (ε ^ 2 * A p.1)))
    simp_rw [hd (_, _)]
    fun_prop
  have hsplit : (fun z ↦ (R (1 + ε ^ 2 * A z, z) - (1 + ε * q z)) / ε ^ 2) =
      fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2 + ∫ t in (0 : ℝ)..1, F z t := by
    funext z
    have hr : ContDiff ℝ ∞ (fun r : ℝ ↦ R (r, z)) :=
      hR.comp (contDiff_id.prodMk contDiff_const)
    rw [← inward_trace_sub_div_eq_integral (pow_ne_zero 2 hε) hr]
    ring
  have hI : ContDiffOn ℝ ∞ (Function.uncurry F) ((univ : Set E) ×ˢ Icc (0 : ℝ) 1) :=
    hF.contDiffOn
  have hIntegral := contDiffOn_unit_intervalIntegral convex_univ uniqueDiffOn_univ hI
  rw [contDiffOn_univ] at hIntegral
  have hEndpoint : ContDiff ℝ ∞
      (fun z ↦ (R (1, z) - (1 + ε * q z)) / ε ^ 2) := by fun_prop
  have hdiff := iteratedFDerivWithin_unit_intervalIntegral convex_univ uniqueDiffOn_univ
    hI n (mem_univ x)
  simp only [iteratedFDerivWithin_univ] at hdiff
  rw [hsplit, fun_iteratedFDeriv_add (hEndpoint.of_le (by simp))
    (hIntegral.of_le (by simp))]
  dsimp only
  rw [hdiff]
  apply (norm_add_le _ _).trans (add_le_add hK _)
  have hnorm : ‖∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ n (fun z ↦ F z t) x‖ ≤
      M * |(1 : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact hM t (Ioc_subset_Icc_self ht)
  simpa only [sub_zero, abs_one, mul_one] using hnorm

/-- The two angular derivatives on an inward chart, at fixed original time
angle. The first coordinate of a profile point is the slow spatial position. -/
@[expose] noncomputable def inwardTiltAngular (ε : ℝ) (P Λ : ℕ)
    (B : InwardTraceParameters → ℝ) (p : InwardTraceParameters) : ℝ × ℝ :=
  (inwardTraceDirectional ((ε, 0), ((Λ : ℝ) / P, 0)) B p,
    inwardTraceDirectional ((0, ε), (0, (Λ : ℝ) / P)) B p)

/-- The flat chart tilt with the actual velocity traced on its graph. -/
@[expose] noncomputable def inwardTiltOnGraph (ε : ℝ) (P Λ : ℕ)
    (R : ℝ × InwardTraceParameters → ℝ) (B : InwardTraceParameters → ℝ)
    (p : InwardTraceParameters) : ℝ :=
  graphTilt ε (B p) (R (B p, p))
    (inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) B p)
    (inwardTiltAngular ε P Λ B p)

private theorem inward_directional_graph_polynomial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q H : E → ℝ} {p v : E}
    (hQ : DifferentiableAt ℝ Q p) (hH : DifferentiableAt ℝ H p) (ε c : ℝ) :
    inwardTraceDirectional v (fun z ↦ 1 + ε ^ 2 * (Q z + c) + ε ^ 3 * H z) p =
      ε ^ 2 * inwardTraceDirectional v Q p + ε ^ 3 * inwardTraceDirectional v H p := by
  have h := (((hQ.hasFDerivAt.add_const c).const_mul (ε ^ 2)).const_add 1).fun_add
    (hH.hasFDerivAt.const_mul (ε ^ 3))
  unfold inwardTraceDirectional
  rw [h.fderiv]
  rfl

private theorem inward_directional_quadratic_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → ℝ} {p v : E}
    (hQ : DifferentiableAt ℝ Q p) (ε c : ℝ) :
    inwardTraceDirectional v (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p =
      ε ^ 2 * inwardTraceDirectional v Q p := by
  have hzero : inwardTraceDirectional v (fun _ : E ↦ (0 : ℝ)) p = 0 := by
    rw [inwardTraceDirectional, fderiv_const_apply]
    rfl
  simpa only [hzero, mul_zero, add_zero] using
    (inward_directional_graph_polynomial (v := v) hQ
      (differentiableAt_const (c := (0 : ℝ))) ε c)

/-- The cubic perturbation formula on the actual chart graph, with the time
and angular derivatives computed from the shifted height. -/
theorem abs_inward_tilt_on_graph_cubic_shift_le {ε c M : ℝ} {P Λ : ℕ}
    {Q H : InwardTraceParameters → ℝ} {R : ℝ × InwardTraceParameters → ℝ}
    (p : InwardTraceParameters) (hε : 0 < ε)
    (hQ : DifferentiableAt ℝ Q p) (hH : DifferentiableAt ℝ H p)
    (hR : Differentiable ℝ (fun r ↦ R (r, p)))
    (hM : ∀ r ∈ uIcc (1 + ε ^ 2 * (Q p + c))
      (1 + ε ^ 2 * (Q p + c) + ε ^ 3 * H p), |deriv (fun t ↦ R (t, p)) r| ≤ M)
    (hU : 1 / 2 ≤ R (1 + ε ^ 2 * (Q p + c), p))
    (hV : 1 / 2 ≤ R (1 + ε ^ 2 * (Q p + c) + ε ^ 3 * H p, p)) :
    |inwardTiltOnGraph ε P Λ R (fun z ↦ 1 + ε ^ 2 * (Q z + c) + ε ^ 3 * H z) p -
      inwardTiltOnGraph ε P Λ R (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p +
      ε ^ 2 * inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) H p| ≤
      ε ^ 3 * (|H p + planarDot (inwardTiltAngular ε P Λ Q p) (inwardTiltAngular ε P Λ H p) / 2 +
        ε * planarNormSq (inwardTiltAngular ε P Λ H p) / 4| + 4 * (M * |H p|)) := by
  have ht v : inwardTraceDirectional v (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p =
      ε ^ 2 * inwardTraceDirectional v Q p := by
    exact inward_directional_quadratic_graph hQ ε c
  unfold inwardTiltOnGraph
  rw [inward_directional_graph_polynomial hQ hH, ht]
  have hangular :
      inwardTiltAngular ε P Λ (fun z ↦ 1 + ε ^ 2 * (Q z + c) + ε ^ 3 * H z) p =
        ε ^ 2 • (inwardTiltAngular ε P Λ Q p + ε • inwardTiltAngular ε P Λ H p) := by
    unfold inwardTiltAngular
    rw [inward_directional_graph_polynomial hQ hH, inward_directional_graph_polynomial hQ hH]
    apply Prod.ext
    · change _ = ε ^ 2 * (_ + ε * _)
      ring
    · change _ = ε ^ 2 * (_ + ε * _)
      ring
  have hbase : inwardTiltAngular ε P Λ (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p =
      ε ^ 2 • inwardTiltAngular ε P Λ Q p := by
    unfold inwardTiltAngular
    rw [ht, ht]
    rfl
  rw [hangular, hbase]
  exact abs_inward_graph_tilt_shift_error_le _ _ hε hR hM hU hV


/-- On the uncorrected chart graph the first temporal term cancels exactly.
The remainder is computed from the actual shifted inward velocity. -/
theorem inward_tilt_on_quadratic_graph_div_sq_eq {ε c : ℝ} {P Λ : ℕ}
    {Q : InwardTraceParameters → ℝ} (R : ℝ × InwardTraceParameters → ℝ)
    (p : InwardTraceParameters) (hε : ε ≠ 0) (hQ : DifferentiableAt ℝ Q p)
    (hU : R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) :
    let q := inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) Q p
    let U := R (1 + ε ^ 2 * (Q p + c), p)
    let u := (U - (1 + ε * q)) / ε ^ 2
    inwardTiltOnGraph ε P Λ R (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p / ε ^ 2 =
      Q p + c + (u - q * (q + ε * u)) / U +
        planarNormSq (inwardTiltAngular ε P Λ Q p) / 4 := by
  intro q U u
  have ht v : inwardTraceDirectional v (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p =
      ε ^ 2 * inwardTraceDirectional v Q p := by
    exact inward_directional_quadratic_graph hQ ε c
  have hbase : inwardTiltAngular ε P Λ (fun z ↦ 1 + ε ^ 2 * (Q z + c)) p =
      ε ^ 2 • inwardTiltAngular ε P Λ Q p := by
    unfold inwardTiltAngular
    rw [ht, ht]
    rfl
  have hremainder : 1 + ε * q + ε ^ 2 * u = U := by
    dsimp only [u]
    field_simp [hε]
    ring
  unfold inwardTiltOnGraph
  rw [ht, hbase]
  simpa only [hremainder] using
    inward_graph_tilt_div_sq_eq (Q := Q p) (c := c) (q := q) (u := u)
      (inwardTiltAngular ε P Λ Q p) hε (hremainder ▸ hU)

end NLW
