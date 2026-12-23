module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.GraphJoinActualProbes

import all NLW.Scalar.LevelPhysicalCutoff
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.GraphAdjointSlabEnergy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Actual band tests on the graph-join failure sequence

The tests are evaluated on the extracted subsequence, in physical radian
coordinates. Time localization is kept separate from the logarithmic top cutoff;
`exists_bandSlabCutoff` makes its derivative pairing identically zero.

`eventually_bandActualBalance` gives the `hbal` row for a fixed readout and band
index. Use the carrier readout and the two comparison readouts for each smooth
test. The rows have the sign of the differentiated signed current; negate all
five together if the ray transport is written as free minus slow.

The finite-scale inputs of the balance are:

* smooth metric and drift, symmetry, compact spatial exterior, ellipticity,
  continuous potentials, and the Schwartz decomposition of the metric;
  these are realized-coefficient inputs from `GraphJoinSignedExtraction`
  and the physical metric construction;
* the drift, material-rate, root, reciprocal and root-time amplitude orders,
  the root/time-root and on-slab root/drift/rapid growth bounds, and drift
  measurability; these belong to `GraphJoinSignedComposition`,
  `GraphJoinSignedMaterialRate` and `GraphJoinSignedMixedRows`;
* measurable square-integrable signed modes and lower rows, as in
  `GraphJoinSignedMixedSynthesis` and `GraphJoinSignedMixedForcing`;
* the differentiable test quantization with its support, measurability,
  envelope and symmetry; and the spatial slice and midpoint integrabilities
  of the four summands in the time derivative, used for linearity.
  `contDiff_localizedBandTest`, `hasCompactSupport_localizedBandTest`,
  `exists_bandTest_quantization_jet` and `exists_bandTest_quantization`
  supply the test quantization on a containing slab under the stated band
  geometry and smoothness. The summand integrabilities remain explicit.

The limit hypotheses of `LogFaceBandSum` that are not proved here are:

* `hV`: for each smooth test and fixed `J`, the comparison principal pairing
  tends to `v f J`; `hv`: as `J → ∞` these limits converge to the transport
  integral of the band-rescaled measure. These require the band readout and
  the identification of the rescaled diagonal and current measures.
* `htrans`: the material edge pairing tends to zero for fixed `J`. The
  narrow energy and the identification with the operator in
  `LogBandNarrowTransition` are needed.
* `htop`: the actual top pairing is eventually bounded by `D f / N m`,
  uniform in `J`. `LogFaceTopRemainder` estimates the matrix operator
  pairing; the pairing identification and uniform hypotheses remain.
* `hrepl`, `hc`, `hr`: for fixed `J`, the coefficient replacement defect
  plus rapid row is bounded in absolute value by `c f J + r f J m`,
  with `c f J → 0` as `J → ∞` and `r f J m → 0` as `m → ∞`.
* `hrem`: the drift and root product defects and lower-row defect tend to
  zero for fixed `J`, with the slab derivative removed by localization.

`hN` is proved here as `tendsto_bandLog`. No transport identity for the limit
measure is assumed in proving the finite-scale balance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff FourierTransform Topology SchwartzMap

namespace NLW
namespace GraphJoinFailureSequence

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Slice" => ℝ → Space → Space → ℂ
local notation "Jb" => japaneseBracket

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The local semiclassical scale on the extracted sequence. -/
@[expose] def bandScale (m : ℕ) (t : ℝ) : ℝ := carrierScale (S.k (S.σ m)) δ t

/-- The normalized logarithm at the reference time zero. -/
@[expose] def bandLog (α : ℝ) (m : ℕ) : ℝ := Real.log (1 / S.k (S.σ m)) / α

theorem tendsto_bandLog {α : ℝ} (hα : 0 < α) : Tendsto (S.bandLog α) atTop atTop := by
  have hk : Tendsto (S.k ∘ S.σ) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.tendsto_k.comp S.strictMono.tendsto_atTop,
      .of_forall fun m ↦ S.k_pos (S.σ m)⟩
  change Tendsto (fun m ↦ Real.log (1 / S.k (S.σ m)) / α) atTop atTop
  simpa only [one_div, Real.log_inv, Function.comp_apply] using
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hk)).atTop_div_const hα

/-- The actual metric in the matrix convention used by the narrow window. -/
@[expose] def bandMetric (m : ℕ) (t : ℝ) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ S.metric (S.σ m) i j (t, y)

/-- The slow phase, with the two unused compactification slots held fixed. -/
@[expose] def bandPhase (m : ℕ) (t : ℝ) : WeylPhaseAmbient × (ℝ × ℝ) :=
  (graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ m)) t, (0, 0))

/-- The physical band-center variable, at fixed radian covector. -/
@[expose] def bandFrequency (m : ℕ) (t : ℝ) (y ξ : Space) : ℝ :=
  narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) y
    (WithLp.ofLp (S.bandScale m t • ξ))

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (J : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

/-- The scalar `φ_m` of (8.33), before time localization and Fourier synthesis. -/
@[expose] def bandTest (t : ℝ) (y ξ : Space) : ℝ :=
  logBandSymbol hn hα J graphJoinBandStep graphJoinBandTopCutoff w (S.bandScale m t)
    (S.bandFrequency m t y ξ) y (S.bandScale m t • ξ) (graphJoinCarrierProbe Q (S.bandPhase m t))

theorem bandTest_smul_current (t : ℝ) (y ξ : Space) :
    S.bandTest hn hα J w Q m t y ξ • hillCurrentMatrix =
      graphJoinActualBandSymbol hn hα J graphJoinBandStep graphJoinBandTopCutoff
        w Q (S.bandPhase m t) (S.bandMetric m t) (S.bandScale m t) y (S.bandScale m t • ξ) := rfl

/-- Freeze the active prefix at half the slice scale when taking a derivative. -/
@[expose] def bandPrefix (t : ℝ) : Finset ℕ :=
  scaledNarrowWindowActive n hn hα J (S.bandScale m t / 2)

/-- The coefficient of the Hill current contributed by differentiating only `φ`. -/
@[expose] def bandTop (t : ℝ) (y ξ : Space) : ℝ :=
  let H := S.bandScale m t
  let N := Real.log (1 / H) / α
  ∑ j ∈ S.bandPrefix hn hα J m t,
    deriv graphJoinBandTopCutoff (n j / N) * (-(n j * (δ / α)) / N ^ 2) *
      (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ) *
        graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (H • ξ)))

/-- Edge derivative along any prescribed rate of change of the band frequency.
The time derivative uses the partial rate, whereas the transport row uses the
material rate after the drift bracket is included. -/
@[expose] def bandEdge (r : ℝ) (t : ℝ) (y ξ : Space) : ℝ :=
  let H := S.bandScale m t
  let k := S.bandFrequency m t y ξ
  let d (j : ℕ) := deriv graphJoinBandStep ((k - n j) / w j) * (k * r / w j)
  ∑ j ∈ S.bandPrefix hn hα J m t, graphJoinBandTopCutoff (n j / (Real.log (1 / H) / α)) *
    ((d j - d (j + 1)) * graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (H • ξ)))

/-- Differentiate the sampled carrier function with the weight of each band held fixed. -/
@[expose] def bandReadoutTime (v : WeylPhaseAmbient × (ℝ × ℝ)) (t : ℝ) (y ξ : Space) : ℝ :=
  let H := S.bandScale m t
  let N := Real.log (1 / H) / α
  let G := fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
    graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)
  ∑ j ∈ S.bandPrefix hn hα J m t, graphJoinBandTopCutoff (n j / N) *
    (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ) *
      fderiv ℝ G ((S.bandPhase m t, y), (n j)⁻¹ • (H • ξ))
        ((v, 0), (n j)⁻¹ • ((-δ * H) • ξ)))

/-- (8.33) and (8.35): at fixed radian covector the derivative of the scalar `φ_m` of (8.33) has
separate top, edge and readout rows. -/
theorem hasDerivAt_bandTest (hQ : ContDiff ℝ ∞ Q) {t : ℝ} (y ξ : Space)
    {v : WeylPhaseAmbient × (ℝ × ℝ)} {r : ℝ} (hhi : S.bandScale m t < 1)
    (hv : HasDerivAt (S.bandPhase m) v t)
    (hk : HasDerivAt (fun u ↦ S.bandFrequency m u y ξ) (S.bandFrequency m t y ξ * r) t) :
    HasDerivAt (fun u ↦ S.bandTest hn hα J w Q m u y ξ)
      (S.bandTop hn hα J w Q m t y ξ +
        S.bandEdge hn hα J w Q m r t y ξ +
        S.bandReadoutTime hn hα J w Q m v t y ξ) t := by
  let H := S.bandScale m t
  have hH : 0 < H := mul_pos (S.k_pos (S.σ m)) (Real.exp_pos _)
  let G := fun p : ((WeylPhaseAmbient × (ℝ × ℝ)) × Space) × Space ↦
    graphJoinCarrierProbe Q p.1.1 (p.1.2, p.2)
  have hG : ContDiff ℝ ∞ G := hQ.comp
    ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))
  have hcut : ∀ u, narrowWindowB ≤ u → graphJoinBandTopCutoff u = 0 := fun u hu ↦
    graph_join_log_band_cutoff_spec.2.2.2.2.2.1 u
      ((by norm_num [narrowWindowB] : narrowWindowB / 5 ≤ narrowWindowB).trans hu)
  have hdH : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t :=
    hasDerivAt_carrierScale (S.k (S.σ m)) δ t
  have h := hasDerivAt_logBandSymbol hn hα J (w := w) (H := S.bandScale m) (t := t) (Hmin := H / 2)
    (half_pos hH) (half_lt_self hH) hhi hdH hk
    (hv.prodMk (hasDerivAt_const t y)) (hdH.smul_const ξ)
    (hQ := hG.differentiable (by simp))
    (graph_join_band_step_spec.1.differentiable (by simp))
    (graph_join_log_band_cutoff_spec.1.differentiable (by simp)) hcut
  refine h.congr_deriv ?_
  simp only [bandTop, bandEdge, bandReadoutTime, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [G, mul_add]
  abel

private theorem contDiff_bandPhase : ContDiff ℝ ∞ (S.bandPhase m) := by
  unfold bandPhase graphJoinLargeRebasedPhase
  have he (r L : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ((t + S.s (S.σ m)) * r / L)) * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (((contDiff_id.add contDiff_const).mul contDiff_const).div_const L))).mul
      contDiff_const)
  exact ((he rate.1 L₁).prodMk (he rate.2 L₂)).prodMk contDiff_const

private theorem contDiff_bandFrequency (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (y ξ : Space) : ContDiff ℝ ∞ (fun t ↦ S.bandFrequency m t y ξ) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hval (t : ℝ) : S.bandFrequency m t y ξ = S.bandScale m t *
      graphMetricRoot (fun i j x ↦ S.metric (S.σ m) i j (t, x)) y ((2 * Real.pi : ℝ)⁻¹ • ξ) :=
    narrowGapFrequency_radian_eq_graphMetricRoot _ (mul_nonneg (S.k_pos _).le (Real.exp_pos _).le) y ξ
  simp_rw [hval]
  apply hH.mul
  unfold graphMetricRoot graphMetricQuadratic
  apply ContDiff.sqrt
  · exact contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hb i j).comp (contDiff_id.prodMk contDiff_const)).mul contDiff_const))
  · intro t
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (he (t, y) ((2 * Real.pi : ℝ)⁻¹ • ξ)))).ne'

private theorem bandFrequency_pos
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) : 0 < S.bandFrequency m t y ξ := by
  have hH : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  rw [bandFrequency, narrowGapFrequency_radian_eq_graphMetricRoot _ hH.le]
  exact mul_pos hH (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (he (t, y) ((2 * Real.pi : ℝ)⁻¹ • ξ)))))

local notation "amp" => fun f : Slice ↦ fun t ↦ highSignedShiftAmplitude 0 (f t)

/-- The scalar symbol localized to a time slab, before Fourier synthesis. -/
@[expose] def localizedBandTest (χ : ℝ → ℝ) : Slice :=
  fun t y ξ ↦ (χ t * S.bandTest hn hα J w Q m t y ξ : ℝ)

/-- The Fourier amplitude of the localized band current. -/
@[expose] def bandAmplitude (χ : ℝ → ℝ) : Slice := amp (S.localizedBandTest hn hα J w Q m χ)

/-- The Fourier amplitude of the differentiated logarithmic cutoff. -/
@[expose] def bandTopAmplitude (χ : ℝ → ℝ) : Slice :=
  amp (fun t y ξ ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℝ))

/-- Edge amplitude with a prescribed logarithmic rate at each phase-space point. -/
@[expose] def bandEdgeAmplitude (χ : ℝ → ℝ) (r : ℝ → Space → Space → ℝ) : Slice :=
  amp (fun t y ξ ↦ (χ t * S.bandEdge hn hα J w Q m (r t y ξ) t y ξ : ℝ))

/-- Partial logarithmic frequency derivative, as opposed to the material one. -/
@[expose] def bandPartialRate (t : ℝ) (y ξ : Space) : ℝ :=
  deriv (fun u ↦ S.bandFrequency m u y ξ) t / S.bandFrequency m t y ξ

/-- Material logarithmic frequency derivative in the transport calculation. -/
@[expose] def bandMaterialRate (t : ℝ) (y ξ : Space) : ℝ :=
  graphJoinMaterialRate (fun i j x ↦ S.metric (S.σ m) i j (t, x))
    (fun i j x ↦ graphJoinMaterialMatrix (S.metric (S.σ m)) (S.drift (S.σ m)) i j (t, x)) y ξ - δ

/-- Readout time derivative with the band weights held fixed. -/
@[expose] def bandReadoutAmplitude (χ : ℝ → ℝ) : Slice :=
  amp (fun t y ξ ↦ (χ t * S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ : ℝ))

/-- Derivative of the auxiliary time localization, not of the logarithmic cutoff. -/
@[expose] def bandSlabAmplitude (χ : ℝ → ℝ) : Slice :=
  S.bandAmplitude hn hα J w Q m (deriv χ)

/-- Exact fixed-covector derivative of the localized band symbol. -/
@[expose] def bandDerivativeAmplitude (χ : ℝ → ℝ) : Slice :=
  amp (fun t y ξ ↦ deriv (fun u ↦ S.localizedBandTest hn hα J w Q m χ u y ξ) t)

private theorem hasDerivAt_localizedBandTest (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hH : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    HasDerivAt (fun u ↦ S.localizedBandTest hn hα J w Q m χ u y ξ)
      (↑(deriv χ t * S.bandTest hn hα J w Q m t y ξ + χ t *
        (S.bandTop hn hα J w Q m t y ξ +
          S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ +
          S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ))) t := by
  by_cases ht : t ∈ tsupport χ
  · have hp := ((S.contDiff_bandPhase m).differentiable (by simp) t).hasDerivAt
    have hf := ((S.contDiff_bandFrequency m hb he y ξ).differentiable (by simp) t).hasDerivAt
    have hk : HasDerivAt (fun u ↦ S.bandFrequency m u y ξ)
        (S.bandFrequency m t y ξ * S.bandPartialRate m t y ξ) t :=
      hf.congr_deriv (by rw [bandPartialRate]; field_simp [(S.bandFrequency_pos m he t y ξ).ne'])
    have hd := S.hasDerivAt_bandTest hn hα J w Q m hQ y ξ (hH t ht) hp hk
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hχ t).hasDerivAt.mul hd)
  · have hz : χ =ᶠ[𝓝 t] 0 := (isClosed_tsupport χ).isOpen_compl.eventually_mem ht |>.mono
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
    have hd : deriv χ t = 0 := hz.deriv_eq.trans (deriv_const t 0)
    rw [hd, hz.eq_of_nhds, Pi.zero_apply, zero_mul, zero_mul, add_zero, Complex.ofReal_zero]
    apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hz] with u hu
    simp only [localizedBandTest, hu, Pi.zero_apply, zero_mul, Complex.ofReal_zero]

private theorem amplitude_add {f g : Slice}
    (hf : ∀ t ξ, Integrable (fun y ↦ f t y ξ)) (hg : ∀ t ξ, Integrable (fun y ↦ g t y ξ)) :
    amp (f + g) = amp f + amp g := by
  ext t z ξ
  simp only [highSignedShiftAmplitude, signedAtomShiftAmplitude, windowSpatialFourier, Pi.add_apply]
  split_ifs
  · simp
  · rw [← smul_add]
    congr 1
    exact fourier_add_integrable (hf t ξ) (hg t ξ) _

/-- The exact time derivative splits already at the level of signed shift amplitudes. -/
theorem bandDerivativeAmplitude_eq (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (hH : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hslab : ∀ t ξ, Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv χ) t y ξ))
    (htop : ∀ t ξ, Integrable (fun y ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℂ)))
    (hedge : ∀ t ξ, Integrable (fun y ↦ (χ t *
      S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℂ)))
    (hread : ∀ t ξ, Integrable (fun y ↦ (χ t *
      S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ : ℂ))) :
    S.bandDerivativeAmplitude hn hα J w Q m χ = S.bandSlabAmplitude hn hα J w Q m χ +
      (S.bandTopAmplitude hn hα J w Q m χ +
        (S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m) +
          S.bandReadoutAmplitude hn hα J w Q m χ)) := by
  let f₀ := S.localizedBandTest hn hα J w Q m (deriv χ)
  let f₁ : Slice := fun t y ξ ↦ (χ t * S.bandTop hn hα J w Q m t y ξ : ℝ)
  let f₂ : Slice := fun t y ξ ↦ (χ t *
    S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℝ)
  let f₃ : Slice := fun t y ξ ↦ (χ t *
    S.bandReadoutTime hn hα J w Q m (deriv (S.bandPhase m) t) t y ξ : ℝ)
  have hd : (fun t y ξ ↦ deriv (fun u ↦ S.localizedBandTest hn hα J w Q m χ u y ξ) t) =
      f₀ + (f₁ + (f₂ + f₃)) := by
    funext t y ξ
    rw [(S.hasDerivAt_localizedBandTest hn hα J w Q m hQ hχ hH hb he t y ξ).deriv]
    simp only [f₀, f₁, f₂, f₃, localizedBandTest, Pi.add_apply, mul_add,
      Complex.ofReal_add, add_assoc]
  change amp _ = amp f₀ + (amp f₁ + (amp f₂ + amp f₃))
  have h₁ : ∀ t ξ, Integrable (fun y ↦ f₁ t y ξ) := fun t ξ ↦ by
    simpa only [f₁, Complex.ofReal_mul] using htop t ξ
  have h₂ : ∀ t ξ, Integrable (fun y ↦ f₂ t y ξ) := fun t ξ ↦ by
    simpa only [f₂, Complex.ofReal_mul] using hedge t ξ
  have h₃ : ∀ t ξ, Integrable (fun y ↦ f₃ t y ξ) := fun t ξ ↦ by
    simpa only [f₃, Complex.ofReal_mul] using hread t ξ
  have h₂₃ : ∀ t ξ, Integrable (fun y ↦ (f₂ + f₃) t y ξ) := fun t ξ ↦ (h₂ t ξ).add (h₃ t ξ)
  rw [hd, amplitude_add (f := f₀) (g := f₁ + (f₂ + f₃)) hslab
    (fun t ξ ↦ (h₁ t ξ).add (h₂₃ t ξ)),
    amplitude_add (f := f₁) (g := f₂ + f₃) h₁ h₂₃, amplitude_add (f := f₂) (g := f₃) h₂ h₃]

private theorem midpoint_add_symbol {q r : Slice} {u v : FT → ℂ}
    (hq : Integrable (highPhysicalMidpointKernel id q u v) (highSignedShiftMeasure.prod MFT))
    (hr : Integrable (highPhysicalMidpointKernel id r u v) (highSignedShiftMeasure.prod MFT)) :
    graphJoinMidpointPairing highSignedShiftMeasure (q + r) u v =
      graphJoinMidpointPairing highSignedShiftMeasure q u v +
        graphJoinMidpointPairing highSignedShiftMeasure r u v := by
  rw [graphJoinMidpointPairing, graphJoinMidpointPairing, graphJoinMidpointPairing, ← integral_add hq hr]
  apply integral_congr_ae
  exact .of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul]

private theorem integrable_midpoint_add_symbol {q r : Slice} {u v : FT → ℂ}
    (hq : Integrable (highPhysicalMidpointKernel id q u v) (highSignedShiftMeasure.prod MFT))
    (hr : Integrable (highPhysicalMidpointKernel id r u v) (highSignedShiftMeasure.prod MFT)) :
    Integrable (highPhysicalMidpointKernel id (q + r) u v) (highSignedShiftMeasure.prod MFT) :=
  (hq.add hr).congr (.of_forall fun p ↦ by simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul])

/-- The signed difference pairing, on the actual extracted member. -/
@[expose] def bandPair (q : Slice) : ℝ :=
  graphJoinPhysicalPrincipalRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k (S.σ m)) δ q

/-- The signed modes of the extracted member. -/
@[expose] def bandMode (plus : Bool) : FT → ℂ :=
  graphJoinPhysicalMixedMode (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k (S.σ m)) δ plus

private theorem bandPair_add {q r : Slice}
    (hq : ∀ plus, Integrable (highPhysicalMidpointKernel id q (S.bandMode m plus) (S.bandMode m plus))
      (highSignedShiftMeasure.prod MFT))
    (hr : ∀ plus, Integrable (highPhysicalMidpointKernel id r (S.bandMode m plus) (S.bandMode m plus))
      (highSignedShiftMeasure.prod MFT)) :
    S.bandPair m (q + r) = S.bandPair m q + S.bandPair m r := by
  unfold bandPair graphJoinPhysicalPrincipalRow
  rw [show graphJoinPhysicalMixedMode (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k (S.σ m)) δ = S.bandMode m from rfl,
    midpoint_add_symbol (hq true) (hr true), midpoint_add_symbol (hq false) (hr false)]
  simp only [Complex.add_re]
  abel

/-- An unsigned pairing for the sum of the two free Hamilton brackets. -/
@[expose] def bandSumPair (q : Slice) : ℝ :=
  (graphJoinMidpointPairing highSignedShiftMeasure q (S.bandMode m true) (S.bandMode m true)).re +
    (graphJoinMidpointPairing highSignedShiftMeasure q (S.bandMode m false) (S.bandMode m false)).re

/-- The Hamilton derivative of the carrier readouts, not of the band weights.
The Hamiltonian and its derivatives here use radian covectors. -/
@[expose] def bandBracketAmplitude (χ : ℝ → ℝ) (p : ℝ → Space × Space → ℝ) : Slice :=
  amp (fun t y ξ ↦ ↑(χ t * ∑ j ∈ S.bandPrefix hn hα J m t,
    graphJoinBandTopCutoff (n j / (Real.log (1 / S.bandScale m t) / α)) *
      (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ) * ∑ i : Fin 3,
        let e := EuclideanSpace.basisFun (Fin 3) ℝ i
        let dQ := fderiv ℝ (Function.uncurry (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z)))
          (y, (n j)⁻¹ • (S.bandScale m t • ξ))
        fderiv ℝ (p t) (y, ξ) (0, e) * dQ (e, 0) -
          fderiv ℝ (p t) (y, ξ) (e, 0) * dQ (0, (n j)⁻¹ • (S.bandScale m t • e)))))

/-- Common drift Hamiltonian, in radian variables. -/
@[expose] def bandDriftHamiltonian (t : ℝ) (p : Space × Space) : ℝ :=
  ∑ i : Fin 3, S.drift (S.σ m) (t, p.1) i * p.2 i

/-- Free Hamiltonian, retaining the finite-scale bracket rather than its homogeneous limit. -/
@[expose] def bandRootHamiltonian (t : ℝ) (p : Space × Space) : ℝ :=
  graphMetricRoot (fun i j x ↦ S.metric (S.σ m) i j (t, x)) p.1 ((2 * Real.pi : ℝ)⁻¹ • p.2)

/-- Material and damping contribution kept in the principal pairing. -/
@[expose] def bandDampingAmplitude (χ : ℝ → ℝ) : Slice :=
  amp (fun t y ξ ↦ ↑(χ t * (S.bandMaterialRate m t y ξ + δ - 2 * S.cStar) *
    S.bandTest hn hα J w Q m t y ξ))

omit Q in
/-- The comparison principal row `V` uses two rescaled carrier readouts: the
limiting free Hamilton derivative on the sum of sign squares, and the limiting
slow transport plus action on their difference. Both use the original band
weights, not the fixed-test comparison used to evaluate the limit. -/
@[expose] def bandComparisonPrincipal (χ : ℝ → ℝ)
    (free slow : WeylTestAmbient → ℝ) : ℝ :=
  S.bandPair m (S.bandAmplitude hn hα J w slow m χ) -
    S.bandSumPair m (S.bandAmplitude hn hα J w free m χ)

/-- The actual principal pairing, before homogeneous-root and torus replacements. -/
@[expose] def bandPhysicalPrincipal (χ : ℝ → ℝ) : ℝ :=
  S.bandPair m (S.bandReadoutAmplitude hn hα J w Q m χ) +
    S.bandPair m (S.bandBracketAmplitude hn hα J w Q m χ (S.bandDriftHamiltonian m)) -
    S.bandSumPair m (S.bandBracketAmplitude hn hα J w Q m χ (S.bandRootHamiltonian m)) +
    S.bandPair m (S.bandDampingAmplitude hn hα J w Q m χ)

/-- The transition uses the full material derivative of the frequency. -/
@[expose] def bandTransitionRow (χ : ℝ → ℝ) : ℝ :=
  S.bandPair m (S.bandEdgeAmplitude hn hα J w Q m χ (S.bandMaterialRate m))

/-- Only the derivative of `φ(n_j/N)` enters this row. -/
@[expose] def bandTopRow (χ : ℝ → ℝ) : ℝ :=
  S.bandPair m (S.bandTopAmplitude hn hα J w Q m χ)

/-- The exact rapid row. At fixed `J` the support only gives a finite lower
frequency bound, so we charge it to the replacement budget, not the inner
vanishing remainder. -/
@[expose] def bandRapidRow (χ : ℝ → ℝ) : ℝ :=
  let l := S.σ m
  graphJoinPhysicalRapidRow (S.metric l) (S.drift l) (S.v l) (S.rapidPotential l) (S.k l) δ
    (S.bandAmplitude hn hα J w Q m χ)

/-- The coefficient replacement defect together with the discarded reciprocal
contribution. -/
@[expose] def bandReplacementRow (χ : ℝ → ℝ) (V : ℝ) : ℝ :=
  S.bandPhysicalPrincipal hn hα J w Q m χ - V + S.bandRapidRow hn hα J w Q m χ

/-- Exact ordered-product defects, plus lower forcing and slab errors.
The drift defect subtracts the material edge after adding the partial edge
from the time derivative. No convergence of these differences is asserted here. -/
@[expose] def bandRemainderRow (χ : ℝ → ℝ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : ℝ :=
  let l := S.σ m
  let q := S.bandAmplitude hn hα J w Q m χ
  (graphJoinPhysicalDriftRow (S.metric l) (S.drift l) (S.v l) (S.k l) δ q +
    S.bandPair m (S.bandEdgeAmplitude hn hα J w Q m χ (S.bandPartialRate m)) -
    S.bandTransitionRow hn hα J w Q m χ -
    S.bandPair m (S.bandBracketAmplitude hn hα J w Q m χ (S.bandDriftHamiltonian m))) +
  (graphJoinPhysicalRootRow (S.metric l) (S.drift l) (S.v l) (S.k l) δ q +
    S.bandSumPair m (S.bandBracketAmplitude hn hα J w Q m χ (S.bandRootHamiltonian m))) +
  (graphJoinPhysicalLowerRow (S.metric l) (S.drift l) (S.v l) (S.rapidPotential l)
    (S.slowPotential l) (S.k l) δ S.cStar b₁ q -
    S.bandPair m (S.bandDampingAmplitude hn hα J w Q m χ)) +
  S.bandPair m (S.bandSlabAmplitude hn hα J w Q m χ)

/-- (8.35): the exact signed current on the extracted sequence gives the eventual band balance. The
two differentiated weights are kept separate. The readouts `free` and `slow` specify the comparison
principal pairing; the replacement row retains its difference from the physical principal pairing
and the rapid row. The hypotheses are finite-scale regularity, not estimates of the rows. -/
theorem eventually_bandActualBalance (hQ : ContDiff ℝ ∞ Q) (hδ : 0 ≤ δ)
    (χ : ℕ → ℝ → ℝ) (hχ : ∀ m, Differentiable ℝ (χ m))
    (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ))
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (free slow : WeylTestAmbient → ℝ)
    {K : Set Space} (hK : IsCompact K)
    {a₀ a₁ a₂ a₃ : ℕ → ℝ} (ha₀ : ∀ m, a₀ m < a₁ m) (ha₁ : ∀ m, a₁ m ≤ a₂ m)
    (ha₃ : ∀ m, a₂ m < a₃ m) {κ : ℝ} (hκ : 0 ≤ κ) :
    let b m := S.metric (S.σ m)
    let B m := S.drift (S.σ m)
    let q m := S.bandAmplitude hn hα J w Q m (χ m)
    let qt m := S.bandDerivativeAmplitude hn hα J w Q m (χ m)
    let top m := S.bandTopAmplitude hn hα J w Q m (χ m)
    let edge m := S.bandEdgeAmplitude hn hα J w Q m (χ m) (S.bandPartialRate m)
    let read m := S.bandReadoutAmplitude hn hα J w Q m (χ m)
    let slab m := S.bandSlabAmplitude hn hα J w Q m (χ m)
    (∀ m i j, ContDiff ℝ ∞ (b m i j)) → (∀ m, ContDiff ℝ ∞ (B m)) →
    (∀ m p i j, b m i j p = b m j i p) →
    (∀ m i j p, p.2 ∉ K → b m i j p = if i = j then 1 else 0) →
    (∀ m p, p.2 ∉ K → B m p = 0) →
    (∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b m i j p * (ξ i * ξ j)) →
    (∀ m, Continuous (S.rapidPotential (S.σ m)) ∧ Continuous (S.slowPotential (S.σ m))) →
    (∀ m t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (b m i j (t, y) : ℂ)) →
    (∀ m, ∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ Ioo (a₁ m) (a₂ m) ∧
      (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q m t) u) ∧
      (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt m t) u) ∧
      (∀ t ∉ Ioo (a₁ m) (a₂ m), q m t = 0 ∧ qt m t = 0)) →
    (∀ m, Measurable (fun p : ℝ × Space × Space ↦ q m p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ qt m p.1 p.2.1 p.2.2)) →
    (∀ m, ∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧
      ∀ t z ξ, ‖q m t z ξ‖ ≤ M z ∧ ‖qt m t z ξ‖ ≤ M z) →
    (∀ m t z ξ, conj (q m t (-z) ξ) = q m t z ξ) →
    (∀ m t, WeylAmplitudeBounds
      (graphJoinCommonDriftAmplitude (fun i p ↦ B m (levelPhysicalCoordinates p) i) t) 1) →
    (∀ m t, WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (b m) (B m) t) 0) →
    (∀ m t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b m i j (t, y)) false) 1) →
    (∀ m t, WeylAmplitudeBounds
      (graphJoinMetricSignedAmplitude (fun i j y ↦ b m i j (t, y)) true) (-1)) →
    (∀ m t, WeylAmplitudeBounds (graphJoinMetricTimeAmplitude (b m) t) 1) →
    (∀ m, ∃ A ≥ (0 : ℝ), ∀ t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ b m i j (t, y)) false z ξ‖ ≤ A * Jb ξ ∧
      ‖graphJoinMetricTimeAmplitude (b m) t z ξ‖ ≤ A * Jb ξ) →
    (∀ m, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioo (a₀ m) (a₃ m), ∀ z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j y ↦ b m i j (t, y)) false z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinCommonDriftAmplitude (fun i p ↦ B m (levelPhysicalCoordinates p) i) t z ξ‖ ≤ C * Jb ξ ∧
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ b m i j (t, y)) (S.bandScale m t)
        (S.rapidPotential (S.σ m) t) z ξ‖ ≤ C * Jb ξ) →
    (∀ m, Measurable (fun p : ℝ × Space × Space ↦ graphJoinCommonDriftAmplitude
      (fun i x ↦ B m (levelPhysicalCoordinates x) i) p.1 p.2.1 p.2.2)) →
    (∀ m plus, Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT) →
    (∀ m plus, let l := S.σ m
      let L := fun p : FT ↦ graphJoinPhysicalMixedLower (b m) (B m) (S.v l)
        (S.rapidPotential l) (S.slowPotential l) (S.k l) δ S.cStar (b₁ m) plus p.1 p.2
      Measurable L ∧ MemLp L 2 MFT) →
    (∀ m t ξ, Integrable (fun y ↦ S.localizedBandTest hn hα J w Q m (deriv (χ m)) t y ξ) ∧
      Integrable (fun y ↦ (χ m t * S.bandTop hn hα J w Q m t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandEdge hn hα J w Q m (S.bandPartialRate m t y ξ) t y ξ : ℂ)) ∧
      Integrable (fun y ↦ (χ m t * S.bandReadoutTime hn hα J w Q m
        (deriv (S.bandPhase m) t) t y ξ : ℂ))) →
    (∀ m (f : Slice), f ∈ ({slab m, top m, edge m, read m} : Set Slice) → ∀ plus,
      Integrable (highPhysicalMidpointKernel id f (S.bandMode m plus) (S.bandMode m plus))
        (highSignedShiftMeasure.prod MFT)) →
    let V m := S.bandComparisonPrincipal hn hα J w m (χ m) free slow
    ∀ᶠ m in atTop, V m + S.bandTransitionRow hn hα J w Q m (χ m) +
      S.bandTopRow hn hα J w Q m (χ m) + S.bandReplacementRow hn hα J w Q m (χ m) (V m) +
      S.bandRemainderRow hn hα J w Q m (χ m) (b₁ m) = 0 := by
  intro b B q qt top edge read slab hb hB hsym hbE hBE hell hp hb₁ hA hqm hM hqR hD hR hF hRec
    hFt hRoot hC hDm hZ hL hsp hpair V
  have hk : Tendsto (S.k ∘ S.σ) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  filter_upwards [hk.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with m hm
  have hH (t : ℝ) (ht : t ∈ tsupport (χ m)) : S.bandScale m t < 1 :=
    ((carrierScale_mem_Icc (S.k_pos (S.σ m)).le hδ (hχ₀ m ht)).2).trans_lt hm
  have he (p : FT) (ξ : Space) : 0 ≤ ∑ i, ∑ j, b m i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ (sq_nonneg _)).trans (hell m p ξ)
  obtain ⟨A, hA₁, hAs, hAq, hAqt, hAz⟩ := hA m
  obtain ⟨M, hMi, hMb⟩ := hM m
  have hbal := S.row_balance (S.σ m) hK (hb m) (hB m) (hsym m) (hbE m) (hBE m) hκ (hell m)
    (hp m).1 (hp m).2 (b₁ m) (hb₁ m) (ha₀ m) (ha₁ m) (ha₃ m) hA₁ hAs hAq hAqt
    (fun t ht ↦ (hAz t ht).1) (fun t ht ↦ (hAz t ht).2) (hqm m).1 (hqm m).2 hMi hMi
    (fun t z ξ ↦ (hMb t z ξ).1) (fun t z ξ ↦ (hMb t z ξ).2) (hqR m) (hD m) (hR m)
    (hF m) (hRec m) (hFt m) (hRoot m) (hC m) (hDm m) (hZ m) (hL m)
  have hs : qt m = slab m + (top m + (edge m + read m)) :=
    S.bandDerivativeAmplitude_eq hn hα J w Q m hQ (hχ m) hH (hb m) he
      (fun t ξ ↦ (hsp m t ξ).1) (fun t ξ ↦ (hsp m t ξ).2.1)
      (fun t ξ ↦ (hsp m t ξ).2.2.1) (fun t ξ ↦ (hsp m t ξ).2.2.2)
  have hi₀ := hpair m (slab m) (by simp only [mem_insert_iff, true_or])
  have hi₁ := hpair m (top m) (by simp only [mem_insert_iff, true_or, or_true])
  have hi₂ := hpair m (edge m) (by simp only [mem_insert_iff, true_or, or_true])
  have hi₃ := hpair m (read m) (by simp only [mem_insert_iff, mem_singleton_iff, or_true])
  have h23 plus := integrable_midpoint_add_symbol (hi₂ plus) (hi₃ plus)
  have h123 plus := integrable_midpoint_add_symbol (hi₁ plus) (h23 plus)
  have hsplit : S.bandPair m (qt m) = S.bandPair m (slab m) +
      (S.bandPair m (top m) + (S.bandPair m (edge m) + S.bandPair m (read m))) := by
    rw [hs, S.bandPair_add m hi₀ h123, S.bandPair_add m hi₁ h23, S.bandPair_add m hi₂ hi₃]
  change S.bandPair m (qt m) + _ + _ + _ + _ = 0 at hbal
  rw [hsplit] at hbal
  unfold bandReplacementRow bandPhysicalPrincipal bandRapidRow bandRemainderRow bandTopRow
  dsimp only [slab, top, edge, read, q] at hbal
  linarith only [hbal]

/-- The top amplitude is the scalar coefficient of the existing matrix top
symbol at the rescaled covector. -/
theorem bandTop_smul_current (t : ℝ) (y ξ : Space) :
    S.bandTop hn hα J w Q m t y ξ • hillCurrentMatrix =
      graphJoinLogBandTop (S.bandPrefix hn hα J m t) graphJoinBandStep graphJoinBandTopCutoff
        n w α (S.bandScale m t) δ
        (fun x z ↦ narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x (WithLp.ofLp z))
        (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z))
        y (S.bandScale m t • ξ) := by
  rfl

/-- Along the drift Hamiltonian, the band frequency has logarithmic rate `r₁ - δ`, the rate `𝔩 - δ`
which multiplies `k ω_j'(k)` in the proof of (8.14). -/
theorem hasDerivAt_log_bandFrequency_material
    (hb : ∀ i j, ContDiff ℝ 1 (S.metric (S.σ m) i j))
    (hsym : ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hell : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    {x : ℝ → Space} {ξ : ℝ → Space} {t : ℝ}
    (hx : HasDerivAt x (S.drift (S.σ m) (t, x t)) t)
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i)
      (-∑ j, (fderiv ℝ (S.drift (S.σ m)) (t, x t) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) j *
        ξ t j) t) :
    HasDerivAt (fun s ↦ Real.log (S.bandFrequency m s (x s) (ξ s)))
      (S.bandMaterialRate m t (x t) (ξ t)) t := by
  have hH (s : ℝ) : 0 < S.bandScale m s := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hl (s : ℝ) : 0 < S.bandRootHamiltonian m s (x s, ξ s) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hell (s, x s) ((2 * Real.pi : ℝ)⁻¹ • ξ s))))
  have he (s : ℝ) : S.bandFrequency m s (x s) (ξ s) =
      S.bandScale m s * S.bandRootHamiltonian m s (x s, ξ s) :=
    narrowGapFrequency_radian_eq_graphMetricRoot _ (hH s).le _ _
  have hdH : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t :=
    hasDerivAt_carrierScale (S.k (S.σ m)) δ t
  have hd := graph_join_material_rate_hasDerivAt_log_root (S.metric (S.σ m)) (S.drift (S.σ m))
    hb hsym hell (z := fun s ↦ (s, x s)) (v := ξ) ((hasDerivAt_id t).prodMk hx) hξ
  simp_rw [he, fun s ↦ Real.log_mul (hH s).ne' (hl s).ne']
  have hHd := (hdH.log (hH t).ne').congr_deriv (show -δ * S.bandScale m t / S.bandScale m t = -δ by
    exact mul_div_cancel_right₀ _ (hH t).ne')
  rw [bandMaterialRate, sub_eq_neg_add]
  exact (hHd.add hd).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

private theorem measurable_band_synthesis {f : Slice}
    (hf : Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ amp f p.1 p.2.1 p.2.2) := by
  have hm := measurable_signedCompactAmplitude_family hf
  have hJ : Measurable (fun p : ℝ × Space × Space ↦ japaneseBracket p.2.1 ^ (12 : ℕ)) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).pow_const 12)
  apply hJ.smul
  change Measurable (fun p : ℝ × Space × Space ↦
    if p.2.1 = 0 then (0 : ℂ) else signedCompactAmplitude (f p.1) p.2.1 p.2.2)
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton _)) measurable_const hm

private theorem conj_bandAmplitude (χ : ℝ → ℝ) (t : ℝ) (z ξ : Space) :
    conj (S.bandAmplitude hn hα J w Q m χ t (-z) ξ) = S.bandAmplitude hn hα J w Q m χ t z ξ := by
  unfold bandAmplitude highSignedShiftAmplitude signedAtomShiftAmplitude
  simp only [japaneseBracket, norm_neg, neg_eq_zero, Complex.real_smul, map_mul, Complex.conj_ofReal]
  split_ifs with hz
  · simp
  · congr 1
    simp only [windowSpatialFourier, smul_neg]
    rw [← low_fourier_conjugate_symbol]
    simp only [localizedBandTest, Complex.conj_ofReal]

/-- For (8.30): compact time-localized symbols with finite spatial jets supply the operator,
time-derivative, measurability, envelope and symmetry inputs of the finite-scale row identity. The
jet bound is per member, not uniform. -/
theorem exists_bandTest_quantization (χ : ℝ → ℝ)
    {K : Set Space} (hK : IsCompact K) {s : Set ℝ} (hs : IsClosed s) :
    let f := fun p : ℝ × Space × Space ↦ S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2
    let d := graphJoinFixedCovectorTimeDerivative
    ContDiff ℝ ∞ f → (∀ t y ξ, y ∉ K → f (t, y, ξ) = 0) →
    (∀ t y ξ, t ∉ s → f (t, y, ξ) = 0) →
    (∃ C ≥ (0 : ℝ), ∀ G ∈ ({f, d f, d (d f), d (d (d f))} : Set _),
      ∀ t ξ r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (fun x ↦ G (t, x, ξ)) y‖ ≤ C * (Jb ξ)⁻¹) →
    let q := S.bandAmplitude hn hα J w Q m χ
    let qt := S.bandDerivativeAmplitude hn hα J w Q m χ
    (∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ s ∧
      (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u) ∧
      (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u) ∧
      (∀ t ∉ s, q t = 0 ∧ qt t = 0)) ∧
    (Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) ∧
      Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2)) ∧
    (∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧
      ∀ t z ξ, ‖q t z ξ‖ ≤ M z ∧ ‖qt t z ξ‖ ≤ M z) ∧
    (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) := by
  intro f d hf hfK hfs hjet q qt
  have hderiv (t : ℝ) (y ξ : Space) :
      deriv (fun u ↦ S.localizedBandTest hn hα J w Q m χ u y ξ) t = d f (t, y, ξ) :=
    (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (y, ξ)))).deriv
  have hqt : qt = amp (fun t y ξ ↦ d f (t, y, ξ)) := by
    unfold qt bandDerivativeAmplitude
    congr 1
    exact funext fun t ↦ funext fun y ↦ funext fun ξ ↦ hderiv t y ξ
  have hdf : ContDiff ℝ ∞ (d f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨A, hA, hAs, hAq, hAqt, hzero, M, hM, hb⟩ :=
    exists_graph_join_compact_symbol_test_quantization hf hK hfK hs hfs hjet
  rw [hqt]
  refine ⟨⟨A, hA, hAs, hAq, hAqt, hzero⟩,
    ⟨measurable_band_synthesis (f := S.localizedBandTest hn hα J w Q m χ) hf.continuous.measurable,
      measurable_band_synthesis (f := fun t y ξ ↦ d f (t, y, ξ)) hdf.continuous.measurable⟩,
    ⟨fun _ ↦ M, integrable_const _, fun t z ξ ↦ ?_⟩, S.conj_bandAmplitude hn hα J w Q m χ⟩
  have hb' : M * (Jb ξ)⁻¹ ≤ M :=
    mul_le_of_le_one_right hM (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ))
  exact ⟨(hb t z ξ).1.trans hb', (hb t z ξ).2.trans hb'⟩

private theorem contDiff_bandFrequency_joint
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦ S.bandFrequency m p.1 p.2.1 p.2.2) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hval (p : ℝ × Space × Space) : S.bandFrequency m p.1 p.2.1 p.2.2 = S.bandScale m p.1 *
      S.bandRootHamiltonian m p.1 p.2 :=
    narrowGapFrequency_radian_eq_graphMetricRoot _ (mul_nonneg (S.k_pos _).le (Real.exp_pos _).le) _ _
  simp_rw [hval]
  apply (hH.comp contDiff_fst).mul
  let η := fun p : ℝ × Space × Space ↦ (2 * Real.pi : ℝ)⁻¹ • p.2.2
  have hη : ContDiff ℝ ∞ η := contDiff_const.fun_smul (contDiff_snd.comp contDiff_snd)
  have hx (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ η p i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hη
  unfold bandRootHamiltonian graphMetricRoot graphMetricQuadratic
  apply ContDiff.sqrt
  · exact contDiff_const.add (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ((hb i j).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul ((hx i).mul (hx j))))
  · intro p
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (he (p.1, p.2.1) (η p)))).ne'

/-- Finite scale: the moving active set does not cause any loss of smoothness.
The band cutoff makes a fixed-prefix formula valid in a neighborhood of each
point of the time slab, including at a change of active set. -/
theorem contDiff_localizedBandTest (hQ : ContDiff ℝ ∞ Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j)) :
    ContDiff ℝ ∞ (fun p : ℝ × Space × Space ↦ S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 ∈ tsupport χ
  · let H := S.bandScale m
    have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hpos : 0 < H p.1 := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hcut : ∀ u, narrowWindowB ≤ u → graphJoinBandTopCutoff u = 0 := fun u hu ↦
      graph_join_log_band_cutoff_spec.2.2.2.2.2.1 u
        ((by norm_num [narrowWindowB] : narrowWindowB / 5 ≤ narrowWindowB).trans hu)
    let G (t : ℝ) (j : ℕ) (x : Space × Space) :=
      logBandWeight graphJoinBandStep n w j (S.bandFrequency m t x.1 x.2) *
        graphJoinCarrierProbe Q (S.bandPhase m t) (x.1, (n j)⁻¹ • (H t • x.2))
    have hEq := narrow_active_sum_eventuallyEq hn hα J (hH.continuous.continuousAt)
      (half_pos hpos) (half_lt_self hpos) (hH₁ p.1 hp) hcut G
    let N (t : ℝ) := Real.log (1 / H t) / α
    let s := S.bandPrefix hn hα J m p.1
    let f (z : ℝ × Space × Space) := ((χ z.1 * ∑ j ∈ s,
      graphJoinBandTopCutoff (n j / N z.1) * G z.1 j z.2 : ℝ) : ℂ)
    have hNpos : 0 < N p.1 := div_pos (Real.log_pos ((lt_div_iff₀ hpos).2 (by simpa using hH₁ p.1 hp))) hα
    have hlog : ContDiffAt ℝ ∞ Real.log (1 / H p.1) :=
      Real.contDiffAt_log.mpr (one_div_ne_zero hpos.ne')
    have hdiv : ContDiffAt ℝ ∞ (fun t ↦ 1 / H t) p.1 :=
      contDiffAt_const.div hH.contDiffAt hpos.ne'
    have helog : ContDiffAt ℝ ∞ (Real.log ∘ fun t ↦ 1 / H t) p.1 := hlog.comp p.1 hdiv
    have hN : ContDiffAt ℝ ∞ N p.1 := helog.div_const α
    have hG (j : ℕ) : ContDiff ℝ ∞ (fun z : ℝ × Space × Space ↦ G z.1 j z.2) := by
      have hk := S.contDiff_bandFrequency_joint m hb he
      have hF := graph_join_band_step_spec.1
      exact ((hF.comp ((hk.sub contDiff_const).div_const _)).sub
        (hF.comp ((hk.sub contDiff_const).div_const _))).mul (hQ.comp
          (((S.contDiff_bandPhase m).comp contDiff_fst |>.fst).prodMk
            ((contDiff_fst.comp contDiff_snd).prodMk
              ((contDiff_const.fun_smul ((hH.comp contDiff_fst).fun_smul (contDiff_snd.comp contDiff_snd))).prodMk
                ((S.contDiff_bandPhase m).comp contDiff_fst |>.snd)))))
    have hφ (j : ℕ) : ContDiffAt ℝ ∞ (fun z : ℝ × Space × Space ↦ graphJoinBandTopCutoff (n j / N z.1)) p :=
      graph_join_log_band_cutoff_spec.1.contDiffAt.comp p
        (contDiffAt_const.div (hN.comp p contDiffAt_fst) hNpos.ne')
    have hf : ContDiffAt ℝ ∞ f p := Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((hχ.contDiffAt.comp p contDiffAt_fst).mul (ContDiffAt.sum fun j _ ↦ (hφ j).mul (hG j).contDiffAt))
    refine hf.congr_of_eventuallyEq ?_
    have hh := (continuous_fst.continuousAt (x := p)).eventually hEq
    filter_upwards [hh] with z hz
    have hval := congrFun hz z.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    simp only [f, localizedBandTest, bandTest, logBandSymbol, G, N, s, bandPrefix, H] at hval ⊢
    rw [hval]
  · have hz : ∀ᶠ z : ℝ × Space × Space in 𝓝 p, χ z.1 = 0 :=
      (continuous_fst.continuousAt (x := p)).eventually
        (((isClosed_tsupport χ).isOpen_compl.eventually_mem hp).mono
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hz] with z hz
    simp only [localizedBandTest, hz, zero_mul, Complex.ofReal_zero]

local notation "CT" => ScalarCoordinates 3

/-- The time support inherited from the rebased compact test. -/
@[expose] def bandTimeSupport (m : ℕ) : Set ℝ := Prod.fst '' tsupport (S.v (S.σ m))

private theorem bandMode_eq_zero_off_time (t : ℝ) (ht : t ∉ S.bandTimeSupport m)
    (ξ : Space) (plus : Bool) : S.bandMode m plus (t, ξ) = 0 := by
  let u := S.v (S.σ m)
  let B := fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i
  have hu₀ (x : Fin 3 → ℝ) : (t, x) ∉ tsupport u := fun hx ↦ ht ⟨(t, x), hx, rfl⟩
  have htransport (x : Fin 3 → ℝ) : scalarTransport B u (t, x) = 0 := by
    have hu : u =ᶠ[𝓝 (t, x)] 0 := notMem_tsupport_iff_eventuallyEq.mp (hu₀ x)
    rw [(scalarTransport_congr_nhds (B := B) (fun _ ↦ .rfl) hu).eq_of_nhds]
    simp [scalarTransport, scalarSkewDirection]
  have hprofile {v : CT → ℂ} (h : ∀ x, v (t, x) = 0) (y : Space) :
      physicalCarrierAngularProfile v (t, y) = 0 := by
    have hv : v ∘ scalarSliceMap t = 0 := funext fun _ ↦ h _
    change (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹)) •
      (𝓕 (v ∘ scalarSliceMap t) (adjointAngularCoordinates.symm (t, y)).2) = 0
    rw [hv]
    simp [Real.fourier_eq']
  have hw := hprofile (fun x ↦ image_eq_zero_of_notMem_tsupport (hu₀ x))
  have hB := hprofile htransport
  cases plus <;>
    simp [bandMode, graphJoinPhysicalMixedMode, positiveFrequencyState, highSignPlus, highSignMinus,
      weylFourierOp, B, u, hw, hB]

/-- Section 8.9: the auxiliary slab cutoff can be chosen compactly inside positive time and
identically one near the actual time support. Its derivative contributes zero to the current. -/
theorem exists_bandSlabCutoff : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Ioi (0 : ℝ) ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
    (∀ t ∈ S.bandTimeSupport m, χ =ᶠ[𝓝 t] 1) ∧
    S.bandPair m (S.bandSlabAmplitude hn hα J w Q m χ) = 0 := by
  let T := insert 1 (S.bandTimeSupport m)
  have hT : IsCompact T := ((S.v_isAdjointTest (S.σ m)).2.1.image continuous_fst).insert 1
  have hTne : T.Nonempty := ⟨1, mem_insert _ _⟩
  obtain ⟨l, hl, hlmin⟩ := hT.exists_isLeast hTne
  obtain ⟨r, hr, hrmax⟩ := hT.exists_isGreatest hTne
  have hl₀ : 0 < l := by
    rcases (mem_insert_iff.mp hl) with he | ⟨p, hp, he⟩
    · rw [he]; exact zero_lt_one
    · exact he ▸ ((S.v_isAdjointTest (S.σ m)).2.2 p hp).1
  have hlr : l ≤ r := hlmin hr
  obtain ⟨χ, hχ, hχb, hχs, hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (s := Ioo (l / 4) (r + 2)) (t := Icc (l / 2) (r + 1)) isOpen_Ioo isClosed_Icc
    (fun t ht ↦ ⟨by linarith only [ht.1, hl₀], by linarith only [ht.2]⟩)
  have hsupport : tsupport χ ⊆ Icc (l / 4) (r + 2) := by
    unfold tsupport
    rw [hχs]
    exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  have hone (t : ℝ) (ht : t ∈ S.bandTimeSupport m) : χ =ᶠ[𝓝 t] 1 := by
    have ht' : t ∈ T := mem_insert_of_mem _ ht
    have hl' := hlmin ht'
    have hr' := hrmax ht'
    have hmem : t ∈ Ioo (l / 2) (r + 1) := ⟨by linarith only [hl', hl₀], by linarith only [hr']⟩
    exact (isOpen_Ioo.eventually_mem hmem).mono fun x hx ↦ (hχone x).1 (Ioo_subset_Icc_self hx)
  refine ⟨χ, hχ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupport,
    fun t ht ↦ (by positivity : 0 < l / 4).trans_le (hsupport ht).1, hχb, hone, ?_⟩
  have hz (t : ℝ) (ht : t ∈ S.bandTimeSupport m) :
      S.bandSlabAmplitude hn hα J w Q m χ t = 0 := by
    have hd : deriv χ t = 0 := (hone t ht).deriv_eq.trans (deriv_const t 1)
    funext z ξ
    simp [bandSlabAmplitude, bandAmplitude, localizedBandTest, hd, highSignedShiftAmplitude,
      signedAtomShiftAmplitude, windowSpatialFourier, Real.fourier_eq']
  have hK (plus : Bool) : highPhysicalMidpointKernel id (S.bandSlabAmplitude hn hα J w Q m χ)
      (S.bandMode m plus) (S.bandMode m plus) = 0 := by
    funext p
    by_cases ht : p.2.1 ∈ S.bandTimeSupport m
    · simp only [highPhysicalMidpointKernel, hz _ ht, Pi.zero_apply, zero_mul]
    · have hmode := S.bandMode_eq_zero_off_time m p.2.1 ht p.2.2 plus
      simp only [highPhysicalMidpointKernel, hmode, map_zero, mul_zero, Pi.zero_apply]
  unfold bandPair graphJoinPhysicalPrincipalRow
  change (graphJoinMidpointPairing _ _ (S.bandMode m true) (S.bandMode m true)).re -
    (graphJoinMidpointPairing _ _ (S.bandMode m false) (S.bandMode m false)).re = 0
  simp only [graphJoinMidpointPairing, hK true, hK false, sub_self]

/-- For fixed scale and a compact time slab the real band symbol has compact
spatial and radian-covector support. This is not a uniform symbol bound. -/
theorem hasCompactSupport_localizedBandTest (hQc : HasCompactSupport Q)
    {χ : ℝ → ℝ} (hχc : HasCompactSupport χ) (hH₁ : ∀ t ∈ tsupport χ, S.bandScale m t < 1)
    (hw : ∀ j, 0 < w j) (hw₁ : ∀ j ≥ J, w j ≤ 1) (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    HasCompactSupport (fun p : ℝ × Space × Space ↦ S.localizedBandTest hn hα J w Q m χ p.1 p.2.1 p.2.2) := by
  let Y := (fun p : WeylTestAmbient ↦ p.2.1) '' tsupport Q
  have hY : IsCompact Y := hQc.image (continuous_fst.comp continuous_snd)
  let T := insert 0 (tsupport χ)
  have hT : IsCompact T := hχc.insert 0
  have hcH : Continuous (S.bandScale m) := continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))
  obtain ⟨tmin, _, hmin⟩ := hT.exists_isMinOn ⟨0, mem_insert _ _⟩ hcH.continuousOn
  let Hmin := S.bandScale m tmin
  have hmin₀ : 0 < Hmin := mul_pos (S.k_pos _) (Real.exp_pos _)
  let L := 2 * narrowWindowB * (Real.log (1 / Hmin) / α) + 1
  let R := (Real.sqrt (3 / κ) * L) / Hmin
  apply HasCompactSupport.of_support_subset_isCompact (K := tsupport χ ×ˢ Y ×ˢ Metric.closedBall (0 : Space) R)
    (hχc.prod (hY.prod (isCompact_closedBall _ _)))
  intro p hp
  have hp' : (χ p.1 * S.bandTest hn hα J w Q m p.1 p.2.1 p.2.2 : ℝ) ≠ 0 := fun h ↦ by
    apply hp
    simp only [localizedBandTest, h, Complex.ofReal_zero]
  have hχ : χ p.1 ≠ 0 := left_ne_zero_of_mul hp'
  have hQ : S.bandTest hn hα J w Q m p.1 p.2.1 p.2.2 ≠ 0 := right_ne_zero_of_mul hp'
  have ht : p.1 ∈ tsupport χ := subset_tsupport _ hχ
  have hy : p.2.1 ∈ Y := by
    by_contra hy
    apply hQ
    apply Finset.sum_eq_zero
    intro j _
    have hzero : graphJoinCarrierProbe Q (S.bandPhase m p.1)
        (p.2.1, (n j)⁻¹ • (S.bandScale m p.1 • p.2.2)) = 0 := by
      by_contra hh
      exact hy ⟨_, subset_tsupport Q hh, rfl⟩
    rw [hzero, mul_zero, mul_zero]
  have hHmin : Hmin ≤ S.bandScale m p.1 := hmin (mem_insert_of_mem _ ht)
  have hH : 0 < S.bandScale m p.1 := hmin₀.trans_le hHmin
  have he := logBandSymbol_frequency_le_of_ne_zero hn hα J hH (hH₁ _ ht).le
    graph_join_band_step_spec.2.2.2.1 hw hw₁ hgap _ _ _ hQ
  have hNB : 0 ≤ 2 * narrowWindowB := by norm_num [narrowWindowB]
  have hhlog : Real.log (1 / S.bandScale m p.1) ≤ Real.log (1 / Hmin) :=
    Real.log_le_log (one_div_pos.mpr hH) (one_div_le_one_div_of_le hmin₀ hHmin)
  have hk : S.bandFrequency m p.1 p.2.1 p.2.2 ≤ L := he.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhlog hα.le) hNB) 1)
  have hz := norm_le_logBand_radius_of_frequency_le hκ (fun y z ↦ by
    simpa only [mul_assoc] using hell p.1 y z) hk
  rw [norm_smul, Real.norm_of_nonneg hH.le] at hz
  refine ⟨ht, hy, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hmin₀, mul_comm]
  exact (mul_le_mul_of_nonneg_right hHmin (norm_nonneg _)).trans hz

private theorem exists_spatial_jet_bound_of_compactSupport
    {f : ℝ × Space × Space → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C ≥ (0 : ℝ), ∀ t ξ r, r ≤ 12 → ∀ y,
      ‖iteratedFDeriv ℝ r (fun x ↦ f (t, x, ξ)) y‖ ≤ C * (Jb ξ)⁻¹ := by
  let L : Space →L[ℝ] ℝ × Space × Space :=
    (0 : Space →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] Space))
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖((0, x, 0) : ℝ × Space × Space)‖ ≤ 1 * ‖x‖
    simp [Prod.norm_def, norm_nonneg]
  have hb (r : Fin 13) : ∃ B, ∀ p : ℝ × Space × Space,
      ‖iteratedFDeriv ℝ (r : ℕ) f p‖ * Jb p.2.2 ≤ B := by
    let w := fun p : ℝ × Space × Space ↦ ‖iteratedFDeriv ℝ (r : ℕ) f p‖ * Jb p.2.2
    have hw : Continuous w := (hf.continuous_iteratedFDeriv (by simp)).norm.mul
      (lipschitzWith_japaneseBracket.continuous.comp (continuous_snd.comp continuous_snd))
    have hwc : HasCompactSupport w := (hc.iteratedFDeriv (r : ℕ)).norm.mul_right
    obtain ⟨B, hB⟩ := hw.bounded_above_of_compact_support hwc
    exact ⟨B, fun p ↦ (le_abs_self _).trans (hB p)⟩
  choose B hB using hb
  let C := ∑ r : Fin 13, B r
  have hB₀ (r : Fin 13) : 0 ≤ B r := (mul_nonneg (norm_nonneg _) (japaneseBracket_pos _).le).trans (hB r 0)
  have hC : 0 ≤ C := Finset.sum_nonneg fun r _ ↦ hB₀ r
  refine ⟨C, hC, fun t ξ r hr y ↦ ?_⟩
  let i : Fin 13 := ⟨r, Nat.lt_succ_of_le hr⟩
  have hmain : ‖iteratedFDeriv ℝ r f (t, y, ξ)‖ ≤ C * (Jb ξ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (japaneseBracket_pos ξ)]
    exact (hB i (t, y, ξ)).trans (Finset.single_le_sum (fun j _ ↦ hB₀ j) (Finset.mem_univ i))
  let g : ℝ × Space × Space → ℂ := fun z ↦ f (z + (t, 0, ξ))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have he : (fun x ↦ f (t, x, ξ)) = g ∘ L := by
    funext x
    change f (t, x, ξ) = f (0 + t, x + 0, 0 + ξ)
    simp only [zero_add, add_zero]
  rw [he, L.iteratedFDeriv_comp_right hg y (by simp), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ‖iteratedFDeriv ℝ r f (0 + t, y + 0, 0 + ξ)‖ * ‖L‖ ^ r ≤ _
  simp only [zero_add, add_zero]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans hmain

/-- Smooth compact support of the localized symbol supplies all four
per-member time rows in the finite spatial jet criterion. -/
theorem exists_bandTest_quantization_jet
    {f : ℝ × Space × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let d := graphJoinFixedCovectorTimeDerivative
    ∃ C ≥ (0 : ℝ), ∀ G ∈ ({f, d f, d (d f), d (d (d f))} : Set _),
      ∀ t ξ r, r ≤ 12 → ∀ y, ‖iteratedFDeriv ℝ r (fun x ↦ G (t, x, ξ)) y‖ ≤ C * (Jb ξ)⁻¹ := by
  intro d
  have hd {G : ℝ × Space × Space → ℂ} (h : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (d G) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hs {G : ℝ × Space × Space → ℂ} (h : HasCompactSupport G) : HasCompactSupport (d G) := by
    apply h.of_isClosed_subset (isClosed_tsupport _)
    refine closure_minimal (fun p hp ↦ ?_) isClosed_closure
    by_contra hp'
    apply hp
    change fderiv ℝ G p (1, 0, 0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hp']
    rfl
  obtain ⟨C₀, hC₀, h₀⟩ := exists_spatial_jet_bound_of_compactSupport hf hc
  obtain ⟨C₁, hC₁, h₁⟩ := exists_spatial_jet_bound_of_compactSupport (hd hf) (hs hc)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_spatial_jet_bound_of_compactSupport (hd (hd hf)) (hs (hs hc))
  obtain ⟨C₃, hC₃, h₃⟩ := exists_spatial_jet_bound_of_compactSupport (hd (hd (hd hf))) (hs (hs (hs hc)))
  let C := C₀ + C₁ + C₂ + C₃
  refine ⟨C, by positivity, fun G hG t ξ r hr y ↦ ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hG
  rcases hG with rfl | rfl | rfl | rfl
  all_goals
    first | apply (h₀ t ξ r hr y).trans | apply (h₁ t ξ r hr y).trans |
      apply (h₂ t ξ r hr y).trans | apply (h₃ t ξ r hr y).trans
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
    dsimp only [C]
    linarith only [hC₀, hC₁, hC₂, hC₃]

/-- The signed fields entering the band balance are the signed versions of
exactly the radian state used in the measure extraction. -/
theorem bandMode_eq_radianState (plus : Bool) (p : FT) :
    let l := S.σ m
    let Z := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    S.bandMode m plus p = (if plus then highSignPlus else highSignMinus) (Z.1 p) (Z.2 p) := by
  exact graph_join_physical_mixed_mode_eq_radian_state (S.metric (S.σ m)) (S.drift (S.σ m))
    (S.v (S.σ m)) (F (S.h (S.σ m))) (S.k (S.σ m)) δ
    (fun i x ↦ by simp only [drift, ContinuousLinearEquiv.symm_apply_apply, PiLp.toLp_apply]) plus p

end GraphJoinFailureSequence
end NLW
