module

public import NLW.Scalar.AdjointDriftMoments
public import NLW.Scalar.FrozenWeylPairings
public import NLW.Scalar.WindowFourierDecay

import NLW.Scalar.AdjointCarrierGraphAssembly
import NLW.Scalar.TerminalCoefficient
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Weyl brackets with the physical graph drift

The scalar half-divergence drift acts on each component of the matrix test.
Combining the two midpoint products before estimating them removes the
order-one term.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- Frequency evaluation of the physical graph drift is real-linear. -/
theorem adjoint_graph_drift_midpoints (B : Fin 3 → ST → ℝ)
    (t : ℝ) (z x w : Space) (c : ℝ) :
    adjointGraphDriftAmplitude B t z (x + c • w) =
      adjointGraphDriftAmplitude B t z x + c • adjointGraphDriftAmplitude B t z w := by
  simp only [adjointGraphDriftAmplitude, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Finset.smul_sum,
    Complex.real_smul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The two ordered midpoint products use the same drift at the central
frequency and opposite evaluations on the test shift. -/
theorem adjoint_graph_drift_commutator_midpoints (B : Fin 3 → ST → ℝ)
    (q : Space → Space → ℂ) (t : ℝ) (z w x : Space) :
    adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B t) q (z, w) x =
      adjointGraphDriftAmplitude B t z x *
        (q w (x - (1 / 2 : ℝ) • z) - q w (x + (1 / 2 : ℝ) • z)) +
      ((1 / 2 : ℂ) * adjointGraphDriftAmplitude B t z w) *
        (q w (x - (1 / 2 : ℝ) • z) + q w (x + (1 / 2 : ℝ) • z)) := by
  simp only [adjointWeylCommutatorAmplitude, weylComposeAmplitude, sub_eq_add_neg,
    ← neg_smul, adjoint_graph_drift_midpoints, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem norm_test_symmetric_increment_le {q : Space → ℂ}
    (hq : Differentiable ℝ q) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ x, ‖fderiv ℝ q x‖ ≤ M * (japaneseBracket x)⁻¹) (x z : Space) :
    ‖q (x - (1 / 2 : ℝ) • z) - q (x + (1 / 2 : ℝ) • z)‖ ≤
      (M * ((2 * japaneseBracket z) * (japaneseBracket x)⁻¹)) * ‖z‖ := by
  rw [norm_sub_rev]
  have he (s : ℝ) : x - (1 / 2 : ℝ) • z + s • z = x + (s - 1 / 2) • z := by module
  have h₁ : x - (1 / 2 : ℝ) • z + z = x + (1 / 2 : ℝ) • z := by module
  rw [← h₁]
  apply norm_sub_le_of_segment_fderiv_bound hq (x - (1 / 2 : ℝ) • z) z
  intro s hs
  rw [he]
  have habs : |s - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  refine (hd _).trans (mul_le_mul_of_nonneg_left ?_ hM)
  simpa only [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one] using
    japaneseBracket_add_smul_rpow_le x z habs (-1)

private theorem norm_graph_drift_commutator_le
    {B : Fin 3 → ST → ℝ} {q : Space → Space → ℂ} {A M : Space → ℝ} {t : ℝ}
    (hA : ∀ z, 0 ≤ A z) (hM : ∀ w, 0 ≤ M w)
    (hd₀ : ∀ z x, ‖adjointGraphDriftAmplitude B t z x‖ ≤ A z * japaneseBracket x)
    (hd₁ : ∀ z x, ‖fderiv ℝ (adjointGraphDriftAmplitude B t z) x‖ ≤ A z)
    (hq : ∀ w, Differentiable ℝ (q w))
    (hq₀ : ∀ w x, ‖q w x‖ ≤ M w)
    (hq₁ : ∀ w x, ‖fderiv ℝ (q w) x‖ ≤ M w * (japaneseBracket x)⁻¹)
    (z w x : Space) :
    ‖adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B t) q (z, w) x‖ ≤
      2 * ((A z * (2 * japaneseBracket z) ^ 2) * (M w * (2 * japaneseBracket w))) := by
  let L := japaneseBracket x
  let Z := 2 * japaneseBracket z
  let W := 2 * japaneseBracket w
  have hL : 0 < L := japaneseBracket_pos _
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [one_le_japaneseBracket z]
  have hW : 1 ≤ W := by dsimp [W]; linarith only [one_le_japaneseBracket w]
  have hz : ‖z‖ ≤ Z := by dsimp [Z]; linarith only [norm_le_japaneseBracket z, one_le_japaneseBracket z]
  have hw : ‖w‖ ≤ W := by dsimp [W]; linarith only [norm_le_japaneseBracket w, one_le_japaneseBracket w]
  have hdw : ‖adjointGraphDriftAmplitude B t z w‖ ≤ A z * ‖w‖ := by
    rw [← fderiv_adjointGraphDriftAmplitude_apply B t z x w]
    exact ((fderiv ℝ (adjointGraphDriftAmplitude B t z) x).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hd₁ z x) (norm_nonneg _))
  rw [adjoint_graph_drift_commutator_midpoints]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  calc
    _ ≤ (A z * L) * (M w * (Z * L⁻¹) * ‖z‖) +
        (1 / 2 * (A z * ‖w‖)) * (M w + M w) := by
      exact add_le_add
        (mul_le_mul (hd₀ z x) (norm_test_symmetric_increment_le (hq w) (hM w) (hq₁ w) x z)
          (norm_nonneg _) (mul_nonneg (hA z) hL.le))
        (mul_le_mul (mul_le_mul_of_nonneg_left hdw (by norm_num))
          ((norm_add_le _ _).trans (add_le_add (hq₀ _ _) (hq₀ _ _)))
          (norm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (hA z) (norm_nonneg _))))
    _ = (A z * (Z * ‖z‖)) * M w + (A z * ‖w‖) * M w := by
      field_simp [hL.ne']
      ring
    _ ≤ (A z * Z ^ 2) * M w + (A z * W) * M w := by
      rw [pow_two]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (zero_le_one.trans hZ)) (hA z))
          (hM w))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (hA z)) (hM w))
    _ ≤ _ := by
      have h₁ : (A z * Z ^ 2) * M w ≤ (A z * Z ^ 2) * (M w * W) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hM w) hW) (mul_nonneg (hA z) (sq_nonneg Z))
      have h₂ : (A z * W) * M w ≤ (A z * Z ^ 2) * (M w * W) := by
        rw [show (A z * W) * M w = A z * (M w * W) by ring]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (hA z) (one_le_pow₀ hZ)) (mul_nonneg (hM w) (zero_le_one.trans hW))
      linarith only [h₁, h₂]

/-- An integrable joint shift envelope gives a uniform spacetime estimate
for a scalar entry of the commutator with the actual extended graph drift. -/
theorem exists_memLp_graph_drift_commutator
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {ν : Measure Space} [SFinite ν] {M : Space → ℝ}
    (hMm : Measurable M) (hM : ∀ w, 0 ≤ M w)
    (hMi : Integrable (fun w ↦ M w * (2 * japaneseBracket w)) ν) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ]
      {q : ℝ → Space → Space → ℂ} {v : ST → ℂ},
      Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) →
      (∀ t w, Differentiable ℝ (q t w)) →
      (∀ t w x, ‖q t w x‖ ≤ M w) →
      (∀ t w x, ‖fderiv ℝ (q t w) x‖ ≤ M w * (japaneseBracket x)⁻¹) →
      Measurable v → MemLp v 2 (τ.prod volume) →
      let c := fun p : ST ↦ weylPairIntegral σ ν
        (adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B p.1) (q p.1))
        (fun x ↦ v (p.1, x)) p.2
      MemLp c 2 (τ.prod volume) ∧ lpNorm c 2 (τ.prod volume) ≤ C * lpNorm v 2 (τ.prod volume) := by
  intro B σ
  obtain ⟨D, _, hAm, hA, hdm, _, _, hd₀, hd₁, _, hI⟩ :=
    exists_adjoint_graph_drift_envelope hr hrR hn hψ hs hd hslo hdlo
  let A (z : Space) := D * japaneseBracket z ^ (-8 : ℤ)
  let a (z : Space) := A z * (2 * japaneseBracket z) ^ 2
  let b (w : Space) := M w * (2 * japaneseBracket w)
  let G (p : Space × Space) := 2 * (a p.1 * b p.2)
  let shift (p : Space × Space) := p.1 + p.2
  let : SFinite σ := inferInstanceAs (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  have hAi : Integrable a σ := hI 2 (by decide)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have ha : Measurable a := hAm.mul ((measurable_const.mul hJ).pow_const 2)
  have hb : Measurable b := hMm.mul (measurable_const.mul hJ)
  have hGm : Measurable G := measurable_const.mul ((ha.comp measurable_fst).mul (hb.comp measurable_snd))
  have hGi : Integrable G (σ.prod ν) := (hAi.mul_prod hMi).const_mul 2
  have hG (p : Space × Space) : 0 ≤ G p := by
    dsimp [G, a, b]
    positivity [hA p.1, hM p.2, japaneseBracket_pos p.2]
  refine ⟨∫ p, G p ∂(σ.prod ν), integral_nonneg hG, ?_⟩
  intro τ _ q v hqm hq hq₀ hq₁ hv hv₂ c
  let K (p : ST × (Space × Space)) :=
    adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B p.1.1) (q p.1.1) p.2
      (p.1.2 - (1 / 2 : ℝ) • shift p.2) * v (p.1.1, p.1.2 - shift p.2)
  have hKm : Measurable K := by
    let η (p : ST × (Space × Space)) := p.1.2 - (1 / 2 : ℝ) • shift p.2
    have hη : Measurable η := by dsimp [η, shift]; fun_prop
    have hdPos := hdm.comp (show Measurable (fun p : ST × (Space × Space) ↦
      (p.1.1, p.2.1, η p + (1 / 2 : ℝ) • p.2.2)) by fun_prop)
    have hdNeg := hdm.comp (show Measurable (fun p : ST × (Space × Space) ↦
      (p.1.1, p.2.1, η p - (1 / 2 : ℝ) • p.2.2)) by fun_prop)
    have hqPos := hqm.comp (show Measurable (fun p : ST × (Space × Space) ↦
      (p.1.1, p.2.2, η p + (1 / 2 : ℝ) • p.2.1)) by fun_prop)
    have hqNeg := hqm.comp (show Measurable (fun p : ST × (Space × Space) ↦
      (p.1.1, p.2.2, η p - (1 / 2 : ℝ) • p.2.1)) by fun_prop)
    exact ((hdPos.mul hqNeg).sub (hqPos.mul hdNeg)).mul (hv.comp
      (show Measurable (fun p : ST × (Space × Space) ↦ (p.1.1, p.1.2 - shift p.2)) by
        dsimp [shift]; fun_prop))
  have hcm : Measurable c := hKm.stronglyMeasurable.integral_prod_right'.measurable
  refine memLp_adjoint_commutator_of_slices (integral_nonneg hG) hv hcm hv₂
    (.of_forall fun t ht ↦ ?_)
  have hKt : Measurable (fun p : Space × (Space × Space) ↦ K ((t, p.1), p.2)) :=
    hKm.comp (by fun_prop)
  have hvt : Measurable (fun x ↦ v (t, x)) := hv.comp measurable_prodMk_left
  exact (memLp_integral_of_norm_le_parametric_shift (s := shift) (K := fun x p ↦ K ((t, x), p))
    (measurable_fst.add measurable_snd) hKt hGm hGi hG hvt ht (fun x p ↦ by
      change ‖_ * _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_graph_drift_commutator_le hA hM (hd₀ t) (hd₁ t) (hq t) (hq₀ t) (hq₁ t) _ _ _)
        (norm_nonneg _))).2

/-- A bounded unweighted drift row gains a factor of the time scale in the
joint norm. -/
theorem lpNorm_time_weight_drift_le {τ : Measure ℝ} {H : ℝ → ℝ} {δ : ℝ}
    {c : ST → ℂ} (hc : MemLp c 2 (τ.prod volume)) (hHm : Measurable H)
    (hδ : 0 ≤ δ) (hH : ∀ᵐ p ∂τ.prod (volume : Measure Space), |H p.1| ≤ δ) :
    MemLp (fun p : ST ↦ H p.1 • c p) 2 (τ.prod volume) ∧
      lpNorm (fun p : ST ↦ H p.1 • c p) 2 (τ.prod volume) ≤ δ * lpNorm c 2 (τ.prod volume) := by
  have hm := (hHm.comp measurable_fst).aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hdom : ∀ᵐ p ∂τ.prod (volume : Measure Space), ‖H p.1 • c p‖ ≤ ‖(δ • c) p‖ :=
    hH.mono fun p hp ↦ by
      change ‖H p.1 • c p‖ ≤ ‖δ • c p‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hmajor := hc.const_smul δ
  refine ⟨hmajor.mono hm hdom, ?_⟩
  have hle := ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae (μ := τ.prod volume) hm hdom)
  simp only [toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hδ] at hle
  exact hle

/-- On Schwartz coefficient slices the graph bracket uses the Fourier
amplitude of transport with its half-divergence correction. -/
theorem graph_drift_commutator_eq_spatial_drift_commutator
    (B : Fin 3 → ST → ℝ) (t : ℝ) (b : Fin 3 → 𝓢(Space, ℂ))
    (hb : ∀ i y, b i y = (B i (t, y) : ℂ)) (q : Space → Space → ℂ)
    (p : Space × Space) (x : Space) :
    adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B t) q p x =
      adjointWeylCommutatorAmplitude (adjointSpatialDriftAmplitude b) q p x := by
  simp only [adjointWeylCommutatorAmplitude, weylComposeAmplitude,
    adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B t b (fun i ↦ funext (hb i))]

/-- For an order-zero test and an order-one skew drift, the first correction
and the order-minus-one error of the exact ordered commutator. Taking
`r = -1` bounds the unweighted error by a decaying input weight. -/
theorem physical_drift_commutator_expansion {μ ν : Measure Space}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d q : Space → Space → ℂ} {v : Space → ℂ} (r : ℝ)
    (hd : WeylAmplitudeBounds d 1) (hq : WeylAmplitudeBounds q 0)
    (hμ : Integrable (weylPairMoment r (-1)) μ)
    (hν : Integrable (weylPairMoment r (-1)) ν)
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    (∀ x, weylFourierOp μ d (weylFourierOp ν q v) x -
        weylFourierOp ν q (weylFourierOp μ d v) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude d q p y / Complex.I) v x +
        weylCommutatorRemainder μ ν d q v x) ∧
    MemLp (fun x ↦ japaneseBracket x ^ (r + 1) • weylCommutatorRemainder μ ν d q v x) 2 volume ∧
    lpNorm (fun x ↦ japaneseBracket x ^ (r + 1) • weylCommutatorRemainder μ ν d q v x) 2 volume ≤
      (2 * (((hd.C₂ * hq.C₀ + hd.C₀ * hq.C₂) / 8 + hd.C₁ * hq.C₁ / 4) *
        ((∫ z, weylPairMoment r (-1) z ∂μ) * (∫ z, weylPairMoment r (-1) z ∂ν)))) *
      lpNorm (fun x ↦ japaneseBracket x ^ r • v x) 2 volume := by
  have ho : (1 : ℝ) + 0 - 2 = -1 := by norm_num
  simpa only [ho, sub_neg_eq_add] using weyl_fourier_commutator_expansion r hd hq
    (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) (ho.symm ▸ hμ) (ho.symm ▸ hν) hv hvc

/-- A Cartesian component of the Hamilton field acts by the spatial
directional derivative minus the covariable derivative against the spatial
gradient of the drift coefficient. The complex test gradient is represented
by its real and imaginary vectors. -/
theorem weyl_pair_poisson_linearDrift_hamilton {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    (β : Space → ℂ) (q : Space → Space → ℂ) (e y ξ g₁ g₂ : Space)
    (hβ : Integrable β μ) (hβm : Integrable (fun z ↦ ‖z‖ * ‖β z‖) μ)
    (hq : Integrable (fun z ↦ q z ξ) ν)
    (hqm : Integrable (fun z ↦ ‖z‖ * ‖q z ξ‖) ν)
    (hqm₀ : Measurable (Function.uncurry q)) (hqd : ∀ z, Differentiable ℝ (q z))
    (hDm : Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) ξ p.2))
    {M : Space → ℝ} (hM : Integrable M ν)
    (hD : ∀ w x, ‖fderiv ℝ (q w) x‖ ≤ M w)
    (hgrad : HasFDerivAt (weylShiftSymbol ν q y)
      ((Complex.ofRealCLM.comp (innerSL ℝ g₁)) +
        Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ g₂))) ξ) :
    weylPairShiftSymbol μ ν (weylPairPoissonAmplitude (linearDriftAmplitude β e) q) y ξ =
      weylShiftSymbol μ (fun z _ ↦ β z) y 0 *
        deriv (fun t : ℝ ↦ weylShiftSymbol ν q (y + t • e) ξ) 0 -
      (inner ℝ e ξ : ℂ) *
        (deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β z) (y + t • g₁) 0) 0 +
          Complex.I * deriv (fun t : ℝ ↦ weylShiftSymbol μ (fun z _ ↦ β z) (y + t • g₂) 0) 0) := by
  have hp : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hβi : Integrable (fun z ↦ radianPhase y z * β z) μ :=
    hβ.norm.mono' (hp.aestronglyMeasurable.mul hβ.aestronglyMeasurable)
      (.of_forall fun z ↦ by rw [norm_mul, norm_radianPhase, one_mul])
  have hweighted {ρ : Measure Space} {f : Space → ℂ} {g : Space}
      (hf : Integrable f ρ) (hfm : Integrable (fun z ↦ ‖z‖ * ‖f z‖) ρ) :
      Integrable (fun z ↦ radianPhase y z * (Complex.I * (inner ℝ g z : ℂ) * f z)) ρ := by
    refine (hfm.const_mul ‖g‖).mono' ?_ (.of_forall fun z ↦ ?_)
    · have he : Measurable (fun z : Space ↦ Complex.I * (inner ℝ g z : ℂ)) := by fun_prop
      exact hp.aestronglyMeasurable.mul (he.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    · simp only [norm_mul, norm_radianPhase, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _)
  have hfreq (z : Space) : HasDerivAt (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • z))
      (∫ w, radianPhase y w * fderiv ℝ (q w) ξ z ∂ν) 0 := by
    refine hasDerivAt_weylShiftSymbol_frequency (s := univ) (bound := fun w ↦ M w * ‖z‖)
      univ_mem (.of_forall fun t ↦
        (hqm₀.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hq
      (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun w t _ ↦ ?_) (hM.mul_const _) (.of_forall fun w t _ ↦ hqd w _)
    exact ((fderiv ℝ (q w) (ξ + t • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hD w _) (norm_nonneg _))
  have hpair : Integrable (fun p : Space × Space ↦
      (radianPhase y p.1 * (Complex.I * (inner ℝ e ξ : ℂ) * β p.1)) *
        (radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1)) (μ.prod ν) := by
    let a := Complex.I * (inner ℝ e ξ : ℂ)
    let left (z : Space) := radianPhase y z * (a * β z)
    have hleft : AEStronglyMeasurable left μ := by
      have h := (hβi.const_mul a).aestronglyMeasurable
      refine h.congr (.of_forall fun z ↦ ?_)
      change a * (radianPhase y z * β z) = left z
      simp only [left, mul_left_comm]
    let right (p : Space × Space) := radianPhase y p.2 * fderiv ℝ (q p.2) ξ p.1
    have hright : Measurable right := (hp.comp measurable_snd).mul (hDm.comp measurable_swap)
    refine ((hβm.mul_prod hM).const_mul ‖a‖).mono'
      (hleft.comp_fst.mul hright.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    change ‖left p.1 * right p‖ ≤ ‖a‖ * ((‖p.1‖ * ‖β p.1‖) * M p.2)
    simp only [left, right, norm_mul, norm_radianPhase, one_mul]
    calc
      _ ≤ (‖a‖ * ‖β p.1‖) * (M p.2 * ‖p.1‖) :=
        mul_le_mul_of_nonneg_left
          (((fderiv ℝ (q p.2) ξ).le_opNorm p.1).trans
            (mul_le_mul_of_nonneg_right (hD p.2 ξ) (norm_nonneg _))) (by positivity)
      _ = _ := by ring
  have hξ (z : Space) : deriv (fun t : ℝ ↦ weylShiftSymbol ν q y (ξ + t • z)) 0 =
      (inner ℝ g₁ z : ℂ) + Complex.I * (inner ℝ g₂ z : ℂ) := by
    have hl := ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add ξ
    have hbase : HasFDerivAt (weylShiftSymbol ν q y)
        ((Complex.ofRealCLM.comp (innerSL ℝ g₁)) +
          Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ g₂))) (ξ + (0 : ℝ) • z) := by
      simpa only [zero_smul, add_zero] using hgrad
    have h := (hbase.comp_hasDerivAt (0 : ℝ) hl).deriv
    rw [one_smul] at h
    exact h
  rw [weyl_pair_poisson_linearDrift_symbol β q e y ξ hβi (hweighted hq hqm) hpair,
    ← (hasDerivAt_weylShiftSymbol_space y ξ e hq hqm).deriv,
    integral_linearDrift_frequency_term β q e y ξ hpair hfreq,
    (hasDerivAt_weylShiftSymbol_space (q := fun z _ ↦ β z) y 0 g₁ hβ hβm).deriv,
    (hasDerivAt_weylShiftSymbol_space (q := fun z _ ↦ β z) y 0 g₂ hβ hβm).deriv]
  simp_rw [hξ]
  rw [← integral_const_mul, ← integral_add (hweighted hβ hβm) ((hweighted hβ hβm).const_mul _),
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun _ ↦ by ring

/-- A fixed covariable support in the scaled frequency yields a uniform
order-minus-one first derivative for the Fourier density of the test. -/
theorem exists_scaled_annular_test_fourier_envelope {K : Set Space} (hK : IsCompact K)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ {q : Space → Space → ℂ},
      ContDiff ℝ ∞ (Function.uncurry q) →
      (∀ ξ, tsupport (fun y ↦ q y ξ) ⊆ K) →
      (∀ y ξ, R < ‖ξ‖ → q y ξ = 0) →
      (∀ n ≤ 8, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (q x) ξ) y‖ ≤ L) →
      (∀ n ≤ 8, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (q x)) ξ) y‖ ≤ L) →
      ∀ {H : ℝ}, 0 ≤ H → H ≤ 1 → ∀ z,
      let a := fun ξ : Space ↦ windowSpatialFourier q z (H • ξ)
      Differentiable ℝ a ∧
      (∀ ξ, ‖a ξ‖ ≤ C * japaneseBracket z ^ (-8 : ℤ)) ∧
      ∀ ξ, ‖fderiv ℝ a ξ‖ ≤ (C * japaneseBracket z ^ (-8 : ℤ)) * (japaneseBracket ξ)⁻¹ := by
  obtain ⟨D, hD, hdec⟩ := exists_window_spatial_fourier_decay hK
  refine ⟨(1 + R) * (D * L), by positivity, ?_⟩
  intro q hq hsup hzero h₀ h₁ h₂ H hH hH₁ z a
  have hw (ξ : Space) := hdec hL hq hsup h₀ h₁ h₂ z ξ
  have hD₀ : 0 ≤ D * L := mul_nonneg hD hL
  have hA : 0 ≤ D * L * japaneseBracket z ^ (-8 : ℤ) :=
    mul_nonneg hD₀ (zpow_nonneg (japaneseBracket_pos z).le _)
  have hs (ξ : Space) : DifferentiableAt ℝ (windowSpatialFourier q z) ξ :=
    (window_spatial_fourier_z_derivatives hK hq hsup z ξ).1.differentiableAt
  refine ⟨(fun ξ ↦ (hs (H • ξ)).comp ξ (differentiableAt_id.const_smul H)), ?_, ?_⟩
  · intro ξ
    exact (hw (H • ξ)).1.trans (by
      rw [mul_assoc (1 + R)]
      exact le_mul_of_one_le_left hA (show 1 ≤ 1 + R by linarith only [hR]))
  intro ξ
  change ‖fderiv ℝ (fun η : Space ↦ windowSpatialFourier q z (H • η)) ξ‖ ≤ _
  rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hH]
  by_cases hξ : R < ‖H • ξ‖
  · have hz : windowSpatialFourier q z =ᶠ[𝓝 (H • ξ)] (0 : Space → ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with η hη
      have he : (fun y ↦ q y η) = 0 := funext fun y ↦ hzero y η hη
      simp only [windowSpatialFourier, he, Real.fourier_eq, Pi.zero_apply, smul_zero, integral_zero]
    rw [hz.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity [japaneseBracket_pos z, japaneseBracket_pos ξ]
  · have hj : H * japaneseBracket ξ ≤ 1 + R := by
      have hb : japaneseBracket ξ ≤ 1 + ‖ξ‖ := by
        simpa [japaneseBracket, norm_zero] using japaneseBracket_add_le (0 : Space) ξ
      have hh : H * ‖ξ‖ ≤ R := by
        simpa only [norm_smul, Real.norm_of_nonneg hH] using le_of_not_gt hξ
      calc
        _ ≤ H * (1 + ‖ξ‖) := mul_le_mul_of_nonneg_left hb hH
        _ ≤ _ := by linarith only [hH₁, hh]
    refine (mul_le_mul_of_nonneg_left (hw (H • ξ)).2.1 hH).trans ?_
    rw [← le_div_iff₀ (japaneseBracket_pos ξ)] at hj
    calc
      _ ≤ ((1 + R) / japaneseBracket ξ) * (D * L * japaneseBracket z ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right hj hA
      _ = _ := by ring

/-- The covariance drift row is the negative of the entrywise commutator
with the scalar drift. Uniform entrywise test bounds yield a single constant
for both rows and the scaled estimate follows for any time weight. -/
theorem exists_memLp_frozen_graph_drift_rows
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {ν : Measure Space} [SFinite ν] {M : Space → ℝ}
    (hMm : Measurable M) (hM : ∀ w, 0 ≤ M w)
    (hMi : Integrable (fun w ↦ M w * (2 * japaneseBracket w)) ν) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ]
      {q : ℝ → Space → Space → Matrix (Fin 2) (Fin 2) ℂ} {v : Fin 2 → ST → ℂ},
      (∀ i j, Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2 i j)) →
      (∀ t w i j, Differentiable ℝ (fun ξ ↦ q t w ξ i j)) →
      (∀ t w ξ i j, ‖q t w ξ i j‖ ≤ M w) →
      (∀ t w ξ i j, ‖fderiv ℝ (fun η ↦ q t w η i j) ξ‖ ≤ M w * (japaneseBracket ξ)⁻¹) →
      (∀ j, Measurable (v j)) → (∀ j, MemLp (v j) 2 (τ.prod volume)) →
      let c := fun (i : Fin 2) (p : ST) ↦ -(∑ j : Fin 2, weylPairIntegral σ ν
        (adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B p.1)
          (fun z ξ ↦ q p.1 z ξ i j)) (fun x ↦ v j (p.1, x)) p.2)
      ∀ i, (MemLp (c i) 2 (τ.prod volume) ∧
        lpNorm (c i) 2 (τ.prod volume) ≤ C * ∑ j, lpNorm (v j) 2 (τ.prod volume)) ∧
      ∀ {H : ℝ → ℝ} {δ : ℝ}, Measurable H → 0 ≤ δ →
        (∀ᵐ p ∂τ.prod (volume : Measure Space), |H p.1| ≤ δ) →
        let f := fun p : ST ↦ H p.1 • c i p
        MemLp f 2 (τ.prod volume) ∧
          lpNorm f 2 (τ.prod volume) ≤ δ * C * ∑ j, lpNorm (v j) 2 (τ.prod volume) := by
  intro B σ
  obtain ⟨C, hC, hscalar⟩ := exists_memLp_graph_drift_commutator
    hr hrR hn hψ hs hd hslo hdlo hMm hM hMi
  refine ⟨C, hC, ?_⟩
  intro τ _ q v hqm hq hq₀ hq₁ hvm hv c i
  let a (j : Fin 2) (p : ST) := weylPairIntegral σ ν
    (adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B p.1)
      (fun z ξ ↦ q p.1 z ξ i j)) (fun x ↦ v j (p.1, x)) p.2
  have ha (j : Fin 2) := hscalar (τ := τ) (q := fun t z ξ ↦ q t z ξ i j)
    (hqm i j) (fun t w ↦ hq t w i j) (fun t w ξ ↦ hq₀ t w ξ i j)
    (fun t w ξ ↦ hq₁ t w ξ i j) (hvm j) (hv j)
  have he : c i = -(∑ j, a j) := by
    funext p
    simp only [c, a, Pi.neg_apply, Finset.sum_apply]
  have hc : MemLp (c i) 2 (τ.prod volume) := by
    rw [he]
    exact (memLp_finsetSum' _ fun j _ ↦ (ha j).1).neg
  have hb : lpNorm (c i) 2 (τ.prod volume) ≤ C * ∑ j, lpNorm (v j) 2 (τ.prod volume) := by
    rw [he, lpNorm_neg, Finset.mul_sum]
    exact (lpNorm_sum_le (fun j _ ↦ (ha j).1) (by norm_num)).trans
      (Finset.sum_le_sum fun j _ ↦ (ha j).2)
  refine ⟨⟨hc, hb⟩, ?_⟩
  intro H δ hHm hδ hH f
  obtain ⟨hf, hfb⟩ := lpNorm_time_weight_drift_le hc hHm hδ hH
  exact ⟨hf, (hfb.trans (mul_le_mul_of_nonneg_left hb hδ)).trans_eq (mul_assoc _ _ _).symm⟩

/-- On the Schwartz core the graph Weyl action equals the Fourier transform
of the physical symmetrized drift. -/
theorem fourier_spatial_drift_eq_graph_weyl
    (B : Fin 3 → ST → ℝ) (t : ℝ) (b : Fin 3 → 𝓢(Space, ℂ))
    (hb : ∀ i y, b i y = (B i (t, y) : ℂ)) (u : 𝓢(Space, ℂ)) (x : Space) :
    (𝓕 (adjointSpatialDriftSlice b u) : 𝓢(Space, ℂ)) x =
      weylFourierOp (Measure.map (adjointAngularFrequency (n := 3)) volume)
        (adjointGraphDriftAmplitude B t)
        (fun ξ ↦ (𝓕 u : 𝓢(Space, ℂ)) (adjointAngularFrequency.symm ξ))
        (adjointAngularFrequency x) := by
  rw [fourier_adjointSpatialDriftSlice]
  congr 1
  funext z ξ
  exact (adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B t b
    (fun i ↦ funext (hb i)) z ξ).symm

private theorem exists_uniform_annular_spatial_jets
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set P} {K J : Set Space} {f : P × Space × Space → E}
    (hA : IsCompact A) (hK : IsCompact K) (hJ : IsCompact J)
    (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ p ∈ A, ∀ y ξ, y ∉ K ∨ ξ ∉ J → f (p, y, ξ) = 0) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ n ≤ 8, ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x ↦ f (p, x, ξ)) y‖ ≤ C := by
  have hb (n : Fin 9) : ∃ C : ℝ, ∀ v ∈ A ×ˢ (K ×ˢ J),
      ‖iteratedFDeriv ℝ (n : ℕ) f v‖ ≤ C :=
    (hA.prod (hK.prod hJ)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using hb
  refine ⟨∑ n, max 0 (C n), Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _), ?_⟩
  intro p hp n hn y ξ
  by_cases hyξ : y ∈ K ∧ ξ ∈ J
  · let L : Space →L[ℝ] P × Space × Space :=
      (ContinuousLinearMap.inr ℝ P (Space × Space)).comp (ContinuousLinearMap.inl ℝ Space Space)
    let g := fun w : P × Space × Space ↦ f ((p, 0, ξ) + w)
    have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
    have he : (fun x ↦ f (p, x, ξ)) = g ∘ L := by
      funext x
      simp [g, L]
    have hL : ‖L‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ P _)).trans
          (ContinuousLinearMap.norm_inl_le_one ℝ Space Space))
    let j : Fin 9 := ⟨n, Nat.lt_succ_of_le hn⟩
    rw [he, L.iteratedFDeriv_comp_right hg y (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
    have hg' : iteratedFDeriv ℝ n g (L y) = iteratedFDeriv ℝ n f (p, y, ξ) := by
      rw [iteratedFDeriv_comp_add_left]
      simp [L]
    rw [hg']
    exact (hC j (p, y, ξ) ⟨hp, hyξ⟩).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ j)))
  · have hv : iteratedFDeriv ℝ n (fun x ↦ f (p, x, ξ)) y = 0 := by
      by_cases hξ : ξ ∈ J
      · have hc : tsupport (fun x ↦ f (p, x, ξ)) ⊆ K :=
          closure_minimal (fun x hx ↦ by
            by_contra hxK
            exact hx (hzero p hp x ξ (Or.inl hxK))) hK.isClosed
        by_contra hz
        exact hyξ ⟨hc (support_iteratedFDeriv_subset n hz), hξ⟩
      · rw [show (fun x ↦ f (p, x, ξ)) = (0 : Space → E) from
          funext fun x ↦ hzero p hp x ξ (Or.inr hξ)]
        cases n with
        | zero =>
          ext v
          rw [iteratedFDeriv_zero_apply]
          rfl
        | succ n =>
          rw [show (0 : Space → E) = (fun _ ↦ (0 : E)) from rfl, iteratedFDeriv_succ_const]
          rfl
    rw [hv, norm_zero]
    exact Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)

private theorem contDiff_annular_frequency_fderiv
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : P × Space × Space → E}
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun p : P × Space × Space ↦ fderiv ℝ (fun ξ ↦ q (p.1, p.2.1, ξ)) p.2.2) := by
  have h : ContDiff ℝ ∞ (fun p : (P × Space × Space) × Space ↦ q (p.1.1, p.1.2.1, p.2)) :=
    hq.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  apply h.fderiv (contDiff_snd.comp contDiff_snd)
  exact le_rfl

/-- Compact smooth parameter families, including a period cell for the fast
angle, provide uniform Weyl envelopes for their evaluated fixed-annulus tests. -/
theorem exists_compact_annular_test_fourier_envelope
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K J : Set Space} {f : P × Space × Space → ℂ}
    (hA : IsCompact A) (hK : IsCompact K) (hJ : IsCompact J)
    (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ p ∈ A, ∀ y ξ, y ∉ K ∨ ξ ∉ J → f (p, y, ξ) = 0) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ {H : ℝ}, 0 ≤ H → H ≤ 1 → ∀ z,
      let a := fun ξ : Space ↦ windowSpatialFourier (fun y η ↦ f (p, y, η)) z (H • ξ)
      Differentiable ℝ a ∧
      (∀ ξ, ‖a ξ‖ ≤ C * japaneseBracket z ^ (-8 : ℤ)) ∧
      ∀ ξ, ‖fderiv ℝ a ξ‖ ≤ (C * japaneseBracket z ^ (-8 : ℤ)) * (japaneseBracket ξ)⁻¹ := by
  let f₁ (v : P × Space × Space) := fderiv ℝ (fun ξ ↦ f (v.1, v.2.1, ξ)) v.2.2
  let f₂ (v : P × Space × Space) := fderiv ℝ (fun ξ ↦ f₁ (v.1, v.2.1, ξ)) v.2.2
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_annular_frequency_fderiv hf
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_annular_frequency_fderiv hf₁
  have hz₁ (p : P) (hp : p ∈ A) (y ξ : Space) (hz : y ∉ K ∨ ξ ∉ J) : f₁ (p, y, ξ) = 0 := by
    have hloc : (fun η ↦ f (p, y, η)) =ᶠ[𝓝 ξ] (0 : Space → ℂ) := by
      rcases hz with hy | hξ
      · exact .of_forall fun η ↦ hzero p hp y η (Or.inl hy)
      · filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds hξ] with η hη
        exact hzero p hp y η (Or.inr hη)
    dsimp only [f₁, f₂]
    rw [hloc.fderiv_eq (𝕜 := ℝ), fderiv_zero, Pi.zero_apply]
  have hz₂ (p : P) (hp : p ∈ A) (y ξ : Space) (hz : y ∉ K ∨ ξ ∉ J) : f₂ (p, y, ξ) = 0 := by
    have hloc : (fun η ↦ f₁ (p, y, η)) =ᶠ[𝓝 ξ] 0 := by
      rcases hz with hy | hξ
      · exact .of_forall fun η ↦ hz₁ p hp y η (Or.inl hy)
      · filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds hξ] with η hη
        exact hz₁ p hp y η (Or.inr hη)
    change fderiv ℝ (fun η ↦ f₁ (p, y, η)) ξ = 0
    rw [hloc.fderiv_eq (𝕜 := ℝ), fderiv_zero, Pi.zero_apply]
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_uniform_annular_spatial_jets hA hK hJ hf hzero
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_uniform_annular_spatial_jets hA hK hJ hf₁ hz₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_uniform_annular_spatial_jets hA hK hJ hf₂ hz₂
  obtain ⟨R, hR, hRJ⟩ := hJ.isBounded.exists_pos_norm_le
  obtain ⟨C, hC, hbound⟩ := exists_scaled_annular_test_fourier_envelope hK hR.le
    (show 0 ≤ C₀ + C₁ + C₂ by positivity)
  refine ⟨C, hC, fun p hp ↦ hbound (q := fun y ξ ↦ f (p, y, ξ))
    (hf.comp (contDiff_const.prodMk contDiff_id))
    (fun ξ ↦ closure_minimal (fun y hy ↦ by
      by_contra hyK
      exact hy (hzero p hp y ξ (.inl hyK))) hK.isClosed)
    (fun y ξ hξ ↦ hzero p hp y ξ (.inr fun h ↦ (not_le_of_gt hξ) (hRJ ξ h)))
    (fun n hn y ξ ↦ (hb₀ p hp n hn y ξ).trans (by linarith only [hC₁, hC₂]))
    (fun n hn y ξ ↦ (hb₁ p hp n hn y ξ).trans (by linarith only [hC₀, hC₂]))
    (fun n hn y ξ ↦ (hb₂ p hp n hn y ξ).trans (by linarith only [hC₀, hC₁]))⟩

private theorem angular_decay_le (z : Space) :
    japaneseBracket (adjointAngularFrequency.symm z) ^ (-8 : ℤ) ≤
      (1 + 2 * Real.pi) ^ 8 * japaneseBracket z ^ (-8 : ℤ) := by
  let w : Space := adjointAngularFrequency.symm z
  have hz : z = (2 * Real.pi) • w := (adjointAngularFrequency.apply_symm_apply z).symm
  have hJ : japaneseBracket z ≤ 1 + ‖z‖ := by
    simpa [japaneseBracket, norm_zero] using japaneseBracket_add_le (0 : Space) z
  have hb : japaneseBracket z ≤ (1 + 2 * Real.pi) * japaneseBracket w := by
    refine hJ.trans ?_
    rw [hz, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, add_mul, one_mul]
    exact add_le_add (one_le_japaneseBracket w)
      (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket w) Real.two_pi_pos.le)
  have hL : 0 < 1 + 2 * Real.pi := by linarith only [Real.two_pi_pos]
  have hpow := pow_le_pow_left₀ (japaneseBracket_pos z).le hb 8
  have hi := inv_anti₀ (pow_pos (japaneseBracket_pos z) _) hpow
  rw [mul_pow, mul_inv] at hi
  simp only [zpow_neg, zpow_ofNat]
  have hh := mul_le_mul_of_nonneg_left hi (pow_pos hL 8).le
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_mul] at hh

private theorem measurable_angular_annular_fourier
    {P : Type*} [MeasurableSpace P] {f : P × Space × Space → ℂ}
    (hf : Measurable f) {p : ℝ → P} {H : ℝ → ℝ} (hp : Measurable p) (hH : Measurable H) :
    Measurable (fun x : ℝ × Space × Space ↦ windowSpatialFourier
      (fun y η ↦ f (p x.1, y, η)) (adjointAngularFrequency.symm x.2.1) (H x.1 • x.2.2)) := by
  let F (x : (P × Space) × Space) := 𝓕 (fun y ↦ f (x.1.1, y, x.1.2)) x.2
  let arg (x : ℝ × Space × Space) := ((p x.1, H x.1 • x.2.2), adjointAngularFrequency.symm x.2.1)
  have hF : Measurable F :=
    measurable_fourier_spatial_slices (u := fun (x : P × Space) y ↦ f (x.1, y, x.2))
      (hf.comp (show Measurable (fun x : (P × Space) × Space ↦ (x.1.1, x.2, x.1.2)) by fun_prop))
  have harg : Measurable arg :=
    (((hp.comp measurable_fst).prodMk ((hH.comp measurable_fst).smul measurable_snd.snd)).prodMk
      (adjointAngularFrequency.symm.measurable.comp measurable_snd.fst))
  change Measurable (F ∘ arg)
  exact hF.comp harg

/-- A smooth matrix test with fixed compact spatial and scaled covariable
supports has a uniform graph-drift bound on unweighted spacetime `L²`.
A compact parameter set can include any fixed period cell of the fast angle.
Multiplication by the scale gains its uniform bound on the time interval. -/
theorem exists_memLp_smooth_annular_graph_drift_rows
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {A : Set P} {K J : Set Space} {f : P × Space × Space → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCompact A) (hK : IsCompact K) (hJ : IsCompact J)
    (hf : ∀ i j, ContDiff ℝ ∞ (fun x ↦ f x i j))
    (hzero : ∀ p ∈ A, ∀ y ξ, y ∉ K ∨ ξ ∉ J → f (p, y, ξ) = 0)
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C ≥ 0, ∀ {τ : Measure ℝ} [SFinite τ] {p : ℝ → P} {H : ℝ → ℝ} {δ : ℝ}
      {v : Fin 2 → ST → ℂ},
      Measurable p → (∀ t, p t ∈ A) →
      Measurable H → (∀ t, H t ∈ Icc (0 : ℝ) 1) → 0 ≤ δ →
      (∀ᵐ t ∂τ.prod (volume : Measure Space), |H t.1| ≤ δ) →
      (∀ j, Measurable (v j)) → (∀ j, MemLp (v j) 2 (τ.prod volume)) →
      let q := fun t z ξ i j ↦ windowSpatialFourier (fun y η ↦ f (p t, y, η) i j)
        (adjointAngularFrequency.symm z) (H t • ξ)
      let c := fun (i : Fin 2) (p : ST) ↦ -(∑ j : Fin 2, weylPairIntegral σ σ
        (adjointWeylCommutatorAmplitude (adjointGraphDriftAmplitude B p.1)
          (fun z ξ ↦ q p.1 z ξ i j)) (fun x ↦ v j (p.1, x)) p.2)
      ∀ i, (MemLp (c i) 2 (τ.prod volume) ∧
          lpNorm (c i) 2 (τ.prod volume) ≤ C * ∑ j, lpNorm (v j) 2 (τ.prod volume)) ∧
        (MemLp (fun p : ST ↦ H p.1 • c i p) 2 (τ.prod volume) ∧
          lpNorm (fun p : ST ↦ H p.1 • c i p) 2 (τ.prod volume) ≤
            δ * C * ∑ j, lpNorm (v j) 2 (τ.prod volume)) := by
  intro B σ
  have henv (i j : Fin 2) := exists_compact_annular_test_fourier_envelope hA hK hJ (hf i j)
    (fun p hp y ξ h ↦ congrFun (congrFun (hzero p hp y ξ h) i) j)
  choose D hD hDq using henv
  let U := ∑ i, ∑ j, D i j
  let L := 1 + 2 * Real.pi
  let M (z : Space) := (U * L ^ 8) * japaneseBracket z ^ (-8 : ℤ)
  have hU : 0 ≤ U := Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hD i j))
  have hUL : 0 ≤ U * L ^ 8 := mul_nonneg hU (by positivity)
  have hM : ∀ z, 0 ≤ M z := fun z ↦ mul_nonneg hUL (zpow_nonneg (japaneseBracket_pos z).le _)
  have hMm : Measurable M := measurable_const.mul (by
    simpa only [Real.rpow_intCast] using (continuous_japaneseBracket_rpow (-8 : ℤ)).measurable)
  have hMi : Integrable (fun w ↦ M w * (2 * japaneseBracket w)) σ := by
    simpa only [pow_one] using integrable_adjoint_graph_drift_moment hUL (k := 1) (by decide)
  let : SFinite σ := inferInstanceAs (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  obtain ⟨C, hC, hb⟩ := exists_memLp_frozen_graph_drift_rows hr hrR hn hψ hs hd hslo hdlo hMm hM hMi
  refine ⟨C, hC, ?_⟩
  intro τ _ p H δ v hp hpA hHm hHI hδ hHδ hvm hv q c i
  have hqm (i j : Fin 2) :
      Measurable (fun x : ℝ × Space × Space ↦ q x.1 x.2.1 x.2.2 i j) :=
    measurable_angular_annular_fourier (f := fun x ↦ f x i j) (hf i j).continuous.measurable hp hHm
  have hDle (i j : Fin 2) : D i j ≤ U :=
    (Finset.single_le_sum (fun l _ ↦ hD i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg (fun k _ ↦ hD l k)) (Finset.mem_univ i))
  have hBnd t z i j := hDq i j (p t) (hpA t) (hHI t).1 (hHI t).2 (adjointAngularFrequency.symm z)
  have hmul z i j : D i j * japaneseBracket (adjointAngularFrequency.symm z) ^ (-8 : ℤ) ≤ M z := by
    refine (mul_le_mul_of_nonneg_right (hDle i j)
      (zpow_nonneg (japaneseBracket_pos _).le _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (angular_decay_le z) hU).trans_eq (mul_assoc _ _ _).symm
  obtain ⟨hrow, hscaled⟩ := hb (τ := τ) (q := q) hqm
    (fun t z i j ↦ (hBnd t z i j).1)
    (fun t z ξ i j ↦ ((hBnd t z i j).2.1 ξ).trans (hmul z i j))
    (fun t z ξ i j ↦ ((hBnd t z i j).2.2 ξ).trans
      (mul_le_mul_of_nonneg_right (hmul z i j) (inv_nonneg.mpr (japaneseBracket_pos ξ).le)))
    hvm hv i
  exact ⟨hrow, hscaled hHm hδ hHδ⟩

/-- Absolute second shift moments justify the two ordered Weyl compositions
on bounded Fourier profiles. In a skew drift covariance term the commutator
has the negative sign. -/
theorem drift_covariance_eq_neg_pair_of_moments
    {σ : Measure Space} [SFinite σ] {g q : Space → Space → ℂ}
    {A M : Space → ℝ} {v : Space → ℂ} {V : ℝ}
    (hgm : Measurable (Function.uncurry g)) (hqm : Measurable (Function.uncurry q))
    (hvm : Measurable v) (hv : ∀ x, ‖v x‖ ≤ V)
    (hA : ∀ z, 0 ≤ A z) (hM : ∀ z, 0 ≤ M z)
    (hg : ∀ z ξ, ‖g z ξ‖ ≤ A z * japaneseBracket ξ) (hq : ∀ z ξ, ‖q z ξ‖ ≤ M z)
    (hAi : Integrable (fun w ↦ A w * (2 * japaneseBracket w) ^ 2) σ)
    (hMi : Integrable (fun w ↦ M w * (2 * japaneseBracket w) ^ 2) σ) (x : Space) :
    weylFourierOp σ q (weylFourierOp σ g v) x - weylFourierOp σ g (weylFourierOp σ q v) x =
      -(weylPairIntegral σ σ (adjointWeylCommutatorAmplitude g q) v x) := by
  have hq₁ w ξ : ‖q w ξ‖ ≤ M w * japaneseBracket ξ :=
    (hq w ξ).trans (le_mul_of_one_le_right (hM w) (one_le_japaneseBracket ξ))
  have hqg := integrable_weylComposeAmplitude_of_second_moments hqm hgm hvm hv hM hA
    hq₁ hg hMi hAi x
  have hgq := integrable_weylComposeAmplitude_of_second_moments hgm hqm hvm hv hA hM
    hg hq₁ hAi hMi x
  simpa only [neg_sub] using congrArg Neg.neg (weyl_fourier_commutator_of_integrable
    (σ := σ) g q v x hgq hqg)

/-- Dividing the graph drift's Poisson amplitude by the Weyl factor `i`
gives the Poisson amplitude of its real Hamiltonian coefficient symbol. -/
theorem graph_drift_poisson_div_I (B : Fin 3 → ST → ℝ)
    (q : Space → Space → ℂ) (t : ℝ) (p : Space × Space) (ξ : Space) :
    weylPairPoissonAmplitude (adjointGraphDriftAmplitude B t) q p ξ / Complex.I =
      weylPairPoissonAmplitude (fun z x ↦ ∑ i : Fin 3,
        linearDriftAmplitude (fun w ↦ 𝓕 (fun y ↦ (B i (t, y) : ℂ))
          (adjointAngularFrequency.symm w)) (EuclideanSpace.basisFun (Fin 3) ℝ i) z x) q p ξ := by
  let d (z x : Space) := ∑ i : Fin 3,
    linearDriftAmplitude (fun w ↦ 𝓕 (fun y ↦ (B i (t, y) : ℂ))
      (adjointAngularFrequency.symm w)) (EuclideanSpace.basisFun (Fin 3) ℝ i) z x
  have he (z : Space) : adjointGraphDriftAmplitude B t z = fun x ↦ Complex.I * d z x := by
    funext x
    simp only [d, linearDriftAmplitude, EuclideanSpace.basisFun_inner,
      adjointGraphDriftAmplitude, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hder :
      fderiv ℝ (adjointGraphDriftAmplitude B t p.1) ξ p.2 =
        Complex.I * fderiv ℝ (d p.1) ξ p.2 := by
    have hd : DifferentiableAt ℝ (d p.1) ξ := by
      apply DifferentiableAt.fun_sum
      intro j _
      unfold linearDriftAmplitude
      exact (Complex.ofRealCLM.differentiableAt.comp ξ (innerSL ℝ _).differentiableAt).const_mul _
    have hh := hd.hasFDerivAt.const_mul Complex.I
    rw [he p.1, hh.fderiv]
    rfl
  change weylPairPoissonAmplitude (adjointGraphDriftAmplitude B t) q p ξ / Complex.I =
    weylPairPoissonAmplitude d q p ξ
  rw [weylPairPoissonAmplitude, hder, he]
  unfold weylPairPoissonAmplitude
  apply (div_eq_iff Complex.I_ne_zero).2
  ring

/-- The coefficient appearing in the Hamilton formula reconstructs the
actual graph coefficient by Fourier inversion on its Schwartz slice. -/
theorem weyl_shift_symbol_graph_drift_coefficient (B : Fin 3 → ST → ℝ)
    (t : ℝ) (i : Fin 3) (b : 𝓢(Space, ℂ))
    (hb : ∀ y, b y = (B i (t, y) : ℂ)) (y ξ : Space) :
    weylShiftSymbol (Measure.map (adjointAngularFrequency (n := 3)) volume)
      (fun z _ ↦ 𝓕 (fun x ↦ (B i (t, x) : ℂ)) (adjointAngularFrequency.symm z)) y ξ =
        (B i (t, y) : ℂ) := by
  have he : (fun x ↦ (B i (t, x) : ℂ)) = (b : Space → ℂ) := (funext hb).symm
  rw [weylShiftSymbol, integral_map_equiv adjointAngularFrequency, ← hb y, he]
  trans 𝓕⁻ (𝓕 (b : Space → ℂ)) y
  · rw [Real.fourierInv_eq']
    apply integral_congr_ae
    refine .of_forall fun z ↦ ?_
    have hz := (adjointAngularFrequency (n := 3)).symm_apply_apply z
    dsimp only
    rw [hz]
    simp only [radianPhase, adjointAngularFrequency_apply, real_inner_smul_right,
      real_inner_comm y z, smul_eq_mul]
  · rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

end NLW
