module

public import NLW.Acoustic.GraphAdjointExtension
public import NLW.Scalar.AdjointPhysicalDouble
import all NLW.Acoustic.GraphAdjointExtension
import all NLW.Acoustic.GraphComplexAdjoint
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointGraphConvergence
import NLW.Scalar.AnnularSeparation
import NLW.Scalar.FourierField
import Mathlib.Tactic.Ring

/-! # Fourier moments of the extended graph drift -/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- Angular Weyl amplitude of the Cartesian drift with its half-divergence correction.
The single midpoint factor is the average of the incoming and outgoing derivatives. -/
@[expose] def adjointGraphDriftAmplitude (B : Fin 3 → ST → ℝ) (a : ℝ) (z η : Space) : ℂ :=
  ∑ i, (𝓕 (fun y ↦ (B i (a, y) : ℂ)) (adjointAngularFrequency.symm z)) *
    ((η i : ℂ) * Complex.I)

/-- At output frequency `η` and shift `z`, the drift differentiates at
the incoming frequency and adds half the derivative of the coefficient. -/
theorem adjointGraphDriftAmplitude_sub_half_shift (B : Fin 3 → ST → ℝ)
    (a : ℝ) (z η : Space) :
    adjointGraphDriftAmplitude B a z (η - (1 / 2 : ℝ) • z) =
      ∑ i, (𝓕 (fun y ↦ (B i (a, y) : ℂ)) (adjointAngularFrequency.symm z)) *
        (((((η - z) i : ℝ) : ℂ) + (1 / 2 : ℂ) * (z i : ℂ)) * Complex.I) := by
  unfold adjointGraphDriftAmplitude
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The coefficient-function amplitude agrees with the physical drift
amplitude whenever its slices are supplied as Schwartz maps. -/
theorem adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude
    (B : Fin 3 → ST → ℝ) (a : ℝ) (b : Fin 3 → 𝓢(Space, ℂ))
    (hb : ∀ i, (b i : Space → ℂ) = fun y ↦ (B i (a, y) : ℂ)) (z η : Space) :
    adjointGraphDriftAmplitude B a z η = adjointSpatialDriftAmplitude b z η := by
  simp only [adjointGraphDriftAmplitude, adjointSpatialDriftAmplitude, adjointSpatialSkewAmplitude,
    SchwartzMap.fourier_coe, hb]

private def adjointGraphDriftMidpointCLM (B : Fin 3 → ST → ℝ) (a : ℝ) (z : Space) :
    Space →L[ℝ] ℂ :=
  ∑ i : Fin 3,
    (𝓕 (fun y ↦ (B i (a, y) : ℂ)) (adjointAngularFrequency.symm z) * Complex.I) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

private theorem adjointGraphDriftMidpointCLM_apply (B : Fin 3 → ST → ℝ)
    (a : ℝ) (z η : Space) :
    adjointGraphDriftMidpointCLM B a z η = adjointGraphDriftAmplitude B a z η := by
  simp only [adjointGraphDriftMidpointCLM, adjointGraphDriftAmplitude,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hp : EuclideanSpace.proj i η = η i := rfl
  rw [hp]
  ring

private theorem hasFDerivAt_adjointGraphDriftAmplitude (B : Fin 3 → ST → ℝ)
    (a : ℝ) (z η : Space) :
    HasFDerivAt (adjointGraphDriftAmplitude B a z) (adjointGraphDriftMidpointCLM B a z) η := by
  rw [← show (adjointGraphDriftMidpointCLM B a z : Space → ℂ) =
    adjointGraphDriftAmplitude B a z from funext (adjointGraphDriftMidpointCLM_apply B a z)]
  exact (adjointGraphDriftMidpointCLM B a z).hasFDerivAt

/-- The midpoint derivative replaces the midpoint by the increment, with the
same Fourier coefficients. -/
theorem fderiv_adjointGraphDriftAmplitude_apply (B : Fin 3 → ST → ℝ)
    (a : ℝ) (z η v : Space) :
    fderiv ℝ (adjointGraphDriftAmplitude B a z) η v = adjointGraphDriftAmplitude B a z v := by
  rw [(hasFDerivAt_adjointGraphDriftAmplitude B a z η).fderiv,
    adjointGraphDriftMidpointCLM_apply]

private theorem norm_adjointGraphDriftAmplitude_le {B : Fin 3 → ST → ℝ}
    {a : ℝ} {z : Space} {L : ℝ}
    (h : ∀ i, ‖𝓕 (fun y ↦ (B i (a, y) : ℂ)) (adjointAngularFrequency.symm z)‖ ≤ L)
    (η : Space) :
    ‖adjointGraphDriftAmplitude B a z η‖ ≤ 3 * L * ‖η‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (h 0)
  calc
    _ ≤ ∑ i : Fin 3, ‖(𝓕 (fun y ↦ (B i (a, y) : ℂ)) (adjointAngularFrequency.symm z)) *
        ((η i : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, L * ‖η‖ := Finset.sum_le_sum fun i _ ↦ by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
      exact mul_le_mul (h i) (PiLp.norm_apply_le η i) (norm_nonneg _) hL
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem graph_extended_drift_eq_zero_early {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (ψ : ST → ℝ) (i : Fin 3) {a : ℝ} (ha : a ≤ t₀) (x : Space) :
    graphAdjointExtendedDrift t₀ hr hrR ψ i (a, x) = 0 := by
  simp only [graphAdjointExtendedDrift, graphAdjointExtend, graphSourceExtend,
    ite_eq_right (not_lt.mpr ha), add_zero]

/-- At each differentiable spacetime point, the first graph time jet is the
classical derivative along the time slice with the spatial point fixed. -/
theorem hasDerivAt_graphAdjointTimeJet_one {f : ST → ℝ} {a : ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f (a, x)) :
    HasDerivAt (fun t ↦ f (t, x)) (graphAdjointTimeJet 1 f (a, x)) a := by
  have hslice : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  simp only [graphAdjointTimeJet, spacetimeBasisPartial, spacetimeBasisDirection_zero]
  exact hf.hasFDerivAt.comp_hasDerivAt a hslice

private theorem graph_extended_drift_time_jet_eq_zero_early {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (ψ : ST → ℝ) (i : Fin 3)
    {a : ℝ} (ha : a ≤ t₀) (x : Space) :
    graphAdjointTimeJet 1 (graphAdjointExtendedDrift t₀ hr hrR ψ i) (a, x) = 0 := by
  let B := graphAdjointExtendedDrift t₀ hr hrR ψ i
  change graphAdjointTimeJet 1 B (a, x) = 0
  by_cases hB : DifferentiableAt ℝ B (a, x)
  · have ht := hasDerivAt_graphAdjointTimeJet_one hB
    have hw : HasDerivWithinAt (fun t : ℝ ↦ B (t, x)) 0 (Iic a) a :=
      (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun t ht ↦ graph_extended_drift_eq_zero_early hr hrR ψ i ((mem_Iic.mp ht).trans ha) x)
        (mem_Iic.mpr le_rfl)
    exact (ht.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic a)).symm.trans
      (hw.derivWithin (uniqueDiffWithinAt_Iic a))
  · simp only [graphAdjointTimeJet, spacetimeBasisPartial, fderiv_zero_of_not_differentiableAt hB]
    rfl

private theorem graph_extended_drift_time_jet_support {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (ψ : ST → ℝ) (i : Fin 3) (a : ℝ) (m : Fin 2) :
    tsupport (fun x ↦ graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i) (a, x)) ⊆
      tsupport (graphSourceCutoff hr hrR) := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  have he (t : ℝ) (y : Space) (hy : y ∉ tsupport (graphSourceCutoff hr hrR)) :
      graphAdjointExtendedDrift t₀ hr hrR ψ i (t, y) = 0 := graph_adjoint_extend_eq_const hy
  fin_cases m
  · exact hx (he a x h)
  · have hl : graphAdjointExtendedDrift t₀ hr hrR ψ i =ᶠ[𝓝 (a, x)] (0 : ST → ℝ) :=
      Filter.mem_of_superset
        (((isClosed_closure : IsClosed (tsupport (graphSourceCutoff hr hrR))).isOpen_compl.preimage
          continuous_snd).mem_nhds (show (a, x) ∈ Prod.snd ⁻¹'
            (tsupport (graphSourceCutoff hr hrR))ᶜ from h))
        fun y hy ↦ he y.1 y.2 hy
    apply hx
    simp only [graphAdjointTimeJet, spacetimeBasisPartial, hl.fderiv_eq, fderiv_zero]
    rfl

/-- A single angular Fourier decay constant works for every drift coordinate
and for both the drift and its first time jet. -/
theorem exists_norm_fourier_graph_extended_drift_time_jet_le
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Fin 2) (i : Fin 3) (a : ℝ) (z : Space),
      ‖𝓕 (fun y ↦ (graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i)
        (a, y) : ℂ)) (adjointAngularFrequency.symm z)‖ ≤ C * japaneseBracket z ^ (-8 : ℤ) := by
  let K := tsupport (graphSourceCutoff hr hrR)
  have hK : IsCompact K := (graph_source_cutoff_spec hr hrR).2.1
  have hb (m : Fin 2) (i : Fin 3) :=
    (graph_adjoint_extended_metric_jets hr hrR (fun _ _ ↦ le_rfl)
      ((by decide : (0 : WithTop ℕ) ≤ 8).trans hn)
      hψ hw hd hwlo hdlo (m := m.val) (by omega)).1 i
  choose J hJ₀ hJ using fun m i ↦ (hb m i).bounds
  let L := ∑ m : Fin 2, ∑ i : Fin 3, ∑ j ∈ Finset.range 9, J m i j
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hJ₀ _ _ _
  have hLj (m : Fin 2) (i : Fin 3) (j : ℕ) (hj : j ≤ 8) : J m i j ≤ L :=
    (Finset.single_le_sum (fun k _ ↦ hJ₀ m i k) (Finset.mem_range.mpr (by omega))).trans
      ((Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hJ₀ m k l)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
          Finset.sum_nonneg fun j _ ↦ hJ₀ k l j) (Finset.mem_univ m)))
  let s := max 1 (2 * Real.pi)
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left ..)
  let M := compactFourierDecayConstant 4 K * L
  have hM : 0 ≤ M := by unfold M compactFourierDecayConstant; positivity
  refine ⟨M * s ^ (8 : ℕ), by positivity, ?_⟩
  intro m i a z
  let f := fun y ↦ graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i) (a, y)
  let ξ := adjointAngularFrequency.symm z
  change ‖𝓕 (Complex.ofRealCLM ∘ f) ξ‖ ≤ _
  by_cases ha : t₀ < a
  · have hf : ContDiff ℝ ∞ f := (hb m i).smooth a ha
    have hf₈ : ContDiff ℝ (2 * 4 : ℕ) (Complex.ofRealCLM ∘ f) :=
      (Complex.ofRealCLM.contDiff.comp hf).of_le (by simp)
    have hsub : Function.support (Complex.ofRealCLM ∘ f) ⊆ Function.support f :=
      fun _ hy hz ↦ hy (Complex.ofReal_eq_zero.mpr hz)
    have hsupp : tsupport (Complex.ofRealCLM ∘ f) ⊆ K :=
      (closure_mono hsub).trans
        (graph_extended_drift_time_jet_support hr hrR ψ i a m)
    have hjets (j : ℕ) (hj : j ≤ 2 * 4) (y : Space) :
        ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ f) y‖ ≤ L := by
      change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) y‖ ≤ L
      rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
      have hjn : (j : WithTop ℕ) ≤ 8 := by exact_mod_cast hj
      have hb' : ‖iteratedFDeriv ℝ j f y‖ ≤ J m i j := by
        simpa only [one_pow, mul_one] using hJ m i j (hjn.trans hn) a ha y
      exact hb'.trans (hLj m i j hj)
    have hdec := norm_fourier_le_compact_derivative_bound hK hf₈ hsupp hjets ξ
    change ‖𝓕 (Complex.ofRealCLM ∘ f) ξ‖ ≤ M * japaneseBracket ξ ^ (-8 : ℤ) at hdec
    have hz : adjointAngularFrequency ξ = z := adjointAngularFrequency.apply_symm_apply z
    have hbr : japaneseBracket z ≤ s * japaneseBracket ξ := by
      rw [← hz, japaneseBracket_adjointAngularFrequency, scalarBracketFrequency]
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg hs.le (japaneseBracket_pos ξ).le, ?_⟩
      rw [mul_pow s, japaneseBracket, Real.sq_sqrt (by positivity)]
      have hπ : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
      have hπs : 2 * Real.pi ≤ s := le_max_right ..
      have hs₁ : 1 ≤ s := le_max_left ..
      nlinarith only [pow_le_pow_left₀ hπ hπs 2, pow_le_pow_left₀ zero_le_one hs₁ 2,
        mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hπ hπs 2)) (sq_nonneg ‖ξ‖)]
    refine hdec.trans ?_
    rw [mul_assoc M]
    apply mul_le_mul_of_nonneg_left _ hM
    rw [zpow_neg, zpow_neg]
    have hpow : japaneseBracket z ^ (8 : ℕ) ≤ s ^ (8 : ℕ) * japaneseBracket ξ ^ (8 : ℕ) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (japaneseBracket_pos z).le hbr _
    change (japaneseBracket ξ ^ (8 : ℕ))⁻¹ ≤ s ^ (8 : ℕ) * (japaneseBracket z ^ (8 : ℕ))⁻¹
    rw [← one_div (japaneseBracket ξ ^ (8 : ℕ)), ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) 8)
      (pow_pos (japaneseBracket_pos z) 8)).mpr
    rw [one_mul]
    exact hpow
  · have hzero : f = 0 := by
      funext x
      fin_cases m
      · exact graph_extended_drift_eq_zero_early hr hrR ψ i (not_lt.mp ha) x
      · exact graph_extended_drift_time_jet_eq_zero_early hr hrR ψ i (not_lt.mp ha) x
    rw [hzero]
    change ‖𝓕 (0 : Space → ℂ) ξ‖ ≤ _
    simp only [Real.fourier_eq', Pi.zero_apply, smul_zero, integral_zero, norm_zero]
    positivity

private theorem measurable_adjointGraphDriftAmplitude {B : Fin 3 → ST → ℝ}
    (hB : ∀ i, Measurable (B i)) :
    Measurable (fun p : ℝ × Space × Space ↦ adjointGraphDriftAmplitude B p.1 p.2.1 p.2.2) := by
  have hF (i : Fin 3) : Measurable (fun p : ST ↦
      𝓕 (fun y ↦ (B i (p.1, y) : ℂ)) (adjointAngularFrequency.symm p.2)) := by
    simp only [Real.fourier_eq']
    have hm : Measurable (fun q : ST × Space ↦
        Complex.exp ((↑(-2 * Real.pi * inner ℝ q.2 (adjointAngularFrequency.symm q.1.2)) : ℂ) *
          Complex.I) • (B i (q.1.1, q.2) : ℂ)) := by
      have hz : Measurable (fun q : ST × Space ↦ adjointAngularFrequency.symm q.1.2) :=
        adjointAngularFrequency.symm.measurable.comp (measurable_snd.comp measurable_fst)
      have hi : Measurable (fun q : ST × Space ↦
          inner ℝ q.2 (adjointAngularFrequency.symm q.1.2)) :=
        (continuous_fst.inner continuous_snd : Continuous (fun p : Space × Space ↦
          inner ℝ p.1 p.2)).measurable.comp (measurable_snd.prodMk hz)
      have hv := Complex.continuous_ofReal.measurable.comp
        ((hB i).comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd : Measurable (Prod.snd : ST × Space → Space))))
      exact (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hi)).mul
          measurable_const)).smul hv
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  unfold adjointGraphDriftAmplitude
  apply Finset.measurable_sum
  intro i _
  exact ((hF i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((Complex.continuous_ofReal.measurable.comp
      ((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_snd.comp measurable_snd))).mul measurable_const)

private theorem measurable_graph_extended_drift_time_jet {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (m : Fin 2) (i : Fin 3) :
    Measurable (graphAdjointTimeJet m (graphAdjointExtendedDrift t₀ hr hrR ψ i)) := by
  let U : Set ST := Ioi t₀ ×ˢ univ
  let B := graphAdjointExtendedDrift t₀ hr hrR ψ i
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hB := (contDiffOn_graph_adjoint_extended_metric hr hrR hψ hw hd).1 i
  have hc : ContinuousOn (graphAdjointTimeJet m B) U := by
    fin_cases m
    · exact hB.continuousOn
    · change ContinuousOn (fun z ↦ fderiv ℝ B z (spacetimeBasisDirection 0)) U
      have hf : ContinuousOn (fderiv ℝ B) U := by
        intro z hz
        have hz' : ContDiffAt ℝ 0 (fderiv ℝ B) z :=
          (hB.contDiffAt (ho.mem_nhds hz)).fderiv_right (by simp)
        exact hz'.continuousAt.continuousWithinAt
      exact hf.clm_apply continuousOn_const
  have he : U.piecewise (graphAdjointTimeJet m B) (fun _ ↦ 0) = graphAdjointTimeJet m B := by
    funext z
    by_cases hz : z ∈ U
    · rw [piecewise_eq_of_mem U _ _ hz]
    · rw [piecewise_eq_of_notMem U _ _ hz]
      have ha : z.1 ≤ t₀ := not_lt.mp fun ha ↦ hz ⟨ha, mem_univ _⟩
      fin_cases m
      · exact (graph_extended_drift_eq_zero_early hr hrR ψ i ha z.2).symm
      · exact (graph_extended_drift_time_jet_eq_zero_early hr hrR ψ i ha z.2).symm
  rw [← he]
  exact hc.measurable_piecewise continuousOn_const ho.measurableSet

/-- In three dimensions, decay with eight inverse bracket powers gives all
angular absolute moments through order four. -/
theorem integrable_adjoint_graph_drift_moment {C : ℝ} (hC : 0 ≤ C)
    {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun z : Space ↦ (C * japaneseBracket z ^ (-8 : ℤ)) *
      (2 * japaneseBracket z) ^ k) (Measure.map (adjointAngularFrequency (n := 3)) volume) := by
  rw [adjoint_angular_shift_measure_eq_smul_volume]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  have hc : Continuous (fun z : Space ↦ japaneseBracket z) := by
    simpa only [Real.rpow_one] using continuous_japaneseBracket_rpow 1
  have hc₈ : Continuous (fun z : Space ↦ japaneseBracket z ^ (-8 : ℤ)) := by
    simpa only [Real.rpow_intCast] using continuous_japaneseBracket_rpow (-8 : ℤ)
  apply (integrable_japaneseBracket_neg_four.const_mul (C * 2 ^ k)).mono'
    (((continuous_const.mul hc₈).mul ((continuous_const.mul hc).pow k)).aestronglyMeasurable)
  refine .of_forall fun z ↦ ?_
  have hz := japaneseBracket_pos z
  change ‖(C * japaneseBracket z ^ (-8 : ℤ)) * (2 * japaneseBracket z) ^ k‖ ≤
    (C * 2 ^ k) * japaneseBracket z ^ (-4 : ℤ)
  have hnonneg : 0 ≤ (C * japaneseBracket z ^ (-8 : ℤ)) * (2 * japaneseBracket z) ^ k :=
    mul_nonneg (mul_nonneg hC (zpow_nonneg hz.le _))
      (pow_nonneg (mul_nonneg (by norm_num) hz.le) _)
  rw [Real.norm_of_nonneg hnonneg, mul_pow]
  calc
    _ = (C * 2 ^ k) * (japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z ^ k) := by ring
    _ = (C * 2 ^ k) * japaneseBracket z ^ (-8 + (k : ℤ)) := by
      rw [zpow_add₀ hz.ne', zpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by omega)) (by positivity)

/-- The graph drift and its time derivative have a common measurable envelope
for the first and second weighted drift commutators. -/
theorem exists_adjoint_graph_drift_envelope
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let q := adjointGraphDriftAmplitude B
    let qt := adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (B i))
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C : ℝ, 0 ≤ C ∧
      let A := fun z : Space ↦ C * japaneseBracket z ^ (-8 : ℤ)
      (Measurable A) ∧ (∀ z, 0 ≤ A z) ∧
      (Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2)) ∧
      (Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2)) ∧
      (∀ a z, Differentiable ℝ (q a z)) ∧
      (∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x) ∧
      (∀ a z x, ‖fderiv ℝ (q a z) x‖ ≤ A z) ∧
      (∀ a z x, ‖qt a z x‖ ≤ A z * japaneseBracket x) ∧
      ∀ k ≤ 4, Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ k) σ := by
  intro B q qt σ
  obtain ⟨C, hC, hdec⟩ := exists_norm_fourier_graph_extended_drift_time_jet_le
    hr hrR hn hψ hw hd hwlo hdlo
  have hB (m : Fin 2) := measurable_graph_extended_drift_time_jet hr hrR
    (graph_fixed_smooth hψ) (fun z hz ↦ hw.trans_le (hwlo z hz))
    (fun z hz ↦ hd.trans_le (hdlo z hz)) m
  let A := fun z : Space ↦ (3 * C) * japaneseBracket z ^ (-8 : ℤ)
  have hA (z : Space) : 0 ≤ A z := by unfold A; positivity
  have hb (m : Fin 2) (a : ℝ) (z x : Space) :
      ‖adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet m (B i)) a z x‖ ≤ A z * ‖x‖ := by
    exact (norm_adjointGraphDriftAmplitude_le (fun i ↦ hdec m i a z) x).trans_eq (by
      unfold A
      ring)
  refine ⟨3 * C, by positivity, ?_, hA, measurable_adjointGraphDriftAmplitude (hB 0),
    measurable_adjointGraphDriftAmplitude (hB 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul (by simpa only [Real.rpow_intCast] using
      (continuous_japaneseBracket_rpow (-8 : ℤ)).measurable)
  · intro a z x
    exact (hasFDerivAt_adjointGraphDriftAmplitude B a z x).differentiableAt
  · exact fun a z x ↦ (hb 0 a z x).trans
      (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) (hA z))
  · intro a z x
    apply ContinuousLinearMap.opNorm_le_bound _ (hA z)
    intro v
    rw [fderiv_adjointGraphDriftAmplitude_apply]
    exact hb 0 a z v
  · exact fun a z x ↦ (hb 1 a z x).trans
      (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) (hA z))
  · exact fun k hk ↦ integrable_adjoint_graph_drift_moment (by positivity : 0 ≤ 3 * C) hk

local notation "CT" => ScalarCoordinates 3

private theorem graph_scaled_transport_test {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (h δ : ℝ) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hut : tsupport u ⊆ {p : CT | t₀ < p.1}) :
    let B := fun i ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ graphTrialProductChart.symm
    let v := fun p : CT ↦ carrierScale h δ p.1 • scalarTransport B u p
    ContDiff ℝ ∞ v ∧ HasCompactSupport v := by
  intro B v
  let U := graphTrialProductChart.symm ⁻¹' (Ioi t₀ ×ˢ (univ : Set Space))
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_univ).preimage
    graphTrialProductChart.symm.continuous
  have hsU : tsupport u ⊆ U := fun p hp ↦ ⟨hut hp, mem_univ _⟩
  have hB : ∀ i, ContDiffOn ℝ ∞ (B i) U := fun i ↦
    ((contDiffOn_graph_adjoint_extended_metric hr hrR hψ hw hd).1 i).comp
      graphTrialProductChart.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hD := scalarTransport_contDiffOn hU hB hu.contDiffOn
  have hv : ContDiffOn ℝ ∞ v U :=
    (((contDiff_carrierScale h δ).comp contDiff_fst).contDiffOn).smul hD
  have hvs : tsupport v ⊆ tsupport u :=
    (tsupport_smul_subset_right (fun p : CT ↦ carrierScale h δ p.1) _).trans
      (tsupport_scalarTransport_subset B u)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun p ↦ ?_),
    huc.of_isClosed_subset isClosed_closure hvs⟩
  by_cases hp : p ∈ U
  · exact hv.contDiffAt (hU.mem_nhds hp)
  · have hv₀ : v =ᶠ[𝓝 p] (0 : CT → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hp (hsU (hvs hs)))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hv₀

/-- The second weighted commutator acts on the transform of the compact test,
and the first acts on the transform of its scaled half-divergence transport.
The same coefficient envelope works for every compact test and every scale. -/
theorem memLp_adjoint_graph_drift_weighted_commutators
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    let B := graphAdjointExtendedDrift t₀ hr hrR ψ
    let q := adjointGraphDriftAmplitude B
    let qt := adjointGraphDriftAmplitude (fun i ↦ graphAdjointTimeJet 1 (B i))
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    ∃ C : ℝ, 0 ≤ C ∧
      let N (k : ℕ) := ∫ z, (C * japaneseBracket z ^ (-8 : ℤ)) * (2 * japaneseBracket z) ^ k ∂σ
      ∀ {h : ℝ}, 0 ≤ h → ∀ (δ : ℝ) {u : CT → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ {p : CT | t₀ < p.1} →
        let F := scalarSpatialFourier u
        let G := scalarSpatialFourier (fun p : CT ↦ carrierScale h δ p.1 •
          scalarTransport (fun i ↦ B i ∘ graphTrialProductChart.symm) u p)
        let J₂ := adjointSecondWeightedCommutator σ q qt h δ F
        let J₁ := adjointFirstWeightedCommutator σ q h δ G
        (MemLp J₂ 2 volume ∧ lpNorm J₂ 2 volume ≤
          (5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)) * lpNorm F 2 volume) ∧
        (MemLp J₁ 2 volume ∧ lpNorm J₁ 2 volume ≤ (|δ| + N 3) * lpNorm G 2 volume) := by
  intro B q qt σ
  obtain ⟨C, hC, hAm, hA, hqm, hqtm, hq, hq₀, hq₁, hqt₀, hI⟩ :=
    exists_adjoint_graph_drift_envelope hr hrR hn hψ hw hd hwlo hdlo
  let : SFinite σ := inferInstanceAs
    (SFinite (Measure.map (adjointAngularFrequency (n := 3)) volume))
  refine ⟨C, hC, ?_⟩
  intro N h hh δ u hu huc hut F G J₂ J₁
  obtain ⟨hG, hGc⟩ := graph_scaled_transport_test hr hrR (graph_fixed_smooth hψ)
    (fun z hz ↦ hw.trans_le (hwlo z hz)) (fun z hz ↦ hd.trans_le (hdlo z hz)) h δ hu huc hut
  exact ⟨memLp_adjointSecondWeightedCommutator hh δ hqm hqtm hAm hA hq hq₀ hq₁ hqt₀
      (hI 2 (by decide)) (hI 3 (by decide)) (hI 4 (by decide))
      (measurable_scalarSpatialFourier hu.continuous) (memLp_scalarSpatialFourier_test hu huc),
    memLp_adjointFirstWeightedCommutator hqm hA hq₀ (hI 3 (by decide)) hh δ
      (measurable_scalarSpatialFourier hG.continuous) (memLp_scalarSpatialFourier_test hG hGc)⟩

end NLW
