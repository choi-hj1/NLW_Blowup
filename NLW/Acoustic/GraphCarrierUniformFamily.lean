module

public import NLW.Acoustic.GraphBasicPhysicalCoercivity
public import NLW.Acoustic.GraphTrialUniformMetric
public import NLW.Acoustic.GraphTrialJoinInputs
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointDriftMoments
import all NLW.Scalar.AdjointWeightedPairing
import all NLW.Acoustic.GraphComplexAdjoint
import NLW.Scalar.AdjointWindowNorms
public import NLW.Scalar.AdjointJointSchwartz
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Acoustic.GraphMetricFourthMoments
import all NLW.Acoustic.GraphAdjointSlabEnergy
import all NLW.Acoustic.GraphTrialPotential
import all NLW.Acoustic.GraphTrialUniformMetric

/-! # Carrier estimates for varying smoothed graph trials -/

public section

open MeasureTheory Set Metric
open scoped ContDiff

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "N₂" => scalarL2Norm

section Wave

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The evaluated waveform has a uniformly bounded correction after division
by the square of the scale. -/
theorem exists_graph_trial_uniform_waveform_correction_bound
    (rate : E) (Q : (E × ℝ) × ST →L[ℝ] W) {Pwave : W → ℝ} {P : ℝ → ℝ}
    (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    {wave : ℕ → W → ℝ}
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B) (δ : ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ h > 0, ∀ z : ST, sourceScheduleScale h δ z.1 ≤ 1 →
      |((graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ) z -
        P (acousticFastPhase h δ z.1)) / carrierScale h δ z.1 ^ 2| ≤ A := by
  obtain ⟨A, hA, hbound⟩ := exists_trialSmoothedWaveQuotient_bound_200 wave 0 hreg hjets
  refine ⟨A, hA, fun h hh z hz ↦ ?_⟩
  let a := ((z.1 • rate, acousticFastPhase h δ z.1), z)
  change |(trialSmoothedWave Pwave wave (sourceScheduleScale h δ z.1) (Q a) -
    P a.1.2) / sourceScheduleScale h δ z.1 ^ 2| ≤ A
  have hpos : 0 < sourceScheduleScale h δ z.1 := mul_pos hh (Real.exp_pos _)
  rw [← hangle a, trialSmoothedWave_sub_div Pwave wave hpos]
  have hb := hbound 0 0 (by decide) (sourceScheduleScale h δ z.1)
    ⟨mul_pos hh (Real.exp_pos _), hz⟩ (Q a)
  simpa only [Function.iterate_zero, id_eq, Nat.add_zero, Nat.zero_add, norm_iteratedFDeriv_zero,
    Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, Real.norm_eq_abs] using hb

end Wave

private theorem graph_carrier_drift_bounds {B : ST → Space} (hB : ContDiff ℝ ∞ B)
    {S : Set Space} (hS : IsClosed S) (hout : ∀ z : ST, z.2 ∉ S → B z = 0)
    {J : ℝ} (hJ : 0 ≤ J)
    (hj : ∀ n ≤ 8, ∀ a x, ‖iteratedFDeriv ℝ n (fun y ↦ B (a, y)) x‖ ≤ J) :
    let b (i : Fin 3) (x : CT) := B (graphTrialProductChart.symm x) i
    (∀ i, ContDiff ℝ ∞ (b i)) ∧
    (∀ i a, tsupport (b i ∘ scalarSliceMap a) ⊆ S) ∧
    (∀ i a n, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (b i ∘ scalarSliceMap a) x‖ ≤ J) ∧
    (∀ i x, |b i x| ≤ 3 * J) ∧
    ∀ x, |(∑ i : Fin 3, fderiv ℝ (b i) x (scalarSpatialDirection i)) / 2| ≤ 3 * J := by
  intro b
  have hc (i : Fin 3) : ContDiff ℝ ∞ (b i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (hB.comp graphTrialProductChart.symm.contDiff)
  have hs (i : Fin 3) (a : ℝ) : b i ∘ scalarSliceMap a = fun x ↦ B (a, x) i := rfl
  have hjet (i : Fin 3) (a : ℝ) (n : ℕ) (hn : n ≤ 8) (x : Space) :
      ‖iteratedFDeriv ℝ n (b i ∘ scalarSliceMap a) x‖ ≤ J := by
    rw [hs]
    exact (norm_iteratedFDeriv_graph_drift_component_le hB a x i n).trans (hj n hn a x)
  refine ⟨hc, fun i a ↦ closure_minimal (fun x hx ↦ ?_) hS, hjet, ?_, ?_⟩
  · by_contra h
    exact hx (by rw [hs]; exact congrArg (fun v : Space ↦ v i) (hout (a, x) h))
  · intro i x
    have hz := hjet i x.1 0 (by decide) (WithLp.toLp 2 x.2)
    rw [norm_iteratedFDeriv_zero] at hz
    exact hz.trans (le_mul_of_one_le_left hJ (by norm_num))
  · intro x
    have hder (i : Fin 3) : |fderiv ℝ (b i) x (scalarSpatialDirection i)| ≤ J := by
      let y : Space := WithLp.toLp 2 x.2
      let v : Space := EuclideanSpace.single i 1
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
      let L := (0 : Space →L[ℝ] ℝ).prod e.toContinuousLinearMap
      have hslic : HasFDerivAt (scalarSliceMap x.1) L y :=
        (hasFDerivAt_const x.1 y).prodMk e.hasFDerivAt
      have hdir : L v = scalarSpatialDirection i := by
        change (0, WithLp.ofLp (EuclideanSpace.single i 1)) = _
        rw [scalarSpatialDirection, EuclideanSpace.single, PiLp.ofLp_single]
      have he : fderiv ℝ (b i ∘ scalarSliceMap x.1) y v =
          fderiv ℝ (b i) x (scalarSpatialDirection i) := by
        have hd := ((hc i).differentiable (by simp) (scalarSliceMap x.1 y)).hasFDerivAt.comp y hslic
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, hdir]
        rfl
      have hz := hjet i x.1 1 (by decide) y
      rw [norm_iteratedFDeriv_one] at hz
      rw [← he, ← Real.norm_eq_abs]
      have hv : ‖v‖ = 1 := by
        rw [show v = PiLp.single 2 i (1 : ℝ) from rfl, PiLp.norm_single, Real.norm_eq_abs, abs_one]
      exact ((fderiv ℝ (b i ∘ scalarSliceMap x.1) y).le_opNorm v).trans
        (by simpa only [hv, mul_one] using hz)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      |∑ i : Fin 3, fderiv ℝ (b i) x (scalarSpatialDirection i)| ≤
        ∑ i : Fin 3, |fderiv ℝ (b i) x (scalarSpatialDirection i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, J := Finset.sum_le_sum fun i _ ↦ hder i
      _ ≤ 3 * J * 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        linarith only [hJ]


section Family

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- One bound controls the extended Cartesian drift, its half-divergence and
its spatial derivatives through order eight across all the realized trials. -/
theorem exists_graph_trial_uniform_carrier_coefficient_bounds
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      let B i (x : CT) := graphGlobalDrift t₀ η hr hrR graph.ψ (graphTrialProductChart.symm x) i
      let g i j (x : CT) := graphGlobalMatrix t₀ η hr hrR graph.ψ i j (graphTrialProductChart.symm x)
      (∀ i, ContDiff ℝ ∞ (B i)) ∧
      (∀ i a, tsupport (B i ∘ scalarSliceMap a) ⊆ tsupport (graphSourceCutoff hr hrR)) ∧
      (∀ i a n, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (B i ∘ scalarSliceMap a) x‖ ≤ D) ∧
      (∀ i x, |B i x| ≤ 3 * D) ∧
      (∀ x, |(∑ i : Fin 3, fderiv ℝ (B i) x (scalarSpatialDirection i)) / 2| ≤ 3 * D) ∧
      (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
      (∀ i j x, |g i j x| ≤ D) := by
  obtain ⟨_, _, D, hD, hmetric⟩ :=
    exists_graph_trial_uniform_metric_bounds rate L hη hr hrR hw hε hscale hf hbd
  refine ⟨D, hD, fun h hh graph hR hW hE hψ ↦ ?_⟩
  obtain ⟨hB, hg, _, _, hgval, _, hj, _⟩ := hmetric h hh graph hR hW hE hψ
  have hout (z : ST) (hz : z.2 ∉ tsupport (graphSourceCutoff hr hrR)) :
      graphGlobalDrift t₀ η hr hrR graph.ψ z = 0 :=
    (graph_global_coefficients_eq_exterior (η := η) hr hrR 0 graph.ψ (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0) hz).1
  obtain ⟨hc, hs, hb, hv, hd⟩ := graph_carrier_drift_bounds hB isClosed_closure hout
    (zero_le_one.trans hD) (fun n hn ↦ hj n (hn.trans (by decide)))
  exact ⟨hc, hs, hb, hv, hd, fun i j ↦ (hg i j).comp graphTrialProductChart.symm.contDiff,
    fun i j x ↦ hgval (graphTrialProductChart.symm x) i j⟩

end Family


open scoped FourierTransform SchwartzMap

local notation "S" => 𝓢(Space, ℂ)
local notation "F" => graphTrialProductChart.symm

private theorem exists_angular_fourier_decay_of_real_spatial_jets
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Space → ℝ}, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      (∀ n ≤ 8, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ D) → ∀ z : Space,
      ‖𝓕 (fun x ↦ (f x : ℂ)) (adjointAngularFrequency.symm z)‖ ≤
        C * japaneseBracket z ^ (-8 : ℤ) := by
  let s := max 1 (2 * Real.pi)
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left ..)
  let M := compactFourierDecayConstant 4 K * D
  have hM : 0 ≤ M := by unfold M compactFourierDecayConstant; positivity
  refine ⟨M * s ^ (8 : ℕ), by positivity, ?_⟩
  intro f hf hsupp₀ hjet z
  let ξ := adjointAngularFrequency.symm z
  change ‖𝓕 (Complex.ofRealCLM ∘ f) ξ‖ ≤ _
  have hf₈ : ContDiff ℝ (2 * 4 : ℕ) (Complex.ofRealCLM ∘ f) :=
    (Complex.ofRealCLM.contDiff.comp hf).of_le (by simp)
  have hsub : Function.support (Complex.ofRealCLM ∘ f) ⊆ Function.support f :=
    fun _ hy hz ↦ hy (Complex.ofReal_eq_zero.mpr hz)
  have hsupp : tsupport (Complex.ofRealCLM ∘ f) ⊆ K := (closure_mono hsub).trans hsupp₀
  have hjets (j : ℕ) (hj : j ≤ 2 * 4) (y : Space) :
      ‖iteratedFDeriv ℝ j (Complex.ofRealCLM ∘ f) y‖ ≤ D := by
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ f) y‖ ≤ D
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact hjet j hj y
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


/-- Commuting saturated transport through the physical Fourier multiplier
costs a common constant determined by the spatial support and drift jets. -/
theorem exists_uniform_carrier_transport_compare {K : Set Space} (hK : IsCompact K)
    {D : ℝ} (hD : 0 ≤ D) (δ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {B : Fin 3 → ST → ℝ}, (∀ i, ContDiff ℝ ∞ (B i)) →
      (∀ i a, tsupport (fun x ↦ B i (a, x)) ⊆ K) →
      (∀ i a n, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ B i (a, y)) x‖ ≤ D) →
      ∀ {h : ℝ}, 0 ≤ h → ∀ {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      let H := carrierScale h δ
      let u := adjointCarrierQPhysical hw hc H
      let b i := B i ∘ F
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b w)) z
      MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤
        N₂ (scalarTimeWeight H (scalarTransport b u)) + C * N₂ w := by
  let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
  obtain ⟨M, hM, hdec⟩ := exists_angular_fourier_decay_of_real_spatial_jets hK hD
  let A := fun z : Space ↦ (3 * M) * japaneseBracket z ^ (-8 : ℤ)
  let C' := |δ| + ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  have hA (z : Space) : 0 ≤ A z :=
    mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos z).le _)
  have hI := integrable_adjoint_graph_drift_moment (by positivity : 0 ≤ 3 * M) (by decide : 3 ≤ 4)
  have hC' : 0 ≤ C' := add_nonneg (abs_nonneg _) (integral_nonneg fun z ↦
    mul_nonneg (hA z) (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le) _))
  refine ⟨C', hC', ?_⟩
  intro B hB hsup hjet h hh w hw hc H u b Z
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := (hB i).comp graphTrialProductChart.symm.contDiff
  have hslice₀ (i : Fin 3) (a : ℝ) : ContDiff ℝ ∞ (fun x ↦ B i (a, x)) :=
    (hB i).comp (contDiff_const.prodMk contDiff_id)
  let q := adjointGraphDriftAmplitude B
  have hqA (a : ℝ) (z x : Space) : ‖q a z x‖ ≤ A z * japaneseBracket x := by
    have hbnd := norm_adjointGraphDriftAmplitude_le
      (B := B) (a := a) (z := z) (fun i ↦ hdec (hslice₀ i a) (hsup i a) (hjet i a) z) x
    rw [← mul_assoc] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket x) (hA z))
  have hqm := measurable_adjointGraphDriftAmplitude (fun i ↦ (hB i).continuous.measurable)
  have hH := contDiff_carrierScale h δ
  have hH₀ (a : ℝ) : 0 ≤ H a := mul_nonneg hh (Real.exp_pos _).le
  let D : (CT → ℂ) → CT → ℂ := scalarTransport b
  let Z' (z : ST) := carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier (D w) z
  have hZ : Z = Z' := by
    funext z
    change carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H x.1 • D w x) z = _
    rw [scalarSpatialFourier_time_smul, smul_smul, mul_comm]
    rfl
  have hDw := isTest_transport hb (show IsTest w from ⟨hw, hc⟩)
  have hZ₂ : MemLp Z' 2 volume :=
    (memLp_adjoint_carrierR_physical hH.continuous.measurable hH₀
      (memLp_scalarSpatialFourier_test hDw.1 hDw.2)).1
  have hW := memLp_scalarSpatialFourier hw hc
  let J := adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w)
  obtain ⟨hJ, hJb⟩ := memLp_adjointFirstWeightedCommutator hqm hA hqA hI
    hh δ (measurable_scalarSpatialFourier hw.continuous) hW.1
  let T := scalarTimeWeight H (D u)
  obtain ⟨f, hf, _⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (f : CT → ℂ) = u at hf
  have hu : ContDiff ℝ ∞ u := hf ▸ f.smooth ⊤
  have hcompact (i : Fin 3) (a : ℝ) : HasCompactSupport (fun y ↦ B i (a, y)) :=
    hK.of_isClosed_subset isClosed_closure (hsup i a)
  let drift (a : ℝ) (i : Fin 3) : S :=
    ((hcompact i a).comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hslice₀ i a))
  have hdrift (a : ℝ) (i : Fin 3) (y : Space) : drift a i y = (b i (scalarSliceMap a y) : ℂ) := rfl
  have hBd (i : Fin 3) (a : ℝ) (y : Space) :
      DifferentiableAt ℝ (b i) (scalarSliceMap a y) := (hb i).differentiable (by simp) _
  have hEq : scalarSpatialFourier T = Z' + J := by
    funext z
    obtain ⟨a, x⟩ := z
    have he := scalarSpatialFourier_weighted_transport_adjointCarrierQPhysical hw hc h δ a x
      (drift a) (fun i y ↦ hBd i a y) (hdrift a)
    have hqeq : q a = adjointSpatialDriftAmplitude (drift a) :=
      funext fun z ↦ funext fun y ↦ adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B a
        (drift a) (fun i ↦ rfl) z y
    simpa only [T, D, Z', J, Pi.add_apply, adjointFirstWeightedCommutator, hqeq] using he
  have hTcont : ContDiff ℝ ∞ T :=
    (hH.comp contDiff_fst).smul (contDiffOn_univ.mp (scalarTransport_contDiffOn isOpen_univ
      (fun i ↦ (hb i).contDiffOn) hu.contDiffOn))
  have hslice (a : ℝ) : ∃ s : S, (s : Space → ℂ) = T ∘ scalarSliceMap a := by
    let s := scalarSchwartzSlice f a
    let st := scalarSchwartzSlice (graphDeriv (1, 0) f) a
    have hs (y : Space) : s y = u (scalarSliceMap a y) := by
      rw [scalarSchwartzSlice_apply, hf]
    have hst (y : Space) : st y = scalarTimeDeriv u (scalarSliceMap a y) := by
      rw [scalarSchwartzSlice_apply, graphDeriv_apply, hf]
      rfl
    have hsm (y : Space) : (st + adjointSpatialDriftSlice (drift a) s : S) y =
        D u (scalarSliceMap a y) := by
      rw [_root_.add_apply, hst,
        adjointSpatialDriftSlice_eq_adjointSpatialDrift a y (fun i ↦ hBd i a y)
          ((hf ▸ f.smooth ⊤ : ContDiff ℝ ∞ u).differentiable (by simp) _)
          (hdrift a) hs]
      rfl
    exact ⟨H a • (st + adjointSpatialDriftSlice (drift a) s), funext fun y ↦
      congrArg (H a • ·) (hsm y)⟩
  have hTF : MemLp (scalarSpatialFourier T) 2 volume := by
    rw [hEq]
    exact hZ₂.add hJ
  have hparseval := (memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    hTcont.continuous.measurable hslice hTF).2
  rw [hZ]
  refine ⟨hZ₂, ?_⟩
  have hsub : Z' = scalarSpatialFourier T - J := by rw [hEq, add_sub_cancel_right]
  rw [hsub, hparseval, scalarL2Norm_eq_lpNorm hTF.aestronglyMeasurable]
  exact (lpNorm_sub_le hTF (by norm_num)).trans
    (add_le_add le_rfl (hJb.trans_eq (congrArg (C' * ·) hW.2)))

section WavePotential

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- Replacing the leading oscillator by the full waveform changes the
zeroth-order graph potential by a uniformly bounded multiplication term. -/
theorem exists_graph_trial_uniform_waveform_potential_bound
    (rate : E) (Q : (E × ℝ) × ST →L[ℝ] W) {Pwave : W → ℝ} {P : ℝ → ℝ}
    (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    {wave : ℕ → W → ℝ}
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B) (δ : ℝ) (p : ℕ)
    {J : ℝ} (hJ : 0 ≤ J) (hP : ∀ a, |P a| ≤ J) :
    ∃ A ≥ (0 : ℝ), ∀ h > 0, ∀ z : ST, sourceScheduleScale h δ z.1 ≤ 1 →
      ∀ ψ : ST → ℝ,
      let H := carrierScale h δ
      let Pθ := P ∘ acousticFastPhase h δ
      let V := graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ
      |graphTrialPotential p ψ V H Pθ z -
        graphTrialPotential p ψ (Pθ ∘ Prod.fst) H Pθ z| ≤ A := by
  obtain ⟨A, hA, hcorr⟩ :=
    exists_graph_trial_uniform_waveform_correction_bound rate Q hangle hreg hjets δ
  let C := J + A
  have hC : 0 ≤ C := add_nonneg hJ hA
  refine ⟨(p : ℝ) * (A * ∑ j ∈ Finset.range (p - 1), C ^ j * J ^ (p - 1 - 1 - j)),
    by positivity, ?_⟩
  intro h hh z hz ψ H Pθ V
  have hH : 0 < H z.1 := mul_pos hh (Real.exp_pos _)
  have hH₁ : H z.1 ≤ 1 := hz
  have hquot : |(V z - Pθ z.1) / H z.1 ^ 2| ≤ A := hcorr h hh z hz
  have hdiff : |V z - Pθ z.1| ≤ A := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hH)] at hquot
    exact ((div_le_iff₀ (sq_pos_of_pos hH)).mp hquot).trans
      (mul_le_of_le_one_right hA ((pow_le_pow_left₀ hH.le hH₁ 2).trans_eq (one_pow 2)))
  have hV : |V z| ≤ C := by
    rw [← sub_add_cancel (V z) (Pθ z.1)]
    exact (abs_add_le _ _).trans ((add_le_add hdiff (hP _)).trans_eq (add_comm A J))
  simp only [graph_trial_potential_eq, Function.comp_apply, sub_self, zero_div, zero_mul, add_zero,
    mul_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  refine mul_le_mul hquot ?_ (abs_nonneg _) hA
  calc
    |∑ j ∈ Finset.range (p - 1), V z ^ j * Pθ z.1 ^ (p - 1 - 1 - j)| ≤
        ∑ j ∈ Finset.range (p - 1), |V z ^ j * Pθ z.1 ^ (p - 1 - 1 - j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hV _)
        (pow_le_pow_left₀ (abs_nonneg _) (hP _) _) (pow_nonneg (abs_nonneg _) _) (pow_nonneg hC _)

end WavePotential


private theorem exists_carrier_metric_spatial_moments {K : Set Space} (hK : IsCompact K)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {g : Fin 3 → Fin 3 → ST → ℝ},
      (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ i j z, z.2 ∉ K → g i j z = if i = j then 1 else 0) →
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ g i j (a, x)) y‖ ≤ D) →
      ∃ b : (Fin 3 × Fin 3) → ℝ → S,
        (∀ k a y, b k a y = ((g k.1 k.2 (a, y) - (if k.1 = k.2 then 1 else 0) : ℝ) : ℂ)) ∧
        (∀ k, Measurable (fun z : ST ↦ b k z.1 z.2)) ∧
        ∀ k a, Integrable (adjointMetricFourthMoment (b k a)) ∧
          (∫ z, adjointMetricFourthMoment (b k a) z) ≤ C := by
  let L := compactFourierDecayConstant 4 K * (D + 1) * (2 * Real.pi) ^ 8
  have hL : 0 ≤ L := by unfold L compactFourierDecayConstant; positivity
  refine ⟨∫ z : Space, L * japaneseBracket z ^ (-4 : ℤ),
    integral_nonneg (fun z ↦ mul_nonneg hL (zpow_nonneg (japaneseBracket_pos z).le _)), ?_⟩
  intro g hg hout hjet
  let f (k : Fin 3 × Fin 3) (z : ST) := g k.1 k.2 z - (if k.1 = k.2 then (1 : ℝ) else 0)
  have hf (k : Fin 3 × Fin 3) : ContDiff ℝ ∞ (f k) := (hg k.1 k.2).sub contDiff_const
  have hfs (k : Fin 3 × Fin 3) (a : ℝ) : ContDiff ℝ ∞ (fun y ↦ f k (a, y)) :=
    (hf k).comp (contDiff_const.prodMk contDiff_id)
  let F' (k : Fin 3 × Fin 3) (a : ℝ) := Complex.ofRealCLM ∘ fun y ↦ f k (a, y)
  have hs (k : Fin 3 × Fin 3) (a : ℝ) : tsupport (F' k a) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra h
    apply hy
    change Complex.ofReal (g k.1 k.2 (a, y) - _) = 0
    rw [hout k.1 k.2 (a, y) h, sub_self, Complex.ofReal_zero]
  have hcompact (k : Fin 3 × Fin 3) (a : ℝ) : HasCompactSupport (F' k a) :=
    hK.of_isClosed_subset isClosed_closure (hs k a)
  let b (k : Fin 3 × Fin 3) (a : ℝ) : S :=
    (hcompact k a).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hfs k a))
  refine ⟨b, fun _ _ _ ↦ rfl, fun k ↦ Complex.continuous_ofReal.measurable.comp
    (hf k).continuous.measurable, fun k a ↦ ?_⟩
  apply integrable_graph_metric_fourth_moment
  apply graph_metric_fourth_density_le hK (hs k a) (by positivity : 0 ≤ D + 1)
  intro j hj y
  change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ fun x ↦ f k (a, x)) y‖ ≤ D + 1
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hfs k a).contDiffAt (by simp)]
  have hz := hjet k.1 k.2 a j hj y
  cases j with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hz ⊢
    exact (norm_sub_le _ _).trans (add_le_add hz (by split <;> simp))
  | succ j =>
    change ‖iteratedFDeriv ℝ (j + 1)
      (fun x ↦ g k.1 k.2 (a, x) - (if k.1 = k.2 then (1 : ℝ) else 0)) y‖ ≤ _
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le j))]
    exact hz.trans (le_add_of_nonneg_right zero_le_one)



private theorem uniform_weighted_carrier_residual_slice
    {B' : Fin 3 → CT → ℝ} {m' : Fin 3 → Fin 3 → CT → ℝ}
    (hB' : ∀ i, ContDiff ℝ ∞ (B' i)) (hm' : ∀ i j, ContDiff ℝ ∞ (m' i j))
    (V' : ℝ → ℝ) (W' : CT → ℝ) (c : ℝ)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {h : ℝ} (hh : 0 ≤ h) (δ a : ℝ) (x : Space)
    (b bt : Fin 3 → S) (bg : Fin 3 × Fin 3 → S)
    (hbe : ∀ i y, b i y = (B' i (scalarSliceMap a y) : ℂ))
    (hbte : ∀ i y, bt i y = (fderiv ℝ (B' i) (scalarSliceMap a y) (1, 0) : ℝ))
    (hge : ∀ i j y, ((if i = j then (1 : ℝ) else 0) : ℂ) + bg (i, j) y =
      (m' i j (scalarSliceMap a y) : ℂ))
    (hWst : (W' ∘ scalarSliceMap a).HasTemperateGrowth)
    {q qt : ℝ → Space → Space → ℂ}
    (hqe : adjointSpatialDriftAmplitude b = q a) (hqte : adjointSpatialDriftAmplitude bt = qt a)
    {A : Space → ℝ} (hA : ∀ z, 0 ≤ A z)
    (hqm : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hq₀ : ∀ a z y, ‖q a z y‖ ≤ A z * japaneseBracket y)
    (hI : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 2)
      (Measure.map (adjointAngularFrequency (n := 3)) volume)) :
    let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
    let H := carrierScale h δ
    let u := adjointCarrierQPhysical hw hc H
    let D : (CT → ℂ) → CT → ℂ := scalarTransport B'
    let Pc' : (CT → ℂ) → CT → ℂ := scalarShiftedOperator B' m' (fun z ↦ V' z.1 + W' z) c
    let s := scalarSchwartzSlice (hc.toSchwartzMap hw) a
    let M := adjointMetricDivergenceSlice
      (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) (fun k ↦ bg k)
    let Q := adjointCarrierQSchwartz (H a)
    let EM := H a • (M (Q s) - Q (M s))
    let EW := adjointPotentialCommutatorSlice (H a) (W' ∘ scalarSliceMap a) s
    scalarSpatialFourier (scalarTimeWeight (fun t ↦ H t ^ 2) (Pc' u)) (a, x) =
      carrierR (H a) (adjointAngularFrequency x) •
        scalarSpatialFourier (scalarTimeWeight H (Pc' w)) (a, x) +
      (2 : ℝ) • adjointFirstWeightedCommutator σ q h δ
        (scalarSpatialFourier (scalarTimeWeight H (D w))) (a, x) +
      H a • adjointSecondWeightedCommutator σ q qt h δ (scalarSpatialFourier w) (a, x) +
      (2 * c) • (H a • adjointFirstWeightedCommutator σ q h δ (scalarSpatialFourier w) (a, x)) +
      H a • (𝓕 EM : S) x + H a • (𝓕 EW : S) x := by
  intro σ H u D Pc' f M Q EM EW
  have hqm' : Measurable (Function.uncurry (adjointSpatialDriftAmplitude b)) := by
    rw [hqe]
    have hmap : Measurable (fun z : Space × Space ↦ (a, z)) :=
      measurable_const.prodMk measurable_id
    change Measurable ((fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) ∘
      (fun z : Space × Space ↦ (a, z)))
    exact hqm.comp hmap
  have hqb (z η : Space) : ‖adjointSpatialDriftAmplitude b z η‖ ≤ A z * japaneseBracket η := by
    rw [hqe]
    exact hq₀ a z η
  have he := scalarSpatialFourier_weighted_residual_adjointCarrierQPhysical
    hB' hm' V' W' c hw hc hh δ a x b bt hbe hbte (bg)
    (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) hge hWst hA hqm' hqb hI
  have e₁ (v : ST → ℂ) :=
    first_weighted_drift_congr_slice (q := fun _ ↦ adjointSpatialDriftAmplitude b)
      (q' := q) hqe h δ v x
  have e₂ (v : ST → ℂ) :=
    second_weighted_drift_congr_slice (q := fun _ ↦ adjointSpatialDriftAmplitude b)
      (q' := q) (qt := fun _ ↦ adjointSpatialDriftAmplitude bt) (qt' := qt) hqe hqte h δ v x

  simpa only [e₁, e₂] using he

/-- A compact spatial drift and a compact metric perturbation with common
finite jet bounds give a uniform residual estimate on the saturated tests. -/
theorem exists_uniform_weighted_carrier_residual_le
    {S₀ : Set Space} (hS₀ : IsCompact S₀) {D K δ : ℝ}
    (hD : 0 ≤ D) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (c : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {B : Fin 3 → ST → ℝ} {m : Fin 3 → Fin 3 → ST → ℝ},
      (∀ i, (B i ∘ F).HasTemperateGrowth) → (∀ i j, (m i j ∘ F).HasTemperateGrowth) →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ B i (a, x)) y‖ ≤ D) →
      (∀ i a n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) y‖ ≤ D) →
      (∀ i a, tsupport (fun x ↦ B i (a, x)) ⊆ S₀) →
      (∀ i a, tsupport (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) ⊆ S₀) →
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ m i j (a, x)) y‖ ≤ D) →
      (∀ i j z, z.2 ∉ S₀ → m i j z = if i = j then 1 else 0) →
      (∀ i j z, |m i j z| ≤ K) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {V₀ : ℝ → ℝ} {W' : CT → ℝ},
      ContDiff ℝ ∞ V₀ → W'.HasTemperateGrowth →
      (∀ a, |V₀ a| ≤ K) → (∀ z, |W' z| ≤ K) →
      ∀ {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let B' i := B i ∘ F
      let m' i j := m i j ∘ F
      let u := adjointCarrierQPhysical hw hc H
      let Pc' := scalarShiftedOperator B' m'
        (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W' x) c
      let Q := scalarTimeWeight (fun a ↦ H a ^ 2) (Pc' u)
      MemLp Q 2 volume ∧ N₂ Q ≤ C * (adjointBracketNorm w + N₂ (Pc' w)) := by
  let σ := Measure.map (adjointAngularFrequency (n := 3)) volume
  obtain ⟨Ce, hCe, hdec⟩ := exists_angular_fourier_decay_of_real_spatial_jets hS₀ hD
  obtain ⟨Mbound, hMbound, hmetric⟩ := exists_carrier_metric_spatial_moments hS₀ hD
  let Cm := (4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ _k : Fin 3 × Fin 3, Mbound
  have hCm : 0 ≤ Cm := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hMbound)
  let A := fun z : Space ↦ (3 * Ce) * japaneseBracket z ^ (-8 : ℤ)
  have hA (z : Space) : 0 ≤ A z :=
    mul_nonneg (by positivity) (zpow_nonneg (japaneseBracket_pos z).le _)
  have hAm : Measurable A := measurable_const.mul (by simpa only [Real.rpow_intCast] using
    (continuous_japaneseBracket_rpow (-8 : ℤ)).measurable)
  have hI (k : ℕ) (hk : k ≤ 4) : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ k) σ :=
    integrable_adjoint_graph_drift_moment (by positivity : 0 ≤ 3 * Ce) hk
  let N (k : ℕ) := ∫ z, A z * (2 * japaneseBracket z) ^ k ∂σ
  let C₁ := |δ| + N 3
  let C₂ := 5 * δ ^ 2 + (1 + 6 * |δ|) * N 3 + 12 * (N 2 * N 4)
  have hN (k : ℕ) : 0 ≤ N k :=
    integral_nonneg fun z ↦ mul_nonneg (hA z)
      (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos _).le) _)
  have hC₁ : 0 ≤ C₁ := add_nonneg (abs_nonneg _) (hN 3)
  have hC₂ : 0 ≤ C₂ := by
    have h₂ := hN 2
    have h₃ := hN 3
    have h₄ := hN 4
    dsimp only [C₂]
    positivity

  let C₀ := Real.sqrt (2 * (3 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨1 + 2 * C₁ * (C₀ + 1) + C₂ + |2 * c| * C₁ + Cm + 2 * K, by positivity, ?_⟩
  intro B m hB' hm' hBjet hBtjet hBsup hBtsup hmjet hmout hmK h hh hh₁ V₀ W'
    hV₀ hW' hV₀K hW'K w hw hc hw₀ H B' m' u Pc' Q
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) := by
    convert (hB' i).1.comp graphTrialProductChart.contDiff using 1
    funext z
    exact congrArg (B i) (graphTrialProductChart.symm_apply_apply z).symm
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (m i j) := by
    convert (hm' i j).1.comp graphTrialProductChart.contDiff using 1
    funext z
    exact congrArg (m i j) (graphTrialProductChart.symm_apply_apply z).symm
  have hbK (i j : Fin 3) (x : CT) : |m' i j x| ≤ K := hmK i j (F x)
  obtain ⟨bg, hbg, hbgm, hbgMoment⟩ := hmetric hm hmout hmjet
  let Bt i := graphAdjointTimeJet 1 (B i)
  have hBt (i : Fin 3) : ContDiff ℝ ∞ (Bt i) :=
    (norm_iteratedFDeriv_graphAdjointTimeJet_le (hB i) 1).1
  let q := adjointGraphDriftAmplitude B
  let qt := adjointGraphDriftAmplitude Bt
  have hqm := measurable_adjointGraphDriftAmplitude (fun i ↦ (hB i).continuous.measurable)
  have hqtm := measurable_adjointGraphDriftAmplitude (fun i ↦ (hBt i).continuous.measurable)
  have hab {b : Fin 3 → ST → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
      (hsup : ∀ i a, tsupport (fun y ↦ b i (a, y)) ⊆ S₀)
      (hj : ∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ b i (a, x)) y‖ ≤ D)
      (a : ℝ) (z y : Space) : ‖adjointGraphDriftAmplitude b a z y‖ ≤ A z * ‖y‖ := by
    have hz (i : Fin 3) := hdec ((hb i).comp (contDiff_const.prodMk contDiff_id))
      (hsup i a) (hj i a) z
    simpa only [A, mul_assoc] using norm_adjointGraphDriftAmplitude_le hz y
  have hq₀ (a : ℝ) (z y : Space) : ‖q a z y‖ ≤ A z * japaneseBracket y :=
    (hab hB hBsup hBjet a z y).trans (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket y) (hA z))
  have hqt₀ (a : ℝ) (z y : Space) : ‖qt a z y‖ ≤ A z * japaneseBracket y :=
    (hab hBt hBtsup hBtjet a z y).trans (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket y) (hA z))
  have hq₁ (a : ℝ) (z y : Space) : ‖fderiv ℝ (q a z) y‖ ≤ A z := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hA z)
    intro v
    rw [fderiv_adjointGraphDriftAmplitude_apply]
    exact hab hB hBsup hBjet a z v
  have hq (a : ℝ) (z : Space) : Differentiable ℝ (q a z) :=
    fun y ↦ (hasFDerivAt_adjointGraphDriftAmplitude B a z y).differentiableAt
  let schwartz (b : ST → ℝ) (hb : ContDiff ℝ ∞ b) (a : ℝ)
      (hs : tsupport (fun y ↦ b (a, y)) ⊆ S₀) : S :=
    let hcompact : HasCompactSupport (fun y ↦ b (a, y)) :=
      hS₀.of_isClosed_subset isClosed_closure hs
    (hcompact.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hb.comp (contDiff_const.prodMk contDiff_id)))
  let drift (a : ℝ) (i : Fin 3) := schwartz (B i) (hB i) a (hBsup i a)
  let driftTime (a : ℝ) (i : Fin 3) := schwartz (Bt i) (hBt i) a (hBtsup i a)
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₀ (a : ℝ) : 0 ≤ H a := (hHpos a).le
  let T := Prod.fst '' tsupport w
  have hscale : ∀ a ∈ T, |H a| ≤ 1 := fun a ⟨z, hz, he⟩ ↦ by
    rw [abs_of_pos (hHpos _)]
    exact (carrierScale_mem_Icc hh.le hδ (he ▸ hw₀ z hz)).2.trans hh₁
  let V' : ℝ → ℝ := fun a ↦ (H a)⁻¹ ^ 2 * V₀ a
  obtain ⟨sw, hsw, hst⟩ := exists_schwartz_adjointCarrierQPhysical hw hc hH
  change (sw : CT → ℂ) = u at hsw
  have hut : tsupport u ⊆ T ×ˢ univ := hsw ▸ hst
  have hwt' : tsupport w ⊆ T ×ˢ univ := fun z hz ↦ ⟨⟨z, hz, rfl⟩, mem_univ _⟩
  have hPc := isTest_shifted (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1)
    ((((hH.inv fun a ↦ (hHpos a).ne').pow 2).mul hV₀).comp contDiff_fst |>.add hW'.1)
    c ⟨hw, hc⟩
  have hPcT : tsupport (Pc' w) ⊆ T ×ˢ univ :=
    (tsupport_scalarShiftedOperator_subset _ _ _ c w).trans hwt'
  have hD := scalarTimeWeight_isTest hH
    (isTest_transport (fun i ↦ (hB' i).1) (show IsTest w from ⟨hw, hc⟩))
  let G := scalarTimeWeight H (scalarTransport B' w)
  have hGt : tsupport G ⊆ T ×ˢ univ :=
    (tsupport_smul_subset_right (fun z : CT ↦ H z.1) _).trans
      ((tsupport_scalarTransport_subset _ _).trans hwt')
  let f := scalarTimeWeight H (Pc' w)
  have hf := scalarTimeWeight_isTest hH hPc
  have hft : tsupport f ⊆ T ×ˢ univ :=
    (tsupport_smul_subset_right (fun z : CT ↦ H z.1) _).trans hPcT
  have hfbd : scalarL2Norm f ≤ scalarL2Norm (Pc' w) := by
    exact scalarL2Norm_weight_le hH.continuous hPc.1.continuous hPc.2
      (fun z hz ↦ hscale _ (hPcT (subset_tsupport _ hz)).1)
  have hff : scalarL2Norm (scalarTimeWeight (fun a ↦ H a ^ 2) (Pc' w)) ≤
      scalarL2Norm (Pc' w) := by
    exact scalarL2Norm_weight_le (hH.continuous.pow 2) hPc.1.continuous hPc.2
      (fun z hz ↦ by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (hscale _ (hPcT (subset_tsupport _ hz)).1) 2).trans_eq (one_pow _))
  let W := scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z)
  let L := scalarL2Norm (Pc' w)
  have hW₀ : 0 ≤ W := scalarL2Norm_nonneg _
  have hL₀ : 0 ≤ L := scalarL2Norm_nonneg _
  have hwW : scalarL2Norm w ≤ W := by
    apply le_of_sq_le_sq _ hW₀
    change _ ≤ scalarL2Norm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2
    rw [(scalarBracketFrequency_plancherel hw hc).2]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGbd : scalarL2Norm G ≤ C₀ * W + L :=
    (norm_weighted_transport_le (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1)
      hV₀.continuous hW'.1.continuous hK₀ hbK hV₀K hW'K hh hh₁ hδ c hw hc hw₀).trans
        (add_le_add le_rfl hff)
  let J₁ := adjointFirstWeightedCommutator σ q h δ
  let J₂ := adjointSecondWeightedCommutator σ q qt h δ
  obtain ⟨hfw, hfwn⟩ := memLp_scalarSpatialFourier hw hc
  obtain ⟨hfg, hfgn⟩ := memLp_scalarSpatialFourier hD.1 hD.2
  obtain ⟨hfs, hfsn⟩ := memLp_scalarSpatialFourier hf.1 hf.2
  obtain ⟨h₁, h₁b⟩ := memLp_adjoint_carrierR_physical hH.continuous.measurable hH₀ hfs
  obtain ⟨h₂, h₂b⟩ := memLp_adjointFirstWeightedCommutator hqm hA hq₀ (hI 3 (by decide))
    hh.le δ (measurable_scalarSpatialFourier hD.1.continuous) hfg
  obtain ⟨h₃, h₃b⟩ := memLp_adjointSecondWeightedCommutator hh.le δ hqm hqtm hAm hA
    hq hq₀ hq₁ hqt₀ (hI 2 (by decide)) (hI 3 (by decide)) (hI 4 (by decide))
    (measurable_scalarSpatialFourier hw.continuous) hfw
  obtain ⟨h₄, h₄b⟩ := memLp_adjointFirstWeightedCommutator hqm hA hq₀ (hI 3 (by decide))
    hh.le δ (measurable_scalarSpatialFourier hw.continuous) hfw
  let s := fun a ↦ scalarSchwartzSlice (hc.toSchwartzMap hw) a
  let EM (a : ℝ) := H a •
    (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ))
      (fun k ↦ bg k a) (adjointCarrierQSchwartz (H a) (s a)) -
      adjointCarrierQSchwartz (H a)
        (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ))
          (fun k ↦ bg k a) (s a)))
  let Ws (a : ℝ) : Space → ℝ := W' ∘ scalarSliceMap a
  let EW (a : ℝ) := adjointPotentialCommutatorSlice (H a) (Ws a) (s a)
  have hsm : Measurable (fun z : ST ↦ s z.1 z.2) := by
    simp only [s, scalarSchwartzSlice_apply]
    exact (hw.continuous.comp graphTrialProductChart.continuous).measurable
  have hWs : Measurable (Function.uncurry Ws) :=
    (hW'.1.continuous.comp graphTrialProductChart.continuous).measurable
  have hWst (a : ℝ) : (Ws a).HasTemperateGrowth := by
    apply hW'.comp
    let i := ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    change (scalarSliceMap a).HasTemperateGrowth
    rw [show scalarSliceMap a = (fun _ ↦ (a, (0 : Fin 3 → ℝ))) + ⇑(i.comp e)
      from funext fun _ ↦ by simp [i, e, scalarSliceMap]; rfl]
    exact (Function.HasTemperateGrowth.const _).add (i.comp e).hasTemperateGrowth
  have hvol : MeasurePreserving graphTrialProductChart volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp (Fin 3))
  have hsw₂ : MemLp (fun z : ST ↦ s z.1 z.2) 2 volume :=
    (memLp_of_continuous_compact hw.continuous hc).comp_measurePreserving hvol
  have hsn : lpNorm (fun z : ST ↦ s z.1 z.2) 2 volume = scalarL2Norm w := by
    change lpNorm (w ∘ graphTrialProductChart) 2 volume = _
    rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hw.continuous.aestronglyMeasurable hvol,
      toReal_eLpNorm, scalarL2Norm_eq_lpNorm hw.continuous.aestronglyMeasurable]
  obtain ⟨h₅, h₅b⟩ := lpNorm_adjointMetricDivergenceCommutator_le_of_compact_test
    hH.continuous.measurable hH₀ hw hc (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ))
    bg (fun _ ↦ Mbound) (fun _ ↦ hMbound) hbgm
    (fun k ↦ .of_forall (hbgMoment k))
  obtain ⟨h₆, h₆b⟩ := lpNorm_adjointPotentialCommutator_le H Ws s hK₀ hH.continuous.measurable
    hH₀ hWs hWst (fun a y ↦ by simpa only [Ws, Function.comp_apply, Real.norm_eq_abs] using hW'K (scalarSliceMap a y))
    hsm hsw₂
  obtain ⟨h₅F, h₅Fb⟩ := memLp_fourier_schwartz_family EM
    (measurable_metric_commutator_family H hH.continuous.measurable bg s hbgm hsm) h₅
  obtain ⟨h₆F, h₆Fb⟩ := memLp_fourier_schwartz_family EW
    (measurable_potential_commutator_family H hH.continuous.measurable Ws s hWs hWst hsm) h₆
  have hz {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (y : Space) :
      v (scalarSliceMap a y) = 0 := image_eq_zero_of_notMem_tsupport fun hz ↦ ha (hv hz).1
  have hFz {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (x : Space) :
      scalarSpatialFourier v (a, x) = 0 :=
    scalarSpatialFourier_eq_zero_of_slice_eq_zero (hz hv ha) x
  have hsz {a : ℝ} (ha : a ∉ T) : s a = 0 :=
    DFunLike.ext _ _ fun y ↦ (scalarSchwartzSlice_apply _ _ _).trans (hz hwt' ha y)
  have hJ₁z {v : CT → ℂ} (hv : tsupport v ⊆ T ×ˢ univ) {a : ℝ} (ha : a ∉ T) (x : Space) :
      J₁ (scalarSpatialFourier v) (a, x) = 0 := by
    have he (y : Space) : adjointAngularProfile (scalarSpatialFourier v) (a, y) = 0 :=
      hFz hv ha _
    simp only [J₁, adjointFirstWeightedCommutator, hFz hv ha, he, weylFourierOp,
      smul_zero, mul_zero, integral_zero, add_zero]
  have hJ₂z {a : ℝ} (ha : a ∉ T) (x : Space) : J₂ (scalarSpatialFourier w) (a, x) = 0 := by
    have he (y : Space) : adjointAngularProfile (scalarSpatialFourier w) (a, y) = 0 :=
      hFz hwt' ha _
    simp only [J₂, adjointSecondWeightedCommutator, hFz hwt' ha, he, weylFourierOp,
      weylPairIntegral, smul_zero, mul_zero, integral_zero, add_zero]
  have hEMz {a : ℝ} (ha : a ∉ T) : EM a = 0 := by
    simp [EM, hsz ha, adjointMetricDivergenceSlice, adjointMetricEntry]
  have hEWz {a : ℝ} (ha : a ∉ T) : EW a = 0 := by
    simp only [EW, hsz ha, adjointPotentialCommutatorSlice_eq_smul, map_zero, sub_zero, smul_zero]
  let HJ (v : ST → ℂ) := fun z : ST ↦ H z.1 • v z
  have hHJ {v : ST → ℂ} (hv : MemLp v 2 volume) (hz : ∀ a ∉ T, ∀ x, v (a, x) = 0) :
      MemLp (HJ v) 2 volume ∧ lpNorm (HJ v) 2 volume ≤ lpNorm v 2 volume := by
    obtain ⟨hm, hb⟩ := memLp_time_weight_le (k := fun z : ST ↦ H z.1)
      (hH.continuous.measurable.comp measurable_fst) hv zero_le_one
      (fun z hnz ↦ hscale _ (by exact Classical.byContradiction fun ha ↦ hnz (hz _ ha _)))
    exact ⟨hm, by rwa [one_mul] at hb⟩
  have h₃H := hHJ h₃ (fun _ ↦ hJ₂z)
  have h₄H := hHJ h₄ (fun _ ↦ hJ₁z hwt')
  have h₅H := hHJ h₅F (fun _ ha _ ↦ by rw [hEMz ha]; simp)
  have h₆H := hHJ h₆F (fun _ ha _ ↦ by rw [hEWz ha]; simp)
  let Rf (z : ST) := carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier f z
  have hE : scalarSpatialFourier Q = Rf + (2 : ℝ) • J₁ (scalarSpatialFourier G) +
      HJ (J₂ (scalarSpatialFourier w)) + (2 * c) • HJ (J₁ (scalarSpatialFourier w)) +
      HJ (fun z ↦ (𝓕 (EM z.1) : S) z.2) + HJ (fun z ↦ (𝓕 (EW z.1) : S) z.2) := by
    funext z
    obtain ⟨a, x⟩ := z
    let b := drift a
    let bt := driftTime a
    have hbe (i : Fin 3) (y : Space) : b i y = (B' i (scalarSliceMap a y) : ℂ) := rfl
    have hbte (i : Fin 3) (y : Space) :
        bt i y = (fderiv ℝ (B' i) (scalarSliceMap a y) (1, 0) : ℝ) := by
      change (graphAdjointTimeJet 1 (B i) (a, y) : ℂ) = _
      congr 1
      change fderiv ℝ (B i) (a, y) (spacetimeBasisDirection 0) =
        fderiv ℝ (B i ∘ F) (scalarSliceMap a y) (1, 0)
      have hd := ((hB i).differentiable (by simp) (F (scalarSliceMap a y))).hasFDerivAt.comp
        (scalarSliceMap a y) graphTrialProductChart.symm.hasFDerivAt
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, spacetimeBasisDirection_zero]
      rfl
    have hge (i j : Fin 3) (y : Space) :
        ((if i = j then (1 : ℝ) else 0) : ℂ) + bg (i, j) a y =
          (m' i j (scalarSliceMap a y) : ℂ) := by
      rw [hbg]
      by_cases hij : i = j
      · simp only [hij, ite_true, Complex.ofReal_sub, Complex.ofReal_one]
        subst i
        change 1 + ((m j j (a, y) : ℂ) - 1) = (m j j (a, y) : ℂ)
        ring
      · simp only [hij, ite_false, sub_zero, zero_add]
        rfl
    have hqe : adjointSpatialDriftAmplitude b = q a := by
      funext z y
      exact (adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude B a b
        (fun _ ↦ rfl) z y).symm
    have hqte : adjointSpatialDriftAmplitude bt = qt a := by
      funext z y
      exact (adjointGraphDriftAmplitude_eq_adjointSpatialDriftAmplitude
        (fun i ↦ graphAdjointTimeJet 1 (B i)) a bt (fun _ ↦ rfl) z y).symm
    exact uniform_weighted_carrier_residual_slice
      (fun i ↦ (hB' i).1) (fun i j ↦ (hm' i j).1) V' W' c hw hc hh.le δ a x
      b bt (fun k ↦ bg k a) hbe hbte hge (hWst a) hqe hqte hA hqm hq₀ (hI 2 (by decide))
  have hRf : MemLp Rf 2 volume := h₁
  change MemLp (J₁ (scalarSpatialFourier G)) 2 volume at h₂
  have hJ₂w : MemLp (HJ (J₂ (scalarSpatialFourier w))) 2 volume := h₃H.1
  have hJ₁w : MemLp (HJ (J₁ (scalarSpatialFourier w))) 2 volume := h₄H.1
  have hsum := norm_le_of_six_terms hRf (h₂.const_smul (2 : ℝ)) hJ₂w
    (hJ₁w.const_smul (2 * c)) h₅H.1 h₆H.1
  rw [← hE] at hsum
  obtain ⟨v, hv⟩ := exists_schwartz_weighted_shifted_of_time_support
    (hc.image continuous_fst) hB' hm' (((hH.inv fun a ↦ (hHpos a).ne').pow 2).mul hV₀)
    (hH.pow 2) hW' c sw hst
  have hvQ : (v : CT → ℂ) = Q := by
    rw [hv, hsw]
    rfl
  have hQs (a : ℝ) : ∃ s : S, (s : Space → ℂ) = Q ∘ scalarSliceMap a :=
    ⟨scalarSchwartzSlice v a, funext fun y ↦ by rw [scalarSchwartzSlice_apply, hvQ]; rfl⟩
  obtain ⟨hQ₂, hQnorm⟩ := memLp_and_scalarL2Norm_eq_of_schwartz_spatial_slices
    (hvQ ▸ v.continuous.measurable) hQs hsum.1
  refine ⟨hQ₂, ?_⟩
  rw [hQnorm, scalarL2Norm_eq_lpNorm hsum.1.aestronglyMeasurable]
  rw [lpNorm_const_smul_two, lpNorm_const_smul_two, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  have e₁ := h₁b.trans (hfsn.le.trans hfbd)
  have e₂ := mul_le_mul_of_nonneg_left (h₂b.trans
    (mul_le_mul_of_nonneg_left (hfgn.le.trans hGbd) hC₁)) (show (0 : ℝ) ≤ 2 by norm_num)
  have e₃ := h₃H.2.trans (h₃b.trans (mul_le_mul_of_nonneg_left (hfwn.le.trans hwW) hC₂))
  have e₄ := mul_le_mul_of_nonneg_left (h₄H.2.trans
    (h₄b.trans (mul_le_mul_of_nonneg_left (hfwn.le.trans hwW) hC₁))) (abs_nonneg (2 * c))
  have e₅ := h₅H.2.trans (h₅Fb.trans h₅b)
  have e₆ := h₆H.2.trans (h₆Fb.trans (h₆b.trans
    (mul_le_mul_of_nonneg_left (hsn.le.trans hwW) (by positivity))))
  have htot := hsum.2.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    e₁ e₂) e₃) e₄) e₅) e₆)
  change lpNorm (scalarSpatialFourier Q) 2 volume ≤ _
  refine htot.trans ?_
  change L + 2 * (C₁ * (C₀ * W + L)) + C₂ * W + |2 * c| * (C₁ * W) + Cm * W +
    2 * K * W ≤ (1 + 2 * C₁ * (C₀ + 1) + C₂ + |2 * c| * C₁ + Cm + 2 * K) * (W + L)
  have hextra : 0 ≤ (1 + 2 * C₁) * W + (2 * C₁ * C₀ + C₂ + |2 * c| * C₁ + Cm + 2 * K) * L :=
    add_nonneg (mul_nonneg (by positivity) hW₀) (mul_nonneg (by positivity) hL₀)
  linear_combination hextra


/-- The original residual and bracket control saturated transport with one
constant for all temperate coefficient fields under the same finite jet bounds. -/
theorem exists_uniform_saturated_carrier_transport_le
    {S₀ : Set Space} (hS₀ : IsCompact S₀) {D K δ : ℝ}
    (hD : 0 ≤ D) (hK : 1 ≤ K) (hδ : 0 ≤ δ) (c : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {B : Fin 3 → ST → ℝ} {m : Fin 3 → Fin 3 → ST → ℝ},
      (∀ i, (B i ∘ F).HasTemperateGrowth) → (∀ i j, (m i j ∘ F).HasTemperateGrowth) →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ B i (a, x)) y‖ ≤ D) →
      (∀ i a n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) y‖ ≤ D) →
      (∀ i a, tsupport (fun x ↦ B i (a, x)) ⊆ S₀) →
      (∀ i a, tsupport (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) ⊆ S₀) →
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ m i j (a, x)) y‖ ≤ D) →
      (∀ i j z, z.2 ∉ S₀ → m i j z = if i = j then 1 else 0) →
      (∀ i j z, |m i j z| ≤ K) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {V₀ : ℝ → ℝ} {W₀ : CT → ℝ},
      ContDiff ℝ ∞ V₀ → W₀.HasTemperateGrowth →
      (∀ a, |V₀ a| ≤ K) → (∀ z, |W₀ z| ≤ K) →
      ∀ {w : CT → ℂ} (_hw : ContDiff ℝ ∞ w) (_hc : HasCompactSupport w),
      (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let b i := B i ∘ F
      let g i j := m i j ∘ F
      let Pc := scalarShiftedOperator b g (fun x ↦ (H x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b w)) z
      MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ C * (adjointBracketNorm w + N₂ (Pc w)) := by
  obtain ⟨A, hA, hcomp⟩ := exists_uniform_carrier_transport_compare hS₀ hD δ
  obtain ⟨C, hC, hres⟩ := exists_uniform_weighted_carrier_residual_le hS₀ hD hK hδ c
  let E := Real.sqrt (2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  refine ⟨A + E + C, by positivity, ?_⟩
  intro B m hB hm hBjet hBtjet hBsup hBtsup hmjet hmout hmK h hh hh₁ V₀ W₀
    hV₀ hW₀ hV₀K hW₀K w hw hc hw₀ H b g Pc Z
  have hBs (i : Fin 3) : ContDiff ℝ ∞ (B i) := by
    convert (hB i).1.comp graphTrialProductChart.contDiff using 1
    funext z
    exact congrArg (B i) (graphTrialProductChart.symm_apply_apply z).symm
  obtain ⟨hZ, hZle⟩ := hcomp hBs hBsup hBjet hh.le hw hc
  let u := adjointCarrierQPhysical hw hc H
  let T := N₂ (scalarTimeWeight H (scalarTransport b u))
  let R := N₂ (scalarTimeWeight (fun a ↦ H a ^ 2) (Pc u))
  let W := adjointBracketNorm w
  let L := N₂ (Pc w)
  change MemLp Z 2 volume at hZ
  change lpNorm Z 2 volume ≤ T + A * N₂ w at hZle
  obtain ⟨_, hR⟩ := hres hB hm hBjet hBtjet hBsup hBtsup hmjet hmout hmK
    hh hh₁ hV₀ hW₀ hV₀K hW₀K hw hc hw₀
  change R ≤ C * (W + L) at hR
  have henergy :=
    scalarShiftedOperator_carrier_transport_sq_le_weighted_residual_adjointCarrierQPhysical
      hw hc hw₀ hB hm hV₀ hW₀ (zero_le_one.trans hK) (fun i j x ↦ hmK i j (F x))
      hV₀K hW₀K hh hh₁ hδ c
  change T ^ 2 ≤ 2 * (3 * K *
      (∑ i, N₂ (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) +
    (c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) * N₂ u ^ 2 + R * N₂ u) at henergy
  obtain ⟨hu, hgrad⟩ := scalarL2Norm_adjointCarrierQPhysical_and_weighted_spatialDeriv_le hw hc
    (contDiff_carrierScale h δ) (fun a ↦ mul_nonneg hh.le (Real.exp_pos (-δ * a)).le)
  change N₂ u ≤ W at hu
  change ∀ i, N₂ (scalarSpatialDeriv i (scalarTimeWeight H u)) ≤ W at hgrad
  have hsum : (∑ i, N₂ (scalarSpatialDeriv i (scalarTimeWeight H u)) ^ 2) ≤ 3 * W ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, W ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (scalarL2Norm_nonneg _) (hgrad i) 2
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have hW : 0 ≤ W := scalarL2Norm_nonneg _
  have hL : 0 ≤ L := scalarL2Norm_nonneg _
  have hR₀ : 0 ≤ R := scalarL2Norm_nonneg _
  have hT : T ≤ E * W + R := by
    apply le_of_sq_le_sq _ (by positivity)
    have hE₂ : E ^ 2 = 2 * (9 * K + c ^ 2 + 2 * K + 2 * (δ + c) ^ 2) + 1 :=
      Real.sq_sqrt (by positivity)
    rw [add_sq, mul_pow, hE₂]
    have h₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3 * K by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scalarL2Norm_nonneg _) hu 2)
      (show 0 ≤ c ^ 2 + 2 * K + 2 * (δ + c) ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hu hR₀
    nlinarith only [henergy, h₁, h₂, h₃, sq_nonneg (R - W),
      mul_nonneg (mul_nonneg hE hW) hR₀]
  have hwW : N₂ w ≤ W := by
    apply le_of_sq_le_sq _ hW
    change _ ≤ N₂ (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) ^ 2
    rw [(scalarBracketFrequency_plancherel hw hc).2]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨hZ, hZle.trans ?_⟩
  have hAW := mul_le_mul_of_nonneg_left hwW hA
  have he := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := W) hL) (add_nonneg hA hE)
  change T + A * N₂ w ≤ (A + E + C) * (W + L)
  linarith only [hT, hR, hAW, he]

section LowCarrier

open Filter Function FourierTransform
open scoped Topology

local notation "Y" => Space
local notation "FT" => ℝ × Space
local notation "N" f:arg => lpNorm f 2 (volume : Measure FT)

private theorem uniform_adjoint_low_spacetime_bound
    {σ : Measure Y} [IsFiniteMeasure σ] {A : Y → ℝ}
    {χ : ℝ → ℝ} {K δ c C L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L)
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hmoment : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z)
    (hI₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hI₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hM : 0 ≤ M) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {q : ℝ → Y → Y → ℂ},
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ) →
    (hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2)) →
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1) →
    (hqA : ∀ a z x, ‖q a z x‖ ≤ A z * japaneseBracket x) →
    ∀ {h B : ℝ} {u v : CT → ℂ} {R : FT → ℂ} {α β : ℝ → ℝ},
      let H := carrierScale h δ
      let U := scalarSpatialFourier u
      let V := scalarSpatialFourier v
      let Uq : FT → ℂ := fun p ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) • U p
      let Vr : FT → ℂ := fun p ↦ carrierR (H p.1) (adjointAngularFrequency p.2) • V p
      let Rneg : FT → ℂ := fun p ↦ (scalarBracketFrequency p.2)⁻¹ • R p
      let Ulo := adjointLowFourier χ H u
      let Usp : FT → ℂ := fun p ↦ scalarBracketFrequency p.2 • Ulo p
      let Ut := adjointLowFourierTime χ h δ u
      0 < h → 0 ≤ B → ContDiff ℝ ∞ u → HasCompactSupport u →
      ContDiff ℝ ∞ v → HasCompactSupport v → Measurable α → Measurable β →
      (∀ a, |α a| ≤ M) → (∀ a, |β a| ≤ M) →
      MemLp Uq 2 → MemLp Vr 2 → MemLp Rneg 2 →
      N U ≤ B → N Uq ≤ B → N Vr ≤ B → N Rneg ≤ B →
      scalarSpatialFourier (scalarTimeDeriv u) + adjointCarrierSpatialDrift σ q U +
        (c + δ / 2) • U = V + (fun p ↦ (H p.1 * α p.1) • R p) →
      scalarSpatialFourier (scalarTimeDeriv v) + adjointCarrierSpatialDrift σ q V +
        (c - δ / 2) • V = (fun p ↦ (-β p.1) • R p) →
      MemLp Usp 2 ∧ MemLp Ut 2 ∧ N V + N Usp + N Ut ≤ C' * B := by
  let χ₂ : ℝ → ℝ := fun x ↦ χ x ^ 2
  have hχ₂ : ContDiff ℝ 2 χ₂ := hχ.pow 2
  have hχbAbs (x : ℝ) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχb x).1]
    exact (hχb x).2
  have hχ₂b (x : ℝ) : |χ₂ x| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hχb x).1 (hχb x).2
  have hone₂ (x : ℝ) (hx : x ≤ K) : χ₂ x = 1 := by simp only [χ₂, hone x hx, one_pow]
  have hzero₂ (x : ℝ) (hx : 2 * K ≤ x) : χ₂ x = 0 := by simp [χ₂, hzero x hx]
  have hlog₂ (x : ℝ) : |deriv χ₂ x * x| ≤ 2 * L := by
    have hx := (hχ.differentiable (by norm_num) x).hasDerivAt
    change |deriv (χ ^ 2) x * x| ≤ 2 * L
    rw [(hx.pow 2).deriv]
    change |(2 : ℝ) * χ x ^ (2 - 1) * deriv χ x * x| ≤ 2 * L
    have he : (2 : ℝ) * χ x ^ (2 - 1) * deriv χ x * x =
        (2 * χ x) * (deriv χ x * x) := by norm_num; ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hχbAbs _) (hlog _) (abs_nonneg _) zero_le_one).trans_eq (one_mul L)) zero_le_two
  obtain ⟨Ct, hCt, ht⟩ := exists_lpNorm_adjointLow_time_commutator_le (n := 3) hχ hone hzero
  obtain ⟨Ct₂, hCt₂, ht₂⟩ := exists_lpNorm_adjointLow_time_commutator_le (n := 3) hχ₂ hone₂ hzero₂
  let S₀ := Real.sqrt (1 + (2 * K) ^ 2)
  let F₀ := 2 * K * M
  let J₁ := (∫ z, A z * (2 * japaneseBracket z) ∂σ) * (1 + (2 * Real.pi)⁻¹)
  let J₃ := ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  let E₁ := Ct * |δ| + L * (2 * Real.pi + 1) * J₃
  let E₂ := Ct₂ * |δ| + (2 * L) * (2 * Real.pi + 1) * J₃
  let Z₀ := Real.sqrt 2 + M * S₀ + F₀ + E₂ + |2 * c|
  have hJ₁ : 0 ≤ J₁ := mul_nonneg
    (integral_nonneg fun z ↦ mul_nonneg (hA z) (mul_nonneg zero_le_two (japaneseBracket_pos z).le))
    (by positivity)
  have hJ₃ : 0 ≤ J₃ := integral_nonneg fun z ↦
    mul_nonneg (hA z) (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le) _)
  have hE₁ : 0 ≤ E₁ := by dsimp only [E₁]; positivity
  have hE₂ : 0 ≤ E₂ := by dsimp only [E₂]; positivity
  have hF₀ : 0 ≤ F₀ := mul_nonneg (by linarith) hM
  have hS₀ : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hZ₀ : 0 ≤ Z₀ := by dsimp only [Z₀]; positivity
  refine ⟨6 * Z₀ + S₀ + F₀ + E₁ + |c + δ / 2| + J₁ * S₀, by positivity, ?_⟩
  intro q hskew hq hgrowth hqA h B u v R α β H U V Uq Vr Rneg Ulo Usp Ut hh hB hu huc hv hvc hα hβ hαb hβb
    hUq hVr hRneg hUn hUqn hVrn hRn hfirst hsecond
  let P := fun (field : FT → ℂ) (p : FT) ↦ χ (H p.1 * scalarBracketFrequency p.2) • field p
  let P₂ := fun (field : FT → ℂ) (p : FT) ↦ χ₂ (H p.1 * scalarBracketFrequency p.2) • field p
  let source : FT → ℂ := fun p ↦ (H p.1 * α p.1) • R p
  let T : FT → ℂ := fun p ↦ (-β p.1) • R p
  let W := adjointCarrierSpatialDrift σ q
  have hH : Continuous H := by unfold H carrierScale; fun_prop
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hm : Measurable (fun p : FT ↦ H p.1 * scalarBracketFrequency p.2) :=
    (hH.measurable.comp measurable_fst).mul measurable_bracket
  have hPm : Measurable (fun p : FT ↦ χ (H p.1 * scalarBracketFrequency p.2)) :=
    hχ.continuous.measurable.comp hm
  have hP₂m : Measurable (fun p : FT ↦ χ₂ (H p.1 * scalarBracketFrequency p.2)) :=
    hχ₂.continuous.measurable.comp hm
  have hU := memLp_scalarSpatialFourier_test hu huc
  have hV := memLp_scalarSpatialFourier_test hv hvc
  have hUm := measurable_scalarSpatialFourier hu.continuous
  have hVm := measurable_scalarSpatialFourier hv.continuous
  have hPbound (field : FT → ℂ) (hF : MemLp field 2) : MemLp (P field) 2 ∧ N (P field) ≤ N field := by
    simpa only [one_mul] using bounded_smul hPm hF zero_le_one (fun p : FT ↦ hχbAbs _)
  have hP₂bound (field : FT → ℂ) (hF : MemLp field 2) : MemLp (P₂ field) 2 ∧ N (P₂ field) ≤ N field := by
    simpa only [one_mul] using bounded_smul hP₂m hF zero_le_one (fun p : FT ↦ hχ₂b _)
  have hPU := hPbound U hU
  have hPV := hPbound V hV
  have hP₂U := hP₂bound U hU
  have hP₂V := hP₂bound V hV
  have hsp := memLp_adjointLowFourier_bracket hK hχ.continuous.measurable hχbAbs hzero
    hH.measurable (fun a ↦ (hHp a).le) hUm.aestronglyMeasurable hUq
  have hsp₂ := memLp_adjointLowFourier_bracket hK hχ₂.continuous.measurable hχ₂b hzero₂
    hH.measurable (fun a ↦ (hHp a).le) hUm.aestronglyMeasurable hUq
  have hPS := low_scaled_residual hK hM hχ.continuous.measurable hH.measurable
    (fun a ↦ (hHp a).le) hχbAbs hzero hα hαb hRneg
  have hP₂S := low_scaled_residual hK hM hχ₂.continuous.measurable hH.measurable
    (fun a ↦ (hHp a).le) hχ₂b hzero₂ hα hαb hRneg
  have hWD := memLp_carrier_spatial_drift hq hA hqA hI₁ (hPm.smul hUm) hsp.1
  have hWD₂ := memLp_carrier_spatial_drift hq hA hqA hI₁ (hP₂m.smul hUm) hsp₂.1
  have hWV := memLp_carrier_spatial_drift hq hA hqA hI₁ hVm
    (scalarBracketFrequency_plancherel hv hvc).1
  have hVt := memLp_scalarSpatialFourier_test
    ((hv.fderiv_right (by simp)).clm_apply (contDiff_const (c := ((1, 0) : CT))))
    (hvc.fderiv_apply ℝ (1, 0))
  have hVt : MemLp (scalarSpatialFourier (scalarTimeDeriv v)) 2 := hVt
  obtain ⟨E, hE, hEn, he⟩ := localized_first_carrier hχ hχbAbs hL hlog
    hq hC hgrowth hmoment hA hqA hI₃ hu huc (ht h δ U hU) hfirst
  obtain ⟨E', hE', hE'n, he'⟩ := localized_first_carrier hχ₂ hχ₂b
    (mul_nonneg zero_le_two hL) hlog₂
    hq hC hgrowth hmoment hA hqA hI₃ hu huc (ht₂ h δ U hU) hfirst
  let U₂ := adjointLowFourier χ₂ H u
  let Ut₂ := adjointLowFourierTime χ₂ h δ u
  have he₂ : Ut₂ + W U₂ = P₂ V + P₂ source + E' - (c + δ / 2) • U₂ := he'
  have hsk := integral_adjointLowFourier_transport_pair hh hχ₂ hχ₂b hone₂ hzero₂ hu huc hv hvc
    hC hσ hskew (fun a ↦ hq.comp (measurable_const.prodMk measurable_id)) hgrowth hmoment
    (pair_integrable hWV.1 hP₂U.1) (pair_integrable hV hWD₂.1)
  have hsk' : pair (scalarSpatialFourier (scalarTimeDeriv v)) U₂ + pair (W V) U₂ =
      -(pair V Ut₂ + pair V (W U₂)) := by
    have hi := congrArg Complex.re hsk
    simpa only [pair, W, adjointCarrierSpatialDrift, U₂, Ut₂, V, H, Complex.add_re,
      Complex.neg_re] using hi
  have hident := localized_pair_energy hV hVt hWV.1 hP₂U.1 hWD₂.1 hP₂V.1 hP₂S.1
    hE' hsk' he₂ hsecond
  have hpv : pair V (P₂ V) = N (P V) ^ 2 := by
    change pair V (fun p ↦ χ (H p.1 * scalarBracketFrequency p.2) ^ 2 • V p) = _
    rw [pair_low_square (fun p ↦ χ (H p.1 * scalarBracketFrequency p.2))]
    exact pair_self hPV.1
  change pair V (P₂ V) = -pair T U₂ - pair V (P₂ source) - pair V E' + 2 * c * pair V U₂ at hident
  rw [hpv] at hident
  have hnegT : MemLp (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) 2 ∧
      N (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) ≤ M * N Rneg := by
    have hx : (fun p : FT ↦ (scalarBracketFrequency p.2)⁻¹ • T p) =
        fun p : FT ↦ (-β p.1) • Rneg p := by
      funext p
      exact smul_comm _ _ (R p)
    rw [hx]
    exact bounded_smul (hβ.neg.comp measurable_fst) hRneg hM
      (fun p ↦ by rw [abs_neg]; exact hβb _)
  have hpairT : |pair T U₂| ≤ (M * S₀) * B ^ 2 := by
    rw [pair_reweight (fun p ↦ scalarBracketFrequency p.2)
      (fun p ↦ (frequency_bracket_pos p).ne')]
    refine (abs_pair_le hnegT.1 hsp₂.1).trans ?_
    have ht := hnegT.2.trans (mul_le_mul_of_nonneg_left hRn hM)
    have hu₂ := hsp₂.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)
    exact (mul_le_mul ht hu₂ lpNorm_nonneg (mul_nonneg hM hB)).trans_eq (by ring)
  have hP₂Sn : N (P₂ source) ≤ F₀ * B := hP₂S.2.trans (mul_le_mul_of_nonneg_left hRn hF₀)
  have hE₂n : N E' ≤ E₂ * B := hE'n.trans (mul_le_mul_of_nonneg_left hUn hE₂)
  have hpairS := (abs_pair_le hV hP₂S.1).trans (mul_le_mul_of_nonneg_left hP₂Sn lpNorm_nonneg)
  have hpairE := (abs_pair_le hV hE').trans (mul_le_mul_of_nonneg_left hE₂n lpNorm_nonneg)
  have hpairU := (abs_pair_le hV hP₂U.1).trans
    (mul_le_mul_of_nonneg_left (hP₂U.2.trans hUn) lpNorm_nonneg)
  have hpairc := (abs_mul (2 * c) (pair V U₂)).le.trans
    (mul_le_mul_of_nonneg_left hpairU (abs_nonneg _))
  have henergy : N (P V) ^ 2 ≤ (Z₀ * B) ^ 2 + (Z₀ * B) * N V := by
    apply velocity_energy_bound hB hM hS₀ hF₀ hE₂ lpNorm_nonneg (show Z₀ = _ from rfl)
    have h1 := (neg_le_abs (pair T U₂)).trans hpairT
    have h2 := (neg_le_abs (pair V (P₂ source))).trans hpairS
    have h3 := (neg_le_abs (pair V E')).trans hpairE
    have h4 := (le_abs_self (2 * c * pair V U₂)).trans hpairc
    rw [hident]
    convert add_le_add (add_le_add (add_le_add h1 h2) h3) h4 using 1
    ring
  have hVang : AEStronglyMeasurable (adjointAngularProfile V) (adjointAngularMeasure 3) :=
    (hVm.comp adjointAngularCoordinates.symm.measurable).aestronglyMeasurable
  have hVr' := (memLp_adjointAngularProfile_iff V (fun a ξ ↦ carrierR (H a) ξ) 2).2 hVr
  obtain ⟨_, hhighn⟩ := memLp_one_sub_carrierP_of_carrierR hK hχ.continuous.measurable
    hχb hone hH.measurable (.of_forall fun p ↦ (hHp p.1).le) hVang hVr'
  let Vhi : FT → ℂ := fun p ↦ (1 - χ (H p.1 * scalarBracketFrequency p.2)) • V p
  have hhighn' : N Vhi ≤ Real.sqrt 2 * N Vr := by
    change N (fun p ↦ (1 - χ (H p.1 * scalarBracketFrequency p.2)) • V p) ≤ _
    change lpNorm (fun p ↦ (1 - carrierP χ (H p.1) p.2) • adjointAngularProfile V p)
      2 (adjointAngularMeasure 3) ≤ Real.sqrt 2 *
      lpNorm (fun p ↦ carrierR (H p.1) p.2 • adjointAngularProfile V p)
        2 (adjointAngularMeasure 3) at hhighn
    rw [lpNorm_adjointAngularProfile V (fun a ξ ↦ 1 - carrierP χ (H a) ξ),
      lpNorm_adjointAngularProfile V (fun a ξ ↦ carrierR (H a) ξ)] at hhighn
    simpa only [carrierP, japaneseBracket_adjointAngularFrequency] using hhighn
  have hsplit : V = P V + Vhi := by
    funext p
    simp only [P, Vhi, Pi.add_apply, ← add_smul, add_sub_cancel, one_smul]
  have hhighZ : N Vhi ≤ Z₀ * B := by
    refine (hhighn'.trans (mul_le_mul_of_nonneg_left hVrn (Real.sqrt_nonneg _))).trans ?_
    apply mul_le_mul_of_nonneg_right _ hB
    dsimp only [Z₀]
    linarith [mul_nonneg hM hS₀, abs_nonneg (2*c)]
  have htri : N V ≤ N (P V) + N Vhi :=
    calc
      N V = N (P V + Vhi) := congrArg (fun f ↦ N f) hsplit
      _ ≤ _ := lpNorm_add_le hPV.1 (g := Vhi) (by norm_num)
  have hNv : N V ≤ 3 * (Z₀ * B) := absorb_velocity (mul_nonneg hZ₀ hB) htri henergy hhighZ
  have hloc : Ut + W Ulo = P V + P source + E - (c + δ / 2) • Ulo := he
  have hUlo : MemLp Ulo 2 := hPU.1
  have hSp : MemLp (P source) 2 := hPS.1
  have hWlo : MemLp (W Ulo) 2 := hWD.1
  have hUt := localized_time_norm hPV.1 hSp hE hUlo hWlo hloc
  have hUtN : N Ut ≤ N V + (F₀ + E₁ + |c + δ / 2| + J₁ * S₀) * B := by
    have hPa := hPS.2.trans (mul_le_mul_of_nonneg_left hRn hF₀)
    have hEb := hEn.trans (mul_le_mul_of_nonneg_left hUn hE₁)
    have hcN := mul_le_mul_of_nonneg_left (hPU.2.trans hUn) (abs_nonneg (c + δ / 2))
    have hWn : N (W Ulo) ≤ J₁ * (S₀ * B) :=
      hWD.2.trans (mul_le_mul_of_nonneg_left (hsp.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)) hJ₁)
    exact hUt.2.trans ((add_le_add (add_le_add (add_le_add (add_le_add hPV.2 hPa) hEb) hcN)
      hWn).trans_eq (by ring))
  refine ⟨hsp.1, hUt.1, ?_⟩
  calc
    _ ≤ 3 * (Z₀ * B) + S₀ * B +
        (3 * (Z₀ * B) + (F₀ + E₁ + |c + δ / 2| + J₁ * S₀) * B) :=
      add_le_add (add_le_add hNv (hsp.2.trans (mul_le_mul_of_nonneg_left hUqn hS₀)))
        (hUtN.trans (add_le_add_left hNv _))
    _ = _ := by ring

private theorem uniform_adjoint_low_spacetime_bound_of_physical
    {S₀ : Set Y} {J : ℝ}
    (hS₀ : IsCompact S₀) (hJ : 0 ≤ J)
    {χ : ℝ → ℝ} {K δ c L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x, x ≤ K → χ x = 1) (hzero : ∀ x, 2 * K ≤ x → χ x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv χ x * x| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ},
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) →
    (hd : ∀ i, ContDiff ℝ ∞ (d i)) →
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S₀) →
    (hbc : ∀ i a, |b₀ i a| ≤ J) →
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J) →
      ∀ {h B : ℝ} {u v f : CT → ℂ} {G : Fin 3 → CT → ℂ} {α β : ℝ → ℝ},
      let H := carrierScale h δ
      let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
      let r := f - ∑ i, scalarSpatialDeriv i (G i)
      let Uq : FT → ℂ := fun p ↦ carrierQ (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier u p
      let Vr : FT → ℂ := fun p ↦ carrierR (H p.1) (adjointAngularFrequency p.2) •
        scalarSpatialFourier v p
      let Usp : FT → ℂ := fun p ↦ scalarBracketFrequency p.2 • adjointLowFourier χ H u p
      let Ut := adjointLowFourierTime χ h δ u
      0 < h → h ≤ 1 → 0 ≤ B →
      ContDiff ℝ ∞ u → HasCompactSupport u → (∀ x : CT, x.1 < 0 → u x = 0) →
      ContDiff ℝ ∞ v → HasCompactSupport v →
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ i, ContDiff ℝ ∞ (G i)) → (∀ i, HasCompactSupport (G i)) →
      Continuous α → Measurable β → (∀ a, |α a| ≤ M) → (∀ a, |β a| ≤ M) →
      MemLp Uq 2 volume → MemLp Vr 2 volume → N Uq ≤ B → N Vr ≤ B →
      scalarL2Norm f + (∑ i, scalarL2Norm (G i)) ≤ B →
      scalarTransport b u + (c + δ / 2) • u = v + (fun x ↦ (H x.1 * α x.1) • r x) →
      scalarTransport b v + (c - δ / 2) • v = (fun x ↦ (-β x.1) • r x) →
      MemLp Usp 2 volume ∧ MemLp Ut 2 volume ∧ scalarL2Norm v + N Usp + N Ut ≤ C * B := by
  let D := max J (compactFourierDecayConstant 4 S₀ * J)
  let A := 3 * (2 * Real.pi) * D
  have hD : 0 ≤ D := hJ.trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hb3 := shiftMeasure_bracket_cube
  have hbound (z : Y) : japaneseBracket z ≤ japaneseBracket z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_japaneseBracket z) (by norm_num : 1 ≤ 3)
  have hbr := (lipschitzWith_japaneseBracket (E := Y)).continuous.measurable
  have hm : Integrable (fun z : Y ↦ (1 + ‖z‖) ^ 1) adjointTransportShiftMeasure := by
    refine (hb3.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z, hbound z]
  have hi₁ : Integrable (fun z : Y ↦ A * (2 * japaneseBracket z)) adjointTransportShiftMeasure := by
    refine (hb3.const_mul (2 * A)).mono' ((measurable_const.mul (hbr.const_mul 2)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA (mul_nonneg zero_le_two (japaneseBracket_pos z).le)),
      ← mul_assoc, mul_comm A 2]
    exact mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg zero_le_two hA)
  have hi₃ : Integrable (fun z : Y ↦ A * (2 * japaneseBracket z) ^ 3) adjointTransportShiftMeasure := by
    simpa only [mul_pow, ← mul_assoc] using hb3.const_mul (A * 2 ^ 3)
  obtain ⟨C, hC, hest⟩ := uniform_adjoint_low_spacetime_bound (δ := δ) (c := c)
    hK hχ hχb hone hzero hL hlog hA adjointTransportShiftMeasure_neg hm (fun _ ↦ hA) hi₁ hi₃ hM
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro b₀ d hb₀ hd hds hbc hdj h B u v f G α β H b r Uq Vr Usp Ut hh hh₁ hB hu huc hfwd hv hvc hf hfc
    hG hGc hα hβ hαM hβM hUq hVr hUqB hVrB hflux he₁ he₂
  let k := adjointTransportShiftDensity b₀ d
  let q := adjointTransportWeylAmplitude k
  have hq : Measurable (fun p : ℝ × Y × Y ↦ q p.1 p.2.1 p.2.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_shiftDensity (fun j ↦ (hb₀ j).continuous.measurable)
      (fun j ↦ (hd j).continuous) i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (adjointSpatialDerivativeSymbol i) from by
          unfold adjointSpatialDerivativeSymbol
          fun_prop).measurable.comp (measurable_snd.comp measurable_snd))
  have hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A * japaneseBracket ξ :=
    transport_amplitude_bound hD (norm_shiftDensity_le hS₀ hd hds hbc hdj)
  have hgrowth (a : ℝ) (z ξ : Y) : ‖q a z ξ‖ ≤ A * (1 + ‖z‖ + ‖ξ‖) ^ 1 := by
    rw [pow_one]
    refine (hqA a z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA)
    have h := japaneseBracket_add_le (0 : Y) ξ
    simp [japaneseBracket] at h ⊢
    linarith [norm_nonneg z]
  have hdc i a : HasCompactSupport (d i ∘ scalarSliceMap a) :=
    hS₀.of_isClosed_subset isClosed_closure (hds i a)
  have hGc' i : HasCompactSupport (scalarSpatialDeriv i (G i)) :=
    (hGc i).fderiv_apply ℝ (scalarSpatialDirection i)
  have hG' i : Continuous (scalarSpatialDeriv i (G i)) :=
    ((hG i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsum (s : Finset (Fin 3)) : HasCompactSupport (∑ i ∈ s, scalarSpatialDeriv i (G i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : CT → ℂ))
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hGc' i).add ih
  have hrc : HasCompactSupport r := hfc.sub (hsum Finset.univ)
  have hsum_cont : Continuous (∑ i, scalarSpatialDeriv i (G i)) := by
    rw [show (∑ i, scalarSpatialDeriv i (G i)) = fun x ↦ ∑ i, scalarSpatialDeriv i (G i) x by
      funext x
      simp only [Finset.sum_apply]]
    exact continuous_finsetSum Finset.univ fun i _ ↦ hG' i
  have hr : Continuous r := hf.continuous.sub hsum_cont
  have he := adjoint_carrier_equations_fourier_of_physical hb₀ hd hdc hu huc hv hvc hr hrc hα he₁ he₂
  have hR := memLp_adjoint_carrier_residual_of_flux hf hfc hG hGc
  have hnorm {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
      N (scalarSpatialFourier w) = scalarL2Norm w := by
    rw [← scalarL2Norm_eq_lpNorm (memLp_scalarSpatialFourier_test hw hwc).aestronglyMeasurable]
    unfold scalarL2Norm
    rw [(integral_spatialFourier_sq hw hwc).2]
  have hRn := hR.2
  rw [hnorm hf hfc] at hRn
  simp_rw [fun i ↦ hnorm (hG i) (hGc i)] at hRn
  have hs : 1 ≤ Real.sqrt 2 := by norm_num
  have hBB : B ≤ Real.sqrt 2 * B := le_mul_of_one_le_left hB hs
  have huB := (unweighted_carrier_bound hh.le hh₁ hδ hu huc hfwd hUq).trans
    (mul_le_mul_of_nonneg_left hUqB (Real.sqrt_nonneg _))
  obtain ⟨hsp, ht, hn⟩ := hest (transport_amplitude_skew b₀ d) hq hgrowth hqA hh (mul_nonneg (Real.sqrt_nonneg _) hB) hu huc hv hvc
    hα.measurable hβ hαM hβM hUq hVr hR.1 huB (hUqB.trans hBB) (hVrB.trans hBB)
    ((hRn.trans hflux).trans hBB) he.1 he.2
  rw [hnorm hv hvc, ← mul_assoc] at hn
  exact ⟨hsp, ht, hn⟩


private theorem uniform_physical_carrier_closure
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a) (h₀ : P 0 ≠ 0)
    {Ksupport : Set Y} {J : ℝ}
    (hS : IsCompact Ksupport) (hJ : 0 ≤ J)
    {χ : ℝ → ℝ} {K δ c L M : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ},
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) →
    (hd : ∀ i, ContDiff ℝ ∞ (d i)) →
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ Ksupport) →
    (hbc : ∀ i a, |b₀ i a| ≤ J) →
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J) →
      ∀ {h B : ℝ} {θ : ℝ → ℝ} {m : Fin 3 → Fin 3 → CT → ℝ}
        {W₀ : CT → ℝ} {w : CT → ℂ},
      let H := carrierScale h δ
      let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
      let f := scalarShiftedOperator b m
        (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) c w
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let v := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).2
      let W := fun z : FT ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z
      let Z := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b w x) z
      let Uq := fun z : FT ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier u z
      let Usp := fun z : FT ↦ scalarBracketFrequency z.2 • adjointLowFourier χ H u z
      let Ut := adjointLowFourierTime χ h δ u
      let err := fun z : FT ↦ scalarSpatialFourier w z - g (θ z.1) • adjointLowFourier χ H u z
      0 < h → h ≤ 1 → 0 ≤ B → (∀ a, HasDerivAt θ (H a)⁻¹ a) →
      (∀ i j, ContDiff ℝ ∞ (m i j)) → (∀ i j x, |m i j x| ≤ M) →
      ContDiff ℝ ∞ W₀ → (∀ x, |W₀ x| ≤ M) →
      ContDiff ℝ ∞ w → HasCompactSupport w → (∀ x : CT, x.1 < 0 → w x = 0) →
      MemLp Z 2 volume → N W ≤ B → N Z ≤ B → scalarL2Norm f ≤ B →
      HasCompactSupport u ∧ HasCompactSupport v ∧
      MemLp Uq 2 volume ∧ MemLp Usp 2 volume ∧ MemLp Ut 2 volume ∧ MemLp err 2 volume ∧
      N Uq + scalarL2Norm v + N Usp + N Ut ≤ C * B ∧ N err ≤ C * h * B := by
  obtain ⟨C₁, hC₁, hInv⟩ := carrier_inverse_estimates (c := c)
    hp ho hP hg h₀ hδ hK hχ.continuous.measurable hχb hone hzero
  let α := fun a : ℝ ↦ oscillatorAlpha p * P a / smallHillEnergy p P g
  let β := fun a : ℝ ↦ g a / smallHillEnergy p P g
  let E := smallHillEnergy p P g
  let A := max 1 (E / oscillatorAlpha p)
  let Q := max (oscillatorAlpha p * A / E) (Real.sqrt E / E)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hα : 0 ≤ oscillatorAlpha p := (div_pos zero_lt_two (sub_pos.mpr hp')).le
  have hE := smallHillEnergy_pos hp ho hP hg h₀
  have hQ : 0 ≤ Q := (div_nonneg (Real.sqrt_nonneg _) hE.le).trans (le_max_right _ _)
  have hαQ (a : ℝ) : |α a| ≤ Q := by
    dsimp only [α]
    rw [abs_div, abs_mul, abs_of_nonneg hα, abs_of_pos hE]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg a).2 hα) hE.le).trans
      (le_max_left _ _)
  have hβQ (a : ℝ) : |β a| ≤ Q := by
    dsimp only [β]
    rw [abs_div, abs_of_pos hE]
    exact (div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg a).1 hE.le).trans
      (le_max_right _ _)
  obtain ⟨C₂, hC₂, hLow⟩ := uniform_adjoint_low_spacetime_bound_of_physical (c := c) (M := Q)
    hS hJ hK hχ hχb hone hzero hL hlog hQ hδ
  let S₁ := C₁ + (M + δ ^ 2 / 4 + 1) + 9 * M
  let C := C₁ + C₂ * S₁ + C₁ * (1 + C₂ * S₁)
  have hS₁ : 0 ≤ S₁ := by positivity
  have hS₁C : C₁ ≤ S₁ := by
    dsimp only [S₁]
    linarith [sq_nonneg δ]
  refine ⟨C, by positivity, ?_⟩
  intro b₀ d hb₀ hd hds hbc hdj h B θ m W₀ w H b f u v W Z Uq Usp Ut err hh hh₁ hB hθ' hm hmM hW₀ hW₀M hw hwc hwf hZ hWB hZB hfB
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id))
  have hH₀ (a : ℝ) : H a ≠ 0 := (mul_pos hh (Real.exp_pos _)).ne'
  have hθ : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ' a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ' a).deriv]
    exact hH.inv hH₀
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  obtain ⟨⟨hu, hus⟩, ⟨hv, hvs⟩⟩ :=
    physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH hH₀ hθ hb hw
  have huc : HasCompactSupport u := hwc.of_isClosed_subset isClosed_closure hus
  have hvc : HasCompactSupport v := hwc.of_isClosed_subset isClosed_closure hvs
  have huf (x : CT) (hx : x.1 < 0) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (forward_tsupport hwf (hus ht))
  let G : Fin 3 → CT → ℂ := fun i ↦ ∑ j, m i j • scalarSpatialDeriv j w
  let R₀ : CT → ℂ := (fun x ↦ (W₀ x + δ ^ 2 / 4) • w x) - f
  obtain ⟨hG, hGc, hR₀, hR₀c, hflux, hfluxB⟩ :=
    carrier_residual_flux (p := p) (c := c) (δ := δ) (H := H) (b := b)
      (oscillator_contDiff hP hg).1 hH hH₀ hθ hb hM hm hmM hW₀ hW₀M hw hwc hWB hfB
  have hsys := physical_carrier_system (m := m) (W := W₀) (c := c) hp ho hP hg h₀
    hH hH₀ (hasDerivAt_carrierScale h δ) hθ hθ' hb hw
  dsimp only at hsys
  rw [hflux] at hsys
  obtain ⟨⟨hUq, hUqB⟩, ⟨hVr, hVrB⟩, hErr⟩ :=
    hInv (b := b) hh hh₁ hB hθ.continuous.measurable hb hw hwc hwf hZ hWB hZB
  have hfluxB' : scalarL2Norm R₀ + (∑ i, scalarL2Norm (G i)) ≤ S₁ * B :=
    hfluxB.trans (mul_le_mul_of_nonneg_right (by dsimp only [S₁]; linarith) hB)
  have hscaled : C₁ * B ≤ S₁ * B := mul_le_mul_of_nonneg_right hS₁C hB
  obtain ⟨hsp, ht, hn⟩ := hLow hb₀ hd hds hbc hdj (B := S₁ * B) (u := u) (v := v) (f := R₀) (G := G)
    (α := α ∘ θ) (β := β ∘ θ) hh hh₁ (mul_nonneg hS₁ hB) hu huc huf hv hvc hR₀ hR₀c hG hGc
    (((oscillator_contDiff hP hg).1.continuous.const_mul _).div_const _ |>.comp hθ.continuous)
    (((oscillator_contDiff hP hg).2.continuous.div_const _).comp hθ.continuous).measurable
    (fun a ↦ hαQ (θ a)) (fun a ↦ hβQ (θ a)) hUq hVr (hUqB.trans hscaled)
    (hVrB.trans hscaled) hfluxB' hsys.1 hsys.2
  obtain ⟨he, hen⟩ := hErr (memLp_scalarSpatialFourier_test hv hvc)
  rw [carrier_plancherel_lpNorm hv hvc] at hen
  have hvB : scalarL2Norm v ≤ C₂ * (S₁ * B) := by
    linarith only [hn, show 0 ≤ N Usp from lpNorm_nonneg, show 0 ≤ N Ut from lpNorm_nonneg]
  have hCe : C₁ * (1 + C₂ * S₁) ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ C₂ * S₁ by positivity]
  refine ⟨huc, hvc, hUq, hsp, ht, he, ?_, ?_⟩
  · have hc : C₁ + C₂ * S₁ ≤ C := by
      dsimp only [C]
      linarith [show 0 ≤ C₁ * (1 + C₂ * S₁) by positivity]
    have hsum := add_le_add hUqB hn
    rw [← mul_assoc, ← add_mul] at hsum
    exact (by simpa only [add_assoc] using hsum : N Uq + scalarL2Norm v + N Usp + N Ut ≤
      (C₁ + C₂ * S₁) * B).trans (mul_le_mul_of_nonneg_right hc hB)
  · calc
      N err ≤ h * (C₁ * B + C₁ * scalarL2Norm v) := hen
      _ ≤ h * (C₁ * B + C₁ * (C₂ * (S₁ * B))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvB hC₁)) hh.le
      _ = (C₁ * (1 + C₂ * S₁)) * h * B := by ring
      _ ≤ C * h * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hh.le) hB

end LowCarrier


/-- The reconstruction error for the varying coefficient fields is first
order in the starting scale. Its constant is fixed by the coefficient
budgets, oscillator and spatial cutoff. -/
theorem exists_uniform_physical_carrier_reconstruction
    {S₀ : Set Space} (hS₀ : IsCompact S₀) {D K δ c : ℝ}
    (hD : 0 ≤ D) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K)
    {χ : ℝ → ℝ} {K₀ L : ℝ} (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a, a ≤ K₀ → χ a = 1)
    (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0) (hL : 0 ≤ L)
    (hlog : ∀ a, |deriv χ a * a| ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {B : Fin 3 → ST → ℝ} {m : Fin 3 → Fin 3 → ST → ℝ},
      (∀ i, (B i ∘ F).HasTemperateGrowth) → (∀ i j, (m i j ∘ F).HasTemperateGrowth) →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ B i (a, x)) y‖ ≤ D) →
      (∀ i a n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) y‖ ≤ D) →
      (∀ i a, tsupport (fun x ↦ B i (a, x)) ⊆ S₀) →
      (∀ i a, tsupport (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) ⊆ S₀) →
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ m i j (a, x)) y‖ ≤ D) →
      (∀ i j z, z.2 ∉ S₀ → m i j z = if i = j then 1 else 0) →
      (∀ i j z, |m i j z| ≤ K) →
      ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {θ : ℝ → ℝ} {W₀ : CT → ℝ},
      (∀ a, HasDerivAt θ (carrierScale h δ a)⁻¹ a) → W₀.HasTemperateGrowth →
      (∀ z, |W₀ z| ≤ K) →
      ∀ {w : CT → ℂ} (_hw : ContDiff ℝ ∞ w) (_hc : HasCompactSupport w),
      (∀ x ∈ tsupport w, 0 ≤ x.1) →
      let H := carrierScale h δ
      let b i := B i ∘ F
      let m' i j := m i j ∘ F
      let Pc := scalarShiftedOperator b m'
        (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + W₀ x) c
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ w x).1
      let E := fun x : CT ↦ w x - g (θ x.1) • physicalCarrierLow χ H u x
      MemLp E 2 volume ∧ N₂ E ≤ C * h * (adjointBracketNorm w + N₂ (Pc w)) := by
  obtain ⟨Cz, hCz, hZ⟩ := exists_uniform_saturated_carrier_transport_le hS₀ hD hK hδ c

  obtain ⟨C, hC, hclose⟩ := uniform_physical_carrier_closure (c := c) (δ := δ) (M := K)
    hp ho hP hg h₀ hS₀ hD hK₀ (hχ.of_le (by simp)) hχb hone hzero hL hlog (zero_le_one.trans hK) hδ
  refine ⟨C * (Cz + 1), by positivity, ?_⟩
  intro B m hB hm hBjet hBtjet hBsup hBtsup hmjet hmout hmK h hh hh₁ θ W₀ hθ hW₀ hW₀K
    w hw hc hw₀ H b m' Pc u E
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := (hB i).1
  have hH : ContDiff ℝ ∞ H := contDiff_carrierScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hθc : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ a).deriv]
    exact hH.inv (fun a ↦ (hHp a).ne')
  have hosc := oscillator_contDiff hP hg
  let V₀ (a : ℝ) := (p : ℝ) * P (θ a) ^ (p - 1)
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul ((hosc.1.comp hθc).pow _)
  obtain ⟨hZlp, hZb⟩ := hZ hB hm hBjet hBtjet hBsup hBtsup hmjet hmout hmK
    hh hh₁ hV₀ hW₀ (fun a ↦ hPK (θ a)) hW₀K hw hc hw₀
  let A := adjointBracketNorm w + N₂ (Pc w)
  let Budget := (Cz + 1) * A
  have hA : 0 ≤ A := add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
  have hAB : A ≤ Budget := by
    dsimp only [Budget]
    nlinarith only [mul_nonneg hCz hA]
  have hZB := hZb.trans (show Cz * A ≤ Budget by dsimp only [Budget]; linarith only [hA])
  have hwf (x : CT) (hx : x.1 < 0) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦ (not_le_of_gt hx) (hw₀ x hx')
  have hbss (i : Fin 3) (a : ℝ) : tsupport (b i ∘ scalarSliceMap a) ⊆ S₀ := hBsup i a
  have hbjet (i : Fin 3) (a : ℝ) (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (b i ∘ scalarSliceMap a) y‖ ≤ D := hBjet i a n hn y
  have he := hclose (b₀ := fun _ _ ↦ 0) (d := b) (fun _ ↦ contDiff_const) hb hbss
    (fun _ _ ↦ by simpa only [abs_zero] using hD) hbjet
    (h := h) (B := Budget) (θ := θ) (m := m') (W₀ := W₀) (w := w)
  dsimp only at he
  simp only [zero_add] at he
  have hWlp := (scalarBracketFrequency_plancherel hw hc).1
  have hWb : lpNorm (fun z : ST ↦ scalarBracketFrequency z.2 • scalarSpatialFourier w z) 2 volume ≤
      Budget := by
    rw [← scalarL2Norm_eq_lpNorm hWlp.aestronglyMeasurable]
    exact (le_add_of_nonneg_right (scalarL2Norm_nonneg (Pc w))).trans hAB
  have hLb : N₂ (Pc w) ≤ Budget :=
    (le_add_of_nonneg_left (scalarL2Norm_nonneg _)).trans hAB

  obtain ⟨huc, _, _, _, _, herr, _, hErr⟩ := he hh hh₁ (hA.trans hAB) hθ
    (fun i j ↦ (hm i j).1) (fun i j x ↦ hmK i j (F x)) hW₀.1 hW₀K hw hc hwf hZlp hWb hZB hLb
  have hu := (physical_carrier_amplitudes_smooth_support (c := c) (δ := δ) hP hg hH
    (fun a ↦ (hHp a).ne') hθc hb hw).1.1
  obtain ⟨hE, hEle⟩ := scalarL2Norm_physical_carrier_reconstruction hχ hzero
    hH.continuous.measurable hHp (hosc.2.continuous.comp hθc.continuous).measurable hw hc hu huc herr
  refine ⟨hE, hEle.trans_le (hErr.trans_eq ?_)⟩
  dsimp only [Budget]
  ring


private theorem exists_carrier_time_cutoff :
    ∃ M ≥ (0 : ℝ), ∀ l r : ℝ, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ a, χ a ∈ Icc (0 : ℝ) 1) ∧ (∀ a ∈ Ioo l r, χ a = 1) ∧
      ∀ a, |deriv χ a| ≤ M := by
  let f := Real.smoothTransition
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  let D := max 0 C
  have hD : 0 ≤ D := le_max_left _ _
  have hdb (a : ℝ) : |deriv f a| ≤ D := by
    by_cases ha : a ∈ Icc (0 : ℝ) 1
    · exact (hC a ha).trans (le_max_right _ _)
    · have hz : deriv f a = 0 := by
        rcases lt_or_ge a 0 with hneg | hnonneg
        · have he : f =ᶠ[nhds a] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hneg] with b hb
            exact Real.smoothTransition.zero_of_nonpos hb.le
          rw [he.deriv_eq, deriv_const]
        · have hpos : 1 < a := lt_of_not_ge (fun h ↦ ha ⟨hnonneg, h⟩)
          have he : f =ᶠ[nhds a] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hpos] with b hb
            exact Real.smoothTransition.one_of_one_le hb.le
          rw [he.deriv_eq, deriv_const]
      simp only [hz, abs_zero]
      exact hD
  refine ⟨2 * D, by positivity, fun l r ↦ ?_⟩
  let χ (a : ℝ) := f (a - l + 1) * f (r + 1 - a)
  have hχ : ContDiff ℝ ∞ χ :=
    (hf.comp ((contDiff_id.sub contDiff_const).add contDiff_const)).mul
      (hf.comp (contDiff_const.sub contDiff_id))
  have hχs : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := l - 1) (b := r + 1))
    intro a ha
    refine ⟨le_of_not_gt fun h ↦ ha ?_, le_of_not_gt fun h ↦ ha ?_⟩
    · change Real.smoothTransition (a - l + 1) * Real.smoothTransition (r + 1 - a) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul]
    · change Real.smoothTransition (a - l + 1) * Real.smoothTransition (r + 1 - a) = 0
      rw [Real.smoothTransition.zero_of_nonpos (x := r + 1 - a) (by linarith only [h]), mul_zero]
  have hf₀ (a : ℝ) : 0 ≤ f a := Real.smoothTransition.nonneg a
  have hf₁ (a : ℝ) : f a ≤ 1 := Real.smoothTransition.le_one a
  refine ⟨χ, hχ, hχs, fun a ↦ ⟨mul_nonneg (hf₀ _) (hf₀ _),
      (mul_le_of_le_one_right (hf₀ _) (hf₁ _)).trans (hf₁ _)⟩, fun a ha ↦ ?_, fun a ↦ ?_⟩
  · change Real.smoothTransition (a - l + 1) * Real.smoothTransition (r + 1 - a) = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith only [ha.1]),
      Real.smoothTransition.one_of_one_le (by linarith only [ha.2]), one_mul]
  · have hh₁ : HasDerivAt (fun x : ℝ ↦ x - l + 1) 1 a :=
      ((hasDerivAt_id' a).sub_const l).add_const 1
    have hh₂ : HasDerivAt (fun x : ℝ ↦ r + 1 - x) (-1) a := (hasDerivAt_id' a).const_sub (r + 1)
    have h := (((hf.differentiable (by simp) _).hasDerivAt.comp a hh₁).mul
      ((hf.differentiable (by simp) _).hasDerivAt.comp a hh₂)).deriv
    change |deriv χ a| ≤ _
    rw [show deriv χ a = (deriv f (a - l + 1) * 1) * f (r + 1 - a) +
        f (a - l + 1) * (deriv f (r + 1 - a) * (-1)) from h, mul_one, mul_neg, mul_one]
    calc
      _ ≤ |deriv f (a - l + 1) * f (r + 1 - a)| +
          |f (a - l + 1) * -deriv f (r + 1 - a)| := abs_add_le _ _
      _ ≤ D + D := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (hf₀ _)]
        exact add_le_add
          ((mul_le_of_le_one_right (abs_nonneg _) (hf₁ _)).trans (hdb _))
          ((mul_le_of_le_one_left (abs_nonneg _) (hf₁ _)).trans (hdb _))
      _ = _ := (two_mul D).symm

private theorem carrier_spatial_const_mul_le {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {a D : ℝ} {n : ℕ} {x : Space} (h : ‖iteratedFDeriv ℝ n f x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y ↦ a * f y) x‖ ≤ |a| * D := by
  have he := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := a) (x := x)
    (hf.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
  change ‖iteratedFDeriv ℝ n (a • f) x‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)


private theorem carrier_time_cutoff_drift_jet {χ : ℝ → ℝ} {B : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hB : ContDiff ℝ ∞ B) (a : ℝ) (y : Space) :
    graphAdjointTimeJet 1 (fun z : ST ↦ χ z.1 * B z) (a, y) =
      deriv χ a * B (a, y) + χ a * graphAdjointTimeJet 1 B (a, y) := by
  have hL := hasDerivAt_graphAdjointTimeJet_one
    (((hχ.comp contDiff_fst).mul hB).differentiable (by simp) (a, y))
  have hR := ((hχ.differentiable (by simp) a).hasDerivAt.mul
    (hasDerivAt_graphAdjointTimeJet_one (hB.differentiable (by simp) (a, y))))
  exact hL.deriv.symm.trans hR.deriv

private theorem exists_temperate_carrier_fields_on_slab
    {K : Set Space} (hK : IsCompact K) {D : ℝ} (hD : 0 ≤ D) :
    ∃ J ≥ (0 : ℝ), ∀ {B : Fin 3 → ST → ℝ} {m : Fin 3 → Fin 3 → ST → ℝ} {W : ST → ℝ},
      (∀ i, ContDiff ℝ ∞ (B i)) → (∀ i j, ContDiff ℝ ∞ (m i j)) → ContDiff ℝ ∞ W →
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ B i (a, x)) y‖ ≤ D) →
      (∀ i a n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) y‖ ≤ D) →
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ m i j (a, x)) y‖ ≤ D) →
      (∀ z : ST, z.2 ∉ K → (∀ i, B i z = 0) ∧
        (∀ i j, m i j z = if i = j then 1 else 0) ∧ W z = 0) →
      ∀ {M : ℝ}, 1 ≤ M → (∀ i j z, |m i j z| ≤ M) → (∀ z, |W z| ≤ M) →
      ∀ l r : ℝ, ∃ (B' : Fin 3 → ST → ℝ) (m' : Fin 3 → Fin 3 → ST → ℝ) (W' : ST → ℝ),
      (∀ i, (B' i ∘ F).HasTemperateGrowth) ∧ (∀ i j, (m' i j ∘ F).HasTemperateGrowth) ∧
      (W' ∘ F).HasTemperateGrowth ∧
      (∀ i a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ B' i (a, x)) y‖ ≤ J) ∧
      (∀ i a n, n ≤ 8 → ∀ y,
        ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B' i) (a, x)) y‖ ≤ J) ∧
      (∀ i a, tsupport (fun x ↦ B' i (a, x)) ⊆ K) ∧
      (∀ i a, tsupport (fun x ↦ graphAdjointTimeJet 1 (B' i) (a, x)) ⊆ K) ∧
      (∀ i j a n, n ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ n (fun x ↦ m' i j (a, x)) y‖ ≤ J) ∧
      (∀ i j z, z.2 ∉ K → m' i j z = if i = j then 1 else 0) ∧
      (∀ i j z, |m' i j z| ≤ M) ∧ (∀ z, |W' z| ≤ M) ∧
      (∀ i, EqOn (B' i) (B i) (Ioo l r ×ˢ univ)) ∧
      (∀ i j, EqOn (m' i j) (m i j) (Ioo l r ×ˢ univ)) ∧
      EqOn W' W (Ioo l r ×ˢ univ) := by
  obtain ⟨A, hA, hcut⟩ := exists_carrier_time_cutoff
  let J := (A + 1) * D + 1
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hDJ : D ≤ J := by dsimp only [J]; nlinarith only [mul_nonneg hA hD]
  refine ⟨J, hJ, ?_⟩
  intro B m W hB hm hW hBjet hBtjet hmjet hout M hM hmM hWM l r
  obtain ⟨χ, hχ, hχc, hχr, hχone, hχd⟩ := hcut l r
  let I (i j : Fin 3) : ℝ := if i = j then 1 else 0
  let B' (i : Fin 3) (z : ST) := χ z.1 * B i z
  let m' (i j : Fin 3) (z : ST) := I i j + χ z.1 * (m i j z - I i j)
  let W' (z : ST) := χ z.1 * W z
  have hmul {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hs : ∀ z, z.2 ∉ K → f z = 0) :
      (fun z ↦ χ z.1 * f z).HasTemperateGrowth :=
    (hasCompactSupport_time_mul hχc hK hs).hasTemperateGrowth ((hχ.comp contDiff_fst).mul hf)
  have hFt := graphTrialProductChart.symm.toContinuousLinearMap.hasTemperateGrowth
  have hBs (i : Fin 3) (a : ℝ) : ContDiff ℝ ∞ (fun y ↦ B i (a, y)) :=
    (hB i).comp (contDiff_const.prodMk contDiff_id)
  have hAbs (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχr a).1]; exact (hχr a).2
  have hBzero (i : Fin 3) (z : ST) (hz : z.2 ∉ K) : B' i z = 0 := by
    exact mul_eq_zero_of_right _ ((hout z hz).1 i)
  have hBtzero (i : Fin 3) (z : ST) (hz : z.2 ∉ K) : graphAdjointTimeJet 1 (B' i) z = 0 := by
    have he : B' i =ᶠ[nhds z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz] with x hx
      exact hBzero i x hx
    simp only [graphAdjointTimeJet, spacetimeBasisPartial, he.fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨B', m', W', fun i ↦ (hmul (hB i) (fun z hz ↦ (hout z hz).1 i)).comp hFt,
    fun i j ↦ ((Function.HasTemperateGrowth.const (I i j)).add
      (hmul ((hm i j).sub contDiff_const) (fun z hz ↦ sub_eq_zero.mpr ((hout z hz).2.1 i j)))).comp hFt,
    (hmul hW (fun z hz ↦ (hout z hz).2.2)).comp hFt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a n hn y
    have h := carrier_spatial_const_mul_le (a := χ a) (hBs i a) (hBjet i a n hn y)
    exact h.trans ((mul_le_of_le_one_left hD (hAbs a)).trans hDJ)
  · intro i a n hn y
    have hts : ContDiff ℝ ∞ (fun y : Space ↦ graphAdjointTimeJet 1 (B i) (a, y)) :=
      ((norm_iteratedFDeriv_graphAdjointTimeJet_le (hB i) 1).1).comp
        (contDiff_const.prodMk contDiff_id)
    have he : (fun x ↦ graphAdjointTimeJet 1 (B' i) (a, x)) =
        fun x ↦ deriv χ a * B i (a, x) + χ a * graphAdjointTimeJet 1 (B i) (a, x) :=
      funext (carrier_time_cutoff_drift_jet hχ (hB i) a)
    rw [he]
    have h1 : ContDiff ℝ ∞ (fun y ↦ deriv χ a * B i (a, y)) :=
      contDiff_const.mul (hBs i a)
    have h2 : ContDiff ℝ ∞ (fun y ↦ χ a * graphAdjointTimeJet 1 (B i) (a, y)) :=
      contDiff_const.mul hts
    change ‖iteratedFDeriv ℝ n ((fun y ↦ deriv χ a * B i (a, y)) +
      (fun y ↦ χ a * graphAdjointTimeJet 1 (B i) (a, y))) y‖ ≤ J
    rw [iteratedFDeriv_add (h1.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
      (h2.of_le (by simp : (n : ℕ∞ω) ≤ ∞))]
    refine (norm_add_le _ _).trans ?_
    have e1 := (carrier_spatial_const_mul_le (a := deriv χ a) (hBs i a)
      (hBjet i a n hn y)).trans (mul_le_mul_of_nonneg_right (hχd a) hD)
    have e2 := (carrier_spatial_const_mul_le (a := χ a) hts
      (hBtjet i a n hn y)).trans (mul_le_of_le_one_left hD (hAbs a))
    exact (add_le_add e1 e2).trans (by dsimp only [J]; linarith)
  · intro i a
    exact closure_minimal (fun y hy ↦ by by_contra h; exact hy (hBzero i (a, y) h)) hK.isClosed
  · intro i a
    exact closure_minimal (fun y hy ↦ by by_contra h; exact hy (hBtzero i (a, y) h)) hK.isClosed
  · intro i j a n hn y
    have hms : ContDiff ℝ ∞ (fun y ↦ m i j (a, y)) :=
      (hm i j).comp (contDiff_const.prodMk contDiff_id)
    have hmval : |I i j| ≤ (1 : ℝ) := by by_cases hij : i = j <;> simp [I, hij]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hz := hmjet i j a 0 hn y
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hz
      exact (abs_blend_le (hχr a).1 (hχr a).2 (hz.trans (le_add_of_nonneg_right zero_le_one))
        (hmval.trans (le_add_of_nonneg_left hD))).trans (by dsimp only [J]; nlinarith)
    | succ n =>
      have he : (fun y ↦ m' i j (a, y)) =
          fun y ↦ χ a * (m i j (a, y) - I i j) + I i j := by
        funext y
        exact add_comm _ _
      rw [he]
      rw [iteratedFDeriv_add_const_apply (by omega : 1 ≤ n + 1)]
      have hsub : ‖iteratedFDeriv ℝ (n + 1) (fun y ↦ m i j (a, y) - I i j) y‖ ≤ D := by
        rw [iteratedFDeriv_sub_const_apply (by omega : 1 ≤ n + 1)]
        exact hmjet i j a (n + 1) hn y
      exact (carrier_spatial_const_mul_le (a := χ a) (hms.sub contDiff_const) hsub).trans
        ((mul_le_of_le_one_left hD (hAbs a)).trans hDJ)
  · intro i j z hz
    change I i j + χ z.1 * (m i j z - I i j) = I i j
    rw [(hout z hz).2.1 i j]
    change I i j + χ z.1 * (I i j - I i j) = I i j
    rw [sub_self, mul_zero, add_zero]
  · intro i j z
    have hi : |I i j| ≤ M := by
      by_cases hij : i = j
      · simpa [I, hij] using hM
      · simpa [I, hij] using zero_le_one.trans hM
    exact abs_blend_le (hχr z.1).1 (hχr z.1).2 (hmM i j z) hi
  · intro z
    change |χ z.1 * W z| ≤ M
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hAbs _)).trans (hWM z)
  · intro i z hz
    change χ z.1 * B i z = _
    rw [hχone _ hz.1, one_mul]
  · intro i j z hz
    change I i j + χ z.1 * (m i j z - I i j) = _
    rw [hχone _ hz.1, one_mul, add_sub_cancel]
  · intro z hz
    change χ z.1 * W z = _
    rw [hχone _ hz.1, one_mul]


section GraphFamily

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The physical transport and reconstruction estimates on the common graph
tail use the same constants for all its trials. The potential input bounds
the geometry with the leading waveform. The correction to that waveform is
estimated from the common smoothed coefficients. -/
theorem exists_graph_trial_uniform_physical_carrier_bounds_of_geometric_potential
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (Q : (E × ℝ) × ST →L[ℝ] W) {Pwave : W → ℝ} {wave : ℕ → W → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε) (hh₀ : 0 < h₀) (hδ : 0 ≤ δ)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0) (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    {χ : ℝ → ℝ} {K₀ L₀ : ℝ} (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a, a ≤ K₀ → χ a = 1)
    (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0) (hL₀ : 0 ≤ L₀)
    (hlog : ∀ a, |deriv χ a * a| ≤ L₀) (c : ℝ)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hgeom : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ graph : RegularGraphTrial h δ t₀,
      graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      ∀ z : ST, t₀ < z.1 →
        let Pθ := P ∘ acousticFastPhase h δ
        |graphAdjointExtendedPotential t₀ hr hrR p graph.ψ (Pθ ∘ Prod.fst) (carrierScale h δ) Pθ z| ≤ M₀) :
    ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) a,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      graph.V = graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ →
      ∀ v : CT → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ x ∈ tsupport v, 0 ≤ x.1 ∧ t₀ + 2 * η < x.1) →
      let H := carrierScale h δ
      let θ := acousticFastPhase h δ
      let b i := graphAdjointExtendedDrift t₀ hr hrR graph.ψ i ∘ F
      let f := graphBasicPhysicalOperator t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) c v
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ v x).1
      let E := fun x : CT ↦ v x - g (θ x.1) • physicalCarrierLow χ H u x
      let A := adjointBracketNorm v + N₂ f
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b v)) z
      (MemLp E 2 volume ∧ N₂ E ≤ C * h * A) ∧
      (MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ C * A) ∧
      adjointTruncatedTimeNorm H v ≤ C * A := by
  obtain ⟨_, _, D, hD, hmet⟩ :=
    exists_graph_trial_uniform_metric_bounds rate L hη hr hrR hw hε hscale hf hbd
  let S₀ := tsupport (graphSourceCutoff hr hrR)
  have hS₀ : IsCompact S₀ := (graph_source_cutoff_spec hr hrR).2.1
  let Pmax := max 1 (smallHillEnergy p P g / oscillatorAlpha p)
  have hPmax : 0 ≤ Pmax := zero_le_one.trans (le_max_left _ _)
  have hPa (a : ℝ) : |P a| ≤ Pmax := (carrier_oscillator_bounds hp ho hP hg a).2
  obtain ⟨Mwave, hMwave, hwave⟩ :=
    exists_graph_trial_uniform_waveform_potential_bound rate Q hangle hreg hjets δ p hPmax hPa
  let K := D + M₀ + Mwave + (p : ℝ) * Pmax ^ (p - 1)
  have hpow : 0 ≤ (p : ℝ) * Pmax ^ (p - 1) := by positivity
  have htail : D ≤ K := by dsimp only [K]; linarith only [hM₀, hMwave, hpow]
  have hK : 1 ≤ K := hD.trans htail
  have hPK (a : ℝ) : |(p : ℝ) * P a ^ (p - 1)| ≤ K := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hPa a) _) (Nat.cast_nonneg p)).trans
      (by dsimp only [K]; linarith only [hD, hM₀, hMwave])
  obtain ⟨J, hJ, hlocal⟩ := exists_temperate_carrier_fields_on_slab hS₀ (zero_le_one.trans hD)
  obtain ⟨Cz, hCz, htransport⟩ := exists_uniform_saturated_carrier_transport_le hS₀ hJ hK hδ c
  obtain ⟨Cr, hCr, hrecon⟩ := exists_uniform_physical_carrier_reconstruction hS₀ hJ hK hδ
    hp ho hP hg hP₀ hPK hK₀ hχ hχb hone hzero hL₀ hlog (c := c)
  refine ⟨min h₀ 1, lt_min hh₀ zero_lt_one,
    1 + Cr + (1 + Real.sqrt 2) * Cz + 12 * D, by positivity, ?_⟩
  intro h hh graph hR hw' hε' hψ hV v hv hvc hsupport H θ b f u E A Z₀
  have hh₀' : h ∈ Ioo (0 : ℝ) h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh₁ : h ≤ 1 := hh.2.le.trans (min_le_right _ _)
  obtain ⟨hbglob, hmglob, _, _, hmb, hjoint, hbsp, hmsp⟩ := hmet h hh₀' graph hR hw' hε' hψ
  let B (i : Fin 3) (z : ST) := graphGlobalDrift t₀ η hr hrR graph.ψ z i
  let m := graphGlobalMatrix t₀ η hr hrR graph.ψ
  let W₀ := graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H (P ∘ θ)
  have hθ (a : ℝ) : HasDerivAt θ (H a)⁻¹ a := hasDerivAt_acoustic_fast_phase hh.1 a
  have hH := contDiff_carrierScale h δ
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh.1 (Real.exp_pos _)
  have hθc : ContDiff ℝ ∞ θ := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ a).differentiableAt, ?_⟩
    rw [show deriv θ = fun a ↦ (H a)⁻¹ from funext fun a ↦ (hθ a).deriv]
    exact hH.inv (fun a ↦ (hHpos a).ne')
  have hPθ := (oscillator_contDiff hP hg).1.comp hθc
  have hW₀ : ContDiff ℝ ∞ W₀ := by
    have hψs := graph.phase_smooth
    have hVs := graph.trial_smooth
    rw [hR] at hψs hVs
    apply contDiff_graph_global_potential hη hr hrR p hψs hVs hH.contDiffOn hPθ.contDiffOn
      (fun a _ ↦ (hHpos a).ne')
    · intro z hz
      rw [← hR] at hz
      exact hw.trans_le (hw'.trans ((graph.slope_bounds z hz).1))
    · intro z hz
      rw [← hR] at hz
      exact (sq_pos_of_pos graph.gap_pos).trans_le
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hbglob
  have hbjet (i : Fin 3) (a : ℝ) (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ B i (a, x)) y‖ ≤ D :=
    (norm_iteratedFDeriv_graph_drift_component_le hbglob a y i n).trans
      (hbsp n (hn.trans (by decide)) a y)
  have hbtime (i : Fin 3) (a : ℝ) (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ graphAdjointTimeJet 1 (B i) (a, x)) y‖ ≤ D := by
    obtain ⟨hs, ht⟩ := norm_iteratedFDeriv_graphAdjointTimeJet_le (hB i) 1
    refine (norm_iteratedFDeriv_graph_spatial_slice_le hs a y n).trans ((ht n (a, y)).trans ?_)
    let L : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun y ↦ by
        rw [one_mul]
        change ‖y i‖ ≤ ‖y‖
        exact PiLp.norm_apply_le y i)
    exact ((L.norm_iteratedFDeriv_comp_left hbglob.contDiffAt (by simp : (↑(n + 1) : ℕ∞ω) ≤ ∞)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)).trans ((hjoint (n + 1) (by omega) (a, y)).1)
  have hout (z : ST) (hz : z.2 ∉ S₀) : (∀ i, B i z = 0) ∧
      (∀ i j, m i j z = if i = j then 1 else 0) ∧ W₀ z = 0 := by
    obtain ⟨he, hm, hW⟩ := graph_global_coefficients_eq_exterior (η := η) hr hrR
      p graph.ψ graph.V H (P ∘ θ) hz
    exact ⟨fun i ↦ congrArg (fun y : Space ↦ y i) he, hm, hW⟩
  have hmjet (i j : Fin 3) (a : ℝ) (n : ℕ) (hn : n ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ m i j (a, x)) y‖ ≤ D :=
    hmsp n 0 (by omega) i j a y
  have hWK (z : ST) : |W₀ z| ≤ K := by
    let z' : ST := (graphCoefficientTime t₀ η z.1, z.2)
    have hz' : t₀ < z'.1 := lt_graph_coefficient_time hη z.1
    have hgeom' := hgeom h hh₀' graph hR hw' hε' hψ z' hz'
    have hcorr := hwave h hh.1 z' (hscale h hh₀' z'.1 hz') graph.ψ
    change |graphAdjointExtendedPotential t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) z'| ≤ K
    let a := graphAdjointExtendedPotential t₀ hr hrR p graph.ψ ((P ∘ θ) ∘ Prod.fst) H (P ∘ θ) z'
    let d := graphAdjointExtendedPotential t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) z'
    have he : |d - a| ≤ Mwave := by
      dsimp only [d, a]
      simp only [graphAdjointExtendedPotential, graphAdjointExtend, graphSourceExtend,
        ite_eq_left hz', sub_zero, zero_add, ← mul_sub, abs_mul]
      rw [hV]
      have hcut := (graph_source_cutoff_spec hr hrR).2.2.2.1 z'.2
      rw [abs_of_nonneg hcut.1]
      exact (mul_le_mul_of_nonneg_left hcorr hcut.1).trans (mul_le_of_le_one_left hMwave hcut.2)
    change |d| ≤ K
    rw [← sub_add_cancel d a]
    exact (abs_add_le _ _).trans ((add_le_add he (show |a| ≤ M₀ from hgeom')).trans
      (by dsimp only [K]; linarith only [hD, hpow]))
  let T := Prod.fst '' tsupport v
  have hTc : IsCompact T := hvc.image continuous_fst
  obtain ⟨right, hright⟩ := hTc.bddAbove
  let U := Ioo (t₀ + 2 * η) (right + 1)
  have hvU (x : CT) (hx : x ∈ tsupport v) : x ∈ U ×ˢ (univ : Set (Fin 3 → ℝ)) :=
    ⟨⟨(hsupport x hx).2, (hright ⟨x, hx, rfl⟩).trans_lt (lt_add_one _)⟩, mem_univ _⟩
  obtain ⟨Bt, mt, Wt, hBt, hmt, hWt, hbtj, hbtt, hbts, hbtts, hmtj, hmto, hmtK, hWtK,
    hBte, hmte, hWte⟩ := hlocal hB hmglob hW₀ hbjet hbtime hmjet hout hK
      (fun i j z ↦ (hmb z i j).trans htail) hWK (t₀ + 2 * η) (right + 1)
  let b' i := Bt i ∘ F
  let f' := scalarShiftedOperator b' (fun i j ↦ mt i j ∘ F)
    (fun x ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + Wt (F x)) c v
  have hbe (i : Fin 3) : EqOn (b' i) (b i) (U ×ˢ (univ : Set (Fin 3 → ℝ))) := by
    intro x hx
    exact (hBte i ⟨hx.1, mem_univ _⟩).trans ((graph_global_drift_apply hr hrR graph.ψ
      (F x) i).trans (graph_coefficient_time_extend_eq hη _ hx.1.1.le))
  have hme (i j : Fin 3) : EqOn (mt i j ∘ F)
      (graphAdjointExtendedMatrix t₀ hr hrR graph.ψ i j ∘ F) (U ×ˢ univ) := by
    intro x hx
    exact (hmte i j ⟨hx.1, mem_univ _⟩).trans (graph_coefficient_time_extend_eq hη _ hx.1.1.le)
  have hpot : EqOn (fun x : CT ↦ (H x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ x.1) ^ (p - 1)) + Wt (F x))
      (fun x : CT ↦ graphTrialOscillatorPotential p H (P ∘ θ) (F x) +
        graphAdjointExtendedPotential t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) (F x))
      (U ×ˢ univ) := by
    intro x hx
    have he := (hWte ⟨hx.1, mem_univ _⟩).trans
      (graph_coefficient_time_extend_eq (z := F x) hη
        (graphAdjointExtendedPotential t₀ hr hrR p graph.ψ graph.V H (P ∘ θ)) hx.1.1.le)
    have hfst : (F x).1 = x.1 := rfl
    simp only [he, graphTrialOscillatorPotential, Function.comp_apply, hfst, div_eq_mul_inv,
      inv_pow, mul_comm ((H x.1 ^ 2)⁻¹)]
  obtain ⟨hDe, hfe⟩ := scalar_adjoint_images_eq_of_eqOn_tsupport
    (isOpen_Ioo.prod isOpen_univ) hvU c hbe hme hpot
  change f' = f at hfe
  have hAmp :
      physicalCarrierAmplitudes p P g H θ b' c δ v = physicalCarrierAmplitudes p P g H θ b c δ v := by
    exact congrArg (fun D : CT → ℂ ↦ fun x : CT ↦
      let z := H x.1 • (D x + (c + δ / 2) • v x)
      let uv := carrierInverse p P g (θ x.1) (v x) z
      (uv.1, (H x.1)⁻¹ • uv.2)) hDe
  have hrec := hrecon hBt hmt hbtj hbtt hbts hbtts hmtj hmto hmtK hh.1 hh₁ hθ hWt
    (fun x ↦ hWtK (F x)) hv hvc (fun x hx ↦ (hsupport x hx).1)
  change MemLp (fun x : CT ↦ v x - g (θ x.1) • physicalCarrierLow χ H
    (fun y ↦ (physicalCarrierAmplitudes p P g H θ b' c δ v y).1) x) 2 volume ∧
    N₂ (fun x : CT ↦ v x - g (θ x.1) • physicalCarrierLow χ H
      (fun y ↦ (physicalCarrierAmplitudes p P g H θ b' c δ v y).1) x) ≤
      Cr * h * (adjointBracketNorm v + N₂ f') at hrec
  rw [hAmp, hfe] at hrec
  have hA : 0 ≤ A := add_nonneg (scalarL2Norm_nonneg _) (scalarL2Norm_nonneg _)
  refine ⟨⟨hrec.1, hrec.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by
      have h := mul_nonneg (Real.sqrt_nonneg 2) hCz
      nlinarith only [h, hCz, hD]) hh.1.le)
    hA)⟩, ?_⟩
  let V₀ (a : ℝ) := (p : ℝ) * P (θ a) ^ (p - 1)
  have hV₀ : ContDiff ℝ ∞ V₀ := contDiff_const.mul (hPθ.pow _)
  obtain ⟨hZ, hZle⟩ := htransport hBt hmt hbtj hbtt hbts hbtts hmtj hmto hmtK hh.1 hh₁
    hV₀ hWt (fun a ↦ hPK (θ a)) (fun x ↦ hWtK (F x)) hv hvc (fun x hx ↦ (hsupport x hx).1)
  let bglob (i : Fin 3) (x : CT) := B i (F x)
  have hgbe (i : Fin 3) : EqOn (b' i) (bglob i) (U ×ˢ (univ : Set (Fin 3 → ℝ))) :=
    fun x hx ↦ hBte i ⟨hx.1, mem_univ _⟩
  have hd₀ : scalarTransport b' v = scalarTransport bglob v :=
    (scalar_adjoint_images_eq_of_eqOn_tsupport (isOpen_Ioo.prod isOpen_univ) hvU c hgbe
      (b := fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ rfl) (V := fun _ ↦ 0) (fun _ _ ↦ rfl)).1
  let Z (z : ST) := carrierQ (H z.1) (adjointAngularFrequency z.2) •
    scalarSpatialFourier (scalarTimeWeight H (scalarTransport b' v)) z
  change MemLp Z 2 volume at hZ
  change lpNorm Z 2 volume ≤ Cz * (adjointBracketNorm v + N₂ f') at hZle
  rw [hfe] at hZle
  have horiginal : Z = Z₀ := by
    change (fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (scalarTimeWeight H (scalarTransport b' v)) z) = _
    rw [hDe]
  have hCz' : Cz ≤ 1 + Cr + (1 + Real.sqrt 2) * Cz + 12 * D := by
    have h := mul_nonneg (Real.sqrt_nonneg 2) hCz
    nlinarith only [h, hCr, hD]
  refine ⟨⟨horiginal ▸ hZ, horiginal ▸ hZle.trans (mul_le_mul_of_nonneg_right hCz' hA)⟩, ?_⟩
  have hZeq : Z = fun z : ST ↦ carrierR (H z.1) ((2 * Real.pi) • z.2) •
      scalarSpatialFourier (scalarTransport bglob v) z := by
    funext z
    change carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H x.1 • scalarTransport b' v x) z = _
    rw [scalarSpatialFourier_time_smul, hd₀]
    simp only [adjointAngularFrequency_apply, carrierR, smul_smul, mul_comm (H z.1)]
  have hnorm : adjointCarrierTransportNorm H bglob v = lpNorm Z 2 volume := by
    rw [adjointCarrierTransportNorm, ← hZeq, scalarL2Norm_eq_lpNorm hZ.aestronglyMeasurable]
  obtain ⟨hbgs, _, _, hbgval, hbgdiv⟩ := graph_carrier_drift_bounds hbglob isClosed_closure
    (fun z hz ↦ (graph_global_coefficients_eq_exterior (η := η) hr hrR p graph.ψ graph.V H (P ∘ θ) hz).1)
    (zero_le_one.trans hD) (fun n hn ↦ hbsp n (hn.trans (by decide)))
  have ht := adjointTruncatedTimeNorm_le hH.continuous hHpos (show 0 ≤ 3 * D by positivity)
    hbgs hbgval hbgdiv hv hvc
  rw [hnorm] at ht
  have ht' := add_le_add (mul_le_mul_of_nonneg_left hZle (Real.sqrt_nonneg 2))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := adjointBracketNorm v)
      (scalarL2Norm_nonneg f)) (show 0 ≤ (3 + 1 : ℝ) * (3 * D) by positivity))
  norm_num at ht ht'
  exact ht.trans (ht'.trans (by change _ ≤ _ * A; nlinarith only [mul_nonneg (by positivity : 0 ≤ 1 + Cr + Cz) hA]))

end GraphFamily


section GeometryJets

open Filter
open scoped Topology

local notation "∂ᵢ" => spacetimeBasisPartial

@[reducible] private def CarrierJetValues {ι : Type*} (U : Set ST) (f : ι → ST → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧ ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ U → |f i z| ≤ C

@[reducible] private def CarrierJetBound {ι : Type*} (U : Set ST) (f : ι → ST → ℝ) : ℕ → Prop
  | 0 => CarrierJetValues U f
  | n + 1 => CarrierJetValues U f ∧ ∀ j : Fin 4, CarrierJetBound U (fun i ↦ ∂ᵢ j (f i)) n

private theorem carrierJet_zero {ι : Type*} {U : Set ST} {f : ι → ST → ℝ} {n : ℕ}
    (h : CarrierJetBound U f n) : CarrierJetBound U f 0 := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

private theorem carrierJet_down {ι : Type*} {U : Set ST} {f : ι → ST → ℝ} {n : ℕ}
    (h : CarrierJetBound U f (n + 1)) : CarrierJetBound U f n := by
  induction n generalizing f with
  | zero => exact h.1
  | succ _ ih => exact ⟨h.1, fun j ↦ ih (h.2 j)⟩

private theorem carrierJet_smooth {ι : Type*} {U : Set ST} {f : ι → ST → ℝ} {n : ℕ}
    (h : CarrierJetBound U f n) (i : ι) : ContDiffOn ℝ ∞ (f i) U := (carrierJet_zero h).1 i

private theorem carrierJet_congr {ι : Type*} {U : Set ST} (ho : IsOpen U) {f g : ι → ST → ℝ}
    {n : ℕ} (hf : CarrierJetBound U f n) (he : ∀ i, EqOn (f i) (g i) U) :
    CarrierJetBound U g n := by
  have h0 {f g : ι → ST → ℝ} (hf : CarrierJetBound U f 0) (he : ∀ i, EqOn (f i) (g i) U) :
      CarrierJetBound U g 0 := by
    obtain ⟨hs, C, hC, hb⟩ := hf
    exact ⟨fun i ↦ (hs i).congr (he i).symm, C, hC, fun i z hz ↦ he i hz ▸ hb i z hz⟩
  induction n generalizing f g with
  | zero => exact h0 hf he
  | succ n ih =>
    refine ⟨h0 hf.1 he, fun j ↦ ih (hf.2 j) (fun i z hz ↦ ?_)⟩
    have hd : f i =ᶠ[nhds z] g i := Filter.mem_of_superset (ho.mem_nhds hz) (he i)
    exact congrArg (fun d : ST →L[ℝ] ℝ ↦ d (spacetimeBasisDirection j)) hd.fderiv_eq

private theorem carrierJet_const {ι : Type*} {U : Set ST} (c : ℝ) (n : ℕ) :
    CarrierJetBound U (fun _ : ι ↦ fun _ : ST ↦ c) n := by
  induction n generalizing c with
  | zero => exact ⟨fun _ ↦ contDiffOn_const, |c|, abs_nonneg _, fun _ _ _ ↦ le_rfl⟩
  | succ n ih =>
    exact ⟨⟨fun _ ↦ contDiffOn_const, |c|, abs_nonneg _, fun _ _ _ ↦ le_rfl⟩,
      fun j ↦ by
        have he : (fun _ : ι ↦ ∂ᵢ j (fun _ : ST ↦ c)) = fun _ _ ↦ 0 := by
          funext i z
          rw [spacetimeBasisPartial, fderiv_const_apply]
          rfl
        rw [he]
        exact ih (0 : ℝ)⟩

private theorem carrierJet_add {ι : Type*} {U : Set ST} (ho : IsOpen U) {f g : ι → ST → ℝ}
    {n : ℕ} (hf : CarrierJetBound U f n) (hg : CarrierJetBound U g n) :
    CarrierJetBound U (fun i z ↦ f i z + g i z) n := by
  have hzero {f g : ι → ST → ℝ} (hf : CarrierJetBound U f 0) (hg : CarrierJetBound U g 0) :
      CarrierJetBound U (fun i z ↦ f i z + g i z) 0 := by
    obtain ⟨hs, A, hA, hAb⟩ := hf
    obtain ⟨ht, B, hB, hBb⟩ := hg
    exact ⟨fun i ↦ (hs i).add (ht i), A + B, add_nonneg hA hB, fun i z hz ↦
      (abs_add_le _ _).trans (add_le_add (hAb i z hz) (hBb i z hz))⟩
  induction n generalizing f g with
  | zero => exact hzero hf hg
  | succ n ih =>
    refine ⟨hzero hf.1 hg.1, fun j ↦ carrierJet_congr ho (ih (hf.2 j) (hg.2 j)) (fun i z hz ↦ ?_)⟩
    have hd := ho.mem_nhds hz
    simp only [spacetimeBasisPartial, fderiv_fun_add
      (((carrierJet_smooth hf i).contDiffAt hd).differentiableAt (by simp))
      (((carrierJet_smooth hg i).contDiffAt hd).differentiableAt (by simp)),
      add_apply]

private theorem carrierJet_mul {ι : Type*} {U : Set ST} (ho : IsOpen U) {f g : ι → ST → ℝ}
    {n : ℕ} (hf : CarrierJetBound U f n) (hg : CarrierJetBound U g n) :
    CarrierJetBound U (fun i z ↦ f i z * g i z) n := by
  have hzero {f g : ι → ST → ℝ} (hf : CarrierJetBound U f 0) (hg : CarrierJetBound U g 0) :
      CarrierJetBound U (fun i z ↦ f i z * g i z) 0 := by
    obtain ⟨hs, A, hA, hAb⟩ := hf
    obtain ⟨ht, B, hB, hBb⟩ := hg
    exact ⟨fun i ↦ (hs i).mul (ht i), A * B, mul_nonneg hA hB, fun i z hz ↦ by
      rw [abs_mul]
      exact mul_le_mul (hAb i z hz) (hBb i z hz) (abs_nonneg _) hA⟩
  induction n generalizing f g with
  | zero => exact hzero hf hg
  | succ n ih =>
    refine ⟨hzero hf.1 hg.1, fun j ↦ carrierJet_congr ho
      (carrierJet_add ho (ih (carrierJet_down hf) (hg.2 j)) (ih (hf.2 j) (carrierJet_down hg)))
      (fun i z hz ↦ ?_)⟩
    have hd := ho.mem_nhds hz
    simp only [spacetimeBasisPartial, fderiv_fun_mul
      (((carrierJet_smooth hf i).contDiffAt hd).differentiableAt (by simp))
      (((carrierJet_smooth hg i).contDiffAt hd).differentiableAt (by simp)),
      add_apply, smul_apply, smul_eq_mul, mul_comm (g i z)]

private theorem carrierJet_sub {ι : Type*} {U : Set ST} (ho : IsOpen U) {f g : ι → ST → ℝ}
    {n : ℕ} (hf : CarrierJetBound U f n) (hg : CarrierJetBound U g n) :
    CarrierJetBound U (fun i z ↦ f i z - g i z) n :=
  carrierJet_congr ho (carrierJet_add ho hf (carrierJet_mul ho (carrierJet_const (-1) n) hg))
    (fun _ _ _ ↦ by ring)

private theorem carrierJet_sum {ι κ : Type*} {U : Set ST} (ho : IsOpen U) (s : Finset κ)
    {f : κ → ι → ST → ℝ} {n : ℕ} (h : ∀ j ∈ s, CarrierJetBound U (f j) n) :
    CarrierJetBound U (fun i z ↦ ∑ j ∈ s, f j i z) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (carrierJet_const (ι := ι) (U := U) 0 n)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact carrierJet_add ho (h j (Finset.mem_insert_self _ _))
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private theorem carrierJet_rpow {ι : Type*} {U : Set ST} (ho : IsOpen U) {f : ι → ST → ℝ}
    {n : ℕ} (hf : CarrierJetBound U f n) {w : ℝ} (hw : 0 < w)
    (hlo : ∀ i z, z ∈ U → w ≤ f i z) (e : ℝ) :
    CarrierJetBound U (fun i z ↦ f i z ^ e) n := by
  have hzero (hf : CarrierJetBound U f 0) (e : ℝ) :
      CarrierJetBound U (fun i z ↦ f i z ^ e) 0 := by
    obtain ⟨hs, C, hC, hb⟩ := hf
    let A := max (w ^ e) (C ^ e)
    have hA : 0 ≤ A := (Real.rpow_nonneg hw.le _).trans (le_max_left ..)
    refine ⟨fun i z hz ↦ ((hs i).contDiffAt (ho.mem_nhds hz) |>.rpow_const_of_ne
      (hw.trans_le (hlo i z hz)).ne').contDiffWithinAt, A, hA, fun i z hz ↦ ?_⟩
    have hp := hw.trans_le (hlo i z hz)
    rw [abs_of_nonneg (Real.rpow_nonneg hp.le _)]
    rcases le_or_gt 0 e with he | he
    · exact (Real.rpow_le_rpow hp.le ((le_abs_self _).trans (hb i z hz)) he).trans (le_max_right ..)
    · exact (Real.rpow_le_rpow_of_nonpos hw (hlo i z hz) he.le).trans (le_max_left ..)
  induction n generalizing e with
  | zero => exact hzero hf e
  | succ n ih =>
    refine ⟨hzero hf.1 e, fun j ↦ carrierJet_congr ho
      (carrierJet_mul ho (carrierJet_mul ho (carrierJet_const e n) (ih (carrierJet_down hf) (e - 1)))
        (hf.2 j)) (fun i z hz ↦ ?_)⟩
    have hfd := ((carrierJet_smooth hf i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he := (Real.hasDerivAt_rpow_const (p := e)
      (Or.inl (hw.trans_le (hlo i z hz)).ne')).hasFDerivAt
    change _ = fderiv ℝ ((fun x : ℝ ↦ x ^ e) ∘ f i) z (spacetimeBasisDirection j)
    rw [(he.comp z hfd.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, spacetimeBasisPartial]
    ring

private theorem carrierJet_of_joint {ι : Type*} {U : Set ST} {f : ι → ST → ℝ} {n : ℕ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k ≤ n, ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ U → ‖iteratedFDeriv ℝ k (f i) z‖ ≤ C) :
    CarrierJetBound U f n := by
  have h0 {f : ι → ST → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (hb : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ U → ‖f i z‖ ≤ C) : CarrierJetBound U f 0 := by
    obtain ⟨C, hC, hCb⟩ := hb
    exact ⟨fun i ↦ (hf i).contDiffOn, C, hC,
      fun i z hz ↦ by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCb i z hz⟩
  have hbase : CarrierJetBound U f 0 := h0 hf (by simpa only [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le _))
  induction n generalizing f with
  | zero => exact hbase
  | succ n ih =>
    refine ⟨hbase, fun j ↦ ?_⟩
    let L := ContinuousLinearMap.apply ℝ ℝ (spacetimeBasisDirection j)
    have hs (i : ι) : ContDiff ℝ ∞ (fderiv ℝ (f i)) := (hf i).fderiv_right (by simp)
    have hpart (k : ℕ) (hk : k ≤ n) : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ U →
        ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ (f i)) z‖ ≤ C := by
      obtain ⟨C, hC, hCb⟩ := hb (k + 1) (by omega)
      refine ⟨‖L‖ * C, by positivity, fun i z hz ↦ ?_⟩
      refine (L.norm_iteratedFDeriv_comp_left (hs i).contDiffAt (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_left (hCb i z hz) (norm_nonneg L)
    change CarrierJetBound U (fun i ↦ L ∘ fderiv ℝ (f i)) n
    exact ih (f := fun i ↦ L ∘ fderiv ℝ (f i)) (fun i ↦ L.contDiff.comp (hs i)) hpart
      (h0 (fun i ↦ L.contDiff.comp (hs i)) (by simpa only [norm_iteratedFDeriv_zero] using hpart 0 (Nat.zero_le _)))


private theorem carrierJet_coordinate {ι : Type*} {t₀ R : ℝ} (hR : 0 < R)
    (j : Fin 3) (n : ℕ) :
    CarrierJetBound (Ioi t₀ ×ˢ ball (0 : Space) R) (fun _ : ι ↦ fun z : ST ↦ z.2 j) n := by
  let L := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  change CarrierJetBound _ (fun _ : ι ↦ (L : ST → ℝ)) n
  apply carrierJet_of_joint (fun _ ↦ L.contDiff)
  intro k hk
  by_cases h : 1 ≤ k
  · exact ⟨‖L‖, norm_nonneg _, fun _ z _ ↦ norm_iteratedFDeriv_linear_le L h z⟩
  · have hk : k = 0 := by omega
    subst k
    refine ⟨R, hR.le, fun _ z hz ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact (PiLp.norm_apply_le z.2 j).trans (mem_ball_zero_iff.mp hz.2).le

private theorem carrierJet_trace {ι : Type*} {U : Set ST} (ho : IsOpen U)
    {f : ST → ι → ST → ℝ} {n : ℕ} (h : ∀ v, CarrierJetBound U (f v) n) :
    CarrierJetBound U (fun i z ↦ graphWaveTrace (fun v ↦ f v i z)) n :=
  carrierJet_sub ho (h (1, 0)) (carrierJet_sum ho Finset.univ fun j _ ↦
    h (0, EuclideanSpace.basisFun (Fin 3) ℝ j))

private theorem carrierJet_slope {ι : Type*} {U : Set ST} (ho : IsOpen U)
    {ψ : ι → ST → ℝ} {n : ℕ} (hψ : CarrierJetBound U ψ (n + 1)) :
    CarrierJetBound U (fun i ↦ phaseGraphSlope 1 (ψ i)) n :=
  carrierJet_congr ho (carrierJet_add ho (carrierJet_const 1 n) (hψ.2 0))
    (fun _ _ _ ↦ by simp [phaseGraphSlope, spacetimeBasisPartial])

private theorem carrierJet_log_time_partial {ι : Type*} {U : Set ST} (ho : IsOpen U)
    {ψ : ι → ST → ℝ} {n : ℕ} (hψ : CarrierJetBound U ψ (n + 1)) (j : Fin 4) :
    CarrierJetBound U (fun i ↦ ∂ᵢ j (graphLogTime (ψ i))) n := by
  refine carrierJet_congr ho
    (carrierJet_add ho (carrierJet_const (spacetimeBasisDirection j).1 n) (hψ.2 j))
    (fun i z hz ↦ ?_)
  have hd := ((carrierJet_smooth hψ i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  change _ = fderiv ℝ (fun y : ST ↦ y.1 + ψ i y) z (spacetimeBasisDirection j)
  simp [spacetimeBasisPartial, fderiv_fun_add differentiableAt_fst hd, fderiv_fst]

private theorem carrierJet_slow_component {ι : Type*} {t₀ R : ℝ} (hR : 0 < R)
    {ψ : ι → ST → ℝ} {n : ℕ}
    (hψ : CarrierJetBound (Ioi t₀ ×ˢ ball (0 : Space) R) ψ (n + 1))
    {w : ℝ} (hw : 0 < w)
    (hlo : ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → w ≤ phaseGraphSlope 1 (ψ i) z)
    (v : ST) (j : Fin 4) :
    CarrierJetBound (Ioi t₀ ×ˢ ball (0 : Space) R) (fun i ↦ graphSlowComponent (ψ i) v j) n := by
  let U := Ioi t₀ ×ˢ ball (0 : Space) R
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_ball
  have hu (k : Fin 3) : CarrierJetBound U (fun _ : ι ↦ fun z : ST ↦ (v.2 + v.1 • z.2) k) n := by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      carrierJet_add ho (carrierJet_const (v.2 k) n)
        (carrierJet_mul ho (carrierJet_const v.1 n) (carrierJet_coordinate hR k n))
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · have hsum := carrierJet_sum ho Finset.univ (fun k _ ↦ carrierJet_mul ho (hu k) (hψ.2 k.succ))
    have hinv := carrierJet_rpow ho (carrierJet_slope ho hψ) hw hlo (-1)
    refine carrierJet_congr ho (carrierJet_mul ho (carrierJet_sub ho (carrierJet_const v.1 n) hsum)
      hinv) (fun i z _ ↦ ?_)
    have h := basis_eval (fderiv ℝ (ψ i) z) (0, v.2 + v.1 • z.2)
    rw [Fin.sum_univ_succ] at h
    simp only [boxCoordinates_zero, boxCoordinates_succ, zero_mul, zero_add] at h
    simp only [graphSlowComponent, graphSlowVelocity, boxCoordinates_zero, ← h,
      spacetimeBasisPartial, Real.rpow_neg_one, div_eq_mul_inv]
  · exact carrierJet_congr ho (hu k) (fun _ _ _ ↦ by
      rw [graphSlowComponent, boxCoordinates_succ, graphSlowVelocity])

private theorem carrierJet_slow_derivative {ι : Type*} {U : Set ST} (ho : IsOpen U)
    {ψ f : ι → ST → ℝ} {n : ℕ}
    (hv : ∀ v j, CarrierJetBound U (fun i ↦ graphSlowComponent (ψ i) v j) n)
    (hs : ∀ j, CarrierJetBound U (fun i ↦ ∂ᵢ j (graphLogTime (ψ i))) n)
    (hf : CarrierJetBound U f (n + 1)) (v : ST) (l : ℝ) :
    CarrierJetBound U (fun i ↦ graphSlowDerivative (ψ i) v l (f i)) n :=
  carrierJet_add ho (carrierJet_sum ho Finset.univ fun j _ ↦ carrierJet_mul ho (hv v j) (hf.2 j))
    (carrierJet_mul ho (carrierJet_mul ho (carrierJet_const l n)
      (carrierJet_sum ho Finset.univ fun j _ ↦ carrierJet_mul ho (hv v j) (hs j)))
      (carrierJet_down hf))

private theorem carrierJet_geom_potential {ι : Type*} {t₀ R : ℝ} (hR : 0 < R)
    {ψ : ι → ST → ℝ} (hψ : CarrierJetBound (Ioi t₀ ×ˢ ball (0 : Space) R) ψ 3)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → w ≤ phaseGraphSlope 1 (ψ i) z)
    (hdlo : ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R → d ≤ physicalGraphRadicand (ψ i) z) :
    ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ Ioi t₀ ×ˢ ball (0 : Space) R →
      |graphWaveJetZero (ψ i) (graphTrialFullWeight (ψ i)) z /
        graphCorrectionDenominator (ψ i) (graphTrialFullWeight (ψ i)) z -
        graphTrialTransport (ψ i) (graphTrialTransport (ψ i) (fun _ ↦ 1)) z| ≤ C := by
  let U := Ioi t₀ ×ˢ ball (0 : Space) R
  have ho : IsOpen U := isOpen_Ioi.prod isOpen_ball
  have hs := carrierJet_slope ho hψ
  have hv v j := carrierJet_slow_component hR hψ hw hwlo v j
  have hrad : CarrierJetBound U (fun i ↦ physicalGraphRadicand (ψ i)) 2 := by
    refine carrierJet_congr ho (carrierJet_mul ho (carrierJet_mul ho hs hs)
      (carrierJet_trace ho fun v ↦ carrierJet_mul ho (hv v 0) (hv v 0))) (fun i z hz ↦ ?_)
    have hdiff := ((carrierJet_smooth hψ i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he := graph_principal_coefficient_time_time_eq_mass_sq hdiff (hd.trans_le (hdlo i z hz)).le
    rw [graph_principal_eq_exp_sq_mul_trace] at he
    change _ = (Real.exp (graphLogTime (ψ i) z) * graphSlowMass (ψ i) z) ^ 2 at he
    rw [mul_pow, mul_right_inj' (pow_ne_zero _ (Real.exp_pos _).ne'), graphSlowMass, div_pow,
      Real.sq_sqrt (hd.trans_le (hdlo i z hz)).le] at he
    rw [he, ← pow_two]
    exact mul_div_cancel₀ _ (pow_ne_zero 2 (hw.trans_le (hwlo i z hz)).ne')
  have hK : CarrierJetBound U (fun i ↦ graphSlowWeight (ψ i)) 2 :=
    carrierJet_mul ho (carrierJet_rpow ho hs hw hwlo (1 / 2))
      (carrierJet_rpow ho hrad hd hdlo (-(1 / 2)))
  have hlog j := carrierJet_log_time_partial ho hψ j
  have hinner v := carrierJet_slow_derivative ho (fun v j ↦ carrierJet_down (hv v j))
    (fun j ↦ carrierJet_down (hlog j)) hK v 1
  have hnum := carrierJet_trace ho fun v ↦ carrierJet_slow_derivative ho
    (fun v j ↦ carrierJet_zero (hv v j)) (fun j ↦ carrierJet_zero (hlog j)) (hinner v) v 2
  have hKinv := carrierJet_mul ho (carrierJet_rpow ho hs hw hwlo (-(1 / 2)))
    (carrierJet_rpow ho hrad hd hdlo (1 / 2))
  have hmInvSq := carrierJet_mul ho (carrierJet_mul ho hs hs) (carrierJet_rpow ho hrad hd hdlo (-1))
  have hgeom : CarrierJetBound U (fun i z ↦ graphWaveJetZero (ψ i) (graphTrialFullWeight (ψ i)) z /
      graphCorrectionDenominator (ψ i) (graphTrialFullWeight (ψ i)) z) 0 := by
    refine carrierJet_congr ho (carrierJet_mul ho hnum
      (carrierJet_mul ho (carrierJet_zero hmInvSq) (carrierJet_zero hKinv))) (fun i z hz ↦ ?_)
    have hww z hz := hw.trans_le (hwlo i z hz)
    have hrr z hz := hd.trans_le (hdlo i z hz)
    rw [graph_wave_zero_eq_slow ho (carrierJet_smooth hψ i) hrr hww
      (fun v j ↦ carrierJet_smooth (hv v j) i) hz]
    simp only [graphSlowMass, graphSlowWeight, div_eq_mul_inv, mul_pow,
      Real.sq_sqrt (hrr z hz).le, Real.rpow_neg (hrr z hz).le, Real.rpow_neg (hww z hz).le]
    field_simp [(hww z hz).ne', (hrr z hz).ne',
      (Real.rpow_pos_of_pos (hww z hz) (1 / 2)).ne',
      (Real.rpow_pos_of_pos (hrr z hz) (1 / 2)).ne']
    rw [Real.rpow_one]
    ring
  have hB (j : Fin 3) : CarrierJetBound U (fun i ↦ graphTrialDrift (ψ i) j) 2 := by
    refine carrierJet_congr ho (carrierJet_mul ho
      (carrierJet_trace ho fun v ↦ carrierJet_mul ho (hv v j.succ) (hv v 0)) hmInvSq)
      (fun i z hz ↦ ?_)
    change _ = graphPrincipalCoefficient (ψ i) j.succ 0 z / physicalGraphMass (ψ i) z ^ 2
    rw [graph_trial_normalized_principal_eq_slow, graphSlowMass, div_pow,
      Real.sq_sqrt (hd.trans_le (hdlo i z hz)).le, Real.rpow_neg_one, div_div_eq_mul_div,
      div_eq_mul_inv, pow_two]
    ring
  have hdiv : CarrierJetBound U (fun i ↦ graphTrialHalfDiv (ψ i)) 1 :=
    carrierJet_sum ho Finset.univ fun j _ ↦ carrierJet_mul ho
      (carrierJet_const (1 / 2) 1) ((hB j).2 j.succ)
  have htrans : CarrierJetBound U (fun i z ↦
      graphTrialTransport (ψ i) (graphTrialTransport (ψ i) (fun _ ↦ 1)) z) 0 := by
    refine carrierJet_congr ho (carrierJet_add ho (hdiv.2 0)
      (carrierJet_sum ho Finset.univ fun j _ ↦ carrierJet_add ho
        (carrierJet_mul ho (carrierJet_zero (hB j)) (hdiv.2 j.succ))
        (carrierJet_mul ho (carrierJet_mul ho (carrierJet_const (1 / 2) 0)
          (carrierJet_zero ((hB j).2 j.succ))) (carrierJet_zero hdiv))))
      (fun i z hz ↦ ?_)
    have hb j := ((carrierJet_smooth (hB j) i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have he := graph_trial_transport_one_eq ho (fun j ↦ carrierJet_smooth (hB j) i)
    have hdif := ((carrierJet_smooth hdiv i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    rw [← graph_trial_transport_apply hdif hb]
    let x := graphTrialProductChart z
    have ht : Tendsto F (nhds x) (nhds z) := by
      have h := graphTrialProductChart.symm.continuous.continuousAt (x := x)
      change Tendsto F (nhds x) (nhds (F x)) at h
      simpa only [x, ContinuousLinearEquiv.symm_apply_apply] using h
    have hloc : graphTrialTransport (ψ i) (fun _ ↦ 1) =ᶠ[nhds z] graphTrialHalfDiv (ψ i) :=
      Filter.mem_of_superset (ho.mem_nhds hz) he
    have hl := hloc.comp_tendsto ht
    have hmul (j : Fin 3) :
        (graphTrialDrift (ψ i) j ∘ F) • (graphTrialTransport (ψ i) (fun _ ↦ 1) ∘ F) =ᶠ[nhds x]
          (graphTrialDrift (ψ i) j ∘ F) • (graphTrialHalfDiv (ψ i) ∘ F) := by
      filter_upwards [hl] with y hy
      simp only [Pi.smul_apply', hy]
    change graphTrialTransport (ψ i) (graphTrialHalfDiv (ψ i)) z = _
    simp only [graphTrialTransport, scalarTransport, scalarSkewDirection, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply]
    symm
    rw [hl.fderiv_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.smul_apply']
      rw [hl.fderiv_eq, (hmul j).fderiv_eq]
  exact (carrierJet_sub ho hgeom htrans).2

end GeometryJets


section GraphGeometry

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The geometry contribution to the multiplication potential has one bound
for the entire trial family, including the spatial extension. -/
theorem exists_graph_trial_uniform_geometric_potential_bound
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    {δ t₀ r R w ε h₀ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ 3 (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 3, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ graph : RegularGraphTrial h δ t₀,
      graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      ∀ (p : ℕ) (H P : ℝ → ℝ) (z : ST), t₀ < z.1 →
        |graphAdjointExtendedPotential t₀ hr hrR p graph.ψ (P ∘ Prod.fst) H P z| ≤ C := by
  let φ (h : ℝ) (z : ST) := graphTrialIndependentSmoothedGraph L base corr
    ((z.1 • rate, acousticScale h δ z.1), z)
  let S₀ := Ioi t₀ ×ˢ ball (0 : Space) R
  let Index := {h ∈ Ioo (0 : ℝ) h₀ |
    ∀ z ∈ S₀, w ≤ phaseGraphSlope 1 (φ h) z ∧ ε ^ 2 ≤ physicalGraphRadicand (φ h) z}
  obtain ⟨hs, hb⟩ := exists_graph_trial_uniform_joint_bounds rate δ L 3 hf hbd
  have hj : CarrierJetBound S₀ (fun h : Index ↦ φ h.val) 3 := by
    apply carrierJet_of_joint (f := fun h : Index ↦ φ h.val) (fun h ↦ hs h.val h.property.1.1)
    intro n hn
    obtain ⟨C, hC, hCb⟩ := hb n hn
    exact ⟨C, hC, fun h z hz ↦ hCb h.val h.property.1.1 z (hscale h.val h.property.1 z.1 hz.1)⟩
  obtain ⟨C, hC, hgeom⟩ := carrierJet_geom_potential (hr.trans hrR) hj hw (sq_pos_of_pos hε)
    (fun i z hz ↦ (i.property.2 z hz).1) (fun i z hz ↦ (i.property.2 z hz).2)
  refine ⟨C, hC, fun h hh graph hR hW hD he p H P z hz ↦ ?_⟩
  change graph.ψ = φ h at he
  have hi : h ∈ Index := by
    refine ⟨hh, fun y hy ↦ ?_⟩
    rw [← he]
    change y ∈ Ioi t₀ ×ˢ ball (0 : Space) R at hy
    rw [← hR] at hy
    exact ⟨hW.trans (graph.slope_bounds y hy).1,
      (((sq_le_sq₀ hε.le graph.gap_pos.le).2 hD).trans
        (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap y hy)))⟩
  simp only [graphAdjointExtendedPotential, graphAdjointExtend, graphSourceExtend, ite_eq_left hz,
    sub_zero, zero_add, abs_mul]
  by_cases hsp : z.2 ∈ tsupport (graphSourceCutoff hr hrR)
  · obtain ⟨hχ₀, hχ₁⟩ := (graph_source_cutoff_spec hr hrR).2.2.2.1 z.2
    rw [abs_of_nonneg hχ₀]
    have hp : |graphTrialPotential p graph.ψ (P ∘ Prod.fst) H P z| ≤ C := by
      rw [he, graph_trial_potential_eq]
      simp only [Function.comp_apply, sub_self, zero_div, zero_mul, mul_zero, add_zero]
      exact hgeom ⟨h, hi⟩ z ⟨hz, (graph_source_cutoff_spec hr hrR).2.2.1 hsp⟩
    exact (mul_le_mul_of_nonneg_left hp hχ₀).trans (mul_le_of_le_one_left hC hχ₁)
  · rw [image_eq_zero_of_notMem_tsupport hsp, abs_zero, zero_mul]
    exact hC

end GraphGeometry


section GraphFamily

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The physical carrier reconstruction and truncated time estimate for the
common smoothed graph trials have constants independent of the starting scale.
A spatial bracket estimate with a common constant can be added to the
truncated time estimate on the same tests. -/
theorem exists_graph_trial_uniform_physical_carrier_bounds
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (Q : (E × ℝ) × ST →L[ℝ] W) {Pwave : W → ℝ} {wave : ℕ → W → ℝ}
    {δ t₀ η r R w ε h₀ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (hw : 0 < w) (hε : 0 < ε) (hh₀ : 0 < h₀) (hδ : 0 ≤ δ)
    (hscale : ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ a > t₀, sourceScheduleScale h δ a ≤ 1)
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ n ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ n (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hreg : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (200 : ℕ) (wave i))
    (hjets : ∀ i ∈ Finset.Icc 2 200, ∀ n ≤ 200, ∃ B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ n (wave i) x‖ ≤ B)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (hP₀ : P 0 ≠ 0) (hangle : ∀ q : (E × ℝ) × ST, Pwave (Q q) = P q.1.2)
    {χ : ℝ → ℝ} {K₀ L₀ : ℝ} (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (hone : ∀ a, a ≤ K₀ → χ a = 1)
    (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0) (hL₀ : 0 ≤ L₀)
    (hlog : ∀ a, |deriv χ a * a| ≤ L₀) (c : ℝ) :
    ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) a,
      ∀ graph : RegularGraphTrial h δ t₀, graph.r = R → w ≤ graph.wMin → ε ≤ graph.ε →
      graph.ψ = (fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
        ((q.1 • rate, acousticScale h δ q.1), q)) →
      graph.V = graphTrialSmoothedProfile Q Pwave wave ∘ graphTrialClock rate h δ →
      ∀ v : CT → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ x ∈ tsupport v, 0 ≤ x.1 ∧ t₀ + 2 * η < x.1) →
      let H := carrierScale h δ
      let θ := acousticFastPhase h δ
      let b i := graphAdjointExtendedDrift t₀ hr hrR graph.ψ i ∘ F
      let f := graphBasicPhysicalOperator t₀ hr hrR p graph.ψ graph.V H (P ∘ θ) c v
      let u := fun x ↦ (physicalCarrierAmplitudes p P g H θ b c δ v x).1
      let E := fun x : CT ↦ v x - g (θ x.1) • physicalCarrierLow χ H u x
      let A := adjointBracketNorm v + N₂ f
      let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTimeWeight H (scalarTransport b v)) z
      (MemLp E 2 volume ∧ N₂ E ≤ C * h * A) ∧
      (MemLp Z 2 volume ∧ lpNorm Z 2 volume ≤ C * A) ∧
      (adjointTruncatedTimeNorm H v ≤ C * A) ∧
      ∀ B ≥ (0 : ℝ), adjointBracketNorm v ≤ B * N₂ f →
        adjointBracketNorm v + adjointTruncatedTimeNorm H v ≤ (B + C * (B + 1)) * N₂ f := by
  obtain ⟨M₀, hM₀, hgeom⟩ :=
    exists_graph_trial_uniform_geometric_potential_bound rate L hr hrR hw hε hscale
      (fun i hi ↦ (hf i hi).of_le (by decide : ((3 : ℕ) : ℕ∞ω) ≤ ((103 : ℕ) : ℕ∞ω)))
      (fun i hi n hn ↦ hbd i hi n (hn.trans (by decide)))
  obtain ⟨a, ha, C, hC, hbounds⟩ :=
    exists_graph_trial_uniform_physical_carrier_bounds_of_geometric_potential
      rate L Q hη hr hrR hw hε hh₀ hδ hscale hf hbd hreg hjets hp ho hP hg hP₀ hangle
      hK₀ hχ hχb hone hzero hL₀ hlog c hM₀
      (fun h hh graph hR hW hε hψ z hz ↦ hgeom h hh graph hR hW hε hψ p
        (carrierScale h δ) (P ∘ acousticFastPhase h δ) z hz)
  refine ⟨a, ha, C, hC, fun h hh graph hr' hw' he' hψ hV v hv hc hsupport ↦ ?_⟩
  intro H θ b f u E A Z
  obtain ⟨hrec, hZ, ht⟩ := hbounds h hh graph hr' hw' he' hψ hV v hv hc hsupport
  refine ⟨hrec, hZ, ht, fun B _ hbr ↦ ?_⟩
  have hA : A ≤ (B + 1) * N₂ f := by
    change adjointBracketNorm v + N₂ f ≤ _
    linarith only [hbr]
  have htime : adjointTruncatedTimeNorm H v ≤ (C * (B + 1)) * N₂ f :=
    ht.trans ((mul_le_mul_of_nonneg_left hA hC.le).trans_eq (by ring))
  exact (add_le_add hbr htime).trans_eq (by ring)

end GraphFamily

end

end NLW
