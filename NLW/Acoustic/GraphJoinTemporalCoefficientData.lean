module

public import NLW.Acoustic.GraphJoinReservedJets
public import NLW.Scalar.JoinSpatialSpectral

import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Temporal coefficient slices of the graph join

The localized drift, its time derivative, the transposed spatial matrix
and the potential remainder determine the physical and Fourier slices.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Set FourierTransform
open scoped ContDiff FourierTransform SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

private theorem continuous_spatial_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ST → E} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun p : ST ↦ iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2) := by
  let A := ContinuousLinearMap.inr ℝ ℝ Space
  let R : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ST) E →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Space) E :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ A)
  have hR (p : ST) :
      iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2 = R (iteratedFDeriv ℝ n F p) := by
    let G := fun y : ST ↦ F ((p.1, 0) + y)
    have hG : ContDiff ℝ n G := (hF.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    have he : (fun x : Space ↦ F (p.1, x)) = G ∘ A := by
      funext x
      change F (p.1, x) = F ((p.1, 0) + (0, x))
      simp
    rw [he, A.iteratedFDeriv_comp_right hG p.2 le_rfl]
    simp only [G, iteratedFDeriv_comp_add_left]
    congr 2
    change (p.1, (0 : Space)) + (0, p.2) = p
    simp
  simp only [hR]
  exact R.continuous.comp (hF.continuous_iteratedFDeriv (by simp))

/-- The spatial slice is supported in the common closed support. -/
theorem spatial_tsupport_subset {E : Type*} [Zero E] {F : ST → E} {K : Set Space}
    (hK : IsClosed K) (hout : ∀ t x, x ∉ K → F (t, x) = 0) (t : ℝ) :
    tsupport (fun x ↦ F (t, x)) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (hout t x hxK)

private theorem spatial_jet_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ST → E} {K : Set Space} (hK : IsClosed K)
    (hout : ∀ t x, x ∉ K → F (t, x) = 0) (t : ℝ) (n : ℕ) {x : Space} (hx : x ∉ K) :
    iteratedFDeriv ℝ n (fun y ↦ F (t, y)) x = 0 := by
  by_contra hn
  exact hx (spatial_tsupport_subset hK hout t (support_iteratedFDeriv_subset n hn))

/-- A compactly supported smooth spatial slice, as a Schwartz function. -/
@[expose] def compactSpatialSlice {F : ST → ℂ} {K : Set Space} (hF : ContDiff ℝ ∞ F)
    (hK : IsCompact K) (hout : ∀ t x, x ∉ K → F (t, x) = 0) (t : ℝ) : S :=
  HasCompactSupport.toSchwartzMap
    (hK.of_isClosed_subset (isClosed_tsupport _) (spatial_tsupport_subset hK.isClosed hout t))
    (hF.comp (contDiff_const.prodMk contDiff_id))

private theorem continuous_compactSpatialSlice {F : ST → ℂ} {K : Set Space}
    (hF : ContDiff ℝ ∞ F) (hK : IsCompact K) (hout : ∀ t x, x ∉ K → F (t, x) = 0) :
    Continuous (compactSpatialSlice hF hK hout) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ((schwartz_withSeminorms ℝ Space ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k, n⟩ ε hε
  let J := Icc (t - 1) (t + 1)
  let W (p : ST) := ‖p.2‖ ^ k • iteratedFDeriv ℝ n (fun x ↦ F (p.1, x)) p.2
  have hW : Continuous W :=
    (continuous_snd.norm.pow k).smul (continuous_spatial_jet hF n)
  obtain ⟨r, hr, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK : IsCompact (J ×ˢ K)).uniformContinuousOn_of_continuous hW.continuousOn)
      (ε / 2) (half_pos hε)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hJ, Metric.ball_mem_nhds t hr] with s hs hst
  change SchwartzMap.seminorm ℝ k n (compactSpatialSlice hF hK hout s -
    compactSpatialSlice hF hK hout t) < ε
  refine (SchwartzMap.seminorm_le_bound ℝ k n _ (half_pos hε).le fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  have hsmooth (u : ℝ) : ContDiff ℝ n (fun x : Space ↦ F (u, x)) :=
    (hF.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  simp only [FunLike.coe_sub]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ((fun y ↦ F (s, y)) - fun y ↦ F (t, y)) x‖ ≤ ε / 2
  rw [iteratedFDeriv_sub_apply (hsmooth s).contDiffAt (hsmooth t).contDiffAt]
  by_cases hx : x ∈ K
  · have h := hnear (s, x) ⟨hs, hx⟩ (t, x) ⟨mem_of_mem_nhds hJ, hx⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (Metric.mem_ball.mp hst))
    rw [dist_eq_norm] at h
    have he : W (s, x) - W (t, x) =
        ‖x‖ ^ k • (iteratedFDeriv ℝ n (fun y ↦ F (s, y)) x -
          iteratedFDeriv ℝ n (fun y ↦ F (t, y)) x) := by rw [smul_sub]
    rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at h
    exact h.le
  · rw [spatial_jet_eq_zero hK.isClosed hout s n hx, spatial_jet_eq_zero hK.isClosed hout t n hx,
      sub_self, norm_zero, mul_zero]
    exact (half_pos hε).le

/-- The slice of a smooth real coefficient with constant exterior is the
constant plus the inverse transform of the Fourier profile of its remainder. -/
@[expose] def TemporalCoefficientSlice.ofCompactRemainder
    {U : ST → ℝ} {K : Set Space} (c : ℝ) (hU : ContDiff ℝ ∞ U) (hK : IsCompact K)
    (hout : ∀ t x, x ∉ K → U (t, x) = c) (t : ℝ) : TemporalCoefficientSlice :=
  ⟨c, 𝓕 (compactSpatialSlice (F := fun z ↦ ((U z - c : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp (hU.sub contDiff_const)) hK
    (fun s x hx ↦ by rw [hout s x hx, sub_self, Complex.ofReal_zero]) t)⟩

/-- The compact remainder slice has the prescribed constant, ordinary Fourier
profile and physical coefficient at every time. Its profile is Schwartz-continuous. -/
theorem TemporalCoefficientSlice.ofCompactRemainder_spec
    {U : ST → ℝ} {K : Set Space} (c : ℝ) (hU : ContDiff ℝ ∞ U) (hK : IsCompact K)
    (hout : ∀ t x, x ∉ K → U (t, x) = c) :
    let A := TemporalCoefficientSlice.ofCompactRemainder c hU hK hout
    (∀ t, (A t).constant = (c : ℂ)) ∧
    (∀ t, ((A t).profile : Space → ℂ) = 𝓕 (fun x ↦ ((U (t, x) - c : ℝ) : ℂ))) ∧
    (∀ t, (A t).physical = fun x ↦ (U (t, x) : ℂ)) ∧
    Continuous (fun t ↦ (A t).profile) := by
  intro A
  refine ⟨fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro t
    unfold A ofCompactRemainder
    rw [SchwartzMap.fourier_coe]
    rfl
  · intro t
    funext x
    simp only [A, ofCompactRemainder, physical, backwardBesselPhysicalCoefficient,
      fourierInv_fourier_eq]
    change (c : ℂ) + ((U (t, x) - c : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, add_comm, sub_add_cancel]
  · exact continuous_fourier.comp (continuous_compactSpatialSlice _ hK _)

/-- A smooth real coefficient with fixed compact spatial remainder has
all its spatial jets bounded on any compact time window. The same bounds
can be used with the reserved weights when the scale lies in `(0, 1]`. -/
theorem joinCoefficientJetBounds_of_compact_window
    {U : ST → ℝ} {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ} {r : ℕ} (c : ℝ)
    (hU : ContDiff ℝ ∞ U) (hK : IsCompact K) (hT : IsCompact T)
    (hout : ∀ t x, x ∉ K → U (t, x) = c) (hH : ∀ t ∈ T, H t ∈ Ioc (0 : ℝ) 1) :
    JoinCoefficientJetBounds K T H r (curry U) (fun _ ↦ c) := by
  have hb (n : ℕ) : ∃ C : ℝ, ∀ z ∈ T ×ˢ K,
      ‖iteratedFDeriv ℝ n (fun x ↦ U (z.1, x)) z.2‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hT.prod hK).bddAbove_image (continuous_spatial_jet hU n).norm.continuousOn
    exact ⟨C, fun z hz ↦ hC (mem_image_of_mem _ hz)⟩
  choose C hC using hb
  refine ⟨fun t _ ↦ hU.comp (contDiff_const.prodMk contDiff_id), fun t _ ↦ hout t,
    ⟨fun n ↦ max ‖c‖ (C n), fun n ↦ (norm_nonneg _).trans (le_max_left _ _), ?_⟩⟩
  intro t ht n x
  have hbound : ‖iteratedFDeriv ℝ n (curry U t) x‖ ≤ max ‖c‖ (C n) := by
    by_cases hx : x ∈ K
    · exact (hC n (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)
    · have he : curry U t =ᶠ[𝓝 x] fun _ ↦ c :=
        mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hx) (hout t)
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      cases n with
      | zero => simpa only [norm_iteratedFDeriv_zero] using (le_max_left ‖c‖ (C 0))
      | succ n =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
        exact (norm_nonneg _).trans (le_max_left _ _)
  apply hbound.trans
  conv_lhs => rw [← mul_one (max ‖c‖ (C n))]
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans (le_max_left _ _))
  rw [← Real.rpow_zero (H t)]
  exact Real.rpow_le_rpow_of_exponent_ge (hH t ht).1 (hH t ht).2 (by
    change -(↑(joinCoefficientJetLoss r n) : ℝ) / 2 ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))

/-- Every polynomially weighted absolute moment of a Schwartz Fourier
profile is integrable. -/
theorem TemporalCoefficientSlice.integrable_profile_moment (A : TemporalCoefficientSlice)
    (n : ℕ) : Integrable (fun ξ ↦ japaneseBracket ξ ^ n * ‖A.profile ξ‖) := by
  simpa only [Int.natAbs_natCast] using integrable_backwardBesselMoment_schwartz (n : ℤ) A.profile

/-- Every polynomially weighted absolute moment varies continuously with a
Schwartz profile. -/
theorem continuous_schwartz_profile_moment (n : ℕ) :
    Continuous (fun f : S ↦ ∫ ξ, japaneseBracket ξ ^ n * ‖f ξ‖) := by
  let w (ξ : Space) : ℝ := japaneseBracket ξ ^ n
  have hw : w.HasTemperateGrowth := by
    have heq (ξ : Space) : w ξ = (1 + ‖ξ‖ ^ 2) ^ ((n : ℝ) / 2) := by
      change japaneseBracket ξ ^ n = _
      rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      simp only [div_eq_mul_inv, one_mul, mul_comm]
    change (fun ξ : Space ↦ w ξ).HasTemperateGrowth
    simp_rw [heq]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow Space _
  let W := SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ (w ξ : ℂ))
  have hW : (fun ξ ↦ (w ξ : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp hw
  have hnorm (f : S) :
      ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Space) (W f)‖ =
        ∫ ξ, japaneseBracket ξ ^ n * ‖f ξ‖ := by
    rw [SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp_one]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hW, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _)]
  simp_rw [← hnorm]
  exact ((SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Space)).continuous.comp W.continuous).norm

/-- A continuous Schwartz profile has integrable absolute moments over
every compact time window, as well as at every time. -/
theorem integrableOn_schwartz_profile_moment {F : ℝ → S} (hF : Continuous F)
    {T : Set ℝ} (hT : IsCompact T) (n : ℕ) :
    IntegrableOn (fun t ↦ ∫ ξ, japaneseBracket ξ ^ n * ‖F t ξ‖) T :=
  ((continuous_schwartz_profile_moment n).comp hF).continuousOn.integrableOn_compact hT

/-- A continuous family of Schwartz profiles has jointly integrable weighted
absolute profiles on compact time windows. -/
theorem integrable_schwartz_profile_moment_prod {F : ℝ → S} (hF : Continuous F)
    {T : Set ℝ} (hT : IsCompact T) (n : ℕ) :
    Integrable (fun z : ST ↦ japaneseBracket z.2 ^ n * ‖F z.1 z.2‖)
      ((volume.restrict T).prod volume) := by
  have hprod : Continuous (fun z : ST ↦ F z.1 z.2) :=
    ContinuousEval.continuous_eval.comp
      (((SchwartzMap.toBoundedContinuousFunctionCLM ℂ Space ℂ).continuous.comp
        (hF.comp continuous_fst)).prodMk continuous_snd)
  have hw : Continuous (fun ξ : Space ↦ japaneseBracket ξ ^ n) := by
    simpa only [Real.rpow_natCast] using continuous_japaneseBracket_rpow (n : ℝ)
  have hcont : Continuous (fun z : ST ↦ japaneseBracket z.2 ^ n * ‖F z.1 z.2‖) :=
    (hw.comp continuous_snd).mul hprod.norm
  apply (integrable_prod_iff hcont.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun t ↦ ?_), ?_⟩
  · simpa only [Int.natAbs_natCast] using integrable_backwardBesselMoment_schwartz (n : ℤ) (F t)
  · have he (t : ℝ) : (∫ ξ, ‖japaneseBracket ξ ^ n * ‖F t ξ‖‖) =
        ∫ ξ, japaneseBracket ξ ^ n * ‖F t ξ‖ :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg (japaneseBracket_pos ξ).le _) (norm_nonneg _)))
    simpa only [IntegrableOn, he] using integrableOn_schwartz_profile_moment hF hT n

private theorem contDiff_join_spatial_partial {F : ST → ℝ} (hF : ContDiff ℝ ∞ F)
    (i : Fin 3) : ContDiff ℝ ∞ (fun p : ST ↦ temporalSlicePartial i (fun x ↦ F (p.1, x)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hs : (fun p : ST ↦ temporalSlicePartial i (fun x ↦ F (p.1, x)) p.2) =
      fun p ↦ fderiv ℝ F p (0, e) := by
    funext p
    have h := (hF.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ (F ∘ fun x ↦ (p.1, x)) p.2 e = _
    rw [h.fderiv]
    rfl
  rw [hs]
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- The temporal monomials of jointly smooth coefficients are jointly smooth. -/
theorem contDiff_join_temporal_coefficient
    (b : ℝ) {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {potential : ℝ → Space → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW : ContDiff ℝ ∞ (Function.uncurry potential)) (q : JoinTemporalCoefficient) :
    ContDiff ℝ ∞ (fun p : ST ↦ q.coefficient b B d potential p.1 p.2) := by
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ B p i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hB
  have hvt (i : Fin 3) : ContDiff ℝ ∞ (fun p ↦ (fderiv ℝ B p (1, 0)) i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB.fderiv_right (by simp)).clm_apply contDiff_const)
  have hdiv : ContDiff ℝ ∞ (fun p : ST ↦ joinDriftDiv B p.1 p.2) := by
    simpa only [joinDriftDiv, Finset.sum_apply] using
      ContDiff.sum (s := Finset.univ) (fun i _ ↦ contDiff_join_spatial_partial (hv i) i)
  have hdivt : ContDiff ℝ ∞ (fun p : ST ↦
      ∑ i : Fin 3, temporalSlicePartial i (fun x ↦ (fderiv ℝ B (p.1, x) (1, 0)) i) p.2) :=
    ContDiff.sum (fun i _ ↦ contDiff_join_spatial_partial (hvt i) i)
  let s (p : ST) := ((1 / 2 : ℝ) • joinDriftDiv B p.1 + (fun _ : Space ↦ b)) p.2
  have hs : ContDiff ℝ ∞ s := (contDiff_const.smul hdiv).add contDiff_const
  cases q with
  | t1Drift i => exact contDiff_const.smul (hv i)
  | t1Scalar => exact hdiv.add contDiff_const
  | dt1Drift i => exact contDiff_const.smul (hvt i)
  | dt1Scalar => exact hdivt
  | t2TimeDrift i => exact hvt i
  | t2TimeScalar => exact contDiff_const.smul hdivt
  | t2DriftPartial i j => exact (hv i).mul (contDiff_join_spatial_partial (hv j) i)
  | t2DriftProduct i j => exact (hv i).mul (hv j)
  | t2ShiftPartial i => exact (hv i).mul (contDiff_join_spatial_partial hs i)
  | t2DriftShift i => exact (hv i).mul hs
  | t2ShiftDrift i => exact hs.mul (hv i)
  | t2ShiftSquare => exact hs.mul hs
  | t2MetricPartial i j => exact contDiff_join_spatial_partial (hd j i) i
  | t2Metric i j => exact hd j i
  | t2Potential => exact hW

section Graph

variable {h δ t₀ : ℝ} (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η : ℝ} (hη : 0 < η)

local notation "H" => sourceScheduleScale h δ
local notation "hr" => (zero_lt_one.trans graph.one_lt_joinCoefficientRadius)
local notation "hrR" => graph.joinCoefficientRadius_lt
local notation "K" => tsupport (graphSourceCutoff hr hrR)
local notation "B" => graphGlobalDrift t₀ η hr hrR graph.ψ
local notation "d" => graphGlobalMatrix t₀ η hr hrR graph.ψ
local notation "lead" => (fun s ↦ graph.P (1 / (δ * H s)))
local notation "W" => graphGlobalPotential t₀ η hr hrR p graph.ψ graph.V H lead
local notation "matrixExterior" => (fun (i j : Fin 3) (_ : ℝ) ↦ ite (Eq i j) (1 : ℝ) 0)
local notation "joinRate" => (-graphTrialDensityRate p δ)
local notation "β" => (fun (i : Fin 3) (z : ST) ↦ B z i)
local notation "βt" => (fun (i : Fin 3) (z : ST) ↦ (fderiv ℝ B z (1, 0)) i)
local notation "U" => (fun (j : JoinTemporalCoefficient) (z : ST) ↦
  JoinTemporalCoefficient.coefficient j joinRate B d (curry W) (Prod.fst z) (Prod.snd z))
local notation "e" => (fun j : JoinTemporalCoefficient ↦ JoinTemporalCoefficient.exteriorConstant j joinRate 0 0 matrixExterior 0)

include hη in
private theorem join_geometry_primitive_smooth (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P) :
    (∀ i, ContDiff ℝ ∞ (β i)) ∧ (∀ i, ContDiff ℝ ∞ (βt i)) ∧
      (∀ i j, ContDiff ℝ ∞ (d i j)) ∧ ContDiff ℝ ∞ W := by
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :
      0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) hrad
  have hH : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hlead : ContDiff ℝ ∞ lead :=
    hP.comp (contDiff_const.div (contDiff_const.mul hH)
      (fun s ↦ (mul_pos hδ (hHpos s)).ne'))
  refine ⟨fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp hB,
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      ((hB.fderiv_right (by simp)).clm_apply contDiff_const), hd, ?_⟩
  exact contDiff_graph_global_potential hη hr hrR p graph.phase_smooth graph.trial_smooth
    hH.contDiffOn hlead.contDiffOn (fun s _ ↦ (hHpos s).ne')
    (fun _ hz ↦ graph.slope_pos hz) hrad

private theorem join_geometry_primitive_exterior :
    (∀ i t x, x ∉ K → β i (t, x) = 0) ∧
    (∀ i t x, x ∉ K → βt i (t, x) = 0) ∧
    (∀ i j t x, x ∉ K → d j i (t, x) = matrixExterior i j t) ∧
    (∀ t x, x ∉ K → W (t, x) = 0) := by
  have hout (t : ℝ) (x : Space) (hx : x ∉ K) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr hrR p graph.ψ graph.V H lead
      (z := (t, x)) hx
  refine ⟨fun i t x hx ↦ congrArg (fun v : Space ↦ v i) (hout t x hx).1,
    ?_, fun i j t x hx ↦ ?_, fun t x hx ↦ (hout t x hx).2.2⟩
  · intro i t x hx
    have hc := (graph_source_cutoff_spec hr hrR).2.1
    have he : B =ᶠ[𝓝 (t, x)] fun _ ↦ (0 : Space) :=
      mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds
        (hc.isClosed.isOpen_compl.mem_nhds hx)) (fun z hz ↦ (hout z.1 z.2 hz).1)
    change (fderiv ℝ B (t, x) (1, 0)) i = 0
    rw [he.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
    rfl
  · change d j i (t, x) = if i = j then 1 else 0
    by_cases hij : i = j
    · subst j
      exact (hout t x hx).2.1 i i
    · simpa only [hij, Ne.symm hij, ite_false] using (hout t x hx).2.1 j i

include hη in
/-- For the coefficient extension at the actual join geometry, the temporal
slices use zero exterior drift and potential and the identity exterior
matrix. The matrix indices are in the temporal operator's order. -/
theorem RegularGraphTrial.exists_joinGeometry_temporal_slices
    (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P) :
    ∃ (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
      (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice),
      (∀ t i, (P i t).physical = fun x ↦ (β i (t, x) : ℂ)) ∧
      (∀ t i, (Pt i t).physical = fun x ↦ (βt i (t, x) : ℂ)) ∧
      (∀ t i j, (D i j t).physical = fun x ↦ (d j i (t, x) : ℂ)) ∧
      (∀ t, (Q t).physical = fun x ↦ (W (t, x) : ℂ)) ∧
      (∀ t i, (P i t).constant = 0 ∧ (Pt i t).constant = 0) ∧
      (∀ t i j, (D i j t).constant = (matrixExterior i j t : ℂ)) ∧ (∀ t, (Q t).constant = 0) ∧
      (∀ t i, ((P i t).profile : Space → ℂ) = 𝓕 (fun x ↦ (β i (t, x) : ℂ))) ∧
      (∀ t i, ((Pt i t).profile : Space → ℂ) = 𝓕 (fun x ↦ (βt i (t, x) : ℂ))) ∧
      (∀ t i j, ((D i j t).profile : Space → ℂ) =
        𝓕 (fun x ↦ ((d j i (t, x) - matrixExterior i j t : ℝ) : ℂ))) ∧
      (∀ t, ((Q t).profile : Space → ℂ) = 𝓕 (fun x ↦ (W (t, x) : ℂ))) ∧
      (∀ i, Continuous (fun t ↦ (P i t).profile)) ∧
      (∀ i, Continuous (fun t ↦ (Pt i t).profile)) ∧
      (∀ i j, Continuous (fun t ↦ (D i j t).profile)) ∧
      Continuous (fun t ↦ (Q t).profile) := by
  obtain ⟨hB, hBt, hd, hW⟩ := join_geometry_primitive_smooth graph p hη hh hδ hP
  obtain ⟨eB, eBt, ed, eW⟩ := join_geometry_primitive_exterior (η := η) graph p
  have hK := (graph_source_cutoff_spec hr hrR).2.1
  let P i := TemporalCoefficientSlice.ofCompactRemainder 0 (hB i) hK (eB i)
  let Pt i := TemporalCoefficientSlice.ofCompactRemainder 0 (hBt i) hK (eBt i)
  let D i j := TemporalCoefficientSlice.ofCompactRemainder (matrixExterior i j 0) (hd j i) hK (ed i j)
  let Q := TemporalCoefficientSlice.ofCompactRemainder 0 hW hK eW
  have hP' i := TemporalCoefficientSlice.ofCompactRemainder_spec 0 (hB i) hK (eB i)
  have hPt i := TemporalCoefficientSlice.ofCompactRemainder_spec 0 (hBt i) hK (eBt i)
  have hD i j := TemporalCoefficientSlice.ofCompactRemainder_spec (matrixExterior i j 0) (hd j i) hK (ed i j)
  obtain ⟨hQc, hQf, hQp, hQs⟩ := TemporalCoefficientSlice.ofCompactRemainder_spec 0 hW hK eW
  refine ⟨P, Pt, D, Q, fun t i ↦ (hP' i).2.2.1 t, fun t i ↦ (hPt i).2.2.1 t,
    fun t i j ↦ (hD i j).2.2.1 t, hQp, ?_, fun t i j ↦ (hD i j).1 t, ?_,
    ?_, ?_, fun t i j ↦ (hD i j).2.1 t, ?_, fun i ↦ (hP' i).2.2.2,
    fun i ↦ (hPt i).2.2.2, fun i j ↦ (hD i j).2.2.2, hQs⟩
  · intro t i
    exact ⟨by simpa only [Complex.ofReal_zero] using (hP' i).1 t,
      by simpa only [Complex.ofReal_zero] using (hPt i).1 t⟩
  · simpa only [Complex.ofReal_zero] using hQc
  · intro t i
    simpa only [sub_zero] using (hP' i).2.1 t
  · intro t i
    simpa only [sub_zero] using (hPt i).2.1 t
  · simpa only [sub_zero] using hQf

include hη in
/-- The reserved metric jets and the compact-window potential jets give
every temporal monomial's spatial jet bounds at the actual join geometry. -/
theorem RegularGraphTrial.joinGeometry_temporal_coefficient_jets
    {a : ℝ} (ha : t₀ + 2 * η ≤ a) (hh : 0 < h) (hδ : 0 < δ)
    (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, H s ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ 3 graph.ψ)
    {T : Set ℝ} (hTa : T ⊆ Ioi a) (hT : IsCompact T) (j : JoinTemporalCoefficient) :
    JoinCoefficientJetBounds K T H 0 (j.coefficient joinRate B d (curry W)) (e j) := by
  have hK := (graph_source_cutoff_spec hr hrR).2.1
  have hHT : ∀ s ∈ T, H s ∈ Ioc (0 : ℝ) 1 := fun s hs ↦
    hH s ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)).trans_lt
      (ha.trans_lt (hTa hs)))
  obtain ⟨hBj, hBtj, hdj⟩ :=
    graph.joinGeometry_reserved_coefficient_jets hη ha hH hψ₀ hψ
  have hW := (join_geometry_primitive_smooth graph p hη hh hδ hP).2.2.2
  have eW := (join_geometry_primitive_exterior (η := η) graph p).2.2.2
  have restrict {r : ℕ} {F : ℝ → Space → ℝ} {c : ℝ → ℝ}
      (hf : JoinCoefficientJetBounds K (Ioi a) H r F c) :
      JoinCoefficientJetBounds K T H r F c := by
    obtain ⟨J, hJ, hb⟩ := hf.bound
    exact ⟨fun s hs ↦ hf.smooth s (hTa hs), fun s hs ↦ hf.exterior s (hTa hs),
      ⟨J, hJ, fun s hs ↦ hb s (hTa hs)⟩⟩
  exact join_temporal_coefficient_jets hK.isClosed hHT joinRate
    (fun i ↦ restrict (hBj i)) (fun i ↦ restrict (hBtj i)) (fun i j ↦ restrict (hdj i j))
    (joinCoefficientJetBounds_of_compact_window 0 hW hK hT eW hHT) j

/-- The exterior coefficient of every temporal monomial is constant in time. -/
theorem join_temporal_coefficient_exterior_eq_const (b : ℝ) (j : JoinTemporalCoefficient)
    (t : ℝ) :
    j.exteriorConstant b 0 0 (fun i k _ ↦ if i = k then 1 else 0) 0 t =
      j.exteriorConstant b 0 0 (fun i k _ ↦ if i = k then 1 else 0) 0 0 := by
  cases j <;> rfl

/-- Both grouped exterior coefficient tables are continuous on the full time axis. -/
theorem continuous_join_temporal_exterior_tables (b : ℝ) :
    (∀ i, Continuous ((joinT1JetIndex i).exteriorConstant b 0 0
      (fun j k _ ↦ if j = k then 1 else 0) 0)) ∧
    (∀ i, Continuous (fun t ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant b 0 0
      (fun j k _ ↦ if j = k then 1 else 0) 0 t) i)) := by
  constructor
  · intro i
    have he : (joinT1JetIndex i).exteriorConstant b 0 0 (fun j k _ ↦ if j = k then 1 else 0) 0 =
        fun _ ↦ (joinT1JetIndex i).exteriorConstant b 0 0
          (fun j k _ ↦ if j = k then 1 else 0) 0 0 :=
      funext (join_temporal_coefficient_exterior_eq_const b (joinT1JetIndex i))
    rw [he]
    exact continuous_const
  · intro i
    have he (t : ℝ) : (fun j : JoinTemporalCoefficient ↦ j.exteriorConstant b 0 0
        (fun j k _ ↦ if j = k then 1 else 0) 0 t) =
        fun j ↦ j.exteriorConstant b 0 0 (fun j k _ ↦ if j = k then 1 else 0) 0 0 :=
      funext fun j ↦ join_temporal_coefficient_exterior_eq_const b j t
    simp only [he]
    exact continuous_const


include hη in
/-- The first and second grouped tables are jointly smooth for the actual
graph coefficient extension. -/
theorem RegularGraphTrial.joinGeometry_temporal_tables_smooth
    (hh : 0 < h) (hδ : 0 < δ) (hP : ContDiff ℝ ∞ graph.P) :
    (∀ i, ContDiff ℝ ∞ (fun z : ST ↦ (U (joinT1JetIndex i) z : ℂ))) ∧
    (∀ i, ContDiff ℝ ∞ (fun z : ST ↦ (joinT2JetSlot (fun j ↦ U j z) i : ℂ))) := by
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) graph.r) :
      0 < physicalGraphRadicand graph.ψ z :=
    (pow_pos graph.gap_pos 2).trans_le
      (sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz))
  obtain ⟨hB, hd⟩ := contDiff_graph_global_metric hη hr hrR graph.phase_smooth
    (fun _ hz ↦ graph.slope_pos hz) hrad
  have hW := (join_geometry_primitive_smooth graph p hη hh hδ hP).2.2.2
  have hs j : ContDiff ℝ ∞ (U j) := contDiff_join_temporal_coefficient (potential := curry W) joinRate hB hd hW j
  refine ⟨fun i ↦ Complex.ofRealCLM.contDiff.comp (hs _), fun i ↦
    Complex.ofRealCLM.contDiff.comp ?_⟩
  rcases i with _ | (j | ⟨i, j⟩)
  · exact ((hs .t2TimeScalar).add (ContDiff.sum (fun i _ ↦ hs (.t2ShiftPartial i)))).add
      ((hs .t2ShiftSquare).add (hs .t2Potential))
  · exact ((hs (.t2TimeDrift j)).add (ContDiff.sum (fun i _ ↦
      (hs (.t2DriftPartial i j)).sub (hs (.t2MetricPartial i j))))).add
      ((hs (.t2DriftShift j)).add (hs (.t2ShiftDrift j)))
  · exact (hs (.t2DriftProduct i j)).sub (hs (.t2Metric i j))

/-- On the compact time window, the spatial density built from actual temporal
jets has all absolute polynomial moments, with the corresponding scale bounds. -/
theorem JoinCoefficientJetBounds.exists_cycle_density_moments
    {K₀ : Set Space} {T : Set ℝ} {H₀ : ℝ → ℝ}
    {F : ℝ → Space → ℝ} {c : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K₀ T H₀ 0 F c) (hK : IsCompact K₀)
    (hH : ∀ s ∈ T, H₀ s ∈ Ioc (0 : ℝ) 1) (k : ℕ) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n t, t ∈ T →
      let g := fun ξ ↦ japaneseBracket ξ ^ n *
        ‖joinCycleDensity k (fun s x ↦ (F s x : ℂ)) (fun s ↦ (c s : ℂ)) t ξ‖
      Integrable g ∧ (∫ ξ, g ξ) ≤ C n * H₀ t ^ (-(((n + 4 : ℕ) : ℝ) / 2)) := by
  obtain ⟨hs, he, M, J, hM, hJ, hlow, hhigh⟩ := hj.cycle_jets hH
  exact exists_joinCycleDensity_growing_moments hK k hs he hH hJ hhigh

include hη in
/-- The grouped temporal coefficients inherit all weighted density
integrability on compact time windows from the actual graph jets. -/
theorem RegularGraphTrial.joinGeometry_temporal_table_moments
    {a : ℝ} (ha : t₀ + 2 * η ≤ a) (hh : 0 < h) (hδ : 0 < δ)
    (hP : ContDiff ℝ ∞ graph.P) (hH : ∀ s > t₀, H s ∈ Ioc (0 : ℝ) 1)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ 3 graph.ψ)
    {T : Set ℝ} (hTa : T ⊆ Ioi a) (hT : IsCompact T) :
    let c₁ := fun i ↦ joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U (joinT1JetIndex i))
      (e (joinT1JetIndex i))
    let c₂ := fun (i : Option (Fin 3 ⊕ (Fin 3 × Fin 3))) ↦
      joinRealCycleDensity (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
        (fun z ↦ joinT2JetSlot (fun j ↦ U j z) i) (fun t ↦ joinT2JetSlot (fun j ↦ e j t) i)
    (∀ i, ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n t, t ∈ T →
      let g := fun ξ ↦ japaneseBracket ξ ^ n * ‖c₁ i (t, ξ)‖
      Integrable g ∧ (∫ ξ, g ξ) ≤ C n * H t ^ (-(((n + 4 : ℕ) : ℝ) / 2))) ∧
    (∀ i, ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n t, t ∈ T →
      let g := fun ξ ↦ japaneseBracket ξ ^ n * ‖c₂ i (t, ξ)‖
      Integrable g ∧ (∫ ξ, g ξ) ≤ C n * H t ^ (-(((n + 4 : ℕ) : ℝ) / 2))) := by
  intro c₁ c₂
  have hK := (graph_source_cutoff_spec hr hrR).2.1
  have hHT : ∀ s ∈ T, H s ∈ Ioc (0 : ℝ) 1 := fun s hs ↦
    hH s ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hη.le)).trans_lt
      (ha.trans_lt (hTa hs)))
  have hj := graph.joinGeometry_temporal_coefficient_jets p hη ha hh hδ hP hH hψ₀ hψ hTa hT
  constructor
  · intro i
    exact (hj (joinT1JetIndex i)).exists_cycle_density_moments hK hHT (i.elim 0 (fun _ ↦ 1))
  · intro i
    exact (joinT2JetSlot_bounds hHT hj i).exists_cycle_density_moments hK hHT
      (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))

end Graph

end NLW
