module

public import NLW.Scalar.LiftedStationary
public import NLW.Scalar.TorusRay
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.BandRescale
import NLW.Scalar.OrientedAverage
import NLW.Scalar.StationaryCutoff
import NLW.Scalar.TransportExclusion
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Ring

/-! # Stationary-measure exclusion in a single positive band

A cutoff inside the open regularity region preserves the magnitude and its
first derivative at the entire compact concentration set. Reciprocal
reweighting gives an affine velocity–action pair. Its rate determines the
same measurable control used in the state equation.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complete admissible path in the normalized band, with a single bounded control. -/
@[expose] def single_band_admissible_path (K : Set E) (k : E → ℝ) (M C : ℝ)
    (Z : E → ℝ →ᵃ[ℝ] E) (x : ℝ → E) (v : ℝ → ℝ) : Prop :=
  MapsTo x univ K ∧ (∀ t, k (x t) ∈ Icc 1 M) ∧ Measurable v ∧
    (∀ a b, AbsolutelyContinuousOnInterval x a b) ∧
    (∀ᵐ t ∂volume, HasDerivAt x (Z (x t) (v t)) t) ∧ (∀ᵐ t ∂volume, |v t| ≤ C)

private theorem exists_cutoff_near_compact {K U : Set E} [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨W, hW, hVW, hWU⟩ := normal_exists_closure_subset isClosed_closure hU hVU
  obtain ⟨χ, hχ, _, hSupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW (isClosed_closure (s := V)) hVW
  refine ⟨χ, hχ, ?_, ?_⟩
  · change closure (Function.support χ) ⊆ U
    rwa [hSupp]
  · intro x hx
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    exact (hone y).mp (subset_closure hy)

omit [NormedSpace ℝ E] in
private theorem eventually_eq_zero_of_notMem_tsupport {F : Type*} [Zero F] {f : E → F}
    {x : E} (hx : x ∉ tsupport f) : f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hx] with y hy
  exact Function.notMem_support.mp fun hs ↦ hy (subset_tsupport f hs)

private theorem positive_upper_scaled_rate {v s : ℝ → ℝ} {C a : ℝ}
    (hv : ∀ᵐ t ∂volume, |v t| ≤ C) (ha : 0 < a)
    (hs : ∀ᶠ T in atTop, |s T - 0| = T)
    (hg : 0 < liminf (fun T ↦ (∫ t in 0..s T, v t) / T) atTop) :
    0 < limsup (fun T ↦ (∫ t in 0..s T, a * v t) / T) atTop := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun T ↦ (∫ t in 0..s T, v t) / T) := by
    refine ⟨-C, ?_⟩
    change ∀ᶠ T in atTop, -C ≤ (∫ t in 0..s T, v t) / T
    filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with T hlen hT
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := 0) (b := s T) (f := v) (hv.mono fun t ht _ ↦ by simpa only [Real.norm_eq_abs] using ht)
    rw [Real.norm_eq_abs, hlen] at hI
    rw [le_div_iff₀ hT, neg_mul]
    exact (abs_le.mp hI).1
  exact (mul_pos ha hg).trans_le
    (mul_le_limsup_scaled_action_rate hv ha hs
      (fun _ hd ↦ (eventually_lt_of_lt_liminf hd hb).mono fun _ h ↦ h.le))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A nonzero stationary measure in a single band generates a complete
admissible path with nonpositive upper action rates in both orientations. -/
theorem exists_admissible_path_of_single_band_stationarity
    {μ : Measure E} [IsFiniteMeasure μ] {u k : E → ℝ} {K : Set E} {M C a : ℝ}
    {Z : E → ℝ →ᵃ[ℝ] E}
    (hne : μ ≠ 0) (hK : IsCompact K) (hmag : ∀ x ∈ K, k x ∈ Icc 1 M) (ha : 0 < a)
    (hZ : Continuous (fun p : E × ℝ ↦ Z p.1 p.2))
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x, stationaryIntegrand (fun y ↦ Z y (u y)) (fun y ↦ a * u y) f x ∂μ) = 0) :
    ∃ x v, single_band_admissible_path K k M C Z x v ∧
      limsup (fun T ↦ (∫ t in 0..T, a * v t) / T) atTop ≤ 0 ∧
      limsup (fun T ↦ (∫ t in 0..(-T), a * v t) / T) atTop ≤ 0 := by
  let n := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFunL
  clear_value L n
  let Y := Fin n → ℝ
  let D : (E × ℝ) ≃L[ℝ] (Y × ℝ) := L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let K' : Set Y := L.symm ⁻¹' K
  let S : Set (Y × ℝ) := K' ×ˢ Icc (-C) C
  let A (y : Y) : ℝ →ᵃ[ℝ] (Y × ℝ) :=
    (D.toContinuousLinearMap.toLinearMap.toAffineMap).comp
      ((Z (L.symm y)).prod ((a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap))
  have hA_eq (y : Y) (v : ℝ) : A y v = (L (Z (L.symm y) v), a * v) := rfl
  have hA : Continuous (fun p : Y × ℝ ↦ A p.1 p.2) := by
    simp only [hA_eq]
    exact (L.continuous.comp (hZ.comp ((L.symm.continuous.comp continuous_fst).prodMk
      continuous_snd))).prodMk (continuous_const.mul continuous_snd)
  have hK' : IsCompact K' := L.symm.toHomeomorph.isCompact_preimage.mpr hK
  have hS : IsCompact S := hK'.prod isCompact_Icc
  have hB : Continuous (fun p : Y × (Y × ℝ) ↦ p.2.2 / a) :=
    (continuous_snd.comp continuous_snd).div_const a
  have hleft (y : Y) (v : ℝ) (_ : v ∈ controlInterval S y) :
      (A y v).2 / a = v := by
    rw [hA_eq]
    exact mul_div_cancel_left₀ v ha.ne'
  have he : MeasurableEmbedding (L : E → Y) := L.toHomeomorph.measurableEmbedding
  let u' := u ∘ L.symm
  have hu' : AEMeasurable u' (μ.map L) := by
    apply he.aemeasurable_map_iff.mpr
    change AEMeasurable (fun x ↦ u (L.symm (L x))) μ
    simpa only [L.symm_apply_apply] using hu
  have hμ' : ∀ᵐ y ∂μ.map L, y ∈ K' ∧ u' y ∈ controlInterval S y := by
    apply he.ae_map_iff.mpr
    filter_upwards [hμ, hub] with x hx hb
    have hmem : L x ∈ K' := by
      change L.symm (L x) ∈ K
      rwa [L.symm_apply_apply]
    have hc : u' (L x) ∈ Icc (-C) C := by
      simpa only [u', Function.comp_apply, L.symm_apply_apply, mem_Icc] using abs_le.mp hb
    exact ⟨hmem, ⟨_, _, ⟨hmem, hc⟩, ⟨hmem, hc⟩, le_rfl, le_rfl⟩⟩
  have hweak' (f : Y → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ y, fderiv ℝ f y (A y (u' y)).1 + (A y (u' y)).2 * f y ∂μ.map L) = 0 := by
    simp only [hA_eq, u', Function.comp_apply]
    rw [he.integral_map, ← hweak (f ∘ L) (hf.comp L.contDiff)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    simp only [Function.comp_apply, L.symm_apply_apply, stationaryIntegrand,
      fderiv_comp x (hf.differentiable (by simp) (L x)) L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hne' : μ.map L ≠ 0 := (Measure.map_ne_zero_iff he.measurable.aemeasurable).2 hne
  obtain ⟨R, y, I, v, hlip, hy, hv, _, _, hd, _, hfuture, hpast⟩ :=
    exists_controlled_trajectory_of_ambient_weak_stationarity hne' hK' hS hA
      hB.continuousOn hleft hu' hμ' hweak'
  let x := L.symm ∘ y
  have hx : MapsTo x univ K := hy
  have hlipx := L.symm.toContinuousLinearMap.lipschitzWith.comp (LipschitzWith.prod_fst.comp hlip)
  have hbd : ∀ᵐ t ∂volume, |v t| ≤ C := by
    filter_upwards [hd] with t ht
    obtain ⟨lo, hi, hlo, hhi, hlow, hhigh⟩ := ht.1
    exact abs_le.mpr ⟨hlo.2.1.trans hlow, hhigh.trans hhi.2.2⟩
  have hdx : ∀ᵐ t ∂volume, HasDerivAt x (Z (x t) (v t)) t := by
    filter_upwards [hd] with t ht
    have hh := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ht.2.1
    simpa only [x, Function.comp_apply, hA_eq, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using hh
  have hpath : single_band_admissible_path K k M C Z x v :=
    ⟨hx, fun t ↦ hmag _ (hx (mem_univ t)), hv,
      fun _ _ ↦ hlipx.lipschitzOnWith.absolutelyContinuousOnInterval, hdx, hbd⟩
  exact ⟨x, v, hpath, by simpa only [hA_eq] using hfuture, by simpa only [hA_eq] using hpast⟩

/-- Single-band exclusion for the normalized positive rate. The action component
recovers the control by division by its positive coefficient. -/
theorem measure_eq_zero_of_single_band_stationarity
    {μ : Measure E} [IsFiniteMeasure μ] {u k : E → ℝ} {K : Set E} {M C a : ℝ}
    {Z : E → ℝ →ᵃ[ℝ] E}
    (hK : IsCompact K) (hmag : ∀ x ∈ K, k x ∈ Icc 1 M) (ha : 0 < a)
    (hZ : Continuous (fun p : E × ℝ ↦ Z p.1 p.2))
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      (∫ x, stationaryIntegrand (fun y ↦ Z y (u y)) (fun y ↦ a * u y) f x ∂μ) = 0)
    (hgrowth : ∀ x v, single_band_admissible_path K k M C Z x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ = 0 := by
  by_contra hne
  obtain ⟨x, v, hpath, hfuture, hpast⟩ :=
    exists_admissible_path_of_single_band_stationarity hne hK hmag ha hZ hμ hu hub hweak
  have hbd := hpath.2.2.2.2.2
  rcases hgrowth x v hpath with hg | hg
  · exact (not_lt_of_ge hfuture) (positive_upper_scaled_rate hbd ha
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by simp only [sub_zero, abs_of_nonneg hT]) hg)
  · exact (not_lt_of_ge hpast) (positive_upper_scaled_rate hbd ha
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
        simp only [sub_zero, abs_neg, abs_of_nonneg hT]) hg)

/-- Single-copy exclusion for the original reaction on a compact set in
`1 ≤ k ≤ M₀ ≤ M`. The weak identity uses smooth compactly supported tests
inside the open regularity region. The growth hypothesis concerns all
complete admissible paths in the geometric band. -/
theorem measure_eq_zero_of_single_band_original_stationarity
    {μ : Measure E} [IsFiniteMeasure μ] {u k e : E → ℝ} {K U : Set E}
    {M₀ M C c δ : ℝ} {Z : E → ℝ →ᵃ[ℝ] E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmag : ∀ x ∈ K, k x ∈ Icc 1 M₀) (hM : M₀ ≤ M)
    (hk : ContDiffOn ℝ 1 k U) (ha : 0 < 2 * c - δ)
    (hZ : ContinuousOn (fun p : E × ℝ ↦ Z p.1 p.2) (U ×ˢ univ))
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hmagnitude : ∀ᵐ x ∂μ, fderiv ℝ k x (Z x (u x)) = (δ + e x) * u x * k x)
    (hweak : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, stationaryIntegrand (fun y ↦ Z y (u y)) (fun y ↦ (2 * c + e y) * u y) f x ∂μ) = 0)
    (hgrowth : ∀ x v, single_band_admissible_path K k M C Z x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ = 0 := by
  obtain ⟨χ, hχ, hχU, hnear⟩ := exists_cutoff_near_compact hK hU hKU
  let k' := χ * k
  let Z' (x : E) : ℝ →ᵃ[ℝ] E := χ x • Z x
  have hk' : ContDiff ℝ 1 k' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hχ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt.mul
        (hk.contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [eventually_eq_zero_of_notMem_tsupport (fun h ↦ hx (hχU h))] with y hy
      change χ y * k y = 0
      exact hy ▸ zero_mul _
  have hZ' : Continuous (fun p : E × ℝ ↦ Z' p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p.1 ∈ U
    · exact (hχ.continuous.comp continuous_fst).continuousAt.smul
        (hZ.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually
        (eventually_eq_zero_of_notMem_tsupport (fun h ↦ hp (hχU h)))] with y hy
      change χ y.1 • Z y.1 y.2 = 0
      exact hy ▸ zero_smul _ _
  have hkn (x : E) (hx : x ∈ K) : k' =ᶠ[𝓝 x] k := by
    filter_upwards [hnear x hx] with y hy
    change χ y * k y = k y
    exact hy ▸ one_mul _
  have hZn (x : E) (hx : x ∈ K) (v : ℝ) : Z' x v = Z x v := by
    change χ x • Z x v = _
    rw [(hnear x hx).eq_of_nhds, one_smul]
  let v := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have huv : u =ᵐ[μ] v := hu.ae_eq_mk
  let V (x : E) := Z' x (v x)
  let Q (p : E × ℝ) := (2 * c - δ) * p.2 +
    fderiv ℝ k' p.1 (Z' p.1 p.2) / max 1 (k' p.1)
  let q (x : E) := Q (x, v x)
  let r (x : E) := (2 * c - δ) * v x
  have hQ : Continuous Q :=
    (continuous_const.mul continuous_snd).add
      ((((hk'.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply hZ').div
        (continuous_const.max (hk'.continuous.comp continuous_fst))
        fun p ↦ (zero_lt_one.trans_le (le_max_left 1 (k' p.1))).ne')
  have hV : Measurable V := hZ'.measurable.comp (measurable_id.prodMk hv)
  have hq : Measurable q := hQ.measurable.comp (measurable_id.prodMk hv)
  have hvb : ∀ᵐ x ∂μ, |v x| ≤ C := by
    filter_upwards [huv, hub] with x he hb
    exact he ▸ hb
  obtain ⟨R, hR⟩ := (hK.prod (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn
    (hZ'.prodMk hQ).continuousOn
  have hbound : ∀ᵐ x ∂μ, ‖(V x, q x)‖ ≤ R := by
    filter_upwards [hμ, hvb] with x hx hb
    exact hR (x, v x) ⟨hx, abs_le.mp hb⟩
  have hk₁ : ∀ᵐ x ∂μ, 1 ≤ k' x :=
    hμ.mono fun x hx ↦ ((hkn x hx).eq_of_nhds).symm ▸ (hmag x hx).1
  have hvelocity : ∀ᵐ x ∂μ, fderiv ℝ k' x (V x) = (q x - r x) * k' x := by
    filter_upwards [hk₁] with x hx
    change fderiv ℝ k' x (V x) =
      (r x + fderiv ℝ k' x (V x) / max 1 (k' x) - r x) * k' x
    rw [add_sub_cancel_left, max_eq_right hx, div_mul_cancel₀ _ (zero_lt_one.trans_le hx).ne']
  have hsmooth (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      (∫ x, stationaryIntegrand V q f x ∂μ) = 0 := by
    rw [← hweak (χ * f) (hχ.mul hf) (hfc.mul_left) (tsupport_mul_subset_left.trans hχU)]
    apply integral_congr_ae
    filter_upwards [hμ, hk₁, huv, hmagnitude] with x hx hkx he hm
    have hfnear : χ * f =ᶠ[𝓝 x] f := by
      filter_upwards [hnear x hx] with y hy
      change χ y * f y = f y
      exact hy ▸ one_mul _
    have hVx : V x = Z x (u x) := (hZn x hx _).trans (congrArg (Z x) he.symm)
    have hqx : q x = (2 * c + e x) * u x := by
      change (2 * c - δ) * v x + fderiv ℝ k' x (V x) / max 1 (k' x) = _
      rw [← he, hVx, (hkn x hx).fderiv_eq, max_eq_right hkx, (hkn x hx).eq_of_nhds, hm,
        mul_div_cancel_right₀ _ (zero_lt_one.trans_le (hmag x hx).1).ne']
      ring
    rw [stationaryIntegrand, stationaryIntegrand, hVx, hqx, hfnear.fderiv_eq, hfnear.eq_of_nhds]
  let ν := magnitudeReweightedMeasure μ k'
  let : IsFiniteMeasure ν := isFiniteMeasure_magnitudeReweightedMeasure hk₁
  have hae {P : E → Prop} : (∀ᵐ x ∂ν, P x) ↔ ∀ᵐ x ∂μ, P x :=
    ae_magnitudeReweightedMeasure_iff hk'.continuous.measurable.aemeasurable hk₁
  have hzero : ν = 0 := by
    refine measure_eq_zero_of_single_band_stationarity
      (k := k) (Z := Z') hK (fun x hx ↦ ⟨(hmag x hx).1, (hmag x hx).2.trans hM⟩)
      ha hZ' (hae.mpr hμ) hv.aemeasurable (hae.mpr hvb) ?_ ?_
    · intro f hf
      have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
      rw [(stationaryIntegrand_magnitudeReweightedMeasure hk' hf₁ hk₁ hvelocity).2]
      exact (stationaryIntegrand_eq_zero_of_smooth_of_compact_concentration hK hμ
        isOpen_univ hV hq hbound (fun g hg hgc _ ↦ hsmooth g hg hgc)
        ((contDiff_magnitudeReciprocal.comp hk').mul hf₁) (subset_univ _)).2
    · intro x w hw
      obtain ⟨hx, hkm, hw, hac, hd, hbw⟩ := hw
      exact hgrowth x w ⟨hx, hkm, hw, hac,
        hd.mono (fun t ht ↦ hZn _ (hx (mem_univ t)) _ ▸ ht), hbw⟩
  by_contra hn
  exact magnitudeReweightedMeasure_ne_zero hk'.continuous.measurable.aemeasurable hk₁ hn hzero


section TorusRay

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The controlled torus field is continuous on the open set where the
two Hamiltonians are continuously differentiable. -/
theorem continuousOn_torusRayVelocity {k m : TorusRayPhase F → ℝ}
    {U : Set (TorusRayPhase F)} (hU : IsOpen U) (hk : ContDiffOn ℝ 1 k U)
    (hm : ContDiffOn ℝ 1 m U) (freq : ℝ × ℝ) (δ : ℝ) :
    ContinuousOn (fun p : TorusRayPhase F × ℝ ↦ torusRayVelocity k m freq δ p.1 p.2)
      (U ×ˢ univ) := by
  have hgrad {f : TorusRayPhase F → ℝ} (hf : ContDiffOn ℝ 1 f U)
      (j : F →L[ℝ] TorusRayPhase F) :
      ContinuousOn (fun x ↦ (InnerProductSpace.toDual ℝ F).symm ((fderiv ℝ f x).comp j)) U :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const)
  have hproj : MapsTo (Prod.fst : TorusRayPhase F × ℝ → TorusRayPhase F) (U ×ˢ univ) U :=
    fun _ hp ↦ hp.1
  have hkx : ContinuousOn (fun p : TorusRayPhase F × ℝ ↦ torusRayBaseGrad k p.1)
      (U ×ˢ univ) :=
    (hgrad hk _).comp continuous_fst.continuousOn hproj
  have hkζ : ContinuousOn (fun p : TorusRayPhase F × ℝ ↦ torusRayFiberGrad k p.1)
      (U ×ˢ univ) :=
    (hgrad hk _).comp continuous_fst.continuousOn hproj
  have hmx : ContinuousOn (fun p : TorusRayPhase F × ℝ ↦ torusRayBaseGrad m p.1)
      (U ×ˢ univ) :=
    (hgrad hm _).comp continuous_fst.continuousOn hproj
  have hmζ : ContinuousOn (fun p : TorusRayPhase F × ℝ ↦ torusRayFiberGrad m p.1)
      (U ×ˢ univ) :=
    (hgrad hm _).comp continuous_fst.continuousOn hproj
  have htime : Continuous (fun p : TorusRayPhase F × ℝ ↦ torusAngularVelocity freq p.1.1) := by
    simp only [torusAngularVelocity]
    fun_prop
  simp only [torusRayVelocity_apply]
  exact (continuous_snd.neg.continuousOn.smul htime.continuousOn).prodMk
    ((hkζ.sub (continuous_snd.continuousOn.smul hmζ)).prodMk
      ((hkx.neg.add (continuous_snd.continuousOn.smul hmx)).add
        ((continuous_const.mul continuous_snd).continuousOn.smul
          (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn)))

variable [MeasurableSpace F] [BorelSpace F]

/-- A localized torus-ray measure in `[n,n*M₀]` vanishes after dilating
covectors by `n⁻¹` and applying single-band exclusion. The two Hamiltonians
must be positively homogeneous and continuously differentiable on an open
neighborhood of the original compact concentration set. Geometric confinement
and the oriented growth estimate are supplied for the actual dilated paths.
For the phase torus application the compact set carries the two unit circles,
the closed spatial ball, and the band bounds. -/
theorem measure_eq_zero_of_torus_ray_band_stationarity
    {μ : Measure (TorusRayPhase F)} [IsFiniteMeasure μ]
    {u k m : TorusRayPhase F → ℝ} {K U : Set (TorusRayPhase F)}
    {n M₀ M C c δ : ℝ} (freq : ℝ × ℝ)
    (hn : 0 < n) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hmag : ∀ x ∈ K, k x ∈ Icc n (n * M₀)) (hM : M₀ ≤ M)
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hk : ContDiffOn ℝ 1 k U) (hm : ContDiffOn ℝ 1 m U) (ha : 0 < 2 * c - δ)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hu : AEMeasurable u μ) (hub : ∀ᵐ x ∂μ, |u x| ≤ C)
    (hweak : ∀ f : TorusRayPhase F → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, stationaryIntegrand (fun y ↦ torusRayVelocity k m freq δ y (u y))
        (fun y ↦ (2 * c + torusRayError k m freq y) * u y) f x ∂μ) = 0)
    (hgrowth : ∀ x v, single_band_admissible_path
        ((torusRayFiberScaleEquiv n⁻¹ (inv_ne_zero hn.ne')) '' K) k M C
        (torusRayVelocity k m freq δ) x v →
      0 < liminf (fun T ↦ (∫ t in 0..T, v t) / T) atTop ∨
      0 < liminf (fun T ↦ (∫ t in 0..(-T), v t) / T) atTop) :
    μ = 0 := by
  let D : TorusRayPhase F ≃L[ℝ] TorusRayPhase F :=
    torusRayFiberScaleEquiv n⁻¹ (inv_ne_zero hn.ne')
  let U' := D.symm ⁻¹' U
  let K' := D '' K
  let u' := u ∘ D.symm
  let Z := torusRayVelocity k m freq δ
  let e := torusRayError k m freq
  have hU' : IsOpen U' := hU.preimage D.symm.continuous
  have hK' : IsCompact K' := hK.image D.continuous
  have hKU' : K' ⊆ U' := by
    rintro y ⟨x, hx, rfl⟩
    change D.symm (D x) ∈ U
    rw [D.symm_apply_apply]
    exact hKU hx
  have hmag' : ∀ y ∈ K', k y ∈ Icc 1 M₀ := by
    rintro y ⟨x, hx, rfl⟩
    exact torus_ray_magnitude_fiberScale_inv_mem_Icc hkh hn (hmag x hx)
  have hreg {f : TorusRayPhase F → ℝ} (hf : ContDiffOn ℝ 1 f U)
      (hfh : torus_ray_pos_homogeneous f) : ContDiffOn ℝ 1 f U' := by
    have hcomp : ContDiffOn ℝ 1 (f ∘ D.symm) U' :=
      hf.comp D.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
    have hconst : ContDiffOn ℝ 1 (fun _ : TorusRayPhase F ↦ n⁻¹) U' := contDiffOn_const
    apply (hconst.mul hcomp).congr
    intro y _
    have h := hfh n⁻¹ (inv_pos.mpr hn) (D.symm y)
    change f (D (D.symm y)) = n⁻¹ * f (D.symm y) at h
    rw [D.apply_symm_apply] at h
    exact h
  have hk' := hreg hk hkh
  have hm' := hreg hm hmh
  have hμ' : ∀ᵐ y ∂μ.map D, y ∈ K' := (ae_mem_image_map_continuousLinearEquiv_iff D K).mpr hμ
  have he : MeasurableEmbedding (D : TorusRayPhase F → TorusRayPhase F) :=
    D.toHomeomorph.measurableEmbedding
  have hu' : AEMeasurable u' (μ.map D) := by
    apply he.aemeasurable_map_iff.mpr
    change AEMeasurable (fun x ↦ u (D.symm (D x))) μ
    simpa only [D.symm_apply_apply] using hu
  have hub' : ∀ᵐ y ∂μ.map D, |u' y| ≤ C :=
    (ae_map_continuousLinearEquiv_iff D (fun x ↦ |u x| ≤ C)).mpr hub
  have hmagnitude' : ∀ᵐ y ∂μ.map D,
      fderiv ℝ k y (Z y (u' y)) = (δ + e y) * u' y * k y := by
    filter_upwards [hμ'] with y hy
    have hny := hU'.mem_nhds (hKU' hy)
    exact torus_ray_fderiv_magnitude freq δ (u' y) hkh
      ((hk'.contDiffAt hny).differentiableAt one_ne_zero)
      ((hm'.contDiffAt hny).differentiableAt one_ne_zero)
      (zero_lt_one.trans_le (hmag' y hy).1)
  have hweak' (f : TorusRayPhase F → ℝ) (hf : ContDiff ℝ ∞ f)
      (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U') :
      (∫ y, stationaryIntegrand (fun z ↦ Z z (u' z))
        (fun z ↦ (2 * c + e z) * u' z) f y ∂μ.map D) = 0 := by
    let V (x : TorusRayPhase F) := Z x (u x)
    let q (x : TorusRayPhase F) := (2 * c + e x) * u x
    have hconj : ∀ᵐ y ∂μ.map D, Z y (u' y) = (D ∘ V ∘ D.symm) y ∧
        (2 * c + e y) * u' y = (q ∘ D.symm) y := by
      apply he.ae_map_iff.mpr
      filter_upwards [hμ] with x hx
      have hnx := hU.mem_nhds (hKU hx)
      have hh := torus_ray_velocity_error_fiberScale freq δ (u x) x (inv_pos.mpr hn) hkh hmh
        ((hk.contDiffAt hnx).differentiableAt one_ne_zero)
        ((hm.contDiffAt hnx).differentiableAt one_ne_zero)
      change Z (D x) (u (D.symm (D x))) = D (Z (D.symm (D x)) (u (D.symm (D x)))) ∧
        (2 * c + e (D x)) * u (D.symm (D x)) = (2 * c + e (D.symm (D x))) * u (D.symm (D x))
      rw [D.symm_apply_apply]
      exact ⟨hh.1, congrArg (fun a ↦ (2 * c + a) * u x) hh.2⟩
    have heq : (∫ y, stationaryIntegrand (fun z ↦ Z z (u' z))
        (fun z ↦ (2 * c + e z) * u' z) f y ∂μ.map D) =
        ∫ y, stationaryIntegrand (D ∘ V ∘ D.symm) (q ∘ D.symm) f y ∂μ.map D := by
      apply integral_congr_ae
      filter_upwards [hconj] with y hy
      rw [stationaryIntegrand, stationaryIntegrand, hy.1, hy.2]
    rw [heq, integral_stationaryIntegrand_map_continuousLinearEquiv D V q
      (hf.differentiable (by simp))]
    apply hweak (f ∘ D) (hf.comp D.contDiff) (hasCompactSupport_comp_continuousLinearEquiv D hfc)
    intro x hx
    rw [tsupport_comp_continuousLinearEquiv] at hx
    have hh := hfU hx
    change D.symm (D x) ∈ U at hh
    rwa [D.symm_apply_apply] at hh
  have hzero : μ.map D = 0 :=
    measure_eq_zero_of_single_band_original_stationarity hK' hU' hKU' hmag' hM hk' ha
      (continuousOn_torusRayVelocity hU' hk' hm' freq δ) hμ' hu' hub' hmagnitude' hweak' hgrowth
  by_contra hne
  exact (Measure.map_ne_zero_iff he.measurable.aemeasurable).2 hne hzero

end TorusRay

end NLW
