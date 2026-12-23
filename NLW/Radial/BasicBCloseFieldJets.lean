module

public import NLW.Radial.JoinedNativeBaseBounds
import all NLW.Radial.JoinedNativeBaseBounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Strong jets of smooth shell fields

Section 5.4, (5.40). In Proposition 5.7 the estimate is stated for smooth functions, and the proof
of Proposition 5.3 extends it by density. Here a smooth field is a `C²` compactly supported map `g :
ℝ → C(Y, ℝ)` from the full radial line into continuous transverse functions; its weighted `L²`
slices form a full-line field in the native line space. We prove that its strong radial translation
jet is the field of `g'`, and that its restriction to the shell is represented by the weighted
values of `g`. On the restricted field, phase differentiation gives the restricted field of D,
provided the weight is phase invariant and the profile has a continuous, compactly supported
supremum-norm phase derivative D.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology InnerProductSpace ENNReal NNReal

namespace NLW

variable {S : ℝ}

local notation "Y" => OuterTorus × UnitSphere
local notation "μY" => joinedAngularArea S • outerTransverseMeasure
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)

private local instance basicBCloseFieldJets_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

section Fields

variable (S) in
/-- The weighted slice map `h ↦ w h` from continuous transverse functions to
the transverse `L²` space of the physical area. -/
noncomputable def joinedWeightedSlice (w : C(Y, ℝ)) : C(Y, ℝ) →L[ℝ] Vx :=
  (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ).comp
    (ContinuousLinearMap.mul ℝ C(Y, ℝ) w)

/-- The weighted slice is represented by the pointwise product. -/
theorem joinedWeightedSlice_ae (w h : C(Y, ℝ)) :
    joinedWeightedSlice S w h =ᵐ[μY] fun z => w z * h z :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ (w * h)

variable (S) in
/-- The full-line field of a continuous compactly supported profile. -/
noncomputable def joinedSmoothField (w : C(Y, ℝ)) (g : ℝ → C(Y, ℝ))
    (hg : Continuous g) (hc : HasCompactSupport g) : Lp Vx 2 (volume : Measure ℝ) :=
  (((joinedWeightedSlice S w).continuous.comp hg).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (hc.comp_left (map_zero _))).toLp _

/-- The field is represented by its weighted slices. -/
theorem joinedSmoothField_ae (w : C(Y, ℝ)) {g : ℝ → C(Y, ℝ)} (hg : Continuous g)
    (hc : HasCompactSupport g) :
    joinedSmoothField S w g hg hc =ᵐ[volume] fun r => joinedWeightedSlice S w (g r) :=
  MemLp.coeFn_toLp _

/-- Section 5.4, (5.40): the strong radial translation jet of the field of a `C²` compactly
supported profile is the field of its radial derivative. -/
theorem hasDerivAt_shellLineTranslate_joinedSmoothField (w : C(Y, ℝ)) {g : ℝ → C(Y, ℝ)}
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    HasDerivAt (fun t : ℝ => shellLineTranslate t (joinedSmoothField S w g hg.continuous hc))
      (joinedSmoothField S w (deriv g) (hg.continuous_deriv (by norm_num)) hc.deriv) 0 := by
  let W := joinedWeightedSlice S w
  have hf : ContDiff ℝ 2 (W ∘ g) := W.contDiff.comp hg
  have hd : deriv (W ∘ g) = W ∘ deriv g := by
    funext r
    exact (W.hasFDerivAt.comp_hasDerivAt r
      ((hg.differentiable (by norm_num)) r).hasDerivAt).deriv
  have hf1 : ContDiff ℝ 1 (W ∘ g) := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv (W ∘ g)) := by
    rw [hd]
    exact W.contDiff.comp (hg.iterate_deriv' 1 1)
  have hcW : HasCompactSupport (W ∘ g) := hc.comp_left (map_zero _)
  have h := hasDerivAt_shellLineTranslate_toLp hf1 hdf hcW
  have e₁ : joinedSmoothField S w g hg.continuous hc =
      (hf1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hcW).toLp _ := rfl
  have e₂ : joinedSmoothField S w (deriv g) (hg.continuous_deriv (by norm_num)) hc.deriv =
      (hf1.continuous_deriv_one.memLp_of_hasCompactSupport (μ := volume) (p := 2)
        hcW.deriv).toLp (deriv (W ∘ g)) :=
    MemLp.toLp_congr _ _ (Eventually.of_forall fun r => (congrFun hd r).symm)
  rw [e₁, e₂]
  exact h

/-- Section 5.4, (5.40): the restriction to the shell of the field of `g` is represented by the
weighted values `w g(r)`. -/
theorem joinedSmoothField_restrict_ae {a b : ℝ} (w : C(Y, ℝ)) {g : ℝ → C(Y, ℝ)}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ᵐ r ∂shellIntervalMeasure a b,
      (LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b) (joinedSmoothField S w g hg hc) :
        JoinedPhysicalShellScalarL2 a b S) r =ᵐ[μY] fun z => w z * g r z := by
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Ioc a b) (joinedSmoothField S w g hg hc),
    ae_restrict_of_ae (s := Ioc a b) (joinedSmoothField_ae w hg hc)] with r h₁ h₂
  rw [show (LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    (joinedSmoothField S w g hg hc) : JoinedPhysicalShellScalarL2 a b S) r = _ from h₁, h₂]
  exact joinedWeightedSlice_ae w (g r)

/-- Linearity of the field in the profile. -/
theorem joinedSmoothField_sub_sub_smul (w : C(Y, ℝ)) {A B C : ℝ → C(Y, ℝ)}
    (hA : Continuous A) (hAc : HasCompactSupport A) (hB : Continuous B)
    (hBc : HasCompactSupport B) (hC : Continuous C) (hCc : HasCompactSupport C) (t : ℝ)
    (hH : Continuous fun r => A r - B r - t • C r)
    (hHc : HasCompactSupport fun r => A r - B r - t • C r) :
    joinedSmoothField S w A hA hAc - joinedSmoothField S w B hB hBc -
        t • joinedSmoothField S w C hC hCc =
      joinedSmoothField S w (fun r => A r - B r - t • C r) hH hHc := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (joinedSmoothField S w A hA hAc - joinedSmoothField S w B hB hBc)
      (t • joinedSmoothField S w C hC hCc),
    Lp.coeFn_sub (joinedSmoothField S w A hA hAc) (joinedSmoothField S w B hB hBc),
    Lp.coeFn_smul t (joinedSmoothField S w C hC hCc),
    joinedSmoothField_ae w hA hAc, joinedSmoothField_ae w hB hBc, joinedSmoothField_ae w hC hCc,
    joinedSmoothField_ae w hH hHc] with r h₁ h₂ h₃ hA' hB' hC' hH'
  rw [h₁, Pi.sub_apply, h₂, h₃, Pi.sub_apply, Pi.smul_apply, hA', hB', hC', hH', map_sub,
    map_sub, map_smul]

/-- An `L²` bound for the field of a profile supported in a compact set. -/
theorem norm_joinedSmoothField_le (w : C(Y, ℝ)) {H : ℝ → C(Y, ℝ)} (hH : Continuous H)
    (hc : HasCompactSupport H) {K : Set ℝ} (hK : IsCompact K) (hsupp : ∀ r ∉ K, H r = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r, ‖H r‖ ≤ C) :
    ‖joinedSmoothField S w H hH hc‖ ≤
      (volume K).toReal ^ (2 : ℝ)⁻¹ * (‖joinedWeightedSlice S w‖ * C) := by
  let W := joinedWeightedSlice S w
  let F : ℝ → Vx := W ∘ H
  have hFm : AEStronglyMeasurable F volume := (W.continuous.comp hH).aestronglyMeasurable
  have hFK : K.indicator F = F := by
    funext r
    by_cases hr : r ∈ K
    · exact indicator_of_mem hr F
    · rw [indicator_of_notMem hr]
      change 0 = W (H r)
      rw [hsupp r hr, map_zero]
  have hbound : ∀ᵐ r ∂(volume.restrict K), ‖F r‖ ≤ ‖W‖ * C :=
    Eventually.of_forall fun r => (W.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb r) (norm_nonneg _))
  have he : eLpNorm F 2 volume ≤ (volume K) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (‖W‖ * C) := by
    rw [← hFK, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    have h := eLpNorm_le_of_ae_bound (p := 2) hFm.restrict hbound
    rw [Measure.restrict_apply_univ] at h
    simpa only [ENNReal.toReal_ofNat] using h
  have hfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  rw [Lp.norm_def, eLpNorm_congr_ae (joinedSmoothField_ae w hH hc)]
  calc
    _ ≤ ((volume K) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (‖W‖ * C)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
        ENNReal.ofReal_ne_top) he
    _ = _ := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg W) hC)]

end Fields

section Phase

private theorem basicBCloseField_continuous_outerPhaseShift (Ω : ℝ × ℝ) :
    Continuous (outerPhaseShift Ω) :=
  ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))

/-- The phase flow `(θ, y) ↦ (θ + Ω t, y)` on the transverse factor. -/
@[expose] noncomputable def joinedPhaseShiftMap (Ω : ℝ × ℝ) (t : ℝ) : C(Y, Y) :=
  ⟨fun z => (z.1 + outerPhaseShift Ω t, z.2),
    (continuous_fst.add continuous_const).prodMk continuous_snd⟩

theorem joinedPhaseShiftMap_apply (Ω : ℝ × ℝ) (t : ℝ) (z : Y) :
    joinedPhaseShiftMap Ω t z = (z.1 + outerPhaseShift Ω t, z.2) := rfl

/-- The phase flow is continuous in time, in the compact-open topology. -/
theorem continuous_joinedPhaseShiftMap (Ω : ℝ × ℝ) : Continuous (joinedPhaseShiftMap Ω) := by
  let J : C(ℝ × Y, Y) := ⟨fun p => (p.2.1 + outerPhaseShift Ω p.1, p.2.2),
    (continuous_snd.fst.add ((basicBCloseField_continuous_outerPhaseShift Ω).comp
      continuous_fst)).prodMk continuous_snd.snd⟩
  exact J.curry.continuous

/-- The phase flow does not increase the supremum norm. -/
theorem norm_comp_joinedPhaseShiftMap_le (Ω : ℝ × ℝ) (t : ℝ) (h : C(Y, ℝ)) :
    ‖h.comp (joinedPhaseShiftMap Ω t)‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => h.norm_coe_le_norm _

/-- Joint continuity of the phase-shifted profile. -/
theorem continuous_comp_joinedPhaseShiftMap (Ω : ℝ × ℝ) {D : ℝ → C(Y, ℝ)} (hD : Continuous D) :
    Continuous fun p : ℝ × ℝ => (D p.2).comp (joinedPhaseShiftMap Ω p.1) :=
  ContinuousMap.continuous_comp'.comp
    (((continuous_joinedPhaseShiftMap Ω).comp continuous_fst).prodMk (hD.comp continuous_snd))

/-- A shifted continuous profile is continuous. -/
theorem continuous_comp_joinedPhaseShiftMap_slice (Ω : ℝ × ℝ) {G : ℝ → C(Y, ℝ)}
    (hG : Continuous G) (t : ℝ) :
    Continuous fun r => (G r).comp (joinedPhaseShiftMap Ω t) :=
  (continuous_comp_joinedPhaseShiftMap Ω hG).comp (continuous_const.prodMk continuous_id)

/-- A shifted compactly supported profile is compactly supported. -/
theorem hasCompactSupport_comp_joinedPhaseShiftMap (Ω : ℝ × ℝ) {G : ℝ → C(Y, ℝ)}
    (hc : HasCompactSupport G) (t : ℝ) :
    HasCompactSupport fun r => (G r).comp (joinedPhaseShiftMap Ω t) :=
  hc.comp_left (g := fun h : C(Y, ℝ) => h.comp (joinedPhaseShiftMap Ω t))
    (ContinuousMap.zero_comp _)

/-- The phase flow of the native shell space acts on the restricted field of
a profile by shifting the profile, for a phase-invariant weight. -/
theorem joinedNativePhaseTranslate_restrict_joinedSmoothField {a b : ℝ} (Ω : ℝ × ℝ)
    (w : C(Y, ℝ)) (hw : ∀ t z, w (joinedPhaseShiftMap Ω t z) = w z) {G : ℝ → C(Y, ℝ)}
    (hG : Continuous G) (hc : HasCompactSupport G) (t : ℝ) :
    let Rres : Lp Vx 2 (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    joinedNativePhaseTranslate a b S Ω t (Rres (joinedSmoothField S w G hG hc)) =
      Rres (joinedSmoothField S w (fun r => (G r).comp (joinedPhaseShiftMap Ω t))
        (continuous_comp_joinedPhaseShiftMap_slice Ω hG t)
        (hasCompactSupport_comp_joinedPhaseShiftMap Ω hc t)) := by
  intro Rres
  let u := Rres (joinedSmoothField S w G hG hc)
  apply Lp.ext
  filter_upwards [(nativePhaseSliceTranslate S Ω t).toContinuousLinearMap.coeFn_compLpL u,
    joinedSmoothField_restrict_ae (a := a) (b := b) w hG hc,
    joinedSmoothField_restrict_ae (a := a) (b := b) w
      (continuous_comp_joinedPhaseShiftMap_slice Ω hG t)
      (hasCompactSupport_comp_joinedPhaseShiftMap Ω hc t)] with r h₁ h₂ h₃
  rw [show joinedNativePhaseTranslate a b S Ω t u r = _ from h₁]
  apply Lp.ext
  have hmp := measurePreserving_joinedNativePhase (S := S) Ω t
  filter_upwards [Lp.coeFn_compMeasurePreserving (u r) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp h₂, h₃] with z k₁ k₂ k₃
  change nativePhaseSliceTranslate S Ω t (u r) z = _
  refine k₁.trans (k₂.trans (Eq.trans ?_ k₃.symm))
  have hz := hw t z
  rw [joinedPhaseShiftMap_apply] at hz
  simp only [Function.comp_apply, ContinuousMap.comp_apply, joinedPhaseShiftMap_apply, hz]

/-- Section 5.4, (5.40): the phase flow is differentiable on the restricted field of a profile `G`
whose phase derivative in the supremum norm is `D`, with derivative the restricted field of `D`; the
weight is phase invariant. This is the hypothesis `∂_Ω U = R df₂` of the basic estimate for smooth
fields. -/
theorem hasDerivAt_joinedNativePhaseTranslate_joinedSmoothField {a b : ℝ} (Ω : ℝ × ℝ)
    (w : C(Y, ℝ)) (hw : ∀ t z, w (joinedPhaseShiftMap Ω t z) = w z) {G D : ℝ → C(Y, ℝ)}
    (hG : Continuous G) (hGc : HasCompactSupport G) (hD : Continuous D)
    (hDc : HasCompactSupport D)
    (hder : ∀ r t, HasDerivAt (fun s => (G r).comp (joinedPhaseShiftMap Ω s))
      ((D r).comp (joinedPhaseShiftMap Ω t)) t) :
    let Rres : Lp Vx 2 (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
    HasDerivAt (fun t => joinedNativePhaseTranslate a b S Ω t
      (Rres (joinedSmoothField S w G hG hGc))) (Rres (joinedSmoothField S w D hD hDc)) 0 := by
  intro Rres
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsLittleO.of_bound fun c hc => ?_
  let K := tsupport G ∪ tsupport D
  have hK : IsCompact K := hGc.union hDc
  let A := ‖Rres‖ * ((volume K).toReal ^ (2 : ℝ)⁻¹ * ‖joinedWeightedSlice S w‖)
  have hA : 0 ≤ A := by positivity
  let η := c / (A + 1)
  have hη : 0 < η := by positivity
  have hφ0 (h : C(Y, ℝ)) : h.comp (joinedPhaseShiftMap Ω 0) = h := by
    ext z
    have h0 : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
    simp only [ContinuousMap.comp_apply, joinedPhaseShiftMap_apply, h0, add_zero, Prod.mk.eta]
  have hDz (r : ℝ) (hr : r ∉ K) : D r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr (Or.inr h)
  have hGz (r : ℝ) (hr : r ∉ K) : G r = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hr (Or.inl h)
  have hΦ : Continuous fun p : ℝ × ℝ => (D p.2).comp (joinedPhaseShiftMap Ω p.1) - D p.2 :=
    (continuous_comp_joinedPhaseShiftMap Ω hD).sub (hD.comp continuous_snd)
  have hunif : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r ∈ K,
      ‖(D r).comp (joinedPhaseShiftMap Ω s) - D r‖ < η := by
    refine hK.eventually_forall_of_forall_eventually fun r _ => ?_
    have ht : Tendsto (fun p : ℝ × ℝ => (D p.2).comp (joinedPhaseShiftMap Ω p.1) - D p.2)
        (𝓝 (0, r)) (𝓝 0) := by
      have := hΦ.tendsto (0, r)
      simpa only [hφ0, sub_self] using this
    exact (tendsto_norm_zero.comp ht).eventually (gt_mem_nhds hη)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hunif
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  -- the uniform mean value estimate
  have hmv (r : ℝ) : ‖(G r).comp (joinedPhaseShiftMap Ω t) - G r - t • D r‖ ≤ η * ‖t‖ := by
    by_cases hr : r ∈ K
    · let f := fun s : ℝ => (G r).comp (joinedPhaseShiftMap Ω s) - s • D r
      have hf : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivWithinAt f
          ((D r).comp (joinedPhaseShiftMap Ω s) - D r) (Metric.ball (0 : ℝ) δ) s := by
        intro s _
        have h := (hder r s).sub ((hasDerivAt_id s).smul_const (D r))
        simp only [one_smul] at h
        exact h.hasDerivWithinAt
      have hb : ∀ s ∈ Metric.ball (0 : ℝ) δ,
          ‖(D r).comp (joinedPhaseShiftMap Ω s) - D r‖ ≤ η :=
        fun s hs => (hball s hs r hr).le
      have h := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
        (Metric.mem_ball_self hδ) ht
      simp only [f, hφ0, zero_smul, sub_zero] at h
      rwa [sub_right_comm] at h
    · rw [hGz r hr, hDz r hr, ContinuousMap.zero_comp, smul_zero, sub_self, sub_zero,
        norm_zero]
      positivity
  let H := fun r => (G r).comp (joinedPhaseShiftMap Ω t) - G r - t • D r
  have hHc : Continuous H :=
    ((continuous_comp_joinedPhaseShiftMap_slice Ω hG t).sub hG).sub (hD.const_smul t)
  have hHs : ∀ r ∉ K, H r = 0 := fun r hr => by
    simp only [H, hGz r hr, hDz r hr, ContinuousMap.zero_comp, smul_zero, sub_self]
  have hHk : HasCompactSupport H := HasCompactSupport.intro hK hHs
  have hsplit := joinedSmoothField_sub_sub_smul (S := S) w
    (continuous_comp_joinedPhaseShiftMap_slice Ω hG t)
    (hasCompactSupport_comp_joinedPhaseShiftMap Ω hGc t) hG hGc hD hDc t hHc hHk
  have hnorm := norm_joinedSmoothField_le (S := S) w hHc hHk hK hHs
    (mul_nonneg hη.le (norm_nonneg t)) hmv
  rw [zero_add, joinedNativePhaseTranslate_zero,
    joinedNativePhaseTranslate_restrict_joinedSmoothField Ω w hw hG hGc t]
  change ‖Rres _ - Rres _ - t • Rres _‖ ≤ c * ‖t‖
  rw [← map_smul, ← map_sub, ← map_sub, hsplit]
  calc
    _ ≤ ‖Rres‖ * ‖joinedSmoothField S w H hHc hHk‖ := Rres.le_opNorm _
    _ ≤ ‖Rres‖ * ((volume K).toReal ^ (2 : ℝ)⁻¹ *
          (‖joinedWeightedSlice S w‖ * (η * ‖t‖))) :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = A * η * ‖t‖ := by ring
    _ ≤ c * ‖t‖ := by
        gcongr
        calc
          A * η = c * (A / (A + 1)) := by ring
          _ ≤ c * 1 := by
              gcongr
              exact (div_le_one (by positivity)).2 (by linarith)
          _ = c := mul_one c

/-- Section 5.4, (5.40): if `q` is the phase derivative of a `C¹` profile `g` with `C¹` profile `q`,
then `q'` is the phase derivative of `g'`. The phase increments are integrals of `q`, differentiated
under the integral. -/
theorem hasDerivAt_comp_joinedPhaseShiftMap_deriv (Ω : ℝ × ℝ) {g q : ℝ → C(Y, ℝ)}
    (hg : ContDiff ℝ 1 g) (hq : ContDiff ℝ 1 q)
    (hphase : ∀ r t, HasDerivAt (fun s => (g r).comp (joinedPhaseShiftMap Ω s))
      ((q r).comp (joinedPhaseShiftMap Ω t)) t) (r t : ℝ) :
    HasDerivAt (fun s => (deriv g r).comp (joinedPhaseShiftMap Ω s))
      ((deriv q r).comp (joinedPhaseShiftMap Ω t)) t := by
  let σ := fun u : ℝ => ContinuousMap.compCLM (R := ℝ) ℝ (joinedPhaseShiftMap Ω u)
  have hσ (u : ℝ) (h : C(Y, ℝ)) : σ u h = h.comp (joinedPhaseShiftMap Ω u) := rfl
  have hφ0 (h : C(Y, ℝ)) : h.comp (joinedPhaseShiftMap Ω 0) = h := by
    ext z
    have h0 : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
    simp only [ContinuousMap.comp_apply, joinedPhaseShiftMap_apply, h0, add_zero, Prod.mk.eta]
  have hcs {k : ℝ → C(Y, ℝ)} (hk : Continuous k) (r' : ℝ) :
      Continuous fun u => (k r').comp (joinedPhaseShiftMap Ω u) :=
    (continuous_comp_joinedPhaseShiftMap Ω hk).comp (continuous_id.prodMk continuous_const)
  have hgd (r' : ℝ) : HasDerivAt g (deriv g r') r' :=
    ((hg.differentiable one_ne_zero) r').hasDerivAt
  have hqd (r' : ℝ) : HasDerivAt q (deriv q r') r' :=
    ((hq.differentiable one_ne_zero) r').hasDerivAt
  have hq' : Continuous (deriv q) := hq.continuous_deriv le_rfl
  -- the phase increments of `g` are integrals of `q`
  have hA (s r' : ℝ) : (g r').comp (joinedPhaseShiftMap Ω s) - g r' =
      ∫ u in (0 : ℝ)..s, (q r').comp (joinedPhaseShiftMap Ω u) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hphase r' u)
      ((hcs hq.continuous r').intervalIntegrable _ _), hφ0]
  -- differentiate the increments in the radial variable
  have hB (s : ℝ) : HasDerivAt (fun r' => ∫ u in (0 : ℝ)..s, (q r').comp (joinedPhaseShiftMap Ω u))
      (∫ u in (0 : ℝ)..s, (deriv q r).comp (joinedPhaseShiftMap Ω u)) r := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall r 1).exists_bound_of_continuousOn hq'.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r' u => (q r').comp (joinedPhaseShiftMap Ω u))
      (F' := fun r' u => (deriv q r').comp (joinedPhaseShiftMap Ω u))
      (bound := fun _ => B) (Metric.closedBall_mem_nhds r one_pos)
      (Eventually.of_forall fun r' => (hcs hq.continuous r').aestronglyMeasurable)
      ((hcs hq.continuous r).intervalIntegrable _ _)
      (hcs hq' r).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
    · exact Eventually.of_forall fun u _ r' hr' =>
        (norm_comp_joinedPhaseShiftMap_le Ω u _).trans (hB r' hr')
    · exact Eventually.of_forall fun u _ r' _ =>
        (σ u).hasFDerivAt.comp_hasDerivAt r' (hqd r')
  have hC (s : ℝ) : (deriv g r).comp (joinedPhaseShiftMap Ω s) - deriv g r =
      ∫ u in (0 : ℝ)..s, (deriv q r).comp (joinedPhaseShiftMap Ω u) := by
    have h₁ : HasDerivAt (fun r' => (g r').comp (joinedPhaseShiftMap Ω s) - g r')
        ((deriv g r).comp (joinedPhaseShiftMap Ω s) - deriv g r) r :=
      ((σ s).hasFDerivAt.comp_hasDerivAt r (hgd r)).sub (hgd r)
    have he : (fun r' => (g r').comp (joinedPhaseShiftMap Ω s) - g r') =
        fun r' => ∫ u in (0 : ℝ)..s, (q r').comp (joinedPhaseShiftMap Ω u) :=
      funext fun r' => hA s r'
    rw [he] at h₁
    exact h₁.unique (hB s)
  have he : (fun s => (deriv g r).comp (joinedPhaseShiftMap Ω s)) =
      fun s => deriv g r + ∫ u in (0 : ℝ)..s, (deriv q r).comp (joinedPhaseShiftMap Ω u) :=
    funext fun s => by rw [← hC s, add_sub_cancel]
  rw [he]
  exact ((hcs hq' r).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

end Phase

end NLW
