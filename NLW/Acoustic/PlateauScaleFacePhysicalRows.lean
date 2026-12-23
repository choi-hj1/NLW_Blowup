module

public import NLW.Acoustic.PlateauLocalizedRadianRows
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Physical rows on the positive plateau face

Smooth ambient probes approximate the localized transport expression on each
sign sheet. A common radial support gap gives exact localization of the
signed balance.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
local notation "Lift" => (Fin 12 → ℝ)
local notation "Ray" => TorusRayPhase Space

private def plateauScaleClip (B t : ℝ) : ℝ :=
  t * Real.smoothTransition (B + 1 - t) * Real.smoothTransition (B + 1 + t)

private theorem contDiff_plateauScaleClip (B : ℝ) :
    ContDiff ℝ ∞ (plateauScaleClip B) := by
  exact (contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem plateauScaleClip_eq {B t : ℝ} (ht : |t| ≤ B) :
    plateauScaleClip B t = t := by
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  have hleft : 1 ≤ B + 1 - t := by linarith only [hr]
  have hright : 1 ≤ B + 1 + t := by linarith only [hl]
  rw [plateauScaleClip, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hright, mul_one, mul_one]

private theorem norm_plateauScaleClip_le {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    ‖plateauScaleClip B t‖ ≤ B + 1 := by
  by_cases ht : |t| ≤ B + 1
  · rw [plateauScaleClip, norm_mul, norm_mul, Real.norm_eq_abs t,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _)
      (Real.smoothTransition.nonneg _)) (Real.smoothTransition.le_one _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans ht)
  · by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at ht
      have hz : B + 1 - t ≤ 0 := sub_nonpos.mpr (le_of_not_ge ht)
      rw [plateauScaleClip, Real.smoothTransition.zero_of_nonpos hz,
        mul_zero, zero_mul, norm_zero]
      exact add_nonneg hB zero_le_one
    · rw [abs_of_neg (lt_of_not_ge h)] at ht
      have hlt : B + 1 < -t := lt_of_not_ge ht
      have hz : B + 1 + t ≤ 0 := by linarith only [hlt]
      rw [plateauScaleClip, Real.smoothTransition.zero_of_nonpos hz, mul_zero, norm_zero]
      exact add_nonneg hB zero_le_one

private theorem exists_dominated_plateau_carrier_probes
    {outer B : ℝ} {μ : Measure ↥(Carrier outer)} [IsFiniteMeasure μ]
    {F : ↥(Carrier outer) → ℝ} (hF : AEMeasurable F μ)
    (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ B) :
    ∃ q : ℕ → WeylTestAmbient → ℝ,
      (∀ j, ContDiff ℝ ∞ (q j)) ∧
      (∀ j x, ‖q j x‖ ≤ B + 1) ∧
      ∀ᵐ x : ↥(Carrier outer) ∂μ, Tendsto (fun j ↦ q j x.val) atTop (𝓝 (F x)) := by
  let e : ↥(Carrier outer) → WeylTestAmbient := Subtype.val
  have he : MeasurableEmbedding e :=
    MeasurableEmbedding.subtypeVal
      (isCompact_weylPolynomialTestSet (outer + 1)
        (isCompact_closedBall (0 : Space) 1)).isClosed.measurableSet
  obtain ⟨G, hG, hGe⟩ := he.exists_measurable_extend hF.measurable_mk
    (fun _ ↦ ⟨(0 : ℝ)⟩)
  let ν := μ.map e
  let plateauScaleFacePhysicalRowsFiniteMap : IsFiniteMeasure ν :=
    Measure.isFiniteMeasure_map μ e
  have hread : (G ∘ e) =ᵐ[μ] F := by
    rw [hGe]
    exact hF.ae_eq_mk.symm
  have hGb : ∀ᵐ x ∂ν, ‖G x‖ ≤ B :=
    he.ae_map_iff.mpr (by
      filter_upwards [hread, hb] with x hx hbx
      change G (e x) = F x at hx
      change ‖G (e x)‖ ≤ B
      rw [hx]
      exact hbx)
  have hGL : MemLp G 1 ν := MemLp.of_bound hG.aestronglyMeasurable B hGb
  let d (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have happrox (j : ℕ) :
      ∃ g : WeylTestAmbient → ℝ, ContDiff ℝ ∞ g ∧
        eLpNorm (G - g) 1 ν ≤ ENNReal.ofReal (d j) := by
    have hd : 0 < d j := by dsimp [d]; positivity
    obtain ⟨g, _, hg, herror⟩ := hGL.exist_eLpNorm_sub_le (by simp) le_rfl hd
    exact ⟨g, hg, herror⟩
  choose g hg herror using happrox
  have hnorm : Tendsto (fun j ↦ eLpNorm (g j - G) 1 ν) atTop (𝓝 0) := by
    have hd : Tendsto (fun j ↦ ENNReal.ofReal (d j)) atTop (𝓝 0) := by
      simpa only [d, ENNReal.ofReal_zero] using
        (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ ↦ zero_le) (fun j ↦ ?_)
    exact (eLpNorm_sub_comm (g j) G 1 ν).le.trans (herror j)
  obtain ⟨s, _, hs⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hnorm).exists_seq_tendsto_ae
  refine ⟨fun j ↦ plateauScaleClip B ∘ g (s j),
    fun j ↦ (contDiff_plateauScaleClip B).comp (hg (s j)),
    fun j x ↦ norm_plateauScaleClip_le hB (g (s j) x), ?_⟩
  have hs' : ∀ᵐ x ∂μ, Tendsto (fun j ↦ g (s j) (e x)) atTop (𝓝 (G (e x))) :=
    he.ae_map_iff.mp hs
  filter_upwards [hs', hread, hb] with x hx hxG hxb
  change G (e x) = F x at hxG
  have hfixed : plateauScaleClip B (G (e x)) = F x := by
    rw [hxG]
    exact plateauScaleClip_eq (by simpa only [Real.norm_eq_abs] using hxb)
  have hlim : Tendsto (fun j ↦ plateauScaleClip B (g (s j) (e x))) atTop
      (𝓝 (plateauScaleClip B (G (e x)))) :=
    ((contDiff_plateauScaleClip B).continuous.continuousAt
      (x := G (e x))).tendsto.comp hx
  rw [hfixed] at hlim
  exact hlim

/-- For step 3 of the proof of Proposition 8.1 (Section 8.10), each sign sheet has smooth ambient
radian probes for the localized transport expression, with a common integrable majorant. The probes
vanish throughout the lower radial region. -/
theorem exists_plateau_scale_face_dominated_radian_probes
    {outer a δ c : ℝ} {μ : Measure ↥(Carrier outer)} [IsFiniteMeasure μ]
    {k mom : Ray → ℝ} {Ω : ℝ × ℝ} {ψ : ResolvedRayPhase Space → ℝ}
    {C : Set (Lift × ℝ)} {u f : Lift → ℝ}
    (s : Bool) (hC : IsCompact C) (hf : ContDiff ℝ ∞ f)
    (hA : Continuous (fun z : Lift × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2)) :
    let e (x : ↥(Carrier outer)) := graphJoinScaleFaceEquiv
      (signLiftGraph (fun q : ResolvedRayPhase Space ↦ highCompactRadius q - 10 / 11)
        s (graphJoinCarrierChart x.val))
    let D : Set ↥(Carrier outer) := {x | a < x.val.2.2.2.2}
    let A := graphJoinScaleFaceField k mom Ω δ c ψ
    let F (x : Lift) := fderiv ℝ f x (A x (u x)).1 + (A x (u x)).2 * f x
    AEMeasurable u ((μ.restrict D).map e) →
    (∀ᵐ x ∂(μ.restrict D).map e, u x ∈ controlInterval C x) →
    ∃ (q : ℕ → WeylTestAmbient → ℝ) (M : ↥(Carrier outer) → ℝ),
      (∀ j, ContDiff ℝ ∞ (q j)) ∧ Integrable M μ ∧
      (∀ j, ∀ᵐ x : ↥(Carrier outer) ∂μ, ‖q j x.val‖ ≤ M x) ∧
      (∀ j x, x.2.2.2.2 ≤ a → q j x = 0) ∧
      ∀ᵐ x : ↥(Carrier outer) ∂μ,
        Tendsto (fun j ↦ q j x.val) atTop (𝓝 (D.indicator (F ∘ e) x)) := by
  intro e D A F hu hcontrol
  let rad : WeylTestAmbient → ℝ := fun x ↦ x.2.2.2.2
  have hrad : ContDiff ℝ ∞ rad := contDiff_snd.snd.snd.snd
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    (hrad.continuous.measurable.comp measurable_subtypeVal)
  have hseparator : ContDiff ℝ ∞
      (fun q : ResolvedRayPhase Space ↦ highCompactRadius q - 10 / 11) :=
    (highCompactRadius (E := Space)).contDiff.sub contDiff_const
  have he : Measurable e :=
    (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hseparator s).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
  let Q : Lift × ℝ → ℝ := fun z ↦
    fderiv ℝ f z.1 (A z.1 z.2).1 + (A z.1 z.2).2 * f z.1
  have hQ : Continuous Q :=
    (((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply hA.fst).add
      (hA.snd.mul (hf.continuous.comp continuous_fst))
  have hFm : AEMeasurable F ((μ.restrict D).map e) :=
    hQ.measurable.comp_aemeasurable (measurable_id.aemeasurable.prodMk hu)
  obtain ⟨b, hb⟩ := (isCompact_controlIntervalGraph hC).bddAbove_image hQ.norm.continuousOn
  have hbound : ∀ᵐ x ∂(μ.restrict D).map e, ‖F x‖ ≤ max b 0 :=
    hcontrol.mono fun x hx ↦
      (hb ⟨(x, u x), hx, rfl⟩).trans (le_max_left _ _)
  have hcarrier : AEMeasurable (F ∘ e) (μ.restrict D) := hFm.comp_measurable he
  have hcarrierBound : ∀ᵐ x ∂μ.restrict D, ‖(F ∘ e) x‖ ≤ max b 0 :=
    ae_of_ae_map he.aemeasurable hbound
  obtain ⟨g, hg, hgb, hlim⟩ := exists_dominated_plateau_carrier_probes
    hcarrier (le_max_right b 0) hcarrierBound
  let q (j : ℕ) (x : WeylTestAmbient) := plateauRadianCutoff a j (rad x) * g j x
  refine ⟨q, fun _ ↦ max b 0 + 1,
    fun j ↦ (contDiff_plateauRadianCutoff hrad a j).mul (hg j),
    integrable_const _, fun j ↦ .of_forall fun x ↦ ?_, ?_, ?_⟩
  · change ‖plateauRadianCutoff a j (rad x.val) * g j x.val‖ ≤ max b 0 + 1
    rw [norm_mul, plateauRadianCutoff, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.smoothTransition.le_one _)).trans (hgb j x.val)
  · intro j x hx
    change Real.smoothTransition ((j : ℝ) * (rad x - a)) * g j x = 0
    rw [Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hx)), zero_mul]
  · filter_upwards [(ae_restrict_iff' hD).mp hlim] with x hx
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]
      have hr : 0 < rad x.val - a := sub_pos.mpr hxD
      obtain ⟨N, hN⟩ := exists_nat_ge (1 / (rad x.val - a))
      apply (hx hxD).congr'
      filter_upwards [eventually_ge_atTop N] with j hj
      change g j x.val = Real.smoothTransition ((j : ℝ) * (rad x.val - a)) * g j x.val
      rw [Real.smoothTransition.one_of_one_le
        ((div_le_iff₀ hr).mp (hN.trans (Nat.cast_le.mpr hj))), one_mul]
    · rw [indicator_of_notMem hxD]
      have hr : rad x.val ≤ a := le_of_not_gt (fun h ↦ hxD h)
      apply tendsto_const_nhds.congr'
      exact .of_forall fun j ↦ by
        change (0 : ℝ) = Real.smoothTransition ((j : ℝ) * (rad x.val - a)) * g j x.val
        rw [Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hr)), zero_mul]

/-- For step 3 of the proof of Proposition 8.1 (Section 8.10), a single smooth cutoff localizes the
signed balance at a common radial support gap. On the support of each measure its transport
derivative vanishes almost everywhere. -/
theorem plateau_scale_face_signed_balance_restrict_of_gap
    {p m : Measure Lift} {a g : ℝ} (hg : 0 < g)
    {vP vM : Lift → Lift} {cP cM : Lift → ℝ}
    (hP : ∀ᵐ x ∂p, x 7 < a ∨ a + g < x 7)
    (hM : ∀ᵐ x ∂m, x 7 < a ∨ a + g < x 7)
    (hbalance : ∀ F : Lift → ℝ, ContDiff ℝ ∞ F →
      (∀ x, x 7 ≤ a → F x = 0) →
      (∫ x, fderiv ℝ F x (vP x) + cP x * F x ∂p) +
        (∫ x, fderiv ℝ F x (vM x) + cM x * F x ∂m) = 0)
    {f : Lift → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x in {x : Lift | a < x 7}, fderiv ℝ f x (vP x) + cP x * f x ∂p) +
      (∫ x in {x : Lift | a < x 7}, fderiv ℝ f x (vM x) + cM x * f x ∂m) = 0 := by
  let D : Set Lift := {x | a < x 7}
  let χ (x : Lift) : ℝ := Real.smoothTransition ((x 7 - a) / g)
  have hcoord : ContDiff ℝ ∞ (fun x : Lift ↦ x 7) :=
    contDiff_apply ℝ (fun _ : Fin 12 ↦ ℝ) (7 : Fin 12)
  have hD : MeasurableSet D := measurableSet_lt measurable_const hcoord.continuous.measurable
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hcoord.sub contDiff_const).div_const g)
  have hlo (x : Lift) (hx : x 7 ≤ a) : χ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hg.le)
  have hhi (x : Lift) (hx : a + g < x 7) : χ x = 1 :=
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hg).mpr (by linarith only [hx]))
  have hread (μ : Measure Lift) (v : Lift → Lift) (c : Lift → ℝ)
      (hgap : ∀ᵐ x ∂μ, x 7 < a ∨ a + g < x 7) :
      (∫ x in D, fderiv ℝ f x (v x) + c x * f x ∂μ) =
        ∫ x, fderiv ℝ (χ * f) x (v x) + c x * (χ * f) x ∂μ := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hgap] with x hx
    have hproduct :
        χ x * (fderiv ℝ f x (v x) + c x * f x) + f x * fderiv ℝ χ x (v x) =
          fderiv ℝ (χ * f) x (v x) + c x * (χ * f) x := by
      simpa only [Pi.mul_apply] using
        (graph_join_smooth_localization_pointwise (v := v) (c := c) hf hχ x)
    rw [← hproduct]
    rcases hx with hx | hx
    · have he : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt hcoord.continuous continuous_const).mem_nhds hx]
          with y hy
        exact hlo y hy.le
      have hd : fderiv ℝ χ x = 0 :=
        he.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
      have hxD : x ∉ D := fun h ↦ hx.not_gt h
      rw [indicator_of_notMem hxD, hlo x hx.le, hd]
      simp
    · have he : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const hcoord.continuous).mem_nhds hx]
          with y hy
        exact hhi y hy
      have hd : fderiv ℝ χ x = 0 :=
        he.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))
      have hxD : x ∈ D := (lt_add_of_pos_right a hg).trans hx
      rw [indicator_of_mem hxD, hhi x hx, hd]
      simp
  rw [hread p vP cP hP, hread m vM cM hM]
  exact hbalance (χ * f) (hχ.mul hf) (fun x hx ↦ by
    simp only [Pi.mul_apply, hlo x hx, zero_mul])

end NLW
