module

public import NLW.Scalar.BoxWeak

import NLW.Scalar.BoxCommute
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Algebra

/-! # Product rules for weak coordinate derivatives

Compact localization allows multiplication by a coefficient smooth on the domain.
For two continuous factors with continuous weak derivatives, mollification gives
the Leibniz rule in the specified coordinate.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

local notation "Coordinates" => Fin 4 → ℝ

variable {Ω K : Set Coordinates} {i : Fin 4}
variable {a u v u' v' : Coordinates → ℝ}

private theorem exists_box_cutoff_near_compact (hΩ : IsOpen Ω) (hK : IsCompact K)
    (hsub : K ⊆ Ω) :
    ∃ (V : Set Coordinates) (χ : Coordinates → ℝ), IsOpen V ∧ K ⊆ V ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      EqOn χ (fun _ ↦ 1) V := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hsub
  obtain ⟨W, hW, hVW, hWΩ, hWc⟩ := exists_open_between_and_isCompact_closure hVc hΩ hVΩ
  obtain ⟨χ, hχ, _, hs, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) hW isClosed_closure hVW
  have he : tsupport χ = closure W := congrArg closure hs
  exact ⟨V, χ, hV, hKV, hχ, (show IsCompact (tsupport χ) from he ▸ hWc), he ▸ hWΩ,
    fun x hx ↦ (hOne x).mp (subset_closure hx)⟩

private theorem cutoff_continuous (hΩ : IsOpen Ω) (ha : Continuous a)
    (hs : tsupport a ⊆ Ω) (hu : ContinuousOn u Ω) :
    Continuous (fun x ↦ a x * u x) :=
  (ha.continuousOn.mul hu).continuous_of_tsupport_subset hΩ (tsupport_mul_subset_left.trans hs)

private theorem cutoff_smooth (hΩ : IsOpen Ω) (hχ : ContDiff ℝ ∞ u)
    (hs : tsupport u ⊆ Ω) (ha : ContDiffOn ℝ ∞ a Ω) :
    ContDiff ℝ ∞ (fun x ↦ u x * a x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · exact hχ.contDiffAt.mul (ha.contDiffAt (hΩ.mem_nhds hx))
  · have he : (fun y ↦ u y * a y) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [isClosed_tsupport u |>.isOpen_compl.mem_nhds (fun hy ↦ hx (hs hy))]
        with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem locallyIntegrableOn_of_open_agreement {f : Coordinates → ℝ}
    (h : ∀ x ∈ Ω, ∃ (V : Set Coordinates) (g : Coordinates → ℝ),
      IsOpen V ∧ x ∈ V ∧ EqOn f g V ∧ LocallyIntegrableOn g Ω volume) :
    LocallyIntegrableOn f Ω volume := by
  intro x hx
  obtain ⟨V, g, hV, hxV, he, hg⟩ := h x hx
  obtain ⟨s, hs, hi⟩ := hg x hx
  refine ⟨s ∩ V, inter_mem hs (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)), ?_⟩
  exact (hi.mono_set inter_subset_left).congr <|
    ae_restrict_of_ae_restrict_of_subset inter_subset_right
      ((ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun _ hy ↦ (he hy).symm))

private theorem integral_mul_congr_of_eqOn {f g φ : Coordinates → ℝ}
    (he : EqOn f g (tsupport φ)) :
    (∫ x, f x * φ x) = ∫ x, g x * φ x := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  · rw [he hx]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

/-- The weak Leibniz rule with a coefficient smooth on the open domain.
The factor and its weak derivative may be merely locally integrable. -/
theorem HasWeakPartialOn.mul_smooth_on (h : HasWeakPartialOn Ω i u v)
    (hΩ : IsOpen Ω) (ha : ContDiffOn ℝ ∞ a Ω) :
    HasWeakPartialOn Ω i (fun x ↦ a x * u x)
      (fun x ↦ a x * v x + boxPartial i a x * u x) := by
  have hlocal (K : Set Coordinates) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ (V : Set Coordinates) (b : Coordinates → ℝ),
        IsOpen V ∧ K ⊆ V ∧ ContDiff ℝ ∞ b ∧ EqOn a b V ∧
        EqOn (boxPartial i a) (boxPartial i b) V := by
    obtain ⟨V, χ, hV, hKV, hχ, _, hs, hOne⟩ := exists_box_cutoff_near_compact hΩ hK hKΩ
    refine ⟨V, fun x ↦ χ x * a x, hV, hKV, cutoff_smooth hΩ hχ hs ha, ?_, ?_⟩
    · intro x hx
      simp only [hOne hx, one_mul]
    · intro x hx
      have he : a =ᶠ[𝓝 x] (fun y ↦ χ y * a y) := by
        filter_upwards [hV.mem_nhds hx] with y hy
        simp only [hOne hy, one_mul]
      simp only [boxPartial, he.fderiv_eq (𝕜 := ℝ)]
  have hpoint (x : Coordinates) (hx : x ∈ Ω) :=
    hlocal {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  refine ⟨locallyIntegrableOn_of_open_agreement ?_, locallyIntegrableOn_of_open_agreement ?_, ?_⟩
  · intro x hx
    obtain ⟨V, b, hV, hxV, hb, hab, _⟩ := hpoint x hx
    exact ⟨V, _, hV, hxV (mem_singleton x),
      fun y hy ↦ congrArg (· * u y) (hab hy),
      (h.mul_smooth hb).locallyIntegrableOn⟩
  · intro x hx
    obtain ⟨V, b, hV, hxV, hb, hab, hdab⟩ := hpoint x hx
    exact ⟨V, _, hV, hxV (mem_singleton x),
      fun y hy ↦ congrArg₂ (fun c d ↦ c * v y + d * u y) (hab hy) (hdab hy),
      (h.mul_smooth hb).locallyIntegrableOn_partial⟩
  · intro φ hd hc hs
    obtain ⟨V, b, _, hφV, hb, hab, hdab⟩ := hlocal (tsupport φ) hc hs
    rw [integral_mul_congr_of_eqOn (φ := boxPartial i φ)
      (fun x hx ↦ by rw [hab (hφV (tsupport_boxPartial_subset i φ hx))]),
      integral_mul_congr_of_eqOn (φ := φ) (fun x hx ↦ by rw [hab (hφV hx), hdab (hφV hx)])]
    exact (h.mul_smooth hb).test hd hc hs

private theorem test_integral_tendsto {F : ℕ → Coordinates → ℝ} {f ψ : Coordinates → ℝ}
    (hlim : TendstoLocallyUniformly F f atTop) (hF : ∀ j, Continuous (F j))
    (hf : Continuous f) (hψ : HasCompactSupport ψ)
    (hFψ : ∀ j, EqOn (F j) 0 (tsupport ψ)ᶜ) (hfψ : EqOn f 0 (tsupport ψ)ᶜ) :
    Tendsto (fun j ↦ ∫ x, F j x) atTop (𝓝 (∫ x, f x)) := by
  have hrestrict {g : Coordinates → ℝ} (hg : EqOn g 0 (tsupport ψ)ᶜ) :
      (∫ x in tsupport ψ, g x) = ∫ x, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  simp only [← hrestrict (hFψ _), ← hrestrict hfψ]
  have : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hψ.measure_lt_top⟩
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim (tsupport ψ) hψ
  obtain ⟨C, hC⟩ := (hψ.image hf).isBounded.exists_norm_le
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun j ↦ (hF j).aestronglyMeasurable
  · refine ⟨C + 1, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with j hj
    filter_upwards [self_mem_ae_restrict (isClosed_tsupport ψ).measurableSet] with x hx
    calc
      ‖F j x‖ ≤ ‖F j x - f x‖ + ‖f x‖ := norm_le_norm_sub_add _ _
      _ ≤ C + 1 := by
        rw [add_comm C 1]
        exact add_le_add (by simpa only [← dist_eq_norm, dist_comm] using (hj x hx).le)
          (hC _ (mem_image_of_mem f hx))
  · filter_upwards [self_mem_ae_restrict (isClosed_tsupport ψ).measurableSet] with x hx
    exact hu.tendsto_at hx

private theorem integral_mul_tendsto {F : ℕ → Coordinates → ℝ} {f ψ : Coordinates → ℝ}
    (hlim : TendstoLocallyUniformly F f atTop) (hF : ∀ j, Continuous (F j))
    (hf : Continuous f) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun j ↦ ∫ x, F j x * ψ x) atTop (𝓝 (∫ x, f x * ψ x)) := by
  have hconst : TendstoLocallyUniformly (fun _ : ℕ ↦ ψ) ψ atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K _
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun _ x _ ↦ by simpa only [dist_self] using hε
  exact test_integral_tendsto (hlim.mul₀ hconst hf hψ) (fun j ↦ (hF j).mul hψ)
    (hf.mul hψ) hc
    (fun j x hx ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))
    (fun x hx ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))

private theorem test_smooth (hu : ContDiff ℝ ∞ u) {φ : Coordinates → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, u x * boxPartial i φ x) = -∫ x, boxPartial i u x * φ x := by
  have hi {f g : Coordinates → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hgc : HasCompactSupport g) : Integrable (fun x ↦ f x * g x) :=
    (hf.mul hg).integrable_of_hasCompactSupport
      (hgc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single i 1)
    (hi (continuous_boxPartial hu i) hφ.continuous hc)
    (hi hu.continuous (continuous_boxPartial hφ i) (hasCompactSupport_boxPartial hc i))
    (hi hu.continuous hφ.continuous hc)
    (fun x _ ↦ hu.differentiable (by simp) x)
    (fun x _ ↦ hφ.differentiable (by simp) x)

private theorem test_mul_of_global (hu : HasWeakPartialOn univ i u u')
    (hv : HasWeakPartialOn univ i v v') (huc : Continuous u) (hvc : Continuous v)
    (huc' : Continuous u') (hvc' : Continuous v') {φ : Coordinates → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, (u x * v x) * boxPartial i φ x) =
      -∫ x, (u' x * v x + u x * v' x) * φ x := by
  obtain ⟨ρ, hρ, _, hlim⟩ := exists_box_mollifier_approximation
  let U (j : ℕ) := ρ j ⋆ u
  let V (j : ℕ) := ρ j ⋆ v
  let U' (j : ℕ) := ρ j ⋆ u'
  let V' (j : ℕ) := ρ j ⋆ v'
  have hs {f : Coordinates → ℝ} (hf : Continuous f) (j : ℕ) :
      ContDiff ℝ ∞ (ρ j ⋆ f) :=
    contDiff_box_convolution (hρ j).1 (hρ j).2.1 hf.locallyIntegrable
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := hs huc j
  have hV (j : ℕ) : ContDiff ℝ ∞ (V j) := hs hvc j
  have hU' (j : ℕ) : boxPartial i (U j) = U' j :=
    hu.boxPartial_convolution (hρ j).1 (hρ j).2.1
  have hV' (j : ℕ) : boxPartial i (V j) = V' j :=
    hv.boxPartial_convolution (hρ j).1 (hρ j).2.1
  have hprod (j : ℕ) (x : Coordinates) :
      boxPartial i (fun y ↦ U j y * V j y) x = U' j x * V j x + U j x * V' j x := by
    change boxPartial i (U j * V j) x = _
    rw [← hU', ← hV', boxPartial, fderiv_mul ((hU j).differentiable (by simp) x)
      ((hV j).differentiable (by simp) x)]
    show U j x * boxPartial i (V j) x + V j x * boxPartial i (U j) x = _
    rw [mul_comm (V j x), add_comm]
  have hleft := integral_mul_tendsto ((hlim u huc).mul₀ (hlim v hvc) huc hvc)
    (fun j ↦ ((hU j).mul (hV j)).continuous) (huc.mul hvc)
    (continuous_boxPartial hd i) (hasCompactSupport_boxPartial hc i)
  have hright := integral_mul_tendsto
    (((hlim u' huc').mul₀ (hlim v hvc) huc' hvc).add
      ((hlim u huc).mul₀ (hlim v' hvc') huc hvc'))
    (fun j ↦ (((hs huc' j).mul (hV j)).add ((hU j).mul (hs hvc' j))).continuous)
    ((huc'.mul hvc).add (huc.mul hvc')) hd.continuous hc
  refine tendsto_nhds_unique hleft (hright.neg.congr fun j ↦ ?_)
  simpa only [Pi.mul_apply, Pi.add_apply, hprod] using
    (test_smooth ((hU j).mul (hV j)) hd hc (i := i)).symm

/-- The Leibniz rule for two continuous functions with continuous weak partials in
the same coordinate on an open domain. Only that coordinate is differentiated. -/
theorem HasWeakPartialOn.mul_continuous (hu : HasWeakPartialOn Ω i u u')
    (hv : HasWeakPartialOn Ω i v v') (hΩ : IsOpen Ω)
    (huc : ContinuousOn u Ω) (hvc : ContinuousOn v Ω)
    (huc' : ContinuousOn u' Ω) (hvc' : ContinuousOn v' Ω) :
    HasWeakPartialOn Ω i (fun x ↦ u x * v x)
      (fun x ↦ u' x * v x + u x * v' x) := by
  refine ⟨(huc.mul hvc).locallyIntegrableOn hΩ.measurableSet,
    ((huc'.mul hvc).add (huc.mul hvc')).locallyIntegrableOn hΩ.measurableSet, ?_⟩
  intro φ hd hc hsub
  obtain ⟨V, χ, hV, hφV, hχ, hχc, hχΩ, hOne⟩ := exists_box_cutoff_near_compact hΩ hc hsub
  have hz : EqOn (boxPartial i χ) 0 V := by
    intro x hx
    have he : χ =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
      Filter.Eventually.mono (hV.mem_nhds hx) fun _ hy ↦ hOne hy
    rw [boxPartial, Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he, fderiv_const_apply]
    rfl
  have hcont {f : Coordinates → ℝ} (hf : ContinuousOn f Ω) :
      Continuous (fun x ↦ χ x * f x) := cutoff_continuous hΩ hχ.continuous hχΩ hf
  have hdcont {f g : Coordinates → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
      Continuous (fun x ↦ χ x * g x + boxPartial i χ x * f x) :=
    (hcont hg).add (cutoff_continuous hΩ (continuous_boxPartial hχ i)
      ((tsupport_boxPartial_subset i χ).trans hχΩ) hf)
  have ht := test_mul_of_global (hu.cutoff hχ hχc hχΩ) (hv.cutoff hχ hχc hχΩ)
    (hcont huc) (hcont hvc) (hdcont huc huc') (hdcont hvc hvc') hd hc
  refine Eq.trans ?_ (ht.trans (congrArg Neg.neg ?_))
  · apply integral_mul_congr_of_eqOn
    intro x hx
    have hxV := hφV (tsupport_boxPartial_subset i φ hx)
    simp only [hOne hxV, one_mul]
  · apply integral_mul_congr_of_eqOn
    intro x hx
    have hxV := hφV hx
    simp only [hOne hxV, hz hxV, Pi.zero_apply, one_mul, zero_mul, add_zero]

end NLW
