module

public import NLW.Acoustic.GraphJoinPlateauTubesActual
public import NLW.Acoustic.PlateauPhysicalScaleTransport
public import NLW.Scalar.HighSignedIntegratedCurrent
import Mathlib.Tactic.Ring

/-! # Localized signed currents on the positive plateau face

The time cutoff produces an explicit edge row in the differentiated signed
pairing. The compactified upper edge has vanishing radial cutoff flux.
The Cartesian part of the patched frozen-ray cosine supplies the two
one-sided bounds at center crossings.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- As in Lemma 8.9, a time cutoff on the signed two-row evolution gives the slab balance with its
edge current. The dispersion terms are commutators and the forcing terms are tested against the
original state. -/
theorem integral_plateau_scale_signed_current_with_time_cutoff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : ℝ} {A D L K : ℝ → E →L[ℂ] E}
    {r c cutoff : ℝ → ℝ} {z₁ z₂ F₁ F₂ : ℝ → E}
    (hab : a ≤ b) (hcutoff : ContDiff ℝ 1 cutoff)
    (hcutoffa : cutoff a = 0) (hcutoffb : cutoff b = 0)
    (hA : ContDiff ℝ 1 A) (h₁ : ContDiff ℝ 1 z₁) (h₂ : ContDiff ℝ 1 z₂)
    (hSymA : ∀ t, ((A t) : E →ₗ[ℂ] E).IsSymmetric)
    (hSymL : ∀ t, ((L t) : E →ₗ[ℂ] E).IsSymmetric)
    (hSymK : ∀ t, ((K t) : E →ₗ[ℂ] E).IsSymmetric)
    (hD : ∀ t x y, ⟪D t x, y⟫_ℂ = -⟪x, D t y⟫_ℂ)
    (hz₁ : ∀ t ∈ Icc a b,
      HasDerivAt z₁ (D t (z₁ t) + L t (z₂ t) + (r t : ℂ) • z₁ t + F₁ t) t)
    (hz₂ : ∀ t ∈ Icc a b,
      HasDerivAt z₂ (D t (z₂ t) - K t (z₁ t) + ((-2 * c t : ℝ) : ℂ) • z₂ t + F₂ t) t) :
    let current (t : ℝ) := (⟪z₁ t, A t (z₂ t)⟫_ℂ).im
    let rate (t : ℝ) :=
      (⟪z₁ t, deriv A t (z₂ t) + A t (D t (z₂ t)) - D t (A t (z₂ t))⟫_ℂ).im +
        (r t - 2 * c t) * current t +
        (⟪z₁ t, K t (A t (z₁ t)) - A t (K t (z₁ t))⟫_ℂ).im / 2 +
        (⟪z₂ t, L t (A t (z₂ t)) - A t (L t (z₂ t))⟫_ℂ).im / 2 +
        (⟪F₁ t, A t (z₂ t)⟫_ℂ).im + (⟪z₁ t, A t (F₂ t)⟫_ℂ).im
    (∫ t in a..b, deriv cutoff t * current t + cutoff t * rate t) = 0 := by
  intro current rate
  let restrict :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap
  have hAr : ContDiff ℝ 1 (fun t ↦ (A t).restrictScalars ℝ) :=
    restrict.contDiff.comp hA
  have hcurrent : ContDiff ℝ 1 current :=
    Complex.imCLM.contDiff.comp (h₁.inner ℂ (hAr.clm_apply h₂))
  let e (t : ℝ) := cutoff t * current t
  have he : ContDiff ℝ 1 e := hcutoff.mul hcurrent
  have hrate (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt current (rate t) t :=
    hasDerivAt_high_signed_current_of_rows
      (hA.differentiable one_ne_zero t).hasDerivAt
      (hSymA t) (hSymL t) (hSymK t) (hD t) (hz₁ t ht) (hz₂ t ht)
  calc
    _ = ∫ t in a..b, deriv e t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (((hcutoff.differentiable one_ne_zero t).hasDerivAt).mul
        (hrate t ht)).deriv.symm
    _ = e b - e a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (he.differentiable one_ne_zero t).hasDerivAt)
      ((he.continuous_deriv le_rfl).intervalIntegrable a b)
    _ = 0 := by simp [e, hcutoffa, hcutoffb]

local notation "Lift" => (Fin 12 → ℝ)

/-- For step 3 of the proof of Proposition 8.1 (Section 8.10), the compactified upper edge has
vanishing cutoff flux for the lifted field. The bound follows from the factor `1 - x 7` in the
radial velocity. -/
theorem tendsto_plateau_scale_upper_cutoff_flux
    {μ : Measure Lift} {k m : TorusRayPhase Space → ℝ}
    {Ω : ℝ × ℝ} {δ c : ℝ} {ψ : ResolvedRayPhase Space → ℝ}
    {u f : Lift → ℝ}
    (hr : ∀ᵐ x ∂μ, x 7 ∈ Icc (0 : ℝ) 1)
    (hw : AEMeasurable
      (fun x ↦ f x * (graphJoinScaleFaceField k m Ω δ c ψ x (u x)).1 7) μ)
    (hg : Integrable (fun x ↦
      let q := (graphJoinScaleFaceEquiv.symm x).1
      f x * ψ q * (δ + resolvedRayError k m Ω q) * u x) μ) :
    let flux (j : ℕ) (x : Lift) :=
      ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * (1 - x 7) - 1)) *
        (f x * (graphJoinScaleFaceField k m Ω δ c ψ x (u x)).1 7)
    (∀ j, Integrable (flux j) μ) ∧
      Tendsto (fun j ↦ ∫ x, flux j x ∂μ) atTop (𝓝 0) := by
  intro flux
  let q (x : Lift) := (graphJoinScaleFaceEquiv.symm x).1
  let G (x : Lift) := f x * ψ (q x) * (δ + resolvedRayError k m Ω (q x)) * u x
  let w (x : Lift) := f x * (graphJoinScaleFaceField k m Ω δ c ψ x (u x)).1 7
  have hρ : Measurable (fun x : Lift ↦ 1 - x 7) :=
    measurable_const.sub (measurable_pi_apply 7)
  have hbound : ∀ᵐ x ∂μ, 0 < 1 - x 7 →
      ‖w x‖ ≤ (1 - x 7 - 0) * ‖G x‖ := by
    filter_upwards [hr] with x hx
    intro _
    have hread : highCompactRadius (q x) = x 7 := by
      simpa only [q, ContinuousLinearEquiv.apply_symm_apply] using
        (graphJoinScaleFaceEquiv_apply_seven (graphJoinScaleFaceEquiv.symm x)).symm
    have heq : w x = ((1 - x 7) * x 7) * G x := by
      unfold w
      rw [graphJoinScaleFaceField_radius]
      change f x * (ψ (q x) * (highCompactRadius (q x) *
        (1 - highCompactRadius (q x)) * (δ + resolvedRayError k m Ω (q x)) * u x)) = _
      rw [hread]
      dsimp only [G]
      ring
    rw [heq, norm_mul, Real.norm_of_nonneg
      (mul_nonneg (sub_nonneg.mpr hx.2) hx.1), sub_zero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) hx.2) (norm_nonneg _)
  simpa only [flux, w, sub_zero] using
    (plateau_scale_cutoff_flux_tendsto_zero (a := 0) (G := G) hρ hw hg hbound)

/-- The frozen center-crossing estimate of Lemma 7.6 survives gluing the Cartesian cosine to an
outer cosine at any positive inner patch radius. -/
theorem graph_frozen_base_patched_cosine_axis_jumps
    {F : ℝ × (TorusPhase × Space) → ℝ} {base : (ℝ × ℝ) × Space → ℝ}
    {rate Ω : ℝ × ℝ} {δ η R a b : ℝ} {χ : Space → ℝ}
    (hF : ContDiff ℝ ((2 : ℕ∞ω) + 1) F) (hχ : ContDiff ℝ 2 χ)
    (hR : 0 < R) (hη : 0 < η) (hχ₀ : χ 0 = 1) (ha : 0 < a) (hab : a < b)
    (hLift : ∀ p ∈ torusPhaseSet, ∃ θ, ∀ z : ℝ × Space,
      F (0, graphSignedTorusOrbit Ω p z.1, z.2) = graphTrialBallSlowSlice rate θ base z)
    (hgeom : ∀ θ x, x ∈ ball (0 : Space) R →
      (let g := gradient (fun y ↦ base (θ, y)) x
       ‖g‖ + η ≤ 1 - ⟪g, x⟫_ℝ) ∧
      1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ base) (0, x)) :
    let B₀ := fun p : TorusPhase × Space ↦
      graphHighJetMetric (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let B₁ := fun p : TorusPhase × Space ↦
      graphHighJetDrift (η ^ 2) χ (graphHighPhaseJet F δ Ω (0, p)) p.2
    let Z := torusRayVelocity (graphHamiltonianK B₀) (graphHamiltonianM B₁) Ω δ
    ∃ n₀ > (0 : ℝ), ∀ (y : ℝ → TorusRayPhase Space) (v : ℝ → ℝ)
      (outerCosine : TorusRayPhase Space → ℝ),
      (∀ t, (y t).1 ∈ torusPhaseSet ∧ (y t).2.2 ≠ 0) →
      (∀ l r, AbsolutelyContinuousOnInterval y l r) →
      (∀ᵐ t ∂volume, |v t| ≤ 1 ∧ HasDerivAt y (Z (y t) (v t)) t) →
      let n := graphBandPatch a b graphBandCartesianCosine outerCosine ∘ y
      IsClosed {t | (y t).2.1 = 0} ∧
      ∀ z, (y z).2.1 = 0 →
        (∃ l < z, ∀ t ∈ Ioo l z, n t ≤ -n₀) ∧
        (∃ r > z, ∀ t ∈ Ioo z r, n₀ ≤ n t) := by
  intro B₀ B₁ Z
  obtain ⟨_, _, n₀, hn₀, hjumps⟩ :=
    graph_frozen_base_axis_jumps (δ := δ) hF hχ hR hη hχ₀ hLift hgeom
  refine ⟨n₀, hn₀, ?_⟩
  intro y v outerCosine hy hyac hd n
  obtain ⟨hclosed, hjump⟩ :=
    hjumps y v (graphBandCartesianCosine ∘ y) hy hyac hd (fun _ _ _ ↦ rfl)
  refine ⟨hclosed, ?_⟩
  intro z hz
  obtain ⟨⟨l, hl, hleft⟩, ⟨r, hr, hright⟩⟩ := hjump z hz
  have h₁ : z - 1 < z := sub_lt_self _ zero_lt_one
  have h₂ : z < z + 1 := lt_add_of_pos_right _ zero_lt_one
  have hyc := (hyac (z - 1) (z + 1)).continuousOn
  rw [uIcc_of_le (h₁.trans h₂).le] at hyc
  have hc : ContinuousAt y z := hyc.continuousAt (Icc_mem_nhds h₁ h₂)
  have hnear : {t | ‖(y t).2.1‖ < a} ∈ 𝓝 z :=
    hc.snd.fst.norm.eventually (Iio_mem_nhds (by simpa only [hz, norm_zero] using ha))
  obtain ⟨l', r', hz', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  refine ⟨⟨max l l', max_lt hl hz'.1, ?_⟩, ⟨min r r', lt_min hr hz'.2, ?_⟩⟩
  · intro t ht
    have hsmall : ‖(y t).2.1‖ < a :=
      hsub ⟨(le_max_right l l').trans_lt ht.1, ht.2.trans hz'.2⟩
    change graphBandPatch a b graphBandCartesianCosine outerCosine (y t) ≤ -n₀
    rw [graph_band_patch_eq_inner hab hsmall.le]
    exact hleft t ⟨(le_max_left l l').trans_lt ht.1, ht.2⟩
  · intro t ht
    have hsmall : ‖(y t).2.1‖ < a :=
      hsub ⟨hz'.1.trans ht.1, ht.2.trans_le (min_le_right r r')⟩
    change n₀ ≤ graphBandPatch a b graphBandCartesianCosine outerCosine (y t)
    rw [graph_band_patch_eq_inner hab hsmall.le]
    exact hright t ⟨ht.1, ht.2.trans_le (min_le_left r r')⟩

end NLW
