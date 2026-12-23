module

public import NLW.Acoustic.AcousticTubeLimit

/-! # Gluing interior and outward jets on the time line

The continuation at the end of the proof of Theorem 3(ii). The interior solve supplies a jet on the
cylinder over the ball of radius `r₁`; the outward symmetric-hyperbolic continuation supplies a jet
on the cylinder over the annulus `r₀ < ‖y‖ < R`. When the two agree on the overlap, the glued jet
has weak derivatives on the whole cylinder over the ball of radius `R`, with the norm bounded by the
sum of the two norms.

The gluing of the integration-by-parts identities uses a radial cutoff equal
to one inside the overlap; no condition is imposed at any sphere.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (Ω[B])

/-- The open annulus `r₀ < ‖y‖ < R`, the spatial domain of the outward continuation in Theorem
3(ii). -/
def timeLineOutwardAnnulus (r₀ R : ℝ) : Set Space :=
  Metric.ball (0 : Space) R \ Metric.closedBall (0 : Space) r₀

theorem isOpen_timeLineOutwardAnnulus (r₀ R : ℝ) : IsOpen (timeLineOutwardAnnulus r₀ R) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

theorem mem_timeLineOutwardAnnulus {r₀ R : ℝ} {y : Space} :
    y ∈ timeLineOutwardAnnulus r₀ R ↔ r₀ < ‖y‖ ∧ ‖y‖ < R := by
  simp [timeLineOutwardAnnulus, and_comm]

theorem timeLineOutwardAnnulus_subset_ball (r₀ R : ℝ) :
    timeLineOutwardAnnulus r₀ R ⊆ Metric.ball (0 : Space) R :=
  sdiff_subset

section Restriction

/-- An `L²` entry on a cylinder is `L²` on every sub-cylinder. -/
theorem timeLineOutward_memLp_restrict {B' B : Set Space} (h : B' ⊆ B)
    (u : Lp ℝ 2 (μ[B])) : MemLp u 2 (μ[B']) :=
  (Lp.memLp u).mono_measure (Measure.restrict_mono_set _ (prod_mono Subset.rfl h))

/-- Spatial restriction of a jet to a sub-cylinder. -/
def timeLineOutwardRestrictJet {k : ℕ} {B' B : Set Space} (h : B' ⊆ B)
    (u : AcousticSegmentJet k univ B) : AcousticSegmentJet k univ B' :=
  WithLp.toLp 2 fun α ↦ MemLp.toLp (u α) (timeLineOutward_memLp_restrict h (u α))

theorem timeLineOutwardRestrictJet_apply_ae {k : ℕ} {B' B : Set Space} (h : B' ⊆ B)
    (u : AcousticSegmentJet k univ B) (α : AcousticMultiIndex k) :
    timeLineOutwardRestrictJet h u α =ᵐ[μ[B']] u α :=
  MemLp.coeFn_toLp (timeLineOutward_memLp_restrict h (u α))

/-- Spatial restriction is contractive in the square-sum jet norm. -/
theorem norm_timeLineOutwardRestrictJet_le {k : ℕ} {B' B : Set Space} (h : B' ⊆ B)
    (u : AcousticSegmentJet k univ B) : ‖timeLineOutwardRestrictJet h u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun α _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  change ‖(timeLineOutward_memLp_restrict h (u α)).toLp (u α)‖ ≤ ‖u α‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (u α))
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (prod_mono Subset.rfl h)))

private theorem timeLineOutward_integral_eq {T S : Set ST}
    (hTS : T ⊆ S) (hT : MeasurableSet T) {f g : ST → ℝ}
    (hfg : f =ᵐ[volume.restrict T] g) (hzero : ∀ z ∉ T, f z = 0) :
    (∫ z, f z ∂volume.restrict S) = ∫ z, g z ∂volume.restrict T := by
  have hind : f = T.indicator f := by
    funext z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hzero z hz]
  rw [hind, integral_indicator hT, Measure.restrict_restrict_of_subset hTS]
  exact integral_congr_ae hfg

private theorem spacetimeBasisPartial_eq_zero_of_notMem {Ω : Set ST} {φ : ST → ℝ}
    (hs : tsupport φ ⊆ Ω) (i : Fin 4) {z : ST} (hz : z ∉ Ω) :
    spacetimeBasisPartial i φ z = 0 := by
  have h0 : φ =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h ↦ hz (hs h))]
      with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  change fderiv ℝ φ z (spacetimeBasisDirection i) = 0
  rw [h0.fderiv_eq]
  simp

/-- Integration by parts against tests supported in a sub-cylinder only sees
the entries on that sub-cylinder. -/
theorem acousticSegmentIBP_congr_restrict {B' B : Set Space} (hB' : MeasurableSet B')
    (h : B' ⊆ B) {Ω : Set ST} (hΩ : Ω ⊆ Ω[B']) {i : Fin 4}
    {u v : Lp ℝ 2 (μ[B])} {u' v' : Lp ℝ 2 (μ[B'])}
    (hu : (u' : ST → ℝ) =ᵐ[μ[B']] u) (hv : (v' : ST → ℝ) =ᵐ[μ[B']] v) :
    AcousticSegmentIBP Ω i u v ↔ AcousticSegmentIBP Ω i u' v' := by
  have hT : MeasurableSet (Ω[B']) := MeasurableSet.univ.prod hB'
  have hTS : Ω[B'] ⊆ Ω[B] := prod_mono Subset.rfl h
  have key : ∀ φ : ST → ℝ, tsupport φ ⊆ Ω →
      ((∫ z, u z * spacetimeBasisPartial i φ z ∂μ[B]) =
        ∫ z, u' z * spacetimeBasisPartial i φ z ∂μ[B']) ∧
      ((∫ z, v z * φ z ∂μ[B]) = ∫ z, v' z * φ z ∂μ[B']) := by
    intro φ hs
    refine ⟨timeLineOutward_integral_eq hTS hT ?_ ?_, timeLineOutward_integral_eq hTS hT ?_ ?_⟩
    · filter_upwards [hu] with z hz
      rw [hz]
    · intro z hz
      rw [spacetimeBasisPartial_eq_zero_of_notMem (hs.trans hΩ) i hz, mul_zero]
    · filter_upwards [hv] with z hz
      rw [hz]
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun h' ↦ hz (hΩ (hs h'))), mul_zero]
  constructor
  · intro hIBP φ hφ hc hs
    rw [← (key φ hs).1, ← (key φ hs).2]
    exact hIBP φ hφ hc hs
  · intro hIBP φ hφ hc hs
    rw [(key φ hs).1, (key φ hs).2]
    exact hIBP φ hφ hc hs

/-- The interior integration-by-parts identities restrict to sub-cylinders. -/
theorem acousticSegmentIBP_timeLineOutwardRestrictJet {k : ℕ} {B' B : Set Space}
    (hB' : MeasurableSet B') (h : B' ⊆ B) (u : AcousticSegmentJet k univ B)
    {a b : AcousticMultiIndex k} {i : Fin 4} (hIBP : AcousticSegmentIBP (Ω[B]) i (u a) (u b)) :
    AcousticSegmentIBP (Ω[B']) i (timeLineOutwardRestrictJet h u a)
      (timeLineOutwardRestrictJet h u b) := by
  refine (acousticSegmentIBP_congr_restrict hB' h Subset.rfl
    (timeLineOutwardRestrictJet_apply_ae h u a) (timeLineOutwardRestrictJet_apply_ae h u b)).mp ?_
  intro φ hφ hc hs
  exact hIBP φ hφ hc (hs.trans (prod_mono Subset.rfl h))

end Restriction

section Glue

private theorem integrable_lp_mul_test {μ : Measure ST} [IsLocallyFiniteMeasure μ]
    (u : Lp ℝ 2 μ) {f : ST → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun z ↦ u z * f z) μ := by
  have hf₂ : MemLp f 2 μ := hf.memLp_of_hasCompactSupport hc
  refine (L2.integrable_inner (𝕜 := ℝ) (hf₂.toLp _) u).congr ?_
  filter_upwards [MemLp.coeFn_toLp hf₂] with z hz
  simp only [RCLike.inner_apply, conj_trivial, hz]

private theorem continuous_spacetimeBasisPartial {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin 4) :
    Continuous (spacetimeBasisPartial i φ) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem hasCompactSupport_spacetimeBasisPartial {φ : ST → ℝ}
    (hc : HasCompactSupport φ) (i : Fin 4) : HasCompactSupport (spacetimeBasisPartial i φ) :=
  hc.fderiv_apply ℝ (spacetimeBasisDirection i)

/-- Locality of weak derivatives: an integration-by-parts identity on the
cylinder over the ball of radius `r₁` and one on the cylinder over the
annulus `r₀ < ‖y‖ < R` give the identity on the cylinder over the ball of
radius `R`. A radial cutoff splits each test. -/
theorem acousticSegmentIBP_glue {r₀ r₁ R : ℝ} (h0 : 0 ≤ r₀) (h01 : r₀ < r₁)
    {I : Set ℝ} {B : Set Space} {i : Fin 4} {u v : Lp ℝ 2 (volume.restrict (I ×ˢ B))}
    (h₁ : AcousticSegmentIBP (Ω[Metric.ball (0 : Space) r₁]) i u v)
    (h₂ : AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i u v) :
    AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i u v := by
  intro φ hφ hc hs
  let bump : ContDiffBump (0 : Space) :=
    ⟨(r₀ + r₁) / 2, (r₀ + 3 * r₁) / 4, by linarith, by linarith⟩
  let χ : ST → ℝ := fun z ↦ bump z.2
  have hχ : ContDiff ℝ ∞ χ := bump.contDiff.comp contDiff_snd
  let φ₁ : ST → ℝ := fun z ↦ χ z * φ z
  let φ₂ : ST → ℝ := fun z ↦ (1 - χ z) * φ z
  have hφ₁ : ContDiff ℝ ∞ φ₁ := hχ.mul hφ
  have hφ₂ : ContDiff ℝ ∞ φ₂ := (contDiff_const.sub hχ).mul hφ
  have hc₁ : HasCompactSupport φ₁ := hc.mul_left
  have hc₂ : HasCompactSupport φ₂ := hc.mul_left
  have hs₁ : tsupport φ₁ ⊆ Ω[Metric.ball (0 : Space) r₁] := by
    have hcl : IsClosed {z : ST | ‖z.2‖ ≤ (r₀ + 3 * r₁) / 4} :=
      isClosed_le (continuous_norm.comp continuous_snd) continuous_const
    have hsup : tsupport φ₁ ⊆ {z : ST | ‖z.2‖ ≤ (r₀ + 3 * r₁) / 4} := by
      refine closure_minimal (fun z hz ↦ ?_) hcl
      have hχz : χ z ≠ 0 := left_ne_zero_of_mul hz
      have hmem : z.2 ∈ Function.support bump := hχz
      rw [bump.support_eq, mem_ball_zero_iff] at hmem
      exact hmem.le
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball_zero_iff]
    have := hsup hz
    simp only [mem_ofPred_eq] at this
    linarith
  have hs₂ : tsupport φ₂ ⊆ Ω[timeLineOutwardAnnulus r₀ R] := by
    have hcl : IsClosed {z : ST | (r₀ + r₁) / 2 ≤ ‖z.2‖} :=
      isClosed_le continuous_const (continuous_norm.comp continuous_snd)
    have hsup : tsupport φ₂ ⊆ {z : ST | (r₀ + r₁) / 2 ≤ ‖z.2‖} ∩ tsupport φ := by
      refine closure_minimal (fun z hz ↦ ⟨?_, subset_tsupport _ (right_ne_zero_of_mul hz)⟩)
        (hcl.inter (isClosed_tsupport φ))
      by_contra hlt
      simp only [mem_ofPred_eq, not_le] at hlt
      have h1 : χ z = 1 := bump.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]; exact hlt.le)
      exact hz (by simp only [φ₂, h1, sub_self, zero_mul])
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hsup hz
    refine ⟨mem_univ _, mem_timeLineOutwardAnnulus.mpr ⟨?_, ?_⟩⟩
    · simp only [mem_ofPred_eq] at hz₁
      linarith
    · exact mem_ball_zero_iff.mp (hs hz₂).2
  have hsplit : φ = fun z ↦ φ₁ z + φ₂ z := by
    funext z
    simp only [φ₁, φ₂]
    ring
  have hderiv : spacetimeBasisPartial i φ =
      fun z ↦ spacetimeBasisPartial i φ₁ z + spacetimeBasisPartial i φ₂ z := by
    funext z
    change fderiv ℝ φ z (spacetimeBasisDirection i) =
      fderiv ℝ φ₁ z (spacetimeBasisDirection i) +
        fderiv ℝ φ₂ z (spacetimeBasisDirection i)
    rw [hsplit, fderiv_fun_add (hφ₁.differentiable (by simp) z)
      (hφ₂.differentiable (by simp) z)]
    rfl
  have hI₁ := integrable_lp_mul_test u (continuous_spacetimeBasisPartial hφ₁ i)
    (hasCompactSupport_spacetimeBasisPartial hc₁ i)
  have hI₂ := integrable_lp_mul_test u (continuous_spacetimeBasisPartial hφ₂ i)
    (hasCompactSupport_spacetimeBasisPartial hc₂ i)
  have hJ₁ := integrable_lp_mul_test v hφ₁.continuous hc₁
  have hJ₂ := integrable_lp_mul_test v hφ₂.continuous hc₂
  have hL : (∫ z, u z * spacetimeBasisPartial i φ z ∂volume.restrict (I ×ˢ B)) =
      (∫ z, u z * spacetimeBasisPartial i φ₁ z ∂volume.restrict (I ×ˢ B)) +
        ∫ z, u z * spacetimeBasisPartial i φ₂ z ∂volume.restrict (I ×ˢ B) := by
    rw [← integral_add hI₁ hI₂, hderiv]
    simp only [mul_add]
  have hR : (∫ z, v z * φ z ∂volume.restrict (I ×ˢ B)) =
      (∫ z, v z * φ₁ z ∂volume.restrict (I ×ˢ B)) +
        ∫ z, v z * φ₂ z ∂volume.restrict (I ×ˢ B) := by
    rw [← integral_add hJ₁ hJ₂]
    conv_lhs => rw [hsplit]
    simp only [mul_add]
  rw [hL, hR, h₁ φ₁ hφ₁ hc₁ hs₁, h₂ φ₂ hφ₂ hc₂ hs₂]
  ring

end Glue

section JetGlue

/-- Extension by zero from a sub-cylinder, cut off to a measurable set `S`
whose part inside the larger cylinder lies in the sub-cylinder. -/
def timeLineOutwardExtendLp {B' B : Set Space} {S : Set ST} (hS : MeasurableSet S)
    (hSB : S ∩ Ω[B] ⊆ Ω[B']) (u : Lp ℝ 2 (μ[B'])) : Lp ℝ 2 (μ[B]) :=
  MemLp.toLp (S.indicator u) (by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet, Measure.restrict_restrict hS]
    exact (Lp.memLp u).mono_measure (Measure.restrict_mono_set _ hSB))

theorem timeLineOutwardExtendLp_coeFn {B' B : Set Space} {S : Set ST} (hS : MeasurableSet S)
    (hSB : S ∩ Ω[B] ⊆ Ω[B']) (u : Lp ℝ 2 (μ[B'])) :
    timeLineOutwardExtendLp hS hSB u =ᵐ[μ[B]] S.indicator u :=
  MemLp.coeFn_toLp _

theorem norm_timeLineOutwardExtendLp_le {B' B : Set Space} {S : Set ST} (hS : MeasurableSet S)
    (hSB : S ∩ Ω[B] ⊆ Ω[B']) (u : Lp ℝ 2 (μ[B'])) :
    ‖timeLineOutwardExtendLp hS hSB u‖ ≤ ‖u‖ := by
  rw [timeLineOutwardExtendLp, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, Measure.restrict_restrict hS]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hSB))

/-- Extension by zero of a whole jet. -/
def timeLineOutwardExtendJet {k : ℕ} {B' B : Set Space} {S : Set ST} (hS : MeasurableSet S)
    (hSB : S ∩ Ω[B] ⊆ Ω[B']) (u : AcousticSegmentJet k univ B') :
    AcousticSegmentJet k univ B :=
  WithLp.toLp 2 fun α ↦ timeLineOutwardExtendLp hS hSB (u α)

theorem norm_timeLineOutwardExtendJet_le {k : ℕ} {B' B : Set Space} {S : Set ST}
    (hS : MeasurableSet S) (hSB : S ∩ Ω[B] ⊆ Ω[B']) (u : AcousticSegmentJet k univ B') :
    ‖timeLineOutwardExtendJet hS hSB u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun α _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
  exact norm_timeLineOutwardExtendLp_le hS hSB (u α)

/-- An almost-everywhere property on the cylinders over the ball of radius
`r₁` and over the annulus `r₀ < ‖y‖ < R` holds on the cylinder over the
ball of radius `R`. -/
theorem ae_timeLineOutward_glue {r₀ r₁ R : ℝ} (h01 : r₀ < r₁) {P : ST → Prop}
    (h₁ : ∀ᵐ z ∂μ[Metric.ball (0 : Space) r₁], P z)
    (h₂ : ∀ᵐ z ∂μ[timeLineOutwardAnnulus r₀ R], P z) :
    ∀ᵐ z ∂μ[Metric.ball (0 : Space) R], P z := by
  have hsub : Ω[Metric.ball (0 : Space) R] ⊆
      Ω[Metric.ball (0 : Space) r₁] ∪ Ω[timeLineOutwardAnnulus r₀ R] := by
    rintro z ⟨-, hz⟩
    by_cases h : ‖z.2‖ < r₁
    · exact Or.inl ⟨mem_univ _, mem_ball_zero_iff.mpr h⟩
    · refine Or.inr ⟨mem_univ _,
        mem_timeLineOutwardAnnulus.mpr ⟨?_, mem_ball_zero_iff.mp hz⟩⟩
      linarith [not_lt.mp h]
  refine ae_mono (Measure.restrict_mono_set _ hsub) ?_
  rw [ae_restrict_union_eq]
  exact Filter.eventually_sup.mpr ⟨h₁, h₂⟩

private theorem exists_glued_jet_aux {k : ℕ} {B₁ A B : Set Space}
    (hB₁m : MeasurableSet B₁) (hAm : MeasurableSet A) (hB₁B : B₁ ⊆ B) (hAB : A ⊆ B)
    (hsub₂ : (Ω[B₁])ᶜ ∩ Ω[B] ⊆ Ω[A])
    (hglue : ∀ (i : Fin 4) (u v : Lp ℝ 2 (μ[B])), AcousticSegmentIBP (Ω[B₁]) i u v →
      AcousticSegmentIBP (Ω[A]) i u v → AcousticSegmentIBP (Ω[B]) i u v)
    (U : AcousticSegmentJet k univ B₁) (W : AcousticSegmentJet k univ A)
    (hU : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[B₁]) i (U a) (U b))
    (hW : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[A]) i (W a) (W b))
    (hUW : ∀ a, ∀ᵐ z ∂μ[B₁ ∩ A], U a z = W a z) :
    ∃ G : AcousticSegmentJet k univ B,
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[B]) i (G a) (G b)) ∧
      (∀ a, (G a : ST → ℝ) =ᵐ[μ[B₁]] U a) ∧
      (∀ a, (G a : ST → ℝ) =ᵐ[μ[A]] W a) ∧
      ‖G‖ ≤ ‖U‖ + ‖W‖ := by
  have hS₁ : MeasurableSet (Ω[B₁]) := MeasurableSet.univ.prod hB₁m
  have hS₂ : MeasurableSet (Ω[B₁])ᶜ := hS₁.compl
  have hsub₁ : Ω[B₁] ∩ Ω[B] ⊆ Ω[B₁] := inter_subset_left
  let E₁ := timeLineOutwardExtendJet hS₁ hsub₁ U
  let E₂ := timeLineOutwardExtendJet hS₂ hsub₂ W
  let G : AcousticSegmentJet k univ B := E₁ + E₂
  have hG (a : AcousticMultiIndex k) : (G a : ST → ℝ) =ᵐ[μ[B]]
      fun z ↦ (Ω[B₁]).indicator (U a) z + (Ω[B₁])ᶜ.indicator (W a) z := by
    have h₁ := timeLineOutwardExtendLp_coeFn hS₁ hsub₁ (U a)
    have h₂ := timeLineOutwardExtendLp_coeFn hS₂ hsub₂ (W a)
    filter_upwards [Lp.coeFn_add (E₁ a) (E₂ a), h₁, h₂] with z hz hz₁ hz₂
    change (E₁ a + E₂ a : Lp ℝ 2 (μ[B])) z = _
    rw [hz]
    exact congrArg₂ (· + ·) hz₁ hz₂
  have hGU (a : AcousticMultiIndex k) : (G a : ST → ℝ) =ᵐ[μ[B₁]] U a := by
    have hle : μ[B₁] ≤ μ[B] := Measure.restrict_mono_set _ (prod_mono Subset.rfl hB₁B)
    filter_upwards [ae_mono hle (hG a), ae_restrict_mem hS₁] with z hz hmem
    rw [hz, indicator_of_mem hmem, indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero]
  have hGW (a : AcousticMultiIndex k) : (G a : ST → ℝ) =ᵐ[μ[A]] W a := by
    have hle : μ[A] ≤ μ[B] := Measure.restrict_mono_set _ (prod_mono Subset.rfl hAB)
    have hov : ∀ᵐ z ∂μ[A], z ∈ Ω[B₁] → U a z = W a z := by
      have h := hUW a
      rw [ae_restrict_iff' (MeasurableSet.univ.prod (hB₁m.inter hAm))] at h
      rw [ae_restrict_iff' (MeasurableSet.univ.prod hAm)]
      filter_upwards [h] with z hz hzA hzB
      exact hz ⟨mem_univ _, hzB.2, hzA.2⟩
    filter_upwards [ae_mono hle (hG a), hov] with z hz hzov
    rw [hz]
    by_cases hmem : z ∈ Ω[B₁]
    · rw [indicator_of_mem hmem, indicator_of_notMem (notMem_compl_iff.mpr hmem), add_zero,
        hzov hmem]
    · rw [indicator_of_notMem hmem, indicator_of_mem (mem_compl hmem), zero_add]
  refine ⟨G, fun a b i hab ↦ hglue i _ _ ?_ ?_, hGU, hGW, ?_⟩
  · exact (acousticSegmentIBP_congr_restrict hB₁m hB₁B Subset.rfl (hGU a).symm
      (hGU b).symm).mpr (hU a b i hab)
  · exact (acousticSegmentIBP_congr_restrict hAm hAB Subset.rfl (hGW a).symm
      (hGW b).symm).mpr (hW a b i hab)
  · exact (norm_add_le E₁ E₂).trans
      (add_le_add (norm_timeLineOutwardExtendJet_le hS₁ hsub₁ U)
        (norm_timeLineOutwardExtendJet_le hS₂ hsub₂ W))

/-- Theorem 3(ii), gluing at the end of the proof: an interior jet on the cylinder over the ball of
radius `r₁` and an outward jet on the cylinder over the annulus `r₀ < ‖y‖ < R`, both with all
interior weak derivative identities and agreeing on the overlap, define a jet on the cylinder over
the ball of radius `R` with all interior weak derivative identities, equal to each piece on its
domain, with norm at most the sum. -/
theorem exists_timeLineOutward_glued_jet {k : ℕ} {r₀ r₁ R : ℝ} (h0 : 0 ≤ r₀)
    (h01 : r₀ < r₁) (h1R : r₁ ≤ R)
    (U : AcousticSegmentJet k univ (Metric.ball (0 : Space) r₁))
    (W : AcousticSegmentJet k univ (timeLineOutwardAnnulus r₀ R))
    (hU : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[Metric.ball (0 : Space) r₁]) i (U a) (U b))
    (hW : ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
      AcousticSegmentIBP (Ω[timeLineOutwardAnnulus r₀ R]) i (W a) (W b))
    (hUW : ∀ a, ∀ᵐ z ∂μ[Metric.ball (0 : Space) r₁ ∩ timeLineOutwardAnnulus r₀ R],
      U a z = W a z) :
    ∃ G : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[Metric.ball (0 : Space) R]) i (G a) (G b)) ∧
      (∀ a, (G a : ST → ℝ) =ᵐ[μ[Metric.ball (0 : Space) r₁]] U a) ∧
      (∀ a, (G a : ST → ℝ) =ᵐ[μ[timeLineOutwardAnnulus r₀ R]] W a) ∧
      ‖G‖ ≤ ‖U‖ + ‖W‖ := by
  refine exists_glued_jet_aux Metric.isOpen_ball.measurableSet
    (isOpen_timeLineOutwardAnnulus r₀ R).measurableSet (Metric.ball_subset_ball h1R)
    (timeLineOutwardAnnulus_subset_ball r₀ R) ?_
    (fun i u v h₁ h₂ ↦ acousticSegmentIBP_glue h0 h01 h₁ h₂) U W hU hW hUW
  rintro z ⟨hz₁, -, hz⟩
  refine ⟨mem_univ _, mem_timeLineOutwardAnnulus.mpr ⟨?_, mem_ball_zero_iff.mp hz⟩⟩
  have : ¬ ‖z.2‖ < r₁ := fun h ↦ hz₁ ⟨mem_univ _, mem_ball_zero_iff.mpr h⟩
  linarith [not_lt.mp this]

end JetGlue

end NLW
