module

public import NLW.Scalar.LevelPhysicalTests
public import NLW.Scalar.WeightedJointOutput
public import NLW.Scalar.AdjointEnergy

import NLW.Scalar.AdjointCarrierCycles
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.BackwardWaveRange
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

/-! # Physical realization of the smooth weighted level inverse -/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "R[" a "]" => Lp ℝ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)

private theorem two_pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos

/-- The spatial change of variables used on real compact tests. -/
@[expose] def levelSpatialDilation : ST ≃L[ℝ] ST :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.smulOfNeZero ℝ Space (2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero)).toContinuousLinearEquiv

/-- The normalized dilation on real spatial tests, leaving time fixed. -/
@[expose] def levelTestDilation (w : ST → ℝ) (z : ST) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ 3) * w (levelSpatialDilation z)

/-- Dilation identifies physical tests with tests supported in the pulled-back domain. -/
def levelCompactTestDilation (D : Set ST) :
    weightedLevelCompactTests D ≃ₗ[ℝ]
      weightedLevelCompactTests (levelSpatialDilation ⁻¹' D) := by
  let e := levelSpatialDilation
  let k := Real.sqrt ((2 * Real.pi) ^ 3)
  have hk : k ≠ 0 := (Real.sqrt_pos.2 (pow_pos two_pi_pos 3)).ne'
  have hmap (e' : ST ≃L[ℝ] ST) (k' : ℝ) {D' : Set ST}
      (w : weightedLevelCompactTests D') :
      (fun z ↦ k' * (w : ST → ℝ) (e' z)) ∈ weightedLevelCompactTests (e' ⁻¹' D') := by
    have hs : tsupport ((w : ST → ℝ) ∘ e') ⊆ e' ⁻¹' tsupport (w : ST → ℝ) := by
      apply closure_minimal _ (isClosed_tsupport _ |>.preimage e'.continuous)
      exact fun _ hz ↦ subset_tsupport _ hz
    have ht : tsupport (fun z ↦ k' * (w : ST → ℝ) (e' z)) ⊆ tsupport ((w : ST → ℝ) ∘ e') :=
      tsupport_mul_subset_right
    exact ⟨contDiff_const.mul (w.property.1.comp e'.contDiff),
      ((w.property.2.1.comp_homeomorph e'.toHomeomorph).of_isClosed_subset
        (isClosed_tsupport _) ht), ht.trans (hs.trans (preimage_mono w.property.2.2))⟩
  have hinv (w : weightedLevelCompactTests (levelSpatialDilation ⁻¹' D)) :
      (fun z ↦ k⁻¹ * (w : ST → ℝ) (e.symm z)) ∈ weightedLevelCompactTests D := by
    have h := hmap e.symm k⁻¹ w
    rwa [show e.symm ⁻¹' (levelSpatialDilation ⁻¹' D) = D by
      ext z
      change e (e.symm z) ∈ D ↔ z ∈ D
      rw [e.apply_symm_apply]] at h
  refine
    { toFun := fun w ↦ ⟨fun z ↦ k * (w : ST → ℝ) (e z), hmap e k w⟩
      invFun := fun w ↦ ⟨fun z ↦ k⁻¹ * (w : ST → ℝ) (e.symm z), hinv w⟩
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro u v
    apply Subtype.ext
    funext z
    exact mul_add k ((u : ST → ℝ) (e z)) ((v : ST → ℝ) (e z))
  · intro r w
    apply Subtype.ext
    funext z
    exact mul_left_comm k r ((w : ST → ℝ) (e z))

  · intro w
    apply Subtype.ext
    funext z
    change k⁻¹ * (k * (w : ST → ℝ) (e (e.symm z))) = (w : ST → ℝ) z
    rw [e.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  · intro w
    apply Subtype.ext
    funext z
    change k * (k⁻¹ * (w : ST → ℝ) (e.symm (e z))) = (w : ST → ℝ) z
    rw [e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- On real compact tests the equivalence acts by normalized dilation. -/
theorem levelCompactTestDilation_apply {D : Set ST}
    (w : weightedLevelCompactTests D) :
    (levelCompactTestDilation D w : ST → ℝ) = levelTestDilation w := by
  unfold levelCompactTestDilation
  rfl

/-- Conjugation of the actual differential adjoint by normalized dilation of its domain. -/
def dilatedPhysicalLevelAdjoint (D : Set ST)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) :
    weightedLevelCompactTests (levelSpatialDilation ⁻¹' D) →ₗ[ℝ] (ST → ℝ) :=
  let dilate : (ST → ℝ) →ₗ[ℝ] (ST → ℝ) :=
    { toFun := levelTestDilation
      map_add' := fun u v ↦ funext fun z ↦ mul_add _ (u (levelSpatialDilation z)) (v (levelSpatialDilation z))
      map_smul' := fun r u ↦ funext fun z ↦ mul_left_comm _ r (u (levelSpatialDilation z)) }
  dilate.comp ((physicalLevelAdjoint D hB hg hV b).comp
    (levelCompactTestDilation D).symm.toLinearMap)

/-- Applying the conjugated adjoint to a dilated test dilates the physical differential image. -/
theorem dilatedPhysicalLevelAdjoint_apply {D : Set ST}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (w : weightedLevelCompactTests D) :
    dilatedPhysicalLevelAdjoint D hB hg hV b (levelCompactTestDilation D w) =
      levelTestDilation (physicalLevelOperator B g V b w) := by
  simp only [dilatedPhysicalLevelAdjoint, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rw [← physicalLevelAdjoint_apply hB hg hV b w]
  rfl

/-- The cycle transform of the dilated real test is its unitary angular transform. -/
theorem weightedLevelTestFourier_levelTestDilation (w : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (levelTestDilation w) z =
      𝓕 (angularFourierDilation (fun x ↦ (w (z.1, x) : ℂ))) z.2 :=
  weightedLevelTestFourier_eq_angular_of_dilation w z

/-- The normalized angular transform at two pi times a cycles covariable
equals the cycles transform with the exact unitary normalization. -/
theorem weightedLevelTestFourier_levelTestDilation_cycles (w : ST → ℝ) (a : ℝ)
    (ξ : Space) :
    weightedLevelTestFourier (levelTestDilation w) (a, (2 * Real.pi) • ξ) =
      (Real.sqrt ((2 * Real.pi) ^ 3))⁻¹ • weightedLevelTestFourier w (a, ξ) := by
  rw [weightedLevelTestFourier_levelTestDilation, fourier_angularFourierDilation,
    weightedLevelTestFourier, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp only [real_inner_smul_right, neg_mul, mul_assoc]

/-- The Fourier representative of the conjugated adjoint is the angular transform
of the actual physical differential image. -/
theorem weightedLevelTestFourier_dilatedPhysicalLevelAdjoint {D : Set ST}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) (w : weightedLevelCompactTests D) (z : ST) :
    weightedLevelTestFourier
        (dilatedPhysicalLevelAdjoint D hB hg hV b (levelCompactTestDilation D w)) z =
      𝓕 (angularFourierDilation (fun x ↦ (physicalLevelOperator B g V b w (z.1, x) : ℂ)))
        z.2 := by
  rw [dilatedPhysicalLevelAdjoint_apply, weightedLevelTestFourier_levelTestDilation]

/-- Pulling the scheduled threshold multiplier back to the original cycles
covariable replaces its angular bracket by the physical cycles bracket. -/
theorem weightedLevelFrequencyWeight_cycles {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s a : ℝ) (ξ : Space) :
    weightedLevelFrequencyWeight hB t K γ h δ s (a, (2 * Real.pi) • ξ) =
      thresholdWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a)
        K (fun i ↦ smoothStageIncrement A t δ i a) (γ * a) s
        (sourceScheduleScale h δ a) (scalarBracketFrequency ξ) := by
  simp only [weightedLevelFrequencyWeight, ← adjointAngularFrequency_apply,
    japaneseBracket_adjointAngularFrequency]

/-- The source multiplier uses the same pulled-back bracket as its threshold weight. -/
theorem weightedFourierSourceReciprocal_cycles (L : ℝ → ℝ) (W : ST → ℝ)
    (a : ℝ) (ξ : Space) :
    weightedFourierSourceReciprocal L W (a, (2 * Real.pi) • ξ) =
      L a ^ (-(1 / 4) : ℝ) * (W (a, (2 * Real.pi) • ξ))⁻¹ * scalarBracketFrequency ξ := by
  simp only [weightedFourierSourceReciprocal, ← adjointAngularFrequency_apply,
    japaneseBracket_adjointAngularFrequency]


/-- A joint angular Fourier representative, compared in spatial L² for
almost every time. Both function arguments are used only up to joint almost-everywhere equality
when they are jointly square integrable. -/
def JointAngularFourierProfile (μ : Measure ℝ) (u F : ST → ℂ) : Prop :=
  ∀ᵐ a ∂μ, ∃ v : L²,
    (v =ᵐ[volume] angularFourierDilation (fun x ↦ u (a, x))) ∧
    ((𝓕 v : L²) =ᵐ[volume] fun ξ ↦ F (a, ξ))

private theorem ae_angularDilation_congr {u v : Space → ℂ}
    (h : u =ᵐ[volume] v) : angularFourierDilation u =ᵐ[volume] angularFourierDilation v :=
  ((quasiMeasurePreserving_smul (volume : Measure Space) two_pi_pos.ne').ae h).mono
    fun _ hx ↦ congrArg (fun z : ℂ ↦ Real.sqrt ((2 * Real.pi) ^ 3) • z) hx

private theorem angularDilation_ae_injective {u v : Space → ℂ}
    (h : angularFourierDilation u =ᵐ[volume] angularFourierDilation v) :
    u =ᵐ[volume] v := by
  have hd := (quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero two_pi_pos.ne')).ae h
  filter_upwards [hd] with x hx
  change Real.sqrt ((2 * Real.pi) ^ 3) • u ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • x)) =
    Real.sqrt ((2 * Real.pi) ^ 3) • v ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • x)) at hx
  rwa [← mul_smul, mul_inv_cancel₀ two_pi_pos.ne', one_smul,
    smul_right_inj (Real.sqrt_pos.2 (pow_pos two_pi_pos 3)).ne'] at hx

private theorem jointAngularFourierProfile_congr {μ : Measure ℝ} [SFinite μ]
    {u u' F F' : ST → ℂ} (h : JointAngularFourierProfile μ u F)
    (hu : u =ᵐ[μ.prod volume] u') (hF : F =ᵐ[μ.prod volume] F') :
    JointAngularFourierProfile μ u' F' := by
  filter_upwards [h, ae_ae_eq_curry_of_prod hu, ae_ae_eq_curry_of_prod hF]
    with a ha hu' hF'
  obtain ⟨v, hv, hvF⟩ := ha
  exact ⟨v, hv.trans (ae_angularDilation_congr hu'), hvF.trans hF'⟩

private theorem jointAngularFourierProfile_unique {μ : Measure ℝ} [SFinite μ]
    {u v F : ST → ℂ} (hu : AEStronglyMeasurable u (μ.prod volume))
    (hv : AEStronglyMeasurable v (μ.prod volume))
    (h₁ : JointAngularFourierProfile μ u F) (h₂ : JointAngularFourierProfile μ v F) :
    u =ᵐ[μ.prod volume] v := by
  have hs : ∀ᵐ a ∂μ, (fun x ↦ u (a, x)) =ᵐ[volume] fun x ↦ v (a, x) := by
    filter_upwards [h₁, h₂] with a ha hb
    obtain ⟨U, hU, hUF⟩ := ha
    obtain ⟨V, hV, hVF⟩ := hb
    have he : U = V := (Lp.fourierTransformₗᵢ Space ℂ).injective
      (Lp.ext (hUF.trans hVF.symm))
    rw [he] at hU
    exact angularDilation_ae_injective (hU.symm.trans hV)
  have hm : hu.mk u =ᵐ[μ.prod volume] hv.mk v := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun hu.stronglyMeasurable_mk.measurable
      hv.stronglyMeasurable_mk.measurable)).mpr
    filter_upwards [hs, ae_ae_eq_curry_of_prod hu.ae_eq_mk,
      ae_ae_eq_curry_of_prod hv.ae_eq_mk] with a ha hmu hmv
    exact hmu.symm.trans (ha.trans hmv)
  exact hu.ae_eq_mk.trans (hm.trans hv.ae_eq_mk.symm)

private theorem jointAngularFourierProfile_add {μ : Measure ℝ} {u v F G : ST → ℂ}
    (h₁ : JointAngularFourierProfile μ u F) (h₂ : JointAngularFourierProfile μ v G) :
    JointAngularFourierProfile μ (u + v) (F + G) := by
  filter_upwards [h₁, h₂] with a ha hb
  obtain ⟨U, hU, hUF⟩ := ha
  obtain ⟨V, hV, hVF⟩ := hb
  refine ⟨U + V, (Lp.coeFn_add _ _).trans ((hU.add hV).mono fun x hx ↦ ?_), ?_⟩
  · simpa only [angularFourierDilation, Pi.add_apply, smul_add] using hx
  · rw [FourierTransform.fourier_add]
    exact (Lp.coeFn_add _ _).trans (hUF.add hVF)

private theorem jointAngularFourierProfile_smul {μ : Measure ℝ} {u F : ST → ℂ}
    (r : ℝ) (h : JointAngularFourierProfile μ u F) :
    JointAngularFourierProfile μ (r • u) (r • F) := by
  filter_upwards [h] with a ha
  obtain ⟨U, hU, hUF⟩ := ha
  refine ⟨r • U, (Lp.coeFn_smul _ _).trans ((hU.const_smul r).mono fun x hx ↦ ?_), ?_⟩
  · simpa only [angularFourierDilation, Pi.smul_apply,
      smul_comm r (Real.sqrt ((2 * Real.pi) ^ 3))] using hx
  · change (𝓕 ((r : ℂ) • U) : L²) =ᵐ[volume] _
    rw [FourierTransform.fourier_smul]
    exact (Lp.coeFn_smul (r : ℂ) _).trans (hUF.const_smul (r : ℂ))

private theorem exists_angularPhysicalLp {a : ℝ} (F : E[a]) :
    ∃ u : E[a], ‖u‖ = ‖F‖ ∧ JointAngularFourierProfile ν[a] u F := by
  obtain ⟨u, v, _, hu, hn, hv, hvF, _⟩ := exists_joint_angular_fourier_output (Lp.memLp F)
  have hprofile : JointAngularFourierProfile ν[a] u F := by
    filter_upwards [hv, hvF] with b hb hbF
    exact ⟨v b, hb, hbF⟩
  have hu' : MemLp u 2 (sourceTailMeasure a) := hu
  refine ⟨hu'.toLp u, ?_, jointAngularFourierProfile_congr hprofile hu'.coeFn_toLp.symm
    Filter.EventuallyEq.rfl⟩
  change lpNorm u 2 (sourceTailMeasure a) = lpNorm (⇑F) 2 (sourceTailMeasure a) at hn
  rw [Lp.norm_toLp, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm]
  exact hn

/-- Angular inverse Plancherel, acting on joint classes on the entire spatial extension. -/
def levelAngularInverse (a : ℝ) : E[a] →ₗᵢ[ℝ] E[a] where
  toFun F := (exists_angularPhysicalLp F).choose
  map_add' F G := by
    let q := fun F : E[a] ↦ (exists_angularPhysicalLp F).choose
    have h (F : E[a]) := (exists_angularPhysicalLp F).choose_spec.2
    apply Lp.ext
    exact jointAngularFourierProfile_unique (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (h (F + G)) (jointAngularFourierProfile_congr
        (jointAngularFourierProfile_add (h F) (h G))
        (Lp.coeFn_add (q F) (q G)).symm (Lp.coeFn_add F G).symm)
  map_smul' r F := by
    let q := fun F : E[a] ↦ (exists_angularPhysicalLp F).choose
    have h (F : E[a]) := (exists_angularPhysicalLp F).choose_spec.2
    apply Lp.ext
    exact jointAngularFourierProfile_unique (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (h (r • F)) (jointAngularFourierProfile_congr
        (jointAngularFourierProfile_smul r (h F))
        (Lp.coeFn_smul r (q F)).symm (Lp.coeFn_smul r F).symm)
  norm_map' F := (exists_angularPhysicalLp F).choose_spec.1

/-- The inverse Plancherel class has the prescribed angular Fourier representative. -/
theorem jointAngularFourierProfile_levelAngularInverse {a : ℝ} (F : E[a]) :
    JointAngularFourierProfile ν[a] (levelAngularInverse a F) F :=
  (exists_angularPhysicalLp F).choose_spec.2

/-- An angular negative-order source slice pairs against the angular Fourier test. -/
theorem angularPhysicalHnegOneSlice_apply_of_profile {G : L²} {F : Space → ℂ}
    (hG : G =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ)⁻¹ • F ξ)
    (w wbar : 𝓢(Space, ℂ)) (hbar : ∀ x, wbar x = conj (w x)) :
    angularPhysicalHnegOneSlice G wbar =
      ∫ ξ, F ξ * conj ((𝓕 (angularSchwartzDilation w)) ξ) := by
  change physicalHnegOneSlice G (angularSchwartzDilation wbar) = _
  apply physicalHnegOneSlice_apply hG
  intro x
  rw [angularSchwartzDilation_apply, angularSchwartzDilation_apply]
  simp only [angularFourierDilation, hbar, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- The angular negative-order representation identifies a given distribution by
its Fourier pairing on Schwartz tests. -/
theorem angularPhysicalHnegOneSlice_eq_of_fourier_pairing {G : L²}
    {F : Space → ℂ} {T : 𝓢'(Space, ℂ)}
    (hG : G =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ)⁻¹ • F ξ)
    (hT : ∀ w wbar : 𝓢(Space, ℂ), (∀ x, wbar x = conj (w x)) →
      T wbar = ∫ ξ, F ξ * conj ((𝓕 (angularSchwartzDilation w)) ξ)) :
    angularPhysicalHnegOneSlice G = T := by
  ext wbar
  let w : 𝓢(Space, ℂ) := wbar.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hbar (x : Space) : wbar x = conj (w x) := by
    change wbar x = conj (conj (wbar x))
    rw [Complex.conj_conj]
  exact (angularPhysicalHnegOneSlice_apply_of_profile hG w wbar hbar).trans
    (hT w wbar hbar).symm


private def levelDecode {a : ℝ} (m : ST → ℝ)
    (hm : ∀ f : E[a], MemLp (fun z ↦ m z • f z) 2 (sourceTailMeasure a)) :
    E[a] →ₗ[ℝ] E[a] where
  toFun f := (hm f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(hm (f + g)).coeFn_toLp, (hm f).coeFn_toLp, (hm g).coeFn_toLp,
      Lp.coeFn_add f g, Lp.coeFn_add ((hm f).toLp _) ((hm g).toLp _)]
      with z hfg hf hg hsum hsum'
    rw [hfg, hsum', hsum]
    simp only [Pi.add_apply, hf, hg, smul_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(hm (r • f)).coeFn_toLp, (hm f).coeFn_toLp,
      Lp.coeFn_smul r f, Lp.coeFn_smul r ((hm f).toLp _)] with z hrf hf hsmul hsmul'
    rw [RingHom.id_apply, hrf, hsmul', hsmul]
    simp only [Pi.smul_apply, hf, smul_comm (m z) r]

private theorem levelDecode_ae {a : ℝ} (m : ST → ℝ)
    (hm : ∀ f : E[a], MemLp (fun z ↦ m z • f z) 2 (sourceTailMeasure a)) (f : E[a]) :
    levelDecode m hm f =ᵐ[sourceTailMeasure a] fun z ↦ m z • f z :=
  (hm f).coeFn_toLp

section Realization

variable {A t K : ℕ → ℝ} {h δ γ Cb a₀ : ℝ}
variable (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "L" => levelDelayLog h δ
local notation "W₊" => weightedLevelFrequencyWeight hstart t K γ h δ Cb⁻¹
local notation "W₋" => weightedLevelFrequencyWeight hstart t K γ h δ Cb
local notation "mF" => weightedFourierSourceReciprocal L W₊

private theorem ae_levelDelayLog_pos (hh : 0 < h) (hh₁ : h < 1)
    (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀) :
    ∀ᵐ z ∂sourceTailMeasure a₀, 0 < L z.1 := by
  filter_upwards [ae_time_gt_on_late_product volume (volume : Measure Space) a₀] with z hz
  rw [levelDelayLog_eq hh]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hδ (ha₀.trans hz.le))
    (Real.log_pos ((one_lt_inv₀ hh).mpr hh₁))

/-- Decoding the weighted class of a prescribed Fourier source recovers its
actual Fourier representative almost everywhere in the angular coordinates. -/
theorem weightedLevel_source_decode_of_encoded_ae {F : ST → ℂ} (f : E[a₀])
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hf : f =ᵐ[sourceTailMeasure a₀] fun z ↦
      (L z.1 ^ (1 / 4 : ℝ) * W₊ z * (japaneseBracket z.2)⁻¹) • F z) :
    (fun z ↦ mF z • f z) =ᵐ[sourceTailMeasure a₀] F := by
  filter_upwards [hf, ae_levelDelayLog_pos hh hh₁ hδ ha₀] with z hz hL
  have hm : L z.1 ^ (1 / 4 : ℝ) * W₊ z * (japaneseBracket z.2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hL _).ne'
      (weightedLevelFrequencyWeight_pos hstart t K γ h δ Cb⁻¹ z).ne')
      (inv_ne_zero (japaneseBracket_pos z.2).ne')
  rw [hz, weightedFourierSourceReciprocal_eq_inv W₊ z hL.le, inv_smul_smul₀ hm]

/-- A weighted Fourier inverse for the conjugated physical adjoint gives a
real-linear continuous map into one physical joint real L² class. Its
angular Fourier representative satisfies the exact scheduled estimate. The
weak equation uses the prescribed spatial source distribution at almost every time. -/
theorem realize_weightedLevelInverse
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hh₁ : h < 1)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (Ω : Set Space)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ)
    (G : E[a₀] →L[ℝ] E[a₀])
    (hGn : ∀ f, ‖G f‖ ≤ ‖f‖)
    (hGc : ∀ f, G (jointConjReflection ν[a₀] f) = jointConjReflection ν[a₀] (G f))
    (hPair : ∀ (w : weightedLevelCompactTests (levelSpatialDilation ⁻¹' (Ioi a₀ ×ˢ Ω))) f,
      let p := dilatedPhysicalLevelAdjoint (Ioi a₀ ×ˢ Ω) hB hg hV b w
      let lhs := fun z ↦ ((W₋ z)⁻¹ • G f z) * conj (weightedLevelTestFourier p z)
      let rhs := fun z ↦ (mF z • f z) * conj (weightedLevelTestFourier (w : ST → ℝ) z)
      Integrable lhs (sourceTailMeasure a₀) ∧ Integrable rhs (sourceTailMeasure a₀) ∧
        (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = ∫ z, (rhs z).re ∂sourceTailMeasure a₀) :
    ∃ S : E[a₀] →L[ℝ] R[a₀],
      (∀ f, ‖S f‖ ≤ ‖f‖) ∧
      ∀ f : E[a₀], joint_hermitian_ae (sourceTailMeasure a₀) f →
        let U := fun z ↦ (W₋ z)⁻¹ • G f z
        let F := fun z ↦ mF z • f z
        JointAngularFourierProfile ν[a₀] (fun z ↦ (S f z : ℂ)) U ∧
        ‖S f‖ = lpNorm U 2 (sourceTailMeasure a₀) ∧
        lpNorm (fun z ↦ W₋ z • U z) 2 (sourceTailMeasure a₀) ≤
          lpNorm (fun z ↦ (L z.1 ^ (1 / 4 : ℝ) * W₊ z * (japaneseBracket z.2)⁻¹) • F z)
            2 (sourceTailMeasure a₀) ∧
        ∃ P : ℝ → L²,
          (∀ᵐ a ∂ν[a₀], P a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) ∧
          ∀ T : ℝ → 𝓢'(Space, ℂ),
          (∀ᵐ a ∂ν[a₀], ∀ w wbar : 𝓢(Space, ℂ), (∀ x, wbar x = conj (w x)) →
            T a wbar = ∫ ξ, F (a, ξ) * conj ((𝓕 (angularSchwartzDilation w)) ξ)) →
          ∀ w : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω),
            let wc := fun z ↦ ((w : ST → ℝ) z : ℂ)
            let hw : ContDiff ℝ ∞ wc := Complex.ofRealCLM.contDiff.comp w.property.1
            let hc : HasCompactSupport wc := w.property.2.1.mono
              (fun z hx hz ↦ hx (show ((w : ST → ℝ) z : ℂ) = 0 by
                exact_mod_cast hz))
            let test := fun a ↦ (T a (weightedPhysicalTestSlice wc hw hc a)).re
            let image := fun z ↦ S f z * physicalLevelOperator B g V b w z
            Integrable image (sourceTailMeasure a₀) ∧ Integrable test ν[a₀] ∧
              (∫ z, image z ∂sourceTailMeasure a₀) = ∫ a, test a ∂ν[a₀] := by
  have hDecode (f : E[a₀]) := memLp_sourceMinusWeight_decode
    (K := K) (h := h) (C := Cb) ht hA hstart hγ hδ ha₀ f
  let D := levelDecode (fun z ↦ (W₋ z)⁻¹) (fun f ↦ (hDecode f).1)
  let Q := (levelAngularInverse a₀).toLinearMap.comp (D.comp G.toLinearMap)
  let R := Complex.reCLM.compLpL 2 (sourceTailMeasure a₀)
  let S₀ := R.toLinearMap.comp Q
  have hQ (f : E[a₀]) : ‖Q f‖ ≤ ‖G f‖ := by
    change ‖levelAngularInverse a₀ (D (G f))‖ ≤ _
    have hDae : D (G f) =ᵐ[sourceTailMeasure a₀] fun z ↦ (W₋ z)⁻¹ • G f z :=
      levelDecode_ae _ _ _
    rw [(levelAngularInverse a₀).norm_map, Lp.norm_def,
      eLpNorm_congr_ae hDae, toReal_eLpNorm]
    exact (hDecode (G f)).2.1
  have hS₀ (f : E[a₀]) : ‖S₀ f‖ ≤ ‖f‖ := by
    change ‖R (Q f)‖ ≤ _
    calc
      _ ≤ ‖Q f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Complex.reCLM.coeFn_compLpL (Q f)] with z hz
        rw [hz, Complex.reCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      _ ≤ ‖f‖ := (hQ f).trans (hGn f)
  let S := S₀.mkContinuous 1 (fun f ↦ by rw [one_mul]; exact hS₀ f)
  refine ⟨S, hS₀, ?_⟩
  intro f hf U F
  obtain ⟨u, v, P, _, hu, huNorm, _, hv, hvF, hP, hreal, hweak⟩ :=
    exists_weightedLevel_joint_output (C := Cb) hstart ht hA hh hh₁ hγ hδ ha₀ hGc f
  have hpU : JointAngularFourierProfile ν[a₀] u U := by
    filter_upwards [hv, hvF] with a ha hab
    exact ⟨v a, ha, hab⟩
  have hQU : JointAngularFourierProfile ν[a₀] (Q f) U :=
    jointAngularFourierProfile_congr (jointAngularFourierProfile_levelAngularInverse (D (G f)))
      Filter.EventuallyEq.rfl (levelDecode_ae _ _ _)
  have hQu := jointAngularFourierProfile_unique (Lp.aestronglyMeasurable (Q f))
    hu.aestronglyMeasurable hQU hpU
  have hSu : (fun z ↦ (S f z : ℂ)) =ᵐ[sourceTailMeasure a₀] u := by
    filter_upwards [Complex.reCLM.coeFn_compLpL (Q f), hQu, hreal hf] with z hr hq hi
    change (↑(R (Q f) z) : ℂ) = u z
    rw [hr, hq, Complex.reCLM_apply]
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hi.symm)
  have hSNorm : ‖S f‖ = lpNorm U 2 (sourceTailMeasure a₀) := by
    rw [← huNorm, Lp.norm_def, ← toReal_eLpNorm]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (S f)) hu.aestronglyMeasurable
    filter_upwards [hSu] with z hz
    rw [← hz, Complex.norm_real]
  refine ⟨jointAngularFourierProfile_congr hpU hSu.symm Filter.EventuallyEq.rfl, hSNorm,
    ?_, P, hP, ?_⟩
  · have hW : ∀ᵐ z ∂sourceTailMeasure a₀, (W₋ z)⁻¹ ≠ 0 :=
      ae_of_all _ fun z ↦ inv_ne_zero (weightedLevelFrequencyWeight_pos hstart t K γ h δ Cb z).ne'
    have hL : ∀ᵐ z ∂sourceTailMeasure a₀, 0 < L z.1 ∧ W₊ z ≠ 0 :=
      (ae_levelDelayLog_pos hh hh₁ hδ ha₀).mono fun z hz ↦
        ⟨hz, (weightedLevelFrequencyWeight_pos hstart t K γ h δ Cb⁻¹ z).ne'⟩
    have hUnorm := (weightedFourier_decode_norm hW (G f)).2.2
    simp only [inv_inv] at hUnorm
    exact hUnorm.trans_le ((hGn f).trans_eq (weightedFourier_source_decode_norm hL f).2.2.symm)
  · intro T hT w wc hw hc test image
    let p := physicalLevelOperator B g V b (w : ST → ℝ)
    let pc := fun z ↦ (p z : ℂ)
    have hp := physicalLevelOperator_test hB hg hV b w.property.1
    have hpc : HasCompactSupport p := w.property.2.1.of_isClosed_subset (isClosed_tsupport p) hp.2
    have hps : ContDiff ℝ ∞ pc := Complex.ofRealCLM.contDiff.comp hp.1
    have hpcc : HasCompactSupport pc :=
      hpc.mono (fun z hx hz ↦ hx (show (p z : ℂ) = 0 by exact_mod_cast hz))
    obtain ⟨hl, hr, he⟩ := hPair (levelCompactTestDilation _ w) f
    simp only [weightedLevelTestFourier_dilatedPhysicalLevelAdjoint,
      levelCompactTestDilation_apply, weightedLevelTestFourier_levelTestDilation] at hl hr he
    obtain ⟨hi, hj, hEq⟩ := hweak hps hpcc hw hc hl hr he
    have hleft : (fun z ↦ (u z * conj (pc z)).re) =ᵐ[sourceTailMeasure a₀] image := by
      filter_upwards [hSu] with z hz
      rw [← hz]
      simp only [pc, p, image, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hright : (fun a ↦ (angularPhysicalHnegOneTest P hw hc a).re) =ᵐ[ν[a₀]] test := by
      filter_upwards [hP, hT] with a ha hb
      have hsrc := angularPhysicalHnegOneSlice_eq_of_fourier_pairing ha hb
      unfold angularPhysicalHnegOneTest
      rw [hsrc]
      have htEq : weightedPhysicalTestSlice _ (contDiff_weightedPhysicalTest_conj hw)
          (hasCompactSupport_weightedPhysicalTest_conj hc) a =
          weightedPhysicalTestSlice wc hw hc a := by
        ext x
        change conj ((w : ST → ℝ) (a, x) : ℂ) = ((w : ST → ℝ) (a, x) : ℂ)
        exact Complex.conj_ofReal _
      rw [htEq]
    exact ⟨hi.re.congr hleft, hj.re.congr hright,
      (integral_congr_ae hleft.symm).trans (hEq.trans (integral_congr_ae hright))⟩

/-- The conjugated adjoint image is smooth and compactly supported. -/
theorem dilatedPhysicalLevelAdjoint_test {D : Set ST}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ)
    (w : weightedLevelCompactTests (levelSpatialDilation ⁻¹' D)) :
    ContDiff ℝ ∞ (dilatedPhysicalLevelAdjoint D hB hg hV b w) ∧
      HasCompactSupport (dilatedPhysicalLevelAdjoint D hB hg hV b w) := by
  let u := (levelCompactTestDilation D).symm w
  have he : levelCompactTestDilation D u = w := (levelCompactTestDilation D).apply_symm_apply w
  rw [← he, dilatedPhysicalLevelAdjoint_apply]
  obtain ⟨hs, ht⟩ := physicalLevelOperator_test hB hg hV b u.property.1
  have hc : HasCompactSupport (physicalLevelOperator B g V b u) :=
    u.property.2.1.of_isClosed_subset (isClosed_tsupport _) ht
  exact ⟨contDiff_const.mul (hs.comp levelSpatialDilation.contDiff),
    (hc.comp_homeomorph levelSpatialDilation.toHomeomorph).mul_left
      (f := fun _ : ST ↦ Real.sqrt ((2 * Real.pi) ^ 3))⟩

/-- The scheduled inverse weight times the Fourier transform of a compact smooth test is in L². -/
theorem memLp_weightedLevelFourier_of_compact {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀) :
    MemLp (fun z ↦ (W₋ z)⁻¹ • weightedLevelTestFourier w z) 2 (sourceTailMeasure a₀) := by
  have hs : ContDiff ℝ ∞ (fun z ↦ (w z : ℂ)) := Complex.ofRealCLM.contDiff.comp hw
  have hcs : HasCompactSupport (fun z ↦ (w z : ℂ)) :=
    hc.mono (fun z hx hz ↦ hx (show (w z : ℂ) = 0 by exact_mod_cast hz))
  have hm := memLp_weighted_spatial_fourier_wave hs hcs a₀ (w := fun _ ↦ 1)
    measurable_const continuousOn_const (j := 0) (by decide)
  have hmeasure : backwardSourceMeasure a₀ = sourceTailMeasure a₀ := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  have hwL : MemLp (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) := by
    change MemLp (fun z : ST ↦ 𝓕 (fun x ↦ (w (z.1, x) : ℂ)) z.2)
      2 (sourceTailMeasure a₀)
    simpa only [hmeasure, zpow_zero, mul_one, one_smul] using hm
  refine hwL.norm.mono' (((measurable_weightedLevelFrequencyWeight ht hstart K γ h δ Cb).inv.smul
    (measurable_backwardWaveSpatialFourier hs hcs)).aestronglyMeasurable) ?_
  filter_upwards [ae_time_gt_on_late_product volume (volume : Measure Space) a₀] with z hz
  have hwMinus : 1 ≤ W₋ z :=
    (smooth_source_weights_bounds_on_interval (K := K) (h := h) (C := Cb)
      ht hA hstart hγ hδ (ha₀.trans hz.le) (le_refl z.1)).2.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hwMinus))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hwMinus)

/-- The scheduled level estimates apply in the dilated coordinates to the
actual differential adjoint. The resulting inverse acts on weighted source
classes and solves the physical distributional equation on the open tail. -/
theorem exists_weightedLevelPhysicalInverse
    {D S C hShift : ℕ → ℝ}
    (ha₀ : 0 ≤ a₀)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ i, 1 ≤ D i) (hK : ∀ i, 0 ≤ K i)
    (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ L 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) < L (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (L (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    (hγ : 0 ≤ γ) (Ω : Set Space)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) :
    let Ωcycle := (fun x : Space ↦ (2 * Real.pi) • x) ⁻¹' Ω
    let adjoint : weightedLevelCompactTests (Ioi a₀ ×ˢ Ωcycle) →ₗ[ℝ] (ST → ℝ) :=
      dilatedPhysicalLevelAdjoint (Ioi a₀ ×ˢ Ω) hB hg hV b
    let N := delayedLevelCount A hstart
    let scheduleLevel := smoothLevel γ (δ / 32) A t
    let Fplus := fun (a : ℝ) (ξ : Space) ↦ Real.log (W₊ (a, ξ))
    let X := fun (q : ℝ → Space → WithLp 2 (ℂ × ℂ)) (z : ST) ↦
      levelWeightedOutput (L z.1) (Fplus z.1) (q z.1) z.2
    let Y := fun (U : ST → ℂ) z ↦ (W₋ z)⁻¹ • U z
    let Vlevel := fun (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)) j (z : ST) ↦
      Real.exp (-scheduleLevel j z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let hMem := fun (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ωcycle)) ↦
      let htest := dilatedPhysicalLevelAdjoint_test (D := Ioi a₀ ×ˢ Ω) hB hg hV b v
      memLp_weightedLevelFourier_of_compact (h := h) (γ := γ) (Cb := Cb) (K := K)
        hstart htest.1 htest.2 ht (fun i ↦ (lt_trans (by norm_num) (hA i)).le) hγ hδ.le ha₀
    (∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ωcycle),
      let U := weightedLevelTestFourier (adjoint v)
      ∃ (T : ℝ) (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)),
      0 ≤ T ∧
      (∀ z : ST, (q 0 z.1 z.2).fst =
        japaneseBracket z.2 • weightedLevelTestFourier (v : ST → ℝ) z) ∧
      (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧
      (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
      (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
      (∀ a j, MemLp (q j a) 2 volume) ∧
      (MemLp (X (q 0)) 2 (sourceTailMeasure a₀)) ∧
      (∀ j ≤ N T, MemLp (Vlevel q j) 2 (sourceTailMeasure a₀)) ∧
      (∀ a j, a ∈ Icc 0 T → j ≤ N a → 0 < N a →
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (Fplus a) (q j a)) 2 volume +
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (Fplus a) (q (j + 1) a)) 2 volume ≤
        C (N a) * sourceScheduleScale h δ a ^ 3 *
          (lpNorm (fun ξ ↦ X (q 0) (a, ξ)) 2 volume + lpNorm (fun ξ ↦ Y U (a, ξ)) 2 volume)) ∧
      (∀ j ≤ N T,
        (lpNorm (fun z ↦ (Vlevel q j z).fst) 2 (sourceTailMeasure a₀) +
        lpNorm (fun z ↦ (Vlevel q j z).snd) 2 (sourceTailMeasure a₀)) ^ 2 ≤
        D j ^ 2 * ‖(hMem v).toLp (Y U)‖ ^ 2 +
          ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
            (lpNorm (fun ξ ↦ X (q 0) (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ Y U (a, ξ)) 2 volume ^ 2) ∂ν[a₀])) →
    ∃ G : E[a₀] →L[ℝ] E[a₀], ‖G‖ ≤ 1 ∧
    ∃ S : E[a₀] →L[ℝ] R[a₀],
      (∀ f, ‖S f‖ ≤ ‖f‖) ∧
      ∀ f : E[a₀], joint_hermitian_ae (sourceTailMeasure a₀) f →
        let U := fun z ↦ (W₋ z)⁻¹ • G f z
        let F := fun z ↦ mF z • f z
        JointAngularFourierProfile ν[a₀] (fun z ↦ (S f z : ℂ)) U ∧
        ‖S f‖ = lpNorm U 2 (sourceTailMeasure a₀) ∧
        lpNorm (fun z ↦ W₋ z • U z) 2 (sourceTailMeasure a₀) ≤
          lpNorm (fun z ↦ (L z.1 ^ (1 / 4 : ℝ) * W₊ z * (japaneseBracket z.2)⁻¹) • F z)
            2 (sourceTailMeasure a₀) ∧
        ∃ P : ℝ → L²,
          (∀ᵐ a ∂ν[a₀], P a =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile F (a, ξ)) ∧
          ∀ T : ℝ → 𝓢'(Space, ℂ),
          (∀ᵐ a ∂ν[a₀], ∀ w wbar : 𝓢(Space, ℂ), (∀ x, wbar x = conj (w x)) →
            T a wbar = ∫ ξ, F (a, ξ) * conj ((𝓕 (angularSchwartzDilation w)) ξ)) →
          ∀ w : weightedLevelCompactTests (Ioi a₀ ×ˢ Ω),
            let wc := fun z ↦ ((w : ST → ℝ) z : ℂ)
            let hw : ContDiff ℝ ∞ wc := Complex.ofRealCLM.contDiff.comp w.property.1
            let hc : HasCompactSupport wc := w.property.2.1.mono
              (fun z hx hz ↦ hx (show ((w : ST → ℝ) z : ℂ) = 0 by exact_mod_cast hz))
            let test := fun a ↦ (T a (weightedPhysicalTestSlice wc hw hc a)).re
            let image := fun z ↦ S f z * physicalLevelOperator B g V b w z
            Integrable image (sourceTailMeasure a₀) ∧ Integrable test ν[a₀] ∧
              (∫ z, image z ∂sourceTailMeasure a₀) = ∫ a, test a ∂ν[a₀] := by
  intro Ωcycle adjoint N scheduleLevel Fplus X Y Vlevel hMem hLocal
  have hInt (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Ωcycle)) (a : ℝ) :
      Integrable (fun x : Space ↦ (adjoint v (a, x) : ℂ)) :=
    let htest := dilatedPhysicalLevelAdjoint_test (D := Ioi a₀ ×ˢ Ω) hB hg hV b v
    physical_level_slice_integrable htest.1 htest.2 a
  obtain ⟨G, hnorm, hn, _, hcomm, _, hpair⟩ :=
    exists_weightedLevelInverse (hB := hstart) (γ := γ) (Cb := Cb) ha₀
      hh hh₁ hδ ht hD hK hS hShift_pos hR hA hhalf hgap hzero hlog hcost
      Ωcycle adjoint hInt hMem hLocal
  refine ⟨G, hnorm, ?_⟩
  exact realize_weightedLevelInverse hstart ht (fun i ↦ (lt_trans (by norm_num) (hA i)).le)
    hh hh₁ hγ hδ.le ha₀ Ω hB hg hV b G hn hcomm hpair

end Realization

end NLW
