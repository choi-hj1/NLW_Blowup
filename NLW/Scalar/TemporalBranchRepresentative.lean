module

public import NLW.Scalar.TemporalBranchLinearity
public import NLW.Scalar.TemporalJoinVelocity
public import NLW.Scalar.SpatialJetFamily

import NLW.Scalar.WeakTimePrimitive
import NLW.Scalar.TemporalGluing
import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.WeightedProduct

/-! # Closed-tail time representatives for localized temporal branches -/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "Tests" => spacetimeTests Space
local notation "negOne" => (fun (V : ST → ℂ) (z : ST) ↦
  ((japaneseBracket (Prod.snd z) ^ (-1 : ℤ) : ℝ) : ℂ) * V z)

/-- The order-zero Fourier slices and the absolutely continuous order-minus-two
curve of a localized branch, with its strong derivative and the order-minus-one
velocity coordinates used in the low join. -/
structure TemporalBranchRepresentative (a : ℝ) (g V : ST → ℂ) where
  field : ℝ → L²
  primitive : ℝ → L²
  derivative : ℝ → L²
  field_slice : ∀ᵐ t ∂ν[a], field t =ᵐ[volume] fun ξ ↦ g (t, ξ)
  primitive_ae : primitive =ᵐ[ν[a]] fun t ↦ backwardBesselLower 2 (field t)
  absolutelyContinuous : ∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval primitive l r
  hasDerivAt_ae : ∀ᵐ t ∂ν[a], HasDerivAt primitive (derivative t) t
  derivative_slice : ∀ᵐ t ∂ν[a], derivative t =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile V (t, ξ)
  lower_velocity : ∀ᵐ t ∂ν[a], backwardBesselLower 1 (jointSpatialSlice (negOne V) t) = derivative t
  field_profile_memLp : MemLp g 2 (sourceTailMeasure a)
  velocity_profile_memLp : MemLp (negOne V) 2 (sourceTailMeasure a)
  field_memLp : MemLp field 2 ν[a]
  derivative_memLp : MemLp derivative 2 ν[a]

namespace TemporalBranchRepresentative

variable {a : ℝ} {g V : ST → ℂ}

/-- The order-minus-one velocity curve in the spatial Fourier chart. -/
@[expose] def velocity (V : ST → ℂ) : ℝ → L² := jointSpatialSlice (negOne V)

/-- The velocity slices represent the original joint velocity with one Bessel factor removed. -/
theorem velocity_slice (R : TemporalBranchRepresentative a g V) :
    ∀ᵐ t ∂ν[a], velocity V t =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ)⁻¹ • V (t, ξ) := by
  simpa only [velocity, zpow_neg, zpow_one, Complex.real_smul] using
    (memLp_jointSpatialSlice R.velocity_profile_memLp).2.1

/-- The strong derivative has the bounded-interval square integrability required by the join. -/
theorem derivative_memLp_on (R : TemporalBranchRepresentative a g V) (r : ℝ) :
    MemLp R.derivative 2 (volume.restrict (Ioo a r)) :=
  R.derivative_memLp.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)

/-- The continuous order-minus-two representative is square integrable on each bounded window. -/
theorem primitive_memLp_on (R : TemporalBranchRepresentative a g V) (r : ℝ) :
    MemLp R.primitive 2 (volume.restrict (Ioo a r)) :=
  (((backwardBesselLower 2).comp_memLp' R.field_memLp).ae_eq R.primitive_ae.symm).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)

/-- The field and order-minus-one velocity are square integrable on each bounded window. -/
theorem field_velocity_memLp_on (R : TemporalBranchRepresentative a g V) (r : ℝ) :
    MemLp R.field 2 (volume.restrict (Ioo a r)) ∧
    MemLp (velocity V) 2 (volume.restrict (Ioo a r)) := by
  have hm : volume.restrict (Ioo a r) ≤ ν[a] :=
    Measure.restrict_mono_set volume Ioo_subset_Ioi_self
  exact ⟨R.field_memLp.mono_measure hm,
    (memLp_jointSpatialSlice R.velocity_profile_memLp).1.mono_measure hm⟩

/-- The physical field and velocity pairings are integrable on interior
spacetime tests and satisfy the weak time identity used by the low join. -/
theorem join_tests (R : TemporalBranchRepresentative a g V)
    (f : Tests) (hf : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a) :
    let P := fun t ↦ (𝓕⁻ (R.field t : 𝓢'(Space, ℂ))) (joinSpatialTestSlice f t)
    let Q := fun t ↦ physicalHnegOneSlice (velocity V t) (joinSpatialTestSlice f t)
    let Pd := fun t ↦ (𝓕⁻ (R.field t : 𝓢'(Space, ℂ)))
      (joinSpatialTestSlice (spacetimeTestDt f) t)
    Integrable P ν[a] ∧ Integrable Q ν[a] ∧ (∫ t in Ioi a, Pd t) = -(∫ t in Ioi a, Q t) :=
  temporal_velocity_join_tests R.primitive_ae (fun r hr ↦ R.absolutelyContinuous a r le_rfl hr.le)
    R.hasDerivAt_ae (fun r _ ↦ R.derivative_memLp_on r) R.lower_velocity f hf

/-- The joint inverse Fourier field for the same branch is square integrable.
Its physical time test pairing equals the pairing against the order-minus-one
velocity, and the integrands are integrable for every compact spacetime test. -/
theorem exists_physical_field (R : TemporalBranchRepresentative a g V) :
    ∃ (w : ST → ℂ) (p : ℝ → L²),
      Measurable w ∧ MemLp w 2 (sourceTailMeasure a) ∧
      (∀ᵐ t ∂ν[a], p t =ᵐ[volume] fun x ↦ w (t, x)) ∧
      (∀ᵐ t ∂ν[a], (𝓕 (p t) : L²) = R.field t) ∧
      (∀ f : Tests,
        Integrable (fun z ↦ w z * f.val z) (sourceTailMeasure a) ∧
        Integrable (fun t ↦ physicalHnegOneSlice (velocity V t) (joinSpatialTestSlice f t)) ν[a]) ∧
      ∀ f : Tests, Prod.fst '' tsupport f.val ⊆ Ioi a →
        (∫ z, w z * (spacetimeTestDt f).val z ∂sourceTailMeasure a) =
          -(∫ t in Ioi a, physicalHnegOneSlice (velocity V t) (joinSpatialTestSlice f t)) := by
  have hc : Continuous (fun z : ST ↦ (japaneseBracket z.2 ^ (2 : ℕ))⁻¹) :=
    ((lipschitzWith_japaneseBracket.continuous.comp continuous_snd).pow 2).inv₀
      (fun z ↦ pow_ne_zero _ (japaneseBracket_pos z.2).ne')
  have hg₂ : MemLp (temporalHnegTwoProfile g) 2 (sourceTailMeasure a) := by
    refine R.field_profile_memLp.of_le
      (hc.aestronglyMeasurable.smul R.field_profile_memLp.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have hpow : 1 ≤ japaneseBracket z.2 ^ (2 : ℕ) := one_le_pow₀ (one_le_japaneseBracket _)
    rw [temporalHnegTwoProfile, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hpow))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hpow)
  have hP : R.primitive =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile g) := by
    filter_upwards [R.primitive_ae, R.field_slice, (memLp_jointSpatialSlice hg₂).2.1]
      with t ht hft hgt
    rw [ht]
    apply Lp.ext
    filter_upwards [backwardBesselLower_ae 2 (R.field t), hft, hgt] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [temporalHnegTwoProfile, Nat.cast_ofNat, zpow_neg, zpow_ofNat]
  obtain ⟨w, p, hwm, hw, hp, hpF⟩ := exists_temporal_join_physical_field R.field_profile_memLp
  obtain ⟨_, htests, hweak⟩ := temporal_join_physical_weak_velocity
    R.field_profile_memLp R.velocity_profile_memLp hP R.derivative_slice
    (R.absolutelyContinuous a · le_rfl) R.hasDerivAt_ae hw hp hpF
  refine ⟨w, p, hwm, hw, hp, ?_, fun f ↦ ⟨(htests f).2.2.1, (htests f).2.1⟩,
    fun f hf ↦ (hweak f hf).2⟩
  filter_upwards [hpF, R.field_slice] with t h₁ h₂
  exact Lp.ext (h₁.trans h₂.symm)

end TemporalBranchRepresentative

/-- Recover the closed-tail primitive of the actual Fourier slices in the
branch weak identity. Both the field and the velocity bounds transfer from
joint square integrability to the corresponding time curves. -/
theorem exists_temporal_branch_representative {a : ℝ} {g V : ST → ℂ} {q u : ℝ → L²}
    (hg : MemLp g 2 (sourceTailMeasure a))
    (hV : MemLp (negOne V) 2 (sourceTailMeasure a))
    (hq : ∀ᵐ t ∂ν[a], q t =ᵐ[volume] fun ξ ↦ g (t, ξ))
    (hu : ∀ᵐ t ∂ν[a], u t =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile V (t, ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ t, deriv φ t • backwardBesselLower 2 (q t)) = -(∫ t, φ t • u t)) :
    Nonempty (TemporalBranchRepresentative a g V) := by
  obtain ⟨hgLp, hgs, _⟩ := memLp_jointSpatialSlice hg
  obtain ⟨hVLp, hVs, _⟩ := memLp_jointSpatialSlice hV
  have hqLp : MemLp q 2 ν[a] := hgLp.ae_eq (by
    filter_upwards [hgs, hq] with t ht hqt
    exact Lp.ext (ht.trans hqt.symm))
  have hlower : ∀ᵐ t ∂ν[a], backwardBesselLower 1 (jointSpatialSlice (negOne V) t) = u t := by
    filter_upwards [hVs, hu] with t hVt hut
    apply Lp.ext
    filter_upwards [backwardBesselLower_ae 1 (jointSpatialSlice (negOne V) t), hVt, hut]
      with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    simp only [temporalHnegTwoProfile, Nat.cast_one, zpow_neg, zpow_one, ← Complex.real_smul,
      smul_smul, sq, mul_inv]
  have huLp : MemLp u 2 ν[a] :=
    ((backwardBesselLower 1).comp_memLp' hVLp).ae_eq hlower
  have huLoc := locallyIntegrableOn_of_locallyIntegrable_restrict (huLp.locallyIntegrable (by norm_num))
  have hqLoc := locallyIntegrableOn_of_locallyIntegrable_restrict
    (((backwardBesselLower 2).comp_memLp' hqLp).locallyIntegrable (by norm_num))
  have hleft (r : ℝ) (hr : a < r) : IntervalIntegrable u volume a r := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).2
    exact (huLp.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Ioi_self)).integrable
      (by norm_num)
  obtain ⟨P, hP, _, hAC, hDeriv⟩ :=
    exists_time_primitive_of_weak_deriv_Ici hqLoc huLoc hleft hweak
  exact ⟨⟨q, P, u, hq, hP, hAC, hDeriv, hu, hlower, hg, hV, hqLp, huLp⟩⟩

/-- The two scheduled bounds on the assembled branch supply the square
integrability needed to recover its actual time representative. -/
theorem exists_temporal_branch_representative_of_scheduled
    {A t K : ℕ → ℝ} {h δ C_b a : ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {g V : ST → ℂ} {q u : ℝ → L²}
    (hVm : Measurable V)
    (hg : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 0 g)
      2 (sourceTailMeasure a))
    (hV : MemLp (sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b) 1 V)
      2 (sourceTailMeasure a))
    (hq : ∀ᵐ x ∂ν[a], q x =ᵐ[volume] fun ξ ↦ g (x, ξ))
    (hu : ∀ᵐ x ∂ν[a], u x =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile V (x, ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv φ x • backwardBesselLower 2 (q x)) = -(∫ x, φ x • u x)) :
    Nonempty (TemporalBranchRepresentative a g V) := by
  obtain ⟨hg₀, hV₁⟩ := temporal_scheduled_join_memLp hSchedule ht hh hδ ha hVm hg hV
  exact exists_temporal_branch_representative hg₀ hV₁ hq hu hweak

/-- Re-encode a full source in the same order-zero source coordinates as
`temporal_branch_join_inputs`. Its temporal representative uses the
re-encoded field and velocity, and the bound uses the decoded source norm. -/
theorem temporal_branch_reencoded_representative
    {A t K : ℕ → ℝ} {h δ C_b a C : ℝ} {expo : ℝ → ℝ} {plus : ST → ℝ}
    (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hH : Measurable (sourceScheduleScale h δ)) (he : Measurable expo) (hp : Measurable plus)
    (hpos : ∀ᵐ z ∂sourceTailMeasure a,
      0 < sourceScheduleScale h δ z.1 ∧ sourceScheduleScale h δ z.1 < 1 ∧ 0 < plus z)
    (g V : E[a] → ST → ℂ) (q u : E[a] → ℝ → L²) :
    let H := sourceScheduleScale h δ
    let W := sourceTemporalWeightedProfile hSchedule t K (100 * δ) h δ (2 * C_b)
    let decode := fun F : E[a] ↦ sourceDecode H expo plus F
    let enc := fun F : E[a] ↦ (sourceDecode_lp_rep hH he hp hpos F).1.1.toLp
      (sourceX0Profile H plus (decode F))
    (∀ F, Measurable (V F) ∧
      (∀ᵐ x ∂ν[a], q F x =ᵐ[volume] fun ξ ↦ g F (x, ξ)) ∧
      (∀ᵐ x ∂ν[a], u F x =ᵐ[volume] fun ξ ↦ temporalHnegTwoProfile (V F) (x, ξ)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
      MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧
      MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
      lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤
        C * ‖F‖) →
    ∀ F, Nonempty (TemporalBranchRepresentative a (g (enc F)) (V (enc F))) ∧
      lpNorm (W 0 (g (enc F))) 2 (sourceTailMeasure a) +
        lpNorm (W 1 (V (enc F))) 2 (sourceTailMeasure a) ≤
        C * sourceX0 (sourceTailMeasure a) H plus (decode F) := by
  intro H W decode enc hbranch F
  obtain ⟨hVm, hq, hu, hweak, hg, hV, hnorm⟩ := hbranch (enc F)
  have hn : ‖enc F‖ = sourceX0 (sourceTailMeasure a) H plus (decode F) :=
    (Lp.norm_toLp _ _).trans toReal_eLpNorm
  exact ⟨exists_temporal_branch_representative_of_scheduled hSchedule ht hh hδ ha
    hVm hg hV hq hu hweak, hnorm.trans_eq (congrArg (C * ·) hn)⟩

/-- For a selected Fourier profile, the real inverse Fourier integral is
locally integrable on every interior domain. Joint square integrability
provides the bound, and slice integrability identifies the pointwise inverse
Fourier integral with the inverse Plancherel representative. -/
theorem locallyIntegrableOn_realSpatialJet_nil_of_joint_memLp
    {a : ℝ} {D : Set ST} (hD : D ⊆ Ioi a ×ˢ (univ : Set Space))
    {f : ℝ → Space → ℂ} (hf : Measurable (Function.uncurry f))
    (hf₂ : MemLp (Function.uncurry f) 2 (sourceTailMeasure a))
    (hf₁ : ∀ᵐ t ∂ν[a], Integrable (f t)) :
    LocallyIntegrableOn (realSpatialJet f []) D volume := by
  obtain ⟨w, p, hwm, hw, hp, hpF⟩ := exists_temporal_join_physical_field hf₂
  let U : ST → ℂ := fun z ↦ 𝓕⁻ (f z.1) z.2
  have hU : Measurable U := measurable_fourierInv_spatial_slices hf
  have he : w =ᵐ[sourceTailMeasure a] U := by
    apply ae_eq_prod_of_ae_eq_spatial_slices hwm hU
    filter_upwards [hp, hpF, hf₁] with t hpt hFt h₁
    have h₂ : MemLp (f t) 2 volume := (Lp.memLp (𝓕 (p t) : L²)).ae_eq hFt
    have hF : (𝓕 (p t) : L²) = h₂.toLp (f t) := Lp.ext (hFt.trans h₂.coeFn_toLp.symm)
    have h := fourierInv_toLp_ae_eq h₁ h₂
    rw [← hF, fourierInv_fourier_eq] at h
    exact hpt.symm.trans h
  have htail : sourceTailMeasure a =
      (volume : Measure ST).restrict (Ioi a ×ˢ (univ : Set Space)) := by
    rw [sourceTailMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hreal : MemLp (realSpatialJet f []) 2 (sourceTailMeasure a) := by
    refine (Complex.reCLM.comp_memLp' (hw.ae_eq he)).ae_eq (.of_forall fun z ↦ ?_)
    change (U z).re = realSpatialJet f [] z
    exact (realSpatialJet_nil f z).symm
  rw [htail] at hreal
  exact (locallyIntegrableOn_of_locallyIntegrable_restrict (hreal.locallyIntegrable (by norm_num))).mono_set hD

end NLW
