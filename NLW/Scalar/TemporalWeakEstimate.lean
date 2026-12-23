module

public import NLW.Scalar.TemporalPDE
public import NLW.Scalar.TemporalEstimate
public import NLW.Scalar.TemporalLocal

/-! # The weighted weak velocity from the physical adjoint wave equation -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)

/-- A curve represented by the spatial slices of a weighted joint Fourier profile
has the corresponding pointwise Fourier formula almost everywhere. Its local
time `L²` bounds hold up to the initial endpoint. -/
theorem temporal_fourier_slice_of_joint_representation
    {A t K : ℕ → ℝ} {γ h δ s a : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    {p : ℕ} (hp : p ≤ 2) {f : ST → ℂ} {u : ℝ → L²}
    (hf : MemLp (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a))
    (hu : ∀ᵐ x ∂volume.restrict (Ioi a), u x = jointSpatialSlice (temporalHnegTwoProfile f) x) :
    (∀ᵐ x ∂volume.restrict (Ioi a),
      u x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • f (x, ξ)) ∧
    ∀ b, a < b →
      MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp u 2 (volume.restrict (Icc a b)) ∧
      lpNorm u 2 (volume.restrict (Icc a b)) ≤
        (1 + (sourceScheduleScale h δ b)⁻¹) ^ p *
          lpNorm (sourceTemporalWeightedProfile hB t K γ h δ s p f) 2 (sourceTailMeasure a) := by
  obtain ⟨v, _, hv, hloc⟩ := exists_temporalHnegTwo_representative hB ht hh hγ hδ ha hp hf
  have huv : u =ᵐ[volume.restrict (Ioi a)] v := by
    filter_upwards [hu, hv] with x hux hvx
    have hm : MemLp (fun ξ ↦ temporalHnegTwoProfile f (x, ξ)) 2 volume :=
      (Lp.memLp (v x)).ae_eq hvx
    rw [hux]
    exact Lp.ext ((jointSpatialSlice_ae hm).trans hvx.symm)
  refine ⟨?_, ?_⟩
  · filter_upwards [huv, hv] with x hx hvx
    rw [hx]
    exact hvx
  · intro b hb
    have ho : u =ᵐ[volume.restrict (Ioo a b)] v :=
      ae_mono (Measure.restrict_mono_set volume Ioo_subset_Ioi_self) huv
    have hc : u =ᵐ[volume.restrict (Icc a b)] v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ho
    obtain ⟨hopen, hclosed, hnorm⟩ := hloc b hb
    refine ⟨hopen.ae_eq ho.symm, hclosed.ae_eq hc.symm, ?_⟩
    rwa [← toReal_eLpNorm, eLpNorm_congr_ae hc, toReal_eLpNorm]

/-- On sufficiently late tails, the physical adjoint wave identity and the three
weighted joint Fourier profiles of the localized data give a weak time velocity
in the order-minus-two chart and an absolutely continuous representative of the
localized field. The combined field and velocity estimate is uniform over the
activation schedules satisfying the stated bounds and over all output thresholds
at least `s₁`. The two unlocalized curves are locally integrable in their indicated
spatial charts. -/
theorem exists_weighted_temporal_estimate_of_physical_adjoint
    {h δ γ s₁ s₂ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hγ : 0 ≤ γ)
    (hs₂ : 0 < s₂) (hs₁s₂ : s₂ < s₁) :
    ∃ T : ℝ, 0 ≤ T ∧
    ∀ {A t K : ℕ → ℝ} (hSchedule : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (sourceScheduleScale h δ x)⁻¹ ^ (1 / 16 : ℝ)) →
    ∀ a, T ≤ a →
    ∀ {b : ℝ} {Ω : Set Space} {w F : ℝ → L²} {B : ST → Space} {c : ST → ℝ}
      {d : Fin 3 → Fin 3 → ST → ℝ}
      (v : Fin 3 → BackwardBesselCoefficientFamily)
      (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
      (χ₁ : S), tsupport (χ₁ : Space → ℂ) ⊆ Ω →
    ∀ {Vconst : ℝ → ℂ} {Vprofile : ℝ → S}, Continuous Vconst → Continuous Vprofile →
    ∀ (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)),
      (∀ x i y, backwardBesselPhysicalCoefficient ((v i).constant x) ((v i).profile x) y =
        (B (x, y) i : ℂ)) →
      (∀ x i y, backwardBesselPhysicalCoefficient ((v i).constantDeriv x) ((v i).profileDeriv x) y =
        ((fderiv ℝ B (x, y) (1, 0)) i : ℂ)) →
      (∀ x y, c (x, y) =
        (∑ i : Fin 3, fderiv ℝ (fun z ↦ B (x, z) i) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2 - b) →
      (∀ x y, fderiv ℝ c (x, y) (1, 0) =
        (∑ i : Fin 3, fderiv ℝ (fun z ↦ (fderiv ℝ B (x, z) (1, 0)) i) y
          (EuclideanSpace.basisFun (Fin 3) ℝ i)) / 2) →
      (∀ x i j y, backwardBesselPhysicalCoefficient ((m j i).constant x) ((m j i).profile x) y =
        (d i j (x, y) : ℂ)) →
      LocallyIntegrable w (volume.restrict (Ioi a)) →
      LocallyIntegrable F (volume.restrict (Ioi a)) →
      (∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
        tsupport p ⊆ Ioi a ×ˢ Ω →
        (∫ x in Ioi a, backwardBesselReconstruct 0 (w x)
          (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
        ∫ x in Ioi a, backwardBesselReconstruct (-2)
          (F x - backwardBesselCoefficient (-2) (Vconst x) (Vprofile x) (backwardBesselLower 2 (w x)))
          (weightedPhysicalTestSlice p hp hpc x)) →
    ∀ {gF h₁F h₂F : ST → ℂ},
      let g := fun x ↦ temporalPDECutoff (-2) χ₁ (backwardBesselLower 2 (w x))
      let h₁ := fun x ↦ temporalPDECutoff (-2) χ₁ (backwardBesselWeakAdjointB 0 b v x (w x))
      let h₂ := fun x ↦ temporalPDECutoff (-2) χ₁
        (F x - backwardBesselCoefficient (-2) (Vconst x) (Vprofile x) (backwardBesselLower 2 (w x)) +
          backwardBesselAdjointC 0 b v m x (w x))
      (∀ᵐ x ∂volume.restrict (Ioi a), g x = jointSpatialSlice (temporalHnegTwoProfile gF) x) →
      (∀ᵐ x ∂volume.restrict (Ioi a), h₁ x = jointSpatialSlice (temporalHnegTwoProfile h₁F) x) →
      (∀ᵐ x ∂volume.restrict (Ioi a), h₂ x = jointSpatialSlice (temporalHnegTwoProfile h₂F) x) →
      let ν := sourceTailMeasure a
      let W := sourceTemporalWeightedProfile hSchedule t K γ h δ
      MemLp (W s₂ 0 gF) 2 ν → MemLp (W s₂ 1 h₁F) 2 ν → MemLp (W s₂ 2 h₂F) 2 ν →
      ∃ (C : L²) (G : ℝ → L²) (V : ST → ℂ),
        let velocity (x : ℝ) := h₁ x + (∫ y in a..x, h₂ y) + C
        Measurable V ∧
        (∀ᵐ x ∂volume.restrict (Ioi a),
          velocity x =ᵐ[volume] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V (x, ξ)) ∧
        (∀ r, a < r → MemLp velocity 2 (volume.restrict (Ioo a r))) ∧
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
          (∫ x, deriv φ x • g x) = -(∫ x, φ x • velocity x)) ∧
        G =ᵐ[volume.restrict (Ioi a)] g ∧
        (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
        (∀ᵐ x ∂volume.restrict (Ioi a), HasDerivAt G (velocity x) x) ∧
        ∀ s, s₁ ≤ s →
          let bound := 432 * lpNorm (W s₂ 0 gF) 2 ν ^ 2 + 6912 * lpNorm (W s₂ 1 h₁F) 2 ν ^ 2 +
            110592 * lpNorm (W s₂ 2 h₂F) 2 ν ^ 2
          MemLp (W s 0 gF) 2 ν ∧ lpNorm (W s 0 gF) 2 ν ≤ lpNorm (W s₂ 0 gF) 2 ν ∧
          MemLp (W s 1 V) 2 ν ∧ lpNorm (W s 1 V) 2 ν ^ 2 ≤ bound ∧
          lpNorm (W s 0 gF) 2 ν + lpNorm (W s 1 V) 2 ν ≤
            lpNorm (W s₂ 0 gF) 2 ν + Real.sqrt bound := by
  obtain ⟨T, hT, hEstimate⟩ := exists_weighted_temporal_estimate hh hδ hγ hs₂ hs₁s₂
  refine ⟨T, hT, ?_⟩
  intro A t K hSchedule ht hgap hK₀ hK hcap a ha b Ω w F B c d v m χ₁ hχ₁ Vconst Vprofile
    hVconst hVprofile hB hc hd hmatch hmatchDeriv hhalf hhalfDeriv hmetric hw hF hweak
    gF h₁F h₂F g h₁ h₂ hg hh₁ hh₂ ν W hgF hh₁F hh₂F
  have ha₀ := hT.trans ha
  have hg_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le ha₀
    (by decide) hgF hg).1
  have h₁_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le ha₀
    (by decide) hh₁F hh₁).1
  have h₂_rep := (temporal_fourier_slice_of_joint_representation hSchedule ht hh hγ hδ.le ha₀
    (by decide) hh₂F hh₂).1
  have hsecond := temporalPDE_weak_second v m χ₁ hχ₁ hVconst hVprofile hB hc hd hmatch
    hmatchDeriv hhalf hhalfDeriv hmetric hw hF hweak
  exact hEstimate hSchedule ht hgap hK₀ hK hcap a ha hsecond hg_rep h₁_rep h₂_rep hgF hh₁F hh₂F

end NLW
