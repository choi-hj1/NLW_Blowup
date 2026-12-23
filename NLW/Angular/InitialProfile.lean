module

public import NLW.Angular.IncidentRapid
public import NLW.Angular.MeanReconstruction
public import NLW.Angular.ProfileDivision
public import NLW.Angular.ProfileSpectralOperators

import NLW.Angular.LabelDistinct

/-! # Initial inward profiles

The incident field and its normalized radial primitive define slow profiles on a
single closed slab. The Fourier coefficients identify the resonant, angular,
and axial projections and give the leading inward equation.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- Restricting to a later closed slab preserves every global rapid-profile weight. -/
theorem RapidProfile.restrict_slab {a b : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (hf : RapidProfile a S f) (hab : a ≤ b) :
    RapidProfile b S f := by
  have hsub : profileDomain b ⊆ profileDomain a :=
    fun _ hz ↦ ⟨hab.trans hz.1, hz.2⟩
  refine ⟨fun q ↦ (hf.1 q).mono hsub, fun n j m k ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 n j m k
  refine ⟨C, fun z hz q ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_profile_domain b)
    (uniqueDiffOn_profile_domain a) ((hf.1 q).of_le (by simp)) hz]
  exact hC z (hsub hz) q

/-- The initial incident field and leading potential, with their Fourier
identification and rapidity on the same slow slab. -/
structure InitialProfile {N Λ : ℕ} (a : ℝ) (labels : IncidentLabels N Λ)
    (lam : ℝ × ℝ → ℝ) where
  /-- The total incident field in the slow convolution algebra. -/
  qIn : SlowProfile a
  /-- The leading oscillatory potential in the slow convolution algebra. -/
  F0 : SlowProfile a
  /-- The coefficients are those of the prescribed damped incident waves. -/
  qIn_apply (z : profileDomain a) (q : WaveLattice) :
    qIn z q = incidentCoefficients labels lam z.val.1 z.val.2 q
  /-- The leading potential uses the normalized axial primitive. -/
  F0_eq : F0 = SlowProfile.radialPrimitive labels.d qIn
  /-- The chosen representative of the incident profile has all global rapid weights. -/
  rapid_qIn : RapidProfile a (tsupport lam) qIn.representative
  /-- Each incident slice is conjugate-symmetric. -/
  conj_qIn (z : profileDomain a) : LatticeConjSymmetric (qIn z)
  /-- Only nonzero angular and axial resonances occur in the incident field. -/
  support_qIn (z : profileDomain a) :
    Function.support (qIn z : WaveLattice → ℂ) ⊆
      {q | latticeInwardSymbol labels.P labels.d Λ q = 0 ∧ q.1 ≠ 0 ∧ quadValue q.2 ≠ 0}
  /-- The Fourier reconstruction equals the prescribed incident field. -/
  reconstruct_qIn (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    latticeReconstruct labels.d (qIn z) θ x = (NLW.qIn N Λ lam z.val.1 z.val.2 θ x : ℂ)

  /-- Projecting onto an incident line recovers the shifted coefficients of that wave. -/
  mask_line_qIn (i : AngularIndex N) (z : profileDomain a) (q : WaveLattice) :
    SlowProfile.mask (range (fun k : ℤ ↦ k • labels.q i)) qIn z q =
      incidentLineCoefficients labels i (incidentWave N Λ lam i) z.val.1 z.val.2
        (angularOffset N i) q

namespace InitialProfile

variable {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
variable (p : InitialProfile a labels lam)

/-- The leading coefficients are the normalized primitives of the actual incident coefficients. -/
theorem F0_apply (z : profileDomain a) (q : WaveLattice) :
    p.F0 z q = latticeRadialPrimitive labels.d
      (incidentCoefficients labels lam z.val.1 z.val.2) q := by
  rw [p.F0_eq, SlowProfile.radialPrimitive_apply, funext (p.qIn_apply z)]

/-- The leading potential has all global rapid weights of the incident field. -/
theorem rapid_F0 : RapidProfile a (tsupport lam) p.F0.representative := by
  rw [p.F0_eq]
  exact SlowProfile.rapid_radialPrimitive p.rapid_qIn labels.d

/-- The actual incident coefficient family is rapid before bundling its slices. -/
theorem rapid_incident_coefficients (p : InitialProfile a labels lam) :
    RapidProfile a (tsupport lam) (fun z ↦ incidentCoefficients labels lam z.1 z.2) := by
  refine p.rapid_qIn.congr (fun z hz ↦ funext fun q ↦ ?_)
  exact ((p.qIn.representative_apply ⟨z, hz⟩ q).trans (p.qIn_apply ⟨z, hz⟩ q)).symm

/-- The actual normalized primitive coefficients are rapid before bundling their slices. -/
theorem rapid_incident_primitive (p : InitialProfile a labels lam) :
    RapidProfile a (tsupport lam) (fun z ↦
      latticeRadialPrimitive labels.d (incidentCoefficients labels lam z.1 z.2)) :=
  p.rapid_incident_coefficients.radial_primitive labels.d

/-- Projecting the leading potential onto an incident line gives that line's normalized primitive. -/
theorem mask_line_F0 (i : AngularIndex N) (z : profileDomain a) (q : WaveLattice) :
    SlowProfile.mask (range (fun k : ℤ ↦ k • labels.q i)) p.F0 z q =
      latticeRadialPrimitive labels.d
        (incidentLineCoefficients labels i (incidentWave N Λ lam i) z.val.1 z.val.2
          (angularOffset N i)) q := by
  have h := p.mask_line_qIn i z q
  rw [SlowProfile.mask_apply] at h ⊢
  rw [p.F0_eq]
  by_cases hq : q ∈ range (fun k : ℤ ↦ k • labels.q i)
  · rw [indicator_of_mem hq] at h
    rw [indicator_of_mem hq, SlowProfile.radialPrimitive_apply, latticeRadialPrimitive,
      latticeRadialPrimitive, h]
  · rw [indicator_of_notMem hq] at h ⊢
    rw [latticeRadialPrimitive, ← h, zero_div]

/-- The leading slice is also conjugate-symmetric. -/
theorem conj_F0 (z : profileDomain a) : LatticeConjSymmetric (p.F0 z) := by
  rw [p.F0_eq, show (SlowProfile.radialPrimitive labels.d p.qIn z : WaveLattice → ℂ) =
    latticeRadialPrimitive labels.d (p.qIn z) from
      funext (SlowProfile.radialPrimitive_apply labels.d p.qIn z)]
  exact (p.conj_qIn z).radial_primitive labels.d

/-- The primitive introduces no new frequencies. -/
theorem support_F0_subset (z : profileDomain a) :
    Function.support (p.F0 z : WaveLattice → ℂ) ⊆
      Function.support (p.qIn z : WaveLattice → ℂ) := by
  rw [show (p.F0 z : WaveLattice → ℂ) =
    latticeRadialPrimitive labels.d (incidentCoefficients labels lam z.val.1 z.val.2) from
      funext (p.F0_apply z), funext (p.qIn_apply z)]
  exact support_incident_primitive_coefficients_subset labels lam z.val.1 z.val.2

/-- Only nonzero angular and axial resonances occur in the leading potential. -/
theorem support_F0 (z : profileDomain a) :
    Function.support (p.F0 z : WaveLattice → ℂ) ⊆
      {q | latticeInwardSymbol labels.P labels.d Λ q = 0 ∧ q.1 ≠ 0 ∧ quadValue q.2 ≠ 0} :=
  (p.support_F0_subset z).trans (p.support_qIn z)

private theorem projections_of_support (u : SlowProfile a)
    (hu : ∀ z : profileDomain a, Function.support (u z : WaveLattice → ℂ) ⊆
      {q | latticeInwardSymbol labels.P labels.d Λ q = 0 ∧ q.1 ≠ 0 ∧ quadValue q.2 ≠ 0}) :
    SlowProfile.resonantModes labels.P labels.d Λ u = u ∧
      SlowProfile.nonresonantModes labels.P labels.d Λ u = 0 ∧
      SlowProfile.angularMean u = 0 ∧
      SlowProfile.mask {q | quadValue q.2 ≠ 0} u = u := by
  have hz (z : profileDomain a) (q : WaveLattice)
      (h : q ∉ {q | latticeInwardSymbol labels.P labels.d Λ q = 0 ∧
        q.1 ≠ 0 ∧ quadValue q.2 ≠ 0}) : u z q = 0 :=
    not_not.mp (fun hq ↦ h (hu z hq))
  refine ⟨SlowProfile.ext fun z q ↦ ?_, SlowProfile.ext fun z q ↦ ?_,
    SlowProfile.ext fun z q ↦ ?_, SlowProfile.ext fun z q ↦ ?_⟩
  · rw [SlowProfile.resonantModes_apply]
    by_cases h : latticeInwardSymbol labels.P labels.d Λ q = 0
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact (hz z q (fun hq ↦ h hq.1)).symm
  · rw [SlowProfile.nonresonantModes_apply, SlowProfile.zero_apply]
    by_cases h : latticeInwardSymbol labels.P labels.d Λ q = 0
    · exact indicator_of_notMem (show q ∉ {m | latticeInwardSymbol labels.P labels.d Λ m ≠ 0}
        from fun hn ↦ hn h) _
    · rw [indicator_of_mem h]
      exact hz z q (fun hq ↦ h hq.1)
  · rw [SlowProfile.angularMean_apply, SlowProfile.zero_apply]
    by_cases h : q.1 = 0
    · rw [ite_eq_left h]
      exact hz z q (fun hq ↦ hq.2.1 h)
    · rw [ite_eq_right h]
  · rw [SlowProfile.mask_apply]
    by_cases h : quadValue q.2 = 0
    · rw [indicator_of_notMem (show q ∉ {m | quadValue m.2 ≠ 0} from fun hn ↦ hn h)]
      exact (hz z q (fun hq ↦ hq.2.2 h)).symm
    · exact indicator_of_mem h _

/-- The incident field is fixed by the resonant and nonzero axial projections,
and has zero nonresonant part and zero angular mean. -/
theorem qIn_projections :
    SlowProfile.resonantModes labels.P labels.d Λ p.qIn = p.qIn ∧
      SlowProfile.nonresonantModes labels.P labels.d Λ p.qIn = 0 ∧
      SlowProfile.angularMean p.qIn = 0 ∧
      SlowProfile.mask {q | quadValue q.2 ≠ 0} p.qIn = p.qIn :=
  projections_of_support p.qIn p.support_qIn

/-- The leading potential is fixed by the resonant and nonzero axial projections,
and has zero nonresonant part and zero angular mean. -/
theorem F0_projections :
    SlowProfile.resonantModes labels.P labels.d Λ p.F0 = p.F0 ∧
      SlowProfile.nonresonantModes labels.P labels.d Λ p.F0 = 0 ∧
      SlowProfile.angularMean p.F0 = 0 ∧
      SlowProfile.mask {q | quadValue q.2 ≠ 0} p.F0 = p.F0 :=
  projections_of_support p.F0 p.support_F0

/-- The initial incident field is twice the fast axial derivative of the leading potential. -/
theorem two_mul_fastAxialDerivation_F0 :
    2 * SlowProfile.fastAxialDerivation labels.d p.F0 = p.qIn := by
  rw [p.F0_eq]
  apply SlowProfile.ext
  intro z q
  simp only [two_mul, SlowProfile.add_apply, SlowProfile.fastAxialDerivation,
    SlowProfile.fastDirectionalDerivation_apply]
  simpa only [two_mul, add_mul, p.qIn_projections.2.2.2] using
    SlowProfile.two_mul_radial_multiplier_radialPrimitive labels.d_pos p.qIn z q

/-- The inward principal symbol annihilates each coefficient of the leading potential. -/
theorem inward_symbol_mul_F0 (z : profileDomain a) (q : WaveLattice) :
    (latticeInwardSymbol labels.P labels.d Λ q : ℂ) * p.F0 z q = 0 := by
  by_cases h : p.F0 z q = 0
  · rw [h, mul_zero]
  · rw [(p.support_F0 z h).1, Complex.ofReal_zero, zero_mul]

/-- The leading potential reconstructs to the normalized incident primitive. -/
theorem reconstruct_F0 (z : profileDomain a) :
    latticeReconstruct labels.d (p.F0 z) = incidentPrimitive labels lam z.val.1 z.val.2 := by
  rw [funext (p.F0_apply z), incidentPrimitive]

/-- The reconstructed leading potential is real-valued. -/
theorem im_reconstruct_F0 (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    (latticeReconstruct labels.d (p.F0 z) θ x).im = 0 :=
  (p.conj_F0 z).im_reconstruct labels.d θ x

/-- The inward principal operator annihilates the reconstructed leading potential. -/
theorem principal_reconstruct_F0 (z : profileDomain a) :
    latticePrincipalOperator labels.P Λ (latticeReconstruct labels.d (p.F0 z)) = 0 := by
  rw [lattice_principal_operator_reconstruct (p.F0 z).rapid_coe,
    show (fun q ↦ (latticeInwardSymbol labels.P labels.d Λ q : ℂ) * p.F0 z q) = 0 from
      funext (p.inward_symbol_mul_F0 z)]
  funext θ x
  exact lattice_series_zero _

private theorem angular_mean_reconstruct_of_projection_eq_zero (d : ℕ) (u : SlowProfile a)
    (hu : SlowProfile.angularMean u = 0) (z : profileDomain a) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeReconstruct d (u z) θ x) = 0 := by
  rw [angular_mean_complex_lattice_reconstruct (u z).rapid_coe d 0 x]
  have hz (q : WaveLattice) :
      (if q.1 = 0 then u z q else 0) = 0 := by
    rw [← SlowProfile.angularMean_apply u z q, hu, SlowProfile.zero_apply]
  rw [show (fun q ↦ if q.1 = 0 then u z q else 0) = 0 from funext hz]
  exact lattice_series_zero _

/-- The prescribed incident field has zero torus mean at every axial point. -/
theorem angular_mean_qIn (p : InitialProfile a labels lam) (z : profileDomain a) (x : ℝ) :
    angularMeanComplex (fun θ ↦ (NLW.qIn N Λ lam z.val.1 z.val.2 θ x : ℂ)) = 0 := by
  simp_rw [← p.reconstruct_qIn z]
  exact angular_mean_reconstruct_of_projection_eq_zero labels.d p.qIn p.qIn_projections.2.2.1 z x

/-- The reconstructed leading potential has zero torus mean at every axial point. -/
theorem angular_mean_reconstruct_F0 (z : profileDomain a) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeReconstruct labels.d (p.F0 z) θ x) = 0 :=
  angular_mean_reconstruct_of_projection_eq_zero labels.d p.F0 p.F0_projections.2.2.1 z x

/-- Twice the ordinary axial derivative of the reconstructed potential recovers the incident field. -/
theorem two_mul_deriv_reconstruct_F0 (z : profileDomain a) (θ : ℝ × ℝ) (x : ℝ) :
    2 * deriv (latticeReconstruct labels.d (p.F0 z) θ) x =
      (NLW.qIn N Λ lam z.val.1 z.val.2 θ x : ℂ) := by
  rw [funext (p.F0_apply z), ← p.reconstruct_qIn z θ x, funext (p.qIn_apply z)]
  apply two_mul_deriv_lattice_reconstruct_radial_primitive labels.d_pos
  · rw [← funext (p.qIn_apply z)]
    exact (p.qIn z).rapid_coe
  · intro q hq
    rw [← p.qIn_apply z q]
    exact not_not.mp (fun h ↦ (p.support_qIn z h).2.2 hq)

end InitialProfile

private theorem indicator_incident_coefficients_line {N Λ : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) {δ κ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hQ : ∀ i, IsIncidentWave N (Λ : ℝ) δ lam i (incidentWave N Λ lam i))
    (hκ : 1 - δ ≤ κ) (y : ℝ × ℝ) (i : AngularIndex N) (q : WaveLattice) :
    let labels := incidentLabels hN hΛ
    (range (fun k : ℤ ↦ k • labels.q i)).indicator (incidentCoefficients labels lam κ y) q =
      incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y (angularOffset N i) q := by
  let labels := incidentLabels hN hΛ
  let c (j : AngularIndex N) :=
    incidentLineCoefficients labels j (incidentWave N Λ lam j) κ y (angularOffset N j)
  change (range (fun k : ℤ ↦ k • labels.q i)).indicator (fun r ↦ ∑ j, c j r) q = c i q
  have hzero (j : AngularIndex N) (h : q.1 = 0) : c j q = 0 := by
    by_contra hne
    exact (((hQ j).resonant_line hN hΛ hκ y (angularOffset N j)).2.2.1 hne).2 h
  by_cases hi : q ∈ range (fun k : ℤ ↦ k • labels.q i)
  · rw [indicator_of_mem hi]
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hn ↦ (hn (Finset.mem_univ i)).elim)
    by_cases h : q.1 = 0
    · exact hzero j h
    · apply line_embedding_apply_of_not_mem_range
      rintro ⟨l, hl⟩
      obtain ⟨k, hk⟩ := hi
      change k • labels.q i = q at hk
      change l • labels.q j = q at hl
      have hk₀ : k ≠ 0 := by
        rintro rfl
        exact h (by rw [← hk, zero_smul]; rfl)
      have hl₀ : l ≠ 0 := by
        rintro rfl
        exact h (by rw [← hl, zero_smul]; rfl)
      exact hj (labels.eq_of_angular_zsmul_eq hl₀ hk₀ (congrArg Prod.fst (hl.trans hk.symm)))
  · rw [indicator_of_notMem hi]
    exact (line_embedding_apply_of_not_mem_range _ hi).symm

/-- For fixed incident parameters, a single slab works for every smooth envelope
in the unit interval with globally bounded jets. Both profiles use the prescribed
incident coefficients and the same normalized primitive. -/
theorem exists_initial_profile {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
      Nonempty (InitialProfile (1 - δ)
        (incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ) lam) := by
  obtain ⟨δr, hδr, hr⟩ := exists_rapid_profile_incident_series hN hΛ
  obtain ⟨δs, hδs, hs⟩ := exists_incident_series hN hΛ
  refine ⟨min δr δs, lt_min hδr hδs, fun lam hdiff hrange hjet ↦ ?_⟩
  let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
  obtain ⟨hRapid, _, hReconstruct⟩ := hr lam hdiff hrange hjet
  have hslab (z : profileDomain (1 - min δr δs)) :
      z.val ∈ profileDomain (1 - δr) :=
    ⟨(sub_le_sub_left (min_le_left δr δs) 1).trans z.property.1, mem_univ _⟩
  have hqRapid : RapidProfile (1 - min δr δs) (tsupport lam)
      (fun z ↦ incidentCoefficients labels lam z.1 z.2) :=
    hRapid.restrict_slab (sub_le_sub_left (min_le_left δr δs) 1)
  let u := SlowProfile.ofRapid _ hqRapid
  have hSlice (z : profileDomain (1 - min δr δs)) :
      (u z : WaveLattice → ℂ) = incidentCoefficients labels lam z.val.1 z.val.2 :=
    funext (SlowProfile.ofRapid_apply _ hqRapid z)
  have hSeries (z : profileDomain (1 - min δr δs)) :=
    (hs lam hdiff hrange).2 z.val.1
      ((sub_le_sub_left (min_le_right δr δs) 1).trans z.property.1) z.val.2
  refine ⟨⟨u, SlowProfile.radialPrimitive labels.d u, fun z ↦ congrFun (hSlice z), rfl,
    SlowProfile.rapid_ofRapid hqRapid, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    rw [hSlice z]
    exact (hSeries z).2.1
  · intro z
    rw [hSlice z]
    exact (hSeries z).2.2.1
  · intro z θ x
    rw [hSlice z]
    exact hReconstruct z (hslab z) θ x
  · intro i z q
    rw [SlowProfile.mask_apply, hSlice z]
    exact indicator_incident_coefficients_line _ hΛ (hs lam hdiff hrange).1
      ((sub_le_sub_left (min_le_right δr δs) 1).trans z.property.1) z.val.2 i q

end NLW
