module

public import NLW.Angular.FirstNonresonant
public import NLW.Angular.InitialTransport
public import NLW.Angular.GlobalFirstSource
public import NLW.Angular.AdjustedEquation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cancellation of the first inward forcing

Burgers transport cancels the source at the nonzero angular resonances.
The axial derivative of the incident square cancels the source on the entire
zero-angular axis, including the joint constant. The undifferentiated joint
coefficient of the square supplies the next order's heat source.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The canonical leading potential solves the order-zero inward equation. -/
theorem InitialProfile.profilePrincipal_F0_eq_zero
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) :
    profilePrincipal (inwardProfileOperators a labels.P labels.d Λ) p.F0 = 0 := by
  apply SlowProfile.ext
  intro z q
  rw [SlowProfile.zero_apply, inward_profile_principal_apply]
  exact p.inward_symbol_mul_F0 z q

/-- The actual order-one residual equals the known forcing on the full
resonance set, regardless of the choice of first correction. -/
theorem InitialProfile.profileResidualCoeff_one_apply_of_resonant
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol labels.P labels.d Λ q = 0) :
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z q =
      firstInwardForcing labels.P labels.d Λ p.F0 p.qIn z q := by
  rw [p.profileResidualCoeff_one_eq ℓ F H Gb hF, SlowProfile.add_apply,
    inward_profile_principal_apply, hq, Complex.ofReal_zero, zero_mul, zero_add]

/-- The entire zero-angular part of the actual order-one residual vanishes,
including every axial mode and the joint constant. -/
theorem InitialProfile.profileResidualCoeff_one_apply_of_fst_eq_zero
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    (hF : F 0 = p.F0) (z : profileDomain a) {q : WaveLattice} (hq : q.1 = 0) :
    profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
      (kappa a) (ell a ℓ) 1 F H Gb z q = 0 := by
  have hs : latticeInwardSymbol labels.P labels.d Λ q = 0 := by
    simp [latticeInwardSymbol, planarNormSq, hq, quadValue]
  rw [p.profileResidualCoeff_one_apply_of_resonant ℓ F H Gb hF z hs]
  exact p.firstInwardForcing_apply_of_fst_eq_zero z hq

/-- The constructed initial profile has zero resonant forcing and zero full
order-one residual with its canonical first correction. The common slab
endpoint is chosen before the envelope. -/
theorem exists_initial_profile_first_inward_cancellation
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
      ∃ p : InitialProfile (1 - δ) labels lam,
        resonantModes labels.P labels.d Λ
          (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn) = 0 ∧
        ∀ (ℓ : ℝ) (F H Gb : ℕ → SlowProfile (1 - δ)), F 0 = p.F0 →
          F 1 = p.F1Nonresonant →
          profileResidualCoeff (inwardProfileOperators (1 - δ) labels.P labels.d Λ)
            (kappa (1 - δ)) (ell (1 - δ) ℓ) 1 F H Gb = 0 := by
  intro labels
  obtain ⟨δ, hδ, hex⟩ := exists_initial_profile_resonant_transport hN hΛ
  refine ⟨δ, hδ, fun lam hlam hrange hjet ↦ ?_⟩
  obtain ⟨p, hp⟩ := hex lam hlam hrange hjet
  have hforcing : resonantModes labels.P labels.d Λ
      (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn) = 0 := by
    apply SlowProfile.ext
    intro z q
    rw [resonantModes_apply, SlowProfile.zero_apply]
    by_cases hq : latticeInwardSymbol labels.P labels.d Λ q = 0
    · rw [indicator_of_mem (show q ∈ {r | latticeInwardSymbol labels.P labels.d Λ r = 0}
        from hq)]
      by_cases hangular : q.1 = 0
      · exact p.firstInwardForcing_apply_of_fst_eq_zero z hangular
      · let F : ℕ → SlowProfile (1 - δ) := fun _ ↦ p.F0
        have h := congrArg (fun u : SlowProfile (1 - δ) ↦ u z q) (hp 0 F 0 0 rfl)
        rw [SlowProfile.mask_apply, indicator_of_mem
          (show q ∈ labels.nonzeroAngularResonances from ⟨hangular, hq⟩),
          SlowProfile.zero_apply, p.profileResidualCoeff_one_apply_of_resonant 0 F 0 0
            rfl z hq] at h
        exact h
    · exact indicator_of_notMem
        (show q ∉ {r | latticeInwardSymbol labels.P labels.d Λ r = 0} from hq) _
  exact ⟨p, hforcing, fun ℓ F H Gb hF₀ hF₁ ↦
    (p.profileResidualCoeff_one_eq_resonantModes ℓ F H Gb hF₀ hF₁).trans hforcing⟩

private theorem angularMeanComplex_ofReal (f : ℝ × ℝ → ℝ) :
    angularMeanComplex (fun θ ↦ (f θ : ℂ)) = (angularMean f : ℂ) := by
  simp only [angularMeanComplex, angularMean, intervalIntegral.integral_ofReal,
    Complex.ofReal_div, Complex.ofReal_pow]

/-- The joint Fourier coefficient of the incident square equals its actual
angular mean for every fixed axial phase. -/
theorem InitialProfile.incident_square_apply_zero
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (z : profileDomain a) (x : ℝ) :
    (p.qIn ^ 2) z 0 =
      (angularMean (fun θ ↦ NLW.qIn N Λ lam z.val.1 z.val.2 θ x ^ 2) : ℂ) := by
  have hs : RapidLattice (p.qIn z : WaveLattice → ℂ) := (SlowProfile.eval z p.qIn).rapid_coe
  have ha (q : WaveLattice) (hq : q.1 = 0) : p.qIn z q = 0 := by
    by_contra h
    exact (p.support_qIn z h).2.1 hq
  have hr (q : WaveLattice) (hq : latticeInwardSymbol labels.P labels.d Λ q ≠ 0) :
      p.qIn z q = 0 := by
    by_contra h
    exact hq (p.support_qIn z h).1
  rw [pow_two, SlowProfile.mul_apply]
  have hm := angular_mean_complex_lattice_reconstruct_mul_of_resonant_support
    labels.P_pos labels.d_pos hs hs ha ha hr hr x
  simp_rw [p.reconstruct_qIn z, ← Complex.ofReal_mul, ← pow_two,
    angularMeanComplex_ofReal] at hm
  exact hm.symm


/-- Slow time differentiation of one profile coefficient is differentiation
along the time line with the slow spatial coordinate held fixed. -/
theorem SlowProfile.hasDerivWithinAt_representative_time
    {a : ℝ} (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    HasDerivWithinAt (fun t ↦ u.representative (t, z.val.2) q)
      (kappaDerivation a u z q) (Ici a) z.val.1 := by
  rw [kappaDerivation, directionalDerivation_apply]
  have hf := ((u.locallyRapid_representative.contDiffOn q).differentiableOn
    (by simp) z.val z.property).hasFDerivWithinAt
  have ht : HasDerivAt (fun t : ℝ ↦ (t, z.val.2)) (1, 0, 0) z.val.1 :=
    (hasDerivAt_id' z.val.1).prodMk (hasDerivAt_const z.val.1 z.val.2)
  exact hf.comp_hasDerivWithinAt z.val.1 ht.hasDerivWithinAt
    (show MapsTo (fun t : ℝ ↦ (t, z.val.2)) (Ici a) (profileDomain a) from
      fun t ht ↦ ⟨ht, mem_univ _⟩)

/-- The joint coefficient of the weighted incident square has the actual
angular-mean derivative within the closed profile slab. -/
theorem InitialProfile.kappaDerivation_incident_square_apply_zero
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (z : profileDomain a) (x : ℝ) :
    kappaDerivation a (kappa a ^ 2 * p.qIn ^ 2) z 0 =
      Complex.ofReal (derivWithin (fun t ↦ t ^ 2 *
        angularMean (fun θ ↦ NLW.qIn N Λ lam t z.val.2 θ x ^ 2))
        (Ici a) z.val.1) := by
  let u := kappa a ^ 2 * p.qIn ^ 2
  let G (t : ℝ) := t ^ 2 * angularMean (fun θ ↦ NLW.qIn N Λ lam t z.val.2 θ x ^ 2)
  have hG (t : ℝ) (ht : t ∈ Ici a) :
      (G t : ℂ) = u.representative (t, z.val.2) 0 := by
    let w : profileDomain a := ⟨(t, z.val.2), ht, mem_univ _⟩
    have hκ (v : SlowProfile a) : (kappa a * v) w 0 = (t : ℂ) * v w 0 := by
      rw [kappa, zeroMode_mul_apply]
      rfl
    change (G t : ℂ) = u.representative w 0
    rw [u.representative_apply w 0]
    dsimp only [G, u]
    rw [pow_two (kappa a), mul_assoc, hκ, hκ, p.incident_square_apply_zero w x,
      Complex.ofReal_mul, Complex.ofReal_pow, pow_two, mul_assoc]
  have hc := (u.hasDerivWithinAt_representative_time z 0).congr hG (hG _ z.property.1)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt z.val.1 hc
  have hreal : HasDerivWithinAt G (kappaDerivation a u z 0).re (Ici a) z.val.1 := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr
  have hcast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt z.val.1 hreal
  have hu := uniqueDiffOn_Ici a _ z.property.1
  rw [show derivWithin _ (Ici a) z.val.1 = (kappaDerivation a u z 0).re from
    hreal.derivWithin hu]
  exact (hc.derivWithin hu).symm.trans (hcast.derivWithin hu)

private theorem closed_eq_of_incident_mean_deriv
    {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (P : InitialProfile a labels lam) (y : ℝ × ℝ) {G : ℝ → ℝ} (hG : Continuous G)
    (heq : ∀ s > a, G s = (1 / 4) * deriv (fun t ↦ t ^ 2 *
      angularMean (fun θ ↦ NLW.qIn N Λ lam t y θ 0 ^ 2)) s)
    (t : ℝ) (ht : a ≤ t) :
    (G t : ℂ) = kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
      ⟨(t, y), ht, mem_univ _⟩ 0 / 4 := by
  let v := kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
  let V (s : ℝ) := v.representative (s, y) 0 / 4
  have hV : ContinuousOn V (Ici a) := by
    apply ContinuousOn.div_const
    exact (v.locallyRapid_representative.contDiffOn 0).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) (profileDomain a) from
        fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hzero (s : ℝ) (hs : s ∈ Ioi a) : (G s : ℂ) - V s = 0 := by
    let z : profileDomain a := ⟨(s, y), hs.le, mem_univ _⟩
    have hmem : Ici a ∈ nhds s := Filter.mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self
    change (G s : ℂ) - v.representative z 0 / 4 = 0
    rw [v.representative_apply z, P.kappaDerivation_incident_square_apply_zero z 0,
      derivWithin_of_mem_nhds hmem, heq s hs]
    push_cast
    ring
  have hc : ContinuousWithinAt (fun s ↦ (G s : ℂ) - V s) (Ioi a) t :=
    (((Complex.ofRealCLM.continuous.comp hG).continuousOn.sub hV) t ht).mono Ioi_subset_Ici_self
  have hclosure : t ∈ closure (Ioi a) := by rwa [closure_Ioi]
  have hh := hc.eq_const_of_mem_closure hclosure hzero
  change (G t : ℂ) - V t = 0 at hh
  let z : profileDomain a := ⟨(t, y), ht, mem_univ _⟩
  change (G t : ℂ) = v z 0 / 4
  rw [← v.representative_apply z]
  exact sub_eq_zero.mp hh

private theorem globalFirstHeatSource_eq_incident_square_coefficient
    {N Λ : ℕ} {a J D : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
    {lam : Fin n → ℝ × ℝ → ℝ} {labels : IncidentLabels N Λ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (hlam : ∀ i, ContDiff ℝ ∞ (lam i))
    (i : Fin n) (P : InitialProfile a labels (lam i)) (y : Space)
    (heq : ∀ s > a, globalFirstHeatSource N Λ p lam hJ hD s y =
      (1 / 4) * deriv (fun u ↦ u ^ 2 *
        angularMean (fun θ ↦ NLW.qIn N Λ (lam i) u (frameProjection (p i) (J • y)) θ 0 ^ 2)) s)
    (t : ℝ) (ht : a ≤ t) :
    Complex.ofReal (globalFirstHeatSource N Λ p lam hJ hD t y) =
      kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
        ⟨(t, frameProjection (p i) (J • y)), ht, mem_univ _⟩ 0 / 4 := by
  let f : ℝ → Space → ℝ := globalFirstHeatSource N Λ p lam hJ hD
  let line (s : ℝ) : ℝ × Space := (s, y)
  have hline : Continuous line := continuous_id.prodMk continuous_const
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_globalFirstHeatSource (N := N) (Λ := Λ) (p := p) hlam hJ hD
  have hG : Continuous (Function.uncurry f ∘ line) := hf.continuous.comp hline
  change Complex.ofReal (f t y) = _
  exact closed_eq_of_incident_mean_deriv (G := fun s : ℝ ↦ f s y)
    P (frameProjection (p i) (J • y)) hG heq t ht

/-- On each packet core in a common closed slab, the actual spherical heat
source is one quarter of the slow derivative of the joint incident-square
coefficient. The profile may start at any point of that slab. -/
theorem exists_globalFirstHeatSource_eq_incident_square_coefficient
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam : Fin n → ℝ × ℝ → ℝ},
          (∀ i, ContDiff ℝ ∞ (lam i)) → (∀ i y, lam i y ∈ Icc (0 : ℝ) 1) →
          ∀ {a : ℝ}, a₀ ≤ a → ∀ (i : Fin n) (P : InitialProfile a labels (lam i))
            {y : Space}, dist y (p i : Space) ≤ 3 * D / J → ∀ (t : ℝ) (ht : a ≤ t),
              Complex.ofReal (globalFirstHeatSource N Λ p lam hJ hD t y) =
                kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2)
                  ⟨(t, frameProjection (p i) (J • y)), ht, mem_univ _⟩ 0 / 4 := by
  intro labels
  obtain ⟨a₀, ha₀, ha₀₁, hcore⟩ := exists_globalFirstHeatSource_eq_incident_mean_common_slab hN hΛ
  refine ⟨a₀, ha₀, ha₀₁, ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam hrange a ha i P y hy t ht
  exact globalFirstHeatSource_eq_incident_square_coefficient (p := p) hJ hD hlam i P y
    (fun s hs ↦ hcore hgeom hJ hD hlam hrange i s (ha.trans hs.le) y hy 0) t ht

/-- A solution of the spherical heat equation has zero order-two joint
coefficient wherever the heat source is the differentiated incident square.
The hypotheses are the source identification on the core and the heat
identity at the chosen point. The three terms are those left after the
radial cancellation in the joint equation. -/
theorem InitialProfile.spherical_joint_coefficient_eq_zero
    {N Λ : ℕ} {a J : ℝ} {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (P : InitialProfile a labels lam) (z : profileDomain a) (hJ : 0 < J)
    {H : ℝ → UnitSphere → ℝ} (y : UnitSphere) {f : ℝ}
    (hc : (f : ℂ) = kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2) z 0 / 4)
    (hH : HasDerivWithinAt (fun s ↦ H s y)
      (f + (1 / (2 * J)) ^ 2 * sphereLaplacian (H z.val.1) y) (Ici a) z.val.1) :
    kappaDerivation a (kappa a ^ 2 * P.qIn ^ 2) z 0 / 2 +
      (sphereLaplacian (H z.val.1) y : ℂ) / (2 * (J : ℂ) ^ 2) -
      2 * Complex.ofReal (derivWithin (fun s ↦ H s y) (Ici a) z.val.1) = 0 := by
  rw [hH.derivWithin (uniqueDiffOn_Ici a z.val.1 z.property.1)]
  push_cast
  rw [hc]
  have hJ' := Complex.ofReal_ne_zero.mpr hJ.ne'
  field_simp [hJ']
  ring

end NLW
