module

public import NLW.Angular.ResonantStep
public import NLW.Angular.ResonantKnown

import NLW.Angular.ProfileMultipliers
import NLW.Angular.Generators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The joint inward successor

The projected transport source inherits rapidity and conjugate symmetry from
the earlier oscillatory potentials and the slow joint background.
-/

public section

open Set
open scoped ContDiff ComplexConjugate

namespace NLW

open SlowProfile

noncomputable section

/-- The incident-label projection and the inward-symbol projection give the
same residual for the stationary radial background. -/
theorem inwardResonantKnownResidual_eq_inwardKnownResonantResidual
    {N Λ : ℕ} {a : ℝ} (labels : IncidentLabels N Λ) (ℓ : ℝ)
    (c : ℕ → ℝ) (i : ℕ) (F H : ℕ → SlowProfile a) :
    inwardResonantKnownResidual labels ℓ i F H (radialPotentialCoeff a c ℓ) =
      inwardKnownResonantResidual labels.P labels.d Λ ℓ c i F H := rfl

/-- A supported joint coefficient is conjugate-symmetric when its joint
constant is fixed by conjugation. -/
theorem conj_symmetric_of_joint_support {f : WaveLattice → ℂ}
    (hsupp : ∀ q, q ≠ 0 → f q = 0) (hreal : conj (f 0) = f 0) :
    LatticeConjSymmetric f := by
  intro q
  by_cases hq : q = 0
  · simpa only [hq, neg_zero] using hreal.symm
  · rw [hsupp q hq, hsupp (-q) (neg_ne_zero.mpr hq), map_zero]


section PotentialEstimates

variable {a : ℝ} {S : Set (ℝ × ℝ)} {P d Λ : ℕ}

private theorem rapid_of_apply {u : SlowProfile a} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a S f) (h : ∀ (z : profileDomain a) q, u z q = f z q) :
    RapidProfile a S u.representative :=
  hf.congr fun z hz ↦ funext fun q ↦ (u.representative_apply ⟨z, hz⟩ q).trans (h ⟨z, hz⟩ q)

private theorem rapid_add {u v : SlowProfile a}
    (hu : RapidProfile a S u.representative) (hv : RapidProfile a S v.representative) :
    RapidProfile a S (u + v).representative :=
  rapid_of_apply (hu.add hv) fun z q ↦ by
    rw [SlowProfile.add_apply, u.representative_apply, v.representative_apply]

private theorem neg_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (-u) z q = -u z q := by
  change eval z (-u) q = _
  rw [map_neg]
  rfl

private theorem rapid_neg {u : SlowProfile a} (hu : RapidProfile a S u.representative) :
    RapidProfile a S (-u).representative :=
  rapid_of_apply (by simpa only [Pi.neg_apply] using (RapidProfile.zero a S).sub hu)
    (fun z q ↦ by rw [neg_apply, zero_sub, u.representative_apply])

private theorem radial_joint_support (ℓ : ℝ) (c : ℕ → ℝ) (j : ℕ)
    (z : profileDomain a) (q : WaveLattice) (hq : q ≠ 0) :
    radialPotentialCoeff a c ℓ j z q = 0 := by
  simp only [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]

private theorem axial_zero_notMem : (0 : WaveLattice) ∉ meanOscillationModes :=
  fun h ↦ h.2 rfl

private theorem joint_sub_apply (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private def ConjProfile (u : SlowProfile a) : Prop :=
  ∀ z : profileDomain a, LatticeConjSymmetric (u z)

private theorem ConjProfile.add {u v : SlowProfile a} (hu : ConjProfile u) (hv : ConjProfile v) :
    ConjProfile (u + v) := by
  intro z q
  simp only [SlowProfile.add_apply, hu z q, hv z q, map_add]

private theorem ConjProfile.sub {u v : SlowProfile a} (hu : ConjProfile u) (hv : ConjProfile v) :
    ConjProfile (u - v) := by
  intro z q
  simp only [joint_sub_apply, hu z q, hv z q, map_sub]

private theorem ConjProfile.mul {u v : SlowProfile a} (hu : ConjProfile u) (hv : ConjProfile v) :
    ConjProfile (u * v) := by
  intro z q
  simp only [mul_apply, (hu z).conv (hv z) q]

private theorem conjProfile_zero : ConjProfile (0 : SlowProfile a) := by
  intro z q
  simp only [SlowProfile.zero_apply, map_zero]

private theorem conj_delta (r : ℝ) : LatticeConjSymmetric (fun q ↦ (r : ℂ) * latticeDelta q) := by
  intro q
  by_cases h : q = 0
  · subst q
    simp only [neg_zero, latticeDelta, ite_true, mul_one, Complex.conj_ofReal]
  · simp only [latticeDelta, ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), mul_zero, map_zero]

private theorem conjProfile_rat (r : ℚ) : ConjProfile (algebraMap ℚ (SlowProfile a) r) := by
  intro z
  have he (q : WaveLattice) :
      (algebraMap ℚ (SlowProfile a) r) z q = ((r : ℝ) : ℂ) * latticeDelta q := by
    rw [← mul_one (algebraMap ℚ (SlowProfile a) r), ← Algebra.smul_def, rat_smul_apply,
      one_apply, Complex.ofReal_ratCast]
  intro q
  rw [he, he]
  exact conj_delta (r : ℝ) q

private theorem conjProfile_two_mul {u : SlowProfile a} (hu : ConjProfile u) :
    ConjProfile (2 * u) := by
  rw [two_mul]
  exact hu.add hu

private theorem conjProfile_sum {ι : Type*} (I : Finset ι) (f : ι → SlowProfile a)
    (hf : ∀ j ∈ I, ConjProfile (f j)) : ConjProfile (∑ j ∈ I, f j) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact conjProfile_zero
  | insert j I hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private theorem ConjProfile.slow {u : SlowProfile a} (hu : ConjProfile u) (v : ProfilePoint) :
    ConjProfile (directionalDerivation v u) := by
  intro z q
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have he : Set.EqOn (fun y ↦ u.representative y (-q))
      (L ∘ fun y ↦ u.representative y q) (profileDomain a) := by
    intro y hy
    let w : profileDomain a := ⟨y, hy⟩
    change u.representative w (-q) = L (u.representative w q)
    rw [u.representative_apply w, u.representative_apply w]
    exact hu w q
  rw [SlowProfile.directionalDerivation_apply, SlowProfile.directionalDerivation_apply]
  have hx := fderivWithin_congr' (𝕜 := ℝ) he z.property
  rw [hx, L.fderivWithin_comp_left
    ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)
    (uniqueDiffOn_profile_domain a z z.property)]
  rfl

private theorem ConjProfile.fast {u : SlowProfile a} (hu : ConjProfile u)
    (k : ℕ) (v : ℝ × ℝ) (w : ℝ) : ConjProfile (fastDirectionalDerivation k v w u) := by
  intro z q
  rw [fastDirectionalDerivation_apply, fastDirectionalDerivation_apply]
  exact (hu z).mul_char_derivative_multiplier k v w q

private theorem conjProfile_log (κ : SlowProfile a) (R : ℕ → SlowProfile a) (n : ℕ)
    (hκ : ConjProfile κ) (hR : ∀ j ≤ n, ConjProfile (R j)) :
    ConjProfile (logCoeff κ R n) := by
  have hp (l m : ℕ) (hm : m ≤ n) :
      ConjProfile (cauchyPowCoeff (fun j ↦ κ * R j) l m) := by
    induction l generalizing m with
    | zero =>
      rw [cauchyPowCoeff_zero]
      split
      · intro z q
        simpa only [one_apply, Complex.ofReal_one, one_mul] using conj_delta 1 q
      · exact conjProfile_zero
    | succ l ih =>
      rw [cauchyPowCoeff_succ]
      exact conjProfile_sum _ _ fun j hj ↦
        (hκ.mul (hR j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm))).mul
          (ih (m - j) ((Nat.sub_le ..).trans hm))
  unfold logCoeff
  exact conjProfile_sum _ _ fun l _ ↦ (conjProfile_rat _).mul (hp l n le_rfl)

private theorem conjProfile_residual (ℓ : ℝ) (c : ℕ → ℝ)
    (G H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hG : ∀ j ≤ i, ConjProfile (G j)) (hH : ∀ j ≤ i - 2, ConjProfile (H j)) :
    ConjProfile (profileResidualCoeff (inwardProfileOperators a P d Λ)
      (kappa a) (ell a ℓ) i G H (radialPotentialCoeff a c ℓ)) := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let R := profileVelocity D G H Gb
  have hpot (j : ℕ) (hj : j ≤ i - 2) : ConjProfile (profilePotential G H Gb j) := by
    have hb : ConjProfile (Gb j) := by
      intro z q
      simp only [Gb, radialPotentialCoeff_apply]
      exact conj_delta (radialProfilePotentialCoeff c ℓ j z.val.1) q
    exact (hb.add (hH j hj)).add (hG j (hj.trans (Nat.sub_le ..)))
  have hvel (j : ℕ) (hj : j ≤ i) : ConjProfile (R j) := by
    unfold R profileVelocity
    apply ConjProfile.add
    · split
      · exact conjProfile_two_mul ((hG (j - 1) ((Nat.sub_le ..).trans hj)).fast d 0 1)
      · exact conjProfile_zero
    · split
      · exact conjProfile_two_mul ((hpot (j - 2) (Nat.sub_le_sub_right hj 2)).slow (1, 0, 0))
      · exact conjProfile_zero
  have hk : ConjProfile (kappa a) := fun z q ↦ by
    simp only [kappa_apply]
    exact conj_delta z.val.1 q
  have hlog : ConjProfile (logCoeff (kappa a) R i) :=
    conjProfile_log _ _ _ hk hvel
  have hlog' : ConjProfile (logCoeff (kappa a) R (i + 1)) := by
    rw [logCoeff_eq_truncate _ R (by simp [R, profileVelocity])]
    apply conjProfile_log _ _ _ hk
    intro j _
    unfold truncateProfile
    split
    · exact hvel j (by omega)
    · exact conjProfile_zero
  have hprincipal : ConjProfile (profilePrincipal D (G i)) := by
    intro z q
    simp only [D, inward_profile_principal_apply]
    exact LatticeConjSymmetric.mul_inward_symbol (hG i le_rfl z) P d Λ q
  have hmixed : ConjProfile (profileMixed D (G (i - 1))) := by
    unfold profileMixed
    exact ((conjProfile_two_mul (((hG _ (Nat.sub_le ..)).slow (1, 0, 0)).fast 0
      (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0)).add
      (((hG _ (Nat.sub_le ..)).slow (0, 1, 0)).fast 0 _ 0)).add
      (((hG _ (Nat.sub_le ..)).slow (0, 0, 1)).fast 0 _ 0)
  have hlap : ConjProfile (profileLaplacian D (profilePotential G H Gb (i - 2))) := by
    unfold profileLaplacian
    exact (((hpot _ le_rfl).slow (0, 1, 0)).slow (0, 1, 0)).add
      (((hpot _ le_rfl).slow (0, 0, 1)).slow (0, 0, 1))
  have hconstant : ConjProfile (if i = 2 then 2 * ell a ℓ else 0) := by
    split
    · exact conjProfile_two_mul (fun z q ↦ by
        simp only [ell_apply]
        exact conj_delta ℓ q)
    · exact conjProfile_zero
  change ConjProfile (profileResidualCoeff D (kappa a) (ell a ℓ) i G H Gb)
  unfold profileResidualCoeff
  rw [ite_eq_left (show 1 ≤ i by omega), ite_eq_left hi]
  exact (((((hprincipal.add hmixed).add ((conjProfile_rat _).mul hlap)).add
    (hlog.slow (1, 0, 0))).add (hlog'.fast d 0 1)).sub (hvel i le_rfl)).add hconstant

/-- The axial update adds the normalized radial primitive of the axial
projection of the original residual at order `i - 1`. -/
theorem inwardAxialPotentialUpdate_eq_add_axial_residual_primitive
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) {i : ℕ}
    (hi : 2 ≤ i)
    (hAngular : ∀ (z : profileDomain a) m, m.1 = 0 → F 0 z m = 0)
    (hprincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hH : ∀ (z : profileDomain a) m, m ≠ 0 → H (i - 2) z m = 0)
    (hGb : ∀ (z : profileDomain a) m, m ≠ 0 → Gb (i - 2) z m = 0) :
    inwardAxialPotentialUpdate P d Λ i F H Gb (i - 1) =
      F (i - 1) + radialPrimitive d (mask meanOscillationModes
        (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb)) := by
  rw [inwardAxialPotentialUpdate, Function.update_self]
  apply SlowProfile.ext
  intro z q
  rw [SlowProfile.add_apply, SlowProfile.add_apply, mask_apply, radialPrimitive_apply]
  by_cases hq : q ∈ meanOscillationModes
  · rw [indicator_of_notMem (show q ∉ meanOscillationModesᶜ from fun h ↦ h hq), zero_add,
      axial_mean_potential_apply, meanOscillation, latticeRadialPrimitive,
      mean_oscillation_rhs_apply_of_mem hq, latticeRadialPrimitive, mask_apply, indicator_of_mem hq,
      inward_axial_residual_eq_source hP hd ℓ F H Gb hi z hq (hAngular z) hprincipal hH hGb]
    have hv : quadValue q.2 ≠ 0 := fun he ↦ hq.2 (quad_value_injective (he.trans (by simp [quadValue])))
    have hdiv : ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hv (Nat.cast_ne_zero.mpr hd.ne'))
    have hden : -(2 : ℂ) * Complex.I * ((quadValue q.2 / (d : ℝ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by norm_num)) Complex.I_ne_zero) hdiv
    simp only [inwardProfileOperators, Derivation.coeFn_coe, two_mul, SlowProfile.add_apply,
      fastAxialDerivation_apply]
    apply (div_eq_iff hden).mpr
    rw [add_mul, div_mul_cancel₀ _ hden]
    ring
  · rw [indicator_of_mem (show q ∈ meanOscillationModesᶜ from hq),
      axial_mean_potential_apply_of_notMem _ _ _ _ z hq, latticeRadialPrimitive, mask_apply,
      indicator_of_notMem hq, zero_div]

/-- The normalized principal correction inherits rapidity from the projection
of the residual onto the nonzero lattice labels. -/
theorem rapid_inwardPrincipalCorrection_of_nonzero (hP : 0 < P) (hd : 0 < d)
    (E : SlowProfile a)
    (hE : RapidProfile a S (mask {q : WaveLattice | q ≠ 0} E).representative) :
    RapidProfile a S (inwardPrincipalCorrection P d Λ hP hd E).representative := by
  have he : inwardPrincipalCorrection P d Λ hP hd E =
      inwardPrincipalCorrection P d Λ hP hd (mask {q : WaveLattice | q ≠ 0} E) := by
    apply SlowProfile.ext
    intro z q
    by_cases hq : q = 0
    · subst q
      have hz : latticeInwardSymbol P d Λ 0 = 0 := by simp [latticeInwardSymbol, planarNormSq, quadValue]
      rw [inwardPrincipalCorrection_apply_of_resonant hP hd _ z hz,
        inwardPrincipalCorrection_apply_of_resonant hP hd _ z hz]
    · rw [inwardPrincipalCorrection_apply, inwardPrincipalCorrection_apply, mask_apply,
        indicator_of_mem (show q ∈ {q : WaveLattice | q ≠ 0} from hq)]
  rw [he, inwardPrincipalCorrection]
  exact rapid_divInwardSymbol (rapid_neg hE) P d Λ hP hd


private theorem conjProfile_mask {u : SlowProfile a} (hu : ConjProfile u)
    (T : Set WaveLattice) (hT : ∀ q : WaveLattice, -q ∈ T ↔ q ∈ T) :
    ConjProfile (mask T u) := by
  intro z
  rw [show (mask T u z : WaveLattice → ℂ) = T.indicator (u z) from funext (mask_apply T u z)]
  exact (hu z).indicator T hT

private theorem conjProfile_radialPrimitive {u : SlowProfile a}
    (hu : ConjProfile u) (d : ℕ) : ConjProfile (radialPrimitive d u) := by
  intro z q
  rw [radialPrimitive_apply, radialPrimitive_apply]
  exact (hu z).radial_primitive d q

/-- Each potential through the current order inherits rapidity and conjugate
symmetry under the three inward updates. The transport input here is the
velocity already constructed by the characteristic solver. -/
theorem inward_resonant_successor_estimates (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hAngular : ∀ (z : profileDomain a) m, m.1 = 0 → F 0 z m = 0)
    (hprincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j ≤ i, RapidProfile a S (F j).representative)
    (hFreal : ∀ j ≤ i, ∀ z : profileDomain a, LatticeConjSymmetric (F j z))
    (hHsupp : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j))
    (hHreal : ∀ j ≤ i - 2, ∀ z : profileDomain a, LatticeConjSymmetric (H j z))
    (U : SlowProfile a) (hU : RapidProfile a S U.representative)
    (hUreal : ∀ z : profileDomain a, LatticeConjSymmetric (U z)) :
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    let F' := inwardResonantSuccessor P d Λ hP hd ℓ i Fa H Gb U
    ∀ j ≤ i, RapidProfile a S (F' j).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric (F' j z) := by
  let Gb := radialPotentialCoeff a c ℓ
  let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
  let Fr := inwardResonantPotentialUpdate d i Fa U
  let D := inwardProfileOperators a P d Λ
  let E (G : ℕ → SlowProfile a) := profileResidualCoeff D (kappa a) (ell a ℓ) i G H Gb
  have hrapid (T : Set WaveLattice) (hT : 0 ∉ T) (G : ℕ → SlowProfile a)
      (hG : ∀ j ≤ i, RapidProfile a S (G j).representative) :
      RapidProfile a S (mask T (E G)).representative :=
    rapid_mask_inward_profileResidualCoeff P d Λ ℓ T hT G H Gb hi hG hHsupp
      (fun j _ ↦ radial_joint_support ℓ c j) hH
      (fun j _ ↦ hasPolynomialTimeGrowth_radialPotentialCoeff a c ℓ j)
  have hax : Fa (i - 1) = F (i - 1) + radialPrimitive d (mask meanOscillationModes (E F)) :=
    inwardAxialPotentialUpdate_eq_add_axial_residual_primitive hP hd ℓ F H Gb hi
      hAngular hprincipal (hHsupp _ le_rfl) (radial_joint_support ℓ c _)
  have hFa (j : ℕ) (hj : j ≤ i) : RapidProfile a S (Fa j).representative ∧ ConjProfile (Fa j) := by
    by_cases he : j = i - 1
    · subst j
      rw [hax]
      refine ⟨rapid_add (hF _ (Nat.sub_le ..))
        (rapid_radialPrimitive (hrapid _ axial_zero_notMem F hF) d), ?_⟩
      refine ConjProfile.add (hFreal _ (Nat.sub_le ..)) ?_
      apply conjProfile_radialPrimitive
        (conjProfile_mask (conjProfile_residual (P := P) (d := d) (Λ := Λ) ℓ c F H hi hFreal hHreal) _ _) d
      intro q
      change ((-q).1 = 0 ∧ (-q).2 ≠ 0) ↔ q.1 = 0 ∧ q.2 ≠ 0
      simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, neg_ne_zero]
    · have heq : Fa j = F j := Function.update_of_ne he _ _
      rw [heq]
      exact ⟨hF j hj, hFreal j hj⟩
  have hFr (j : ℕ) (hj : j ≤ i) : RapidProfile a S (Fr j).representative ∧ ConjProfile (Fr j) := by
    by_cases he : j = i - 1
    · subst j
      change RapidProfile a S
          (Function.update Fa (i - 1) (Fa (i - 1) + radialPrimitive d U) (i - 1)).representative ∧
        ConjProfile (Function.update Fa (i - 1) (Fa (i - 1) + radialPrimitive d U) (i - 1))
      rw [Function.update_self]
      exact ⟨rapid_add (hFa _ (Nat.sub_le ..)).1 (rapid_radialPrimitive hU d),
        (hFa _ (Nat.sub_le ..)).2.add (conjProfile_radialPrimitive hUreal d)⟩
    · have heq : Fr j = Fa j := Function.update_of_ne he _ _
      rw [heq]
      exact hFa j hj
  dsimp only
  intro j hj
  change RapidProfile a S (inwardPrincipalUpdate P d Λ hP hd ℓ i Fr H Gb j).representative ∧
    ConjProfile (inwardPrincipalUpdate P d Λ hP hd ℓ i Fr H Gb j)
  by_cases he : j = i
  · subst j
    refine ⟨?_, fun z ↦ inwardPrincipalUpdate_conjSymmetric hP hd ℓ i Fr H Gb z
      ((hFr i le_rfl).2 z) (conjProfile_residual (P := P) (d := d) (Λ := Λ) ℓ c Fr H hi
        (fun k hk ↦ (hFr k hk).2) hHreal z)⟩
    rw [inwardPrincipalUpdate_self]
    exact rapid_add (hFr i le_rfl).1 (rapid_inwardPrincipalCorrection_of_nonzero hP hd (E Fr)
      (hrapid {q : WaveLattice | q ≠ 0} (fun h ↦ h rfl) Fr (fun k hk ↦ (hFr k hk).1)))
  · rw [inwardPrincipalUpdate_of_ne hP hd ℓ Fr H Gb he]
    exact hFr j hj

/-- The joint Fourier constant of the oscillatory potential is preserved at
every index by the three normalized updates. -/
theorem inward_joint_successor_apply_zero (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (i : ℕ) (F H Gb : ℕ → SlowProfile a) (U : SlowProfile a)
    (j : ℕ) (z : profileDomain a) :
    inwardResonantSuccessor P d Λ hP hd ℓ i
      (inwardAxialPotentialUpdate P d Λ i F H Gb) H Gb U j z 0 = F j z 0 := by
  let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
  let Fr := inwardResonantPotentialUpdate d i Fa U
  have hz : latticeInwardSymbol P d Λ 0 = 0 := by
    simp [latticeInwardSymbol, planarNormSq, quadValue]
  change inwardPrincipalUpdate P d Λ hP hd ℓ i Fr H Gb j z 0 = _
  have hp : inwardPrincipalUpdate P d Λ hP hd ℓ i Fr H Gb j z 0 = Fr j z 0 := by
    by_cases h : j = i
    · subst j
      exact inwardPrincipalUpdate_apply_of_resonant hP hd ℓ i Fr H Gb z hz
    · rw [inwardPrincipalUpdate_of_ne hP hd ℓ Fr H Gb h]
  rw [hp]
  by_cases h : j = i - 1
  · subst j
    change Function.update Fa (i - 1) (Fa (i - 1) + radialPrimitive d U) (i - 1) z 0 = _
    rw [Function.update_self, SlowProfile.add_apply,
      radialPrimitive_apply_of_radial_label_eq_zero _ _ _ (by simp [quadValue]), add_zero]
    unfold Fa inwardAxialPotentialUpdate
    rw [Function.update_self, SlowProfile.add_apply, mask_apply,
      indicator_of_mem (show (0 : WaveLattice) ∈ meanOscillationModesᶜ from axial_zero_notMem),
      axial_mean_potential_apply_of_notMem _ _ _ _ z axial_zero_notMem, add_zero]
  · have hr : Fr j = Fa j := Function.update_of_ne h _ _
    have ha : Fa j = F j := Function.update_of_ne h _ _
    rw [hr, ha]

end PotentialEstimates

/-- Given the solved joint heat equation and the earlier potentials, construct
the order-`i` inward successor by the axial, characteristic, and principal
updates. Start the new coefficient at zero, then control all coefficients
through order `i` by the earlier potentials and the solved joint background. -/
theorem InitialProfile.inward_joint_successor
    {N Λ : ℕ} {a : ℝ} {S : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i) (hF₀ : F 0 = p.F0)
    (hFzero : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hFreal : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (F j z))
    (hHsupp : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j))
    (hHreal : ∀ j ≤ i - 2, ∀ z : profileDomain a, conj (H j z 0) = H j z 0)
    (hheat : ∀ z : profileDomain a,
      let A := incidentLabels hN hΛ
      let D := inwardProfileOperators a A.P A.d Λ
      let Gb := radialPotentialCoeff a c ℓ
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D F H Gb) (profileVelocity D 0 0 Gb) z) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    ∃ (F' : ℕ → SlowProfile a) (U : SlowProfile a),
      F' = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i
        (inwardAxialPotentialUpdate A.P A.d Λ i (Function.update F i 0) H Gb) H Gb U ∧
      profileResidualCoeff D (kappa a) (ell a ℓ) i F' H Gb = 0 ∧
      (∀ j < i, profileResidualCoeff D (kappa a) (ell a ℓ) j F' H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb ∧
        profileVelocity D F' H Gb j = profileVelocity D F H Gb j) ∧
      (∀ j, j ≠ i → j ≠ i - 1 → F' j = F j) ∧
      RapidProfile a S U.representative ∧
      (∀ z : profileDomain a, LatticeConjSymmetric (U z)) ∧
      (∀ (y : ℝ × ℝ) (q : WaveLattice), U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
      (∀ j ≤ i, RapidProfile a S (F' j).representative ∧
        ∀ z : profileDomain a, LatticeConjSymmetric (F' j z)) ∧
      (∀ (z : profileDomain a) q, latticeInwardSymbol A.P A.d Λ q = 0 → F' i z q = 0) ∧
      (∀ j, j ≠ i → ∀ z : profileDomain a, F' j z 0 = F j z 0) ∧
      (∀ (z : profileDomain a) q, q ∈ A.nonzeroAngularResonances →
        let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
        let Fa := inwardAxialPotentialUpdate A.P A.d Λ i (Function.update F i 0) H Gb
        directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
          b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation A.d
            ((2 * fastAxialDerivation A.d (F 0)) * U) z q =
          b * profileResidualCoeff D (kappa a) (ell a ℓ) i Fa H Gb z q) := by
  let A := incidentLabels hN hΛ
  let Gb := radialPotentialCoeff a c ℓ
  let D := inwardProfileOperators a A.P A.d Λ
  let G := Function.update F i (0 : SlowProfile a)
  have hGi : G i = 0 := Function.update_self _ _ _
  have hGF (j : ℕ) (hj : j ≠ i) : G j = F j := Function.update_of_ne hj _ _
  have hG₀ : G 0 = p.F0 := (hGF 0 (by omega)).trans hF₀
  have hIncident : profilePrincipal D (G 0) = 0 :=
    hG₀.symm ▸ p.profilePrincipal_F0_eq_zero
  have hAngular (z : profileDomain a) (q : WaveLattice) (hq : q.1 = 0) : G 0 z q = 0 := by
    rw [hG₀]
    exact not_not.mp fun h ↦ (p.support_F0 z h).2.1 hq
  have hG (j : ℕ) (hj : j ≤ i) : RapidProfile a S (G j).representative := by
    by_cases he : j = i
    · subst j
      rw [hGi]
      exact rapid_of_apply (RapidProfile.zero a S) SlowProfile.zero_apply
    · rw [hGF j he]
      exact hF j (lt_of_le_of_ne hj he)
  have hGreal (j : ℕ) (hj : j ≤ i) : ConjProfile (G j) := by
    by_cases he : j = i
    · subst j
      rw [hGi]
      exact conjProfile_zero
    · rw [hGF j he]
      exact hFreal j (lt_of_le_of_ne hj he)
  have hHsym (j : ℕ) (hj : j ≤ i - 2) (z : profileDomain a) : LatticeConjSymmetric (H j z) :=
    conj_symmetric_of_joint_support (hHsupp j hj z) (hHreal j hj z)
  have hR : RapidProfile a S (inwardResonantKnownResidual A ℓ i G H Gb).representative := by
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact rapid_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G H hi hIncident
      (fun j hj ↦ hG j hj.le) hHsupp hH
  have hreal (z : profileDomain a) :
      LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i G H Gb z) := by
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c G H hi
      hIncident (fun j hj ↦ hGreal j hj.le) hHsym z
  have hGheat (z : profileDomain a) :
      inwardChartHeatOperator (fun w ↦ (H (i - 2)).representative w 0) z =
        inwardJointHeatSource i (profileVelocity D G H Gb) (profileVelocity D 0 0 Gb) z := by
    rw [inward_joint_heat_source_eq_of_earlier_potentials (d := A.d) (Λ := Λ) A.P
      (F' := F) (H' := H) Gb (fun j hj ↦ hGF j (by omega)) (fun _ _ ↦ rfl) z]
    exact hheat z
  obtain ⟨hcancel, hpreserve, hcoeff, hU, hUreal, hinit⟩ :=
    p.inward_resonant_step_of_joint_heat hN hΛ hlam hcompact hquarter ha ℓ hc hrec
      G H hi hG₀ (fun j hj z ↦ by rw [hGF j (by omega)]; exact hFzero j hj z)
      (hHsupp _ le_rfl) hGheat hR hreal
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR
  refine ⟨_, U, rfl, hcancel, ?_, ?_, hU, hUreal, hinit, ?_, ?_, ?_, ?_⟩
  · intro j hj
    refine ⟨(hpreserve j hj).1.trans ?_, (hpreserve j hj).2.trans ?_⟩
    · change profileResidualCoeff D (kappa a) (ell a ℓ) j G H Gb =
        profileResidualCoeff D (kappa a) (ell a ℓ) j F H Gb
      rw [profileResidualCoeff_eq_add_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (fun k hk ↦ hGF k (hk.trans hj).ne), hGF j hj.ne, sub_self, add_zero]
    · exact profileVelocity_eq_of_agree_below D H Gb hj.le (fun k hk ↦ hGF k hk.ne)
  · exact fun j hj hj' ↦ (hcoeff j hj hj').trans (hGF j hj)
  · exact inward_resonant_successor_estimates A.P_pos A.d_pos ℓ c G H hi hAngular
      hIncident hG hGreal hHsupp hH hHsym U hU hUreal
  · intro z q hq
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ i G H Gb
    let Fr := inwardResonantPotentialUpdate A.d i Fa U
    change inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i Fr H Gb i z q = 0
    rw [inwardPrincipalUpdate_apply_of_resonant A.P_pos A.d_pos ℓ i Fr H Gb z hq]
    have hne : i ≠ i - 1 := by omega
    have hr : Fr i = Fa i := Function.update_of_ne hne _ _
    have hx : Fa i = G i := Function.update_of_ne hne _ _
    rw [hr, hx, hGi, SlowProfile.zero_apply]
  · intro j hj z
    rw [inward_joint_successor_apply_zero A.P_pos A.d_pos ℓ i G H Gb U j z, hGF j hj]
  · intro z q hq
    simpa only [hGF 0 (by omega)] using
      (p.inward_resonant_transport hN hΛ hlam hcompact hquarter ha ℓ i G H Gb hG₀ hR hreal z hq)

end

end NLW
