module

public import NLW.Angular.ResonantRapidity
public import NLW.Angular.ResonantUpdate
import NLW.Angular.ResidualIncrement
import NLW.Angular.ResonantLine
import NLW.Angular.OffIncidentSolution
import NLW.Angular.ProfileMultipliers

/-! # The known source for inward resonant transport

At a nonzero angular resonance the axial correction has zero linear contribution.
Its coupling to the incident wave also vanishes, since shifting a resonant label
by a nonzero axial label leaves the resonance set at that angular frequency.
-/

public section

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ} {S : Set (ℝ × ℝ)} {P d Λ : ℕ}

private theorem sub_apply_eq (u v : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (u - v) z q = u z q - v z q := by
  change eval z (u - v) q = _
  rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]

private theorem two_fast_apply (u : SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    (2 * fastAxialDerivation d u) z q =
      2 * ((Complex.I * (-((quadValue q.2 / (d : ℝ) : ℝ) : ℂ))) * u z q) := by
  rw [two_mul, SlowProfile.add_apply, two_mul, fastAxialDerivation_apply]

private theorem mul_apply_eq_zero_of_axial_support
    (hP : 0 < P) (hd : 0 < d) (u v : SlowProfile a) (z : profileDomain a)
    (hu : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → u z m = 0)
    (hv : ∀ m, m ∉ meanOscillationModes → v z m = 0)
    {q : WaveLattice} (hq : q.1 ≠ 0) (hr : latticeInwardSymbol P d Λ q = 0) :
    (u * v) z q = 0 := by
  rw [mul_apply, latticeConv]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  by_cases hm : latticeInwardSymbol P d Λ m = 0
  · have hnot : q - m ∉ meanOscillationModes := by
      intro hax
      have he : q.1 = m.1 := sub_eq_zero.mp hax.1
      have heq := lattice_eq_of_resonance_of_fst_eq hP hd hq hr hm he
      exact hax.2 (congrArg Prod.snd (sub_eq_zero.mpr heq : q - m = 0))
    rw [hv _ hnot, mul_zero]
  · rw [hu _ hm, zero_mul]

/-- The exact axial update leaves the known residual unchanged at every nonzero
angular resonance. The only support condition is the principal equation for
the incident input. -/
theorem inward_residual_axialPotentialUpdate_apply_of_angular_resonance
    (hP : 0 < P) (hd : 0 < d) (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (z : profileDomain a) {q : WaveLattice} (hq : q.1 ≠ 0)
    (hr : latticeInwardSymbol P d Λ q = 0) :
    let D := inwardProfileOperators a P d Λ
    profileResidualCoeff D (kappa a) (ell a ℓ) i (inwardAxialPotentialUpdate P d Λ i F H Gb)
        H Gb z q =
      profileResidualCoeff D (kappa a) (ell a ℓ) i F H Gb z q := by
  let R := profileVelocity (inwardProfileOperators a P d Λ) F H Gb
  let A := axialMeanPotential P d Λ i R (nonresonantModes P d Λ (R i)) (F (i - 2))
  let V := A - mask meanOscillationModes (F (i - 1))
  have hV (y : profileDomain a) (m : WaveLattice) (hm : m ∉ meanOscillationModes) :
      V y m = 0 := by
    simp only [V, A, sub_apply_eq, axial_mean_potential_apply_of_notMem (P := P) (d := d) (Λ := Λ) i R
        (nonresonantModes P d Λ (R i)) (F (i - 2)) y hm,
      mask_apply, Set.indicator_of_notMem hm, sub_zero]
  have hupdate : inwardAxialPotentialUpdate P d Λ i F H Gb (i - 1) = F (i - 1) + V := by
    unfold inwardAxialPotentialUpdate
    rw [Function.update_self]
    apply SlowProfile.ext
    intro y m
    by_cases hm : m ∈ meanOscillationModes
    · simp only [V, A, R, SlowProfile.add_apply, sub_apply_eq, mask_apply, Set.indicator_of_mem hm,
        Set.indicator_of_notMem (show m ∉ meanOscillationModesᶜ from fun h ↦ h hm), zero_add,
        add_sub_cancel]
    · simp only [V, A, R, SlowProfile.add_apply, sub_apply_eq, mask_apply, Set.indicator_of_notMem hm,
        Set.indicator_of_mem (show m ∈ meanOscillationModesᶜ from hm), sub_zero]
  have hstep := inward_profileResidualCoeff_eq_add_of_increment (P := P) (d := d) (Λ := Λ)
    ℓ (F := F) (F' := inwardAxialPotentialUpdate P d Λ i F H Gb) H Gb hi (V := V) (W := 0)
    (fun _ hj ↦ Function.update_of_ne hj.ne _ _) hupdate
    (by rw [inwardAxialPotentialUpdate, Function.update_of_ne (by omega : i ≠ i - 1), add_zero])
  have hqax : q ∉ meanOscillationModes := fun hm ↦ hq hm.1
  have hmixed : profileMixed (inwardProfileOperators a P d Λ) V z q = 0 := by
    simp only [profileMixed, inwardProfileOperators, Derivation.coeFn_coe, two_mul, SlowProfile.add_apply,
      fastTemporalDerivation_apply, fastSpatialDerivation₁_apply, fastSpatialDerivation₂_apply,
      kappaDerivation, spatialDerivation₁, spatialDerivation₂,
      V.directionalDerivation_apply_eq_zero _ q (fun y ↦ hV y q hqax) z, mul_zero, add_zero]
  have hcouple : ((2 * fastAxialDerivation d (F 0)) * (2 * fastAxialDerivation d V)) z q = 0 := by
    apply mul_apply_eq_zero_of_axial_support hP hd _ _ z _ _ hq hr
    · intro m hm
      have he := congrArg (fun u : SlowProfile a ↦ u z m) hIncident
      rw [inward_profile_principal_apply, SlowProfile.zero_apply] at he
      rw [two_fast_apply, (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hm),
        mul_zero, mul_zero]
    · intro m hm
      rw [two_fast_apply, hV z m hm, mul_zero, mul_zero]
  dsimp only at hstep ⊢
  rw [hstep]
  have hp : profilePrincipal (inwardProfileOperators a P d Λ) (0 : SlowProfile a) z q = 0 := by
    rw [inward_profile_principal_apply, SlowProfile.zero_apply, mul_zero]
  change (_ + (profilePrincipal (inwardProfileOperators a P d Λ) 0 + _ +
    kappa a ^ 2 * fastAxialDerivation d
      ((2 * fastAxialDerivation d (F 0)) * (2 * fastAxialDerivation d V)) -
    2 * fastAxialDerivation d V) : SlowProfile a) z q = _
  have hscaled (u : SlowProfile a) : (kappa a ^ 2 * u) z q = (z.val.1 : ℂ) ^ 2 * u z q := by
    rw [pow_two, mul_assoc]
    simp only [kappa, zeroMode_mul_apply, Function.comp_apply, Complex.ofRealCLM_apply, pow_two, mul_assoc]
  have hf : fastAxialDerivation d
      ((2 * fastAxialDerivation d (F 0)) * (2 * fastAxialDerivation d V)) z q = 0 := by
    rw [fastAxialDerivation_apply, hcouple, mul_zero]
  simp only [SlowProfile.add_apply, sub_apply_eq, hp, hmixed, hscaled, hf, two_fast_apply,
    hV z q hqax, mul_zero, add_zero, sub_zero]

/-- The actual residual after the axial update, projected onto the nonzero
angular resonances used by the characteristic solver. -/
@[expose] def inwardKnownResonantResidual (P d Λ : ℕ) (ℓ : ℝ) (c : ℕ → ℝ) (i : ℕ)
    (F H : ℕ → SlowProfile a) : SlowProfile a :=
  let Gb := radialPotentialCoeff a c ℓ
  let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
  mask {q : WaveLattice | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
    (profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i Fa H Gb)

/-- The projected residual agrees with the updated residual on the active labels
and vanishes elsewhere. -/
theorem inward_known_resonant_residual_apply (P d Λ : ℕ) (ℓ : ℝ) (c : ℕ → ℝ) (i : ℕ)
    (F H : ℕ → SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    inwardKnownResonantResidual P d Λ ℓ c i F H z q =
      if q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0 then
        profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i Fa H Gb z q
      else 0 := by
  dsimp only [inwardKnownResonantResidual]
  rw [mask_apply]
  split_ifs with h
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]

private theorem inward_known_resonant_residual_eq (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0) :
    let T := {m : WaveLattice | m.1 ≠ 0 ∧ latticeInwardSymbol P d Λ m = 0}
    let Gb := radialPotentialCoeff a c ℓ
    let E := profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb
    inwardKnownResonantResidual P d Λ ℓ c i F H = mask T E := by
  dsimp only
  apply SlowProfile.ext
  intro z q
  rw [inward_known_resonant_residual_apply, mask_apply]
  by_cases hq : q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0
  · rw [ite_eq_left hq, Set.indicator_of_mem hq,
      inward_residual_axialPotentialUpdate_apply_of_angular_resonance hP hd ℓ F H
        (radialPotentialCoeff a c ℓ) hi hIncident z hq.1 hq.2]
  · rw [ite_eq_right hq, Set.indicator_of_notMem hq]

/-- The exact known residual has rapid joint slow jets after the axial update. -/
theorem rapid_inward_known_resonant_residual (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) :
    RapidProfile a S (inwardKnownResonantResidual P d Λ ℓ c i F H).representative := by
  rw [inward_known_resonant_residual_eq hP hd ℓ c F H hi hIncident]
  exact rapid_mask_known_inward_resonant_residual P d Λ ℓ
    {q : WaveLattice | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
    (fun h ↦ h.1 rfl) (fun _ h ↦ h.2) F H _ hi hF hH₀
    (fun j _ z q hq ↦ by
      simp only [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero])
    hH (fun j _ ↦ hasPolynomialTimeGrowth_radialPotentialCoeff a c ℓ j)

/-- The known source in normalized transport units, after multiplication by the
squared characteristic speed. -/
@[expose] def inwardKnownResonantForcing (P d Λ : ℕ) (ℓ : ℝ) (c : ℕ → ℝ) (i : ℕ)
    (F H : ℕ → SlowProfile a) (z : ProfilePoint) (q : WaveLattice) : ℂ :=
  (planarNormSq (latticeVelocity Λ q.1) : ℂ) *
    (inwardKnownResonantResidual P d Λ ℓ c i F H).representative z q

/-- The normalized source is exactly the right side of the successor transport
equation on the active labels, and is zero elsewhere. -/
theorem inward_known_resonant_forcing_apply (P d Λ : ℕ) (ℓ : ℝ) (c : ℕ → ℝ) (i : ℕ)
    (F H : ℕ → SlowProfile a) (z : profileDomain a) (q : WaveLattice) :
    let Gb := radialPotentialCoeff a c ℓ
    let Fa := inwardAxialPotentialUpdate P d Λ i F H Gb
    inwardKnownResonantForcing P d Λ ℓ c i F H z q =
      if q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0 then
        (planarNormSq (latticeVelocity Λ q.1) : ℂ) *
          profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i Fa H Gb z q
      else 0 := by
  dsimp only [inwardKnownResonantForcing]
  rw [representative_apply _ z q, inward_known_resonant_residual_apply]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- Normalization by the squared speed preserves all rapid decay weights. -/
theorem rapid_inward_known_resonant_forcing (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j < i, RapidProfile a S (F j).representative)
    (hH₀ : ∀ j ≤ i - 2, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0)
    (hH : ∀ j ≤ i - 2, HasPolynomialTimeGrowth (H j)) :
    RapidProfile a S (inwardKnownResonantForcing P d Λ ℓ c i F H) :=
  (rapid_inward_known_resonant_residual hP hd ℓ c F H hi hIncident hF hH₀ hH).mul_lattice_damping Λ

open scoped ComplexConjugate

private def ConjProfile (u : SlowProfile a) : Prop :=
  ∀ z : profileDomain a, LatticeConjSymmetric (u z)

private theorem ConjProfile.add {u v : SlowProfile a} (hu : ConjProfile u) (hv : ConjProfile v) :
    ConjProfile (u + v) := by
  intro z q
  simp only [SlowProfile.add_apply, hu z q, hv z q, map_add]

private theorem ConjProfile.sub {u v : SlowProfile a} (hu : ConjProfile u) (hv : ConjProfile v) :
    ConjProfile (u - v) := by
  intro z q
  simp only [sub_apply_eq, hu z q, hv z q, map_sub]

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

private theorem conjProfile_residual_truncate (ℓ : ℝ) (c : ℕ → ℝ)
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i, ConjProfile (F j)) (hH : ∀ j ≤ i - 2, ConjProfile (H j)) :
    ConjProfile (profileResidualCoeff (inwardProfileOperators a P d Λ)
      (kappa a) (ell a ℓ) i (truncateProfile i F) H (radialPotentialCoeff a c ℓ)) := by
  let D := inwardProfileOperators a P d Λ
  let G := truncateProfile i F
  let Gb := radialPotentialCoeff a c ℓ
  let R := profileVelocity D G H Gb
  have hG (j : ℕ) : ConjProfile (G j) := by
    unfold G truncateProfile
    split
    · exact hF j (by assumption)
    · exact conjProfile_zero
  have hpot (j : ℕ) (hj : j ≤ i - 2) : ConjProfile (profilePotential G H Gb j) := by
    have hb : ConjProfile (Gb j) := by
      intro z q
      simp only [Gb, radialPotentialCoeff_apply]
      exact conj_delta (radialProfilePotentialCoeff c ℓ j z.val.1) q
    exact (hb.add (hH j hj)).add (hG j)
  have hvel (j : ℕ) (hj : j ≤ i) : ConjProfile (R j) := by
    unfold R profileVelocity
    apply ConjProfile.add
    · split
      · exact conjProfile_two_mul ((hG (j - 1)).fast d 0 1)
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
    exact LatticeConjSymmetric.mul_inward_symbol (hG i z) P d Λ q
  have hmixed : ConjProfile (profileMixed D (G (i - 1))) := by
    unfold profileMixed
    exact ((conjProfile_two_mul (((hG _).slow (1, 0, 0)).fast 0
      (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0)).add
      (((hG _).slow (0, 1, 0)).fast 0 _ 0)).add
      (((hG _).slow (0, 0, 1)).fast 0 _ 0)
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

/-- Conjugate symmetry of the earlier oscillatory and slow mean coefficients
passes to the exact projected residual. -/
theorem conj_symmetric_inward_known_resonant_residual (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (F j z))
    (hH : ∀ j ≤ i - 2, ∀ z : profileDomain a, LatticeConjSymmetric (H j z))
    (z : profileDomain a) :
    LatticeConjSymmetric ((inwardKnownResonantResidual P d Λ ℓ c i F H) z) := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let T := {q : WaveLattice | q.1 ≠ 0 ∧ latticeInwardSymbol P d Λ q = 0}
  let E := profileResidualCoeff D (kappa a) (ell a ℓ) i (truncateProfile i F) H Gb
  have hT (q : WaveLattice) : -q ∈ T ↔ q ∈ T := by
    simp only [T, Set.mem_ofPred_eq, Prod.fst_neg, neg_ne_zero, lattice_inward_symbol_neg]
  have he (q : WaveLattice) : inwardKnownResonantResidual P d Λ ℓ c i F H z q =
      T.indicator (E z) q := by
    rw [inward_known_resonant_residual_eq hP hd ℓ c F H hi hIncident, mask_apply]
    by_cases hq : q ∈ T
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
      have hdif := profileResidualCoeff_sub_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (F' := F) (F := truncateProfile i F)
        (fun j hj ↦ by rw [truncateProfile, ite_eq_left hj])
      have h := congrArg (fun u : SlowProfile a ↦ u z q) hdif
      dsimp only [D] at h
      rw [sub_apply_eq, inward_profile_principal_apply, hq.2, Complex.ofReal_zero, zero_mul] at h
      exact sub_eq_zero.mp h
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
  have hc : LatticeConjSymmetric (E z) :=
    conjProfile_residual_truncate (P := P) (d := d) (Λ := Λ) ℓ c F H hi hF hH z
  rw [funext he]
  exact LatticeConjSymmetric.indicator hc T hT

/-- The characteristic normalization also preserves conjugate symmetry. -/
theorem conj_symmetric_inward_known_resonant_forcing (hP : 0 < P) (hd : 0 < d)
    (ℓ : ℝ) (c : ℕ → ℝ) (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hIncident : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hF : ∀ j < i, ∀ z : profileDomain a, LatticeConjSymmetric (F j z))
    (hH : ∀ j ≤ i - 2, ∀ z : profileDomain a, LatticeConjSymmetric (H j z))
    (z : profileDomain a) :
    LatticeConjSymmetric (inwardKnownResonantForcing P d Λ ℓ c i F H z) := by
  have h := (conj_symmetric_inward_known_resonant_residual hP hd ℓ c F H hi hIncident hF hH z)
    |>.mul_lattice_damping Λ
  intro q
  simpa only [inwardKnownResonantForcing, representative_apply _ z] using h q

end

end NLW
