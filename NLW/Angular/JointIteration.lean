module

public import NLW.Angular.JointSuccessor

import NLW.Angular.ProfileMultipliers
import Mathlib.Tactic.Linarith

/-! # Finite joint inward iteration

Each joint heat equation takes its source from the earlier velocities.
The inward successor constructs the oscillatory potentials with stability across stages.
-/

public section

open Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

open SlowProfile

private theorem conj_directionalDerivation {a : ℝ} {u : SlowProfile a}
    (hu : ∀ z : profileDomain a, LatticeConjSymmetric (u z)) (v : ProfilePoint)
    (z : profileDomain a) : LatticeConjSymmetric (directionalDerivation v u z) := by
  intro q
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have he : EqOn (fun y ↦ u.representative y (-q))
      (L ∘ fun y ↦ u.representative y q) (profileDomain a) := by
    intro y hy
    let w : profileDomain a := ⟨y, hy⟩
    change u.representative w (-q) = L (u.representative w q)
    rw [u.representative_apply w, u.representative_apply w]
    exact hu w q
  rw [directionalDerivation_apply, directionalDerivation_apply,
    fderivWithin_congr' (𝕜 := ℝ) he z.property,
    L.fderivWithin_comp_left
      ((u.locallyRapid_representative.contDiffOn q).differentiableOn (by simp) z z.property)
      (uniqueDiffOn_profile_domain a z z.property)]
  rfl

private theorem conj_fastDirectionalDerivation {a : ℝ} {u : SlowProfile a}
    (d : ℕ) (v : ℝ × ℝ) (w : ℝ) {z : profileDomain a}
    (hu : LatticeConjSymmetric (u z)) :
    LatticeConjSymmetric (fastDirectionalDerivation d v w u z) := by
  intro q
  rw [fastDirectionalDerivation_apply, fastDirectionalDerivation_apply]
  exact hu.mul_char_derivative_multiplier d v w q

/-- The canonical first nonresonant correction has conjugate-symmetric slices. -/
theorem InitialProfile.conj_F1Nonresonant {N Λ : ℕ} {a : ℝ}
    {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ}
    (p : InitialProfile a labels lam) (z : profileDomain a) :
    LatticeConjSymmetric (p.F1Nonresonant z) := by
  let P := labels.P
  let d := labels.d
  have ht : LatticeConjSymmetric (fastTemporalDerivation P (kappaDerivation a p.F0) z) := conj_fastDirectionalDerivation 0 (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) 0
    (conj_directionalDerivation p.conj_F0 (1, 0, 0) z)
  have hx : LatticeConjSymmetric (fastSpatialDerivation₁ P Λ (spatialDerivation₁ a p.F0) z) :=
    conj_fastDirectionalDerivation 0 ((Λ : ℝ) / (P : ℝ), 0) 0
    (conj_directionalDerivation p.conj_F0 (0, 1, 0) z)
  have hy : LatticeConjSymmetric (fastSpatialDerivation₂ P Λ (spatialDerivation₂ a p.F0) z) :=
    conj_fastDirectionalDerivation 0 (0, (Λ : ℝ) / (P : ℝ)) 0
    (conj_directionalDerivation p.conj_F0 (0, 0, 1) z)
  have hax : LatticeConjSymmetric (fastAxialDerivation d p.qIn z) :=
    conj_fastDirectionalDerivation d 0 1 (p.conj_qIn z)
  have hconv := (p.conj_qIn z).conv hax
  have hquad (q : WaveLattice) :
      (kappa a ^ 2 * p.qIn * fastAxialDerivation d p.qIn) z q =
        (z.val.1 : ℂ) ^ 2 * latticeConv (p.qIn z) (fastAxialDerivation d p.qIn z) q := by
    rw [mul_assoc, pow_two, mul_assoc, kappa, zeroMode_mul_apply, zeroMode_mul_apply,
      mul_apply, pow_two, mul_assoc]
    rfl
  have hsub (f g : SlowProfile a) (q : WaveLattice) : (f - g) z q = f z q - g z q := by
    change eval z (f - g) q = _
    rw [map_sub, RapidSeries.sub_apply, eval_apply, eval_apply]
  have hforce : LatticeConjSymmetric (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn z) := by
    change LatticeConjSymmetric (firstInwardForcing P d Λ p.F0 p.qIn z)
    intro q
    simp only [firstInwardForcing, profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
      two_mul, add_apply, hsub, hquad, map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal,
      ht q, hx q, hy q, p.conj_qIn z q, hconv q]
  intro q
  simp only [InitialProfile.F1Nonresonant_apply, lattice_inward_symbol_neg, map_div₀, map_neg,
    Complex.conj_ofReal, hforce q]

/-- At order i, the residual vanishes through i and the top potential
coefficient is normalized on the resonant labels. -/
structure InwardJointStage {N Λ : ℕ} {a : ℝ} {labels : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (i : ℕ) : Prop where
  /-- The leading coefficient is the incident potential. -/
  leading : F 0 = p.F0
  /-- The oscillatory family has zero joint Fourier constant. -/
  joint_zero : ∀ j, ∀ z : profileDomain a, F j z 0 = 0
  /-- Every coefficient is rapid and conjugate-symmetric. -/
  regular : ∀ j, RapidProfile a (tsupport lam) (F j).representative ∧
    ∀ z : profileDomain a, LatticeConjSymmetric (F j z)
  /-- The full residual through the stage order vanishes. -/
  residual_zero : ∀ j ≤ i, profileResidualCoeff (inwardProfileOperators a labels.P labels.d Λ)
    (kappa a) (ell a ℓ) j F H Gb = 0
  /-- The top coefficient has only its nonresonant part. -/
  top_nonresonant : ∀ (z : profileDomain a) q, latticeInwardSymbol labels.P labels.d Λ q = 0 →
    F i z q = 0
  /-- Coefficients beyond the finite stage are zero. -/
  tail_zero : ∀ j > i, F j = 0

/-- The three normalized updates at order i, with the transport velocity
solving the forced resonant equation and having zero initial trace. -/
@[expose] def inward_joint_transition {N Λ : ℕ} {a : ℝ} (A : IncidentLabels N Λ)
    (S : Set (ℝ × ℝ)) (ℓ : ℝ) (i : ℕ) (F G H Gb : ℕ → SlowProfile a) : Prop :=
  let D := inwardProfileOperators a A.P A.d Λ
  let Fa := inwardAxialPotentialUpdate A.P A.d Λ i (Function.update F i 0) H Gb
  ∃ U : SlowProfile a,
    G = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa H Gb U ∧
    RapidProfile a S U.representative ∧
    (∀ z : profileDomain a, LatticeConjSymmetric (U z)) ∧
    (∀ (y : ℝ × ℝ) (q : WaveLattice), U ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
    ∀ (z : profileDomain a) q, q ∈ A.nonzeroAngularResonances →
      let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
      directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (z.val.1 : ℂ) ^ 2 * fastAxialDerivation A.d
          ((2 * fastAxialDerivation A.d (F 0)) * U) z q =
        b * profileResidualCoeff D (kappa a) (ell a ℓ) i Fa H Gb z q

private theorem regular_zero (a : ℝ) (S : Set (ℝ × ℝ)) :
    RapidProfile a S (0 : SlowProfile a).representative ∧
      ∀ z : profileDomain a, LatticeConjSymmetric ((0 : SlowProfile a) z) := by
  refine ⟨(RapidProfile.zero a S).congr ?_, fun z q ↦ ?_⟩
  · intro z hz
    funext q
    rw [(0 : SlowProfile a).representative_apply ⟨z, hz⟩, SlowProfile.zero_apply]
  · simp only [SlowProfile.zero_apply, map_zero]

private theorem inward_symbol_zero (P d Λ : ℕ) : latticeInwardSymbol P d Λ 0 = 0 := by
  simp [latticeInwardSymbol, planarNormSq, quadValue]

/-- First-order cancellation initializes the iteration with the incident
potential and its canonical nonresonant correction. -/
theorem InitialProfile.inward_joint_stage_one {N Λ : ℕ} {a : ℝ}
    {labels : IncidentLabels N Λ} {lam : ℝ × ℝ → ℝ} (p : InitialProfile a labels lam)
    (hforcing : resonantModes labels.P labels.d Λ
      (firstInwardForcing labels.P labels.d Λ p.F0 p.qIn) = 0)
    (ℓ : ℝ) (H Gb : ℕ → SlowProfile a) :
    ∃ F, InwardJointStage p ℓ F H Gb 1 := by
  let F : ℕ → SlowProfile a := fun j ↦ if j = 0 then p.F0 else if j = 1 then p.F1Nonresonant else 0
  have h₀ : F 0 = p.F0 := rfl
  have h₁ : F 1 = p.F1Nonresonant := rfl
  have htail (j : ℕ) (hj : 1 < j) : F j = 0 := by
    simp only [F, ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega)]
  refine ⟨F, h₀, ?_, ?_, ?_, ?_, htail⟩
  · intro j z
    rcases eq_or_ne j 0 with rfl | hj
    · rw [h₀]
      by_contra hn
      exact (p.support_F0 z hn).2.1 rfl
    rcases eq_or_ne j 1 with rfl | hj'
    · rw [h₁]
      exact p.F1Nonresonant_apply_of_resonant z (inward_symbol_zero _ _ _)
    · rw [htail j (by omega), SlowProfile.zero_apply]
  · intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [h₀]
      exact ⟨p.rapid_F0, p.conj_F0⟩
    rcases eq_or_ne j 1 with rfl | hj'
    · rw [h₁]
      exact ⟨p.rapid_F1Nonresonant, p.conj_F1Nonresonant⟩
    · rw [htail j (by omega)]
      exact regular_zero _ _
  · intro j hj
    rcases eq_or_ne j 0 with rfl | hj'
    · rw [profileResidualCoeff_zero, h₀]
      exact p.profilePrincipal_F0_eq_zero
    · obtain rfl : j = 1 := by omega
      exact (p.profileResidualCoeff_one_eq_resonantModes ℓ F H Gb h₀ h₁).trans hforcing
  · rw [h₁]
    exact fun z _ hq ↦ p.F1Nonresonant_apply_of_resonant z hq

/-- The actual incident family supplies first-order cancellation and the
transport quarter bound on a common slab whose left endpoint is nonnegative. -/
theorem exists_initial_profile_for_joint_iteration {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
        (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
        (∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
          |angularTemporal N k * incidentAmplitude N Λ lam y *
            burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4) ∧
        ∃ p : InitialProfile a A lam, resonantModes A.P A.d Λ
          (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 := by
  intro hN₀ A
  obtain ⟨δp, hδp, hp⟩ := exists_initial_profile hN hΛ
  obtain ⟨δw, hδw, hw⟩ := exists_incident_wave_family
    (show (4 : ℝ) ≤ (Λ : ℝ) by exact_mod_cast hΛ) hN
  obtain ⟨δq, hδq, hq⟩ := exists_incident_line_quarter_slab hΛ hN
  let a := max 0 (max (1 - δp) (max (1 - δw) (1 - δq)))
  have hp' : 1 - δp ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hw' : 1 - δw ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hq' : 1 - δq ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, le_max_left _ _, ?_, fun lam hlam hrange hjets ↦
    ⟨hq a hq' lam hrange, ?_⟩⟩
  · exact max_lt (by norm_num) (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
  obtain ⟨p⟩ := hp lam hlam hrange hjets
  let p' := p.restrictSlab hp'
  refine ⟨p', ?_⟩
  apply SlowProfile.ext
  intro z q
  rw [resonantModes_apply, SlowProfile.zero_apply]
  by_cases hs : latticeInwardSymbol A.P A.d Λ q = 0
  · rw [indicator_of_mem (show q ∈ {r | latticeInwardSymbol A.P A.d Λ r = 0} from hs)]
    by_cases hangular : q.1 = 0
    · exact p'.firstInwardForcing_apply_of_fst_eq_zero z hangular
    · let F : ℕ → SlowProfile a := fun _ ↦ p'.F0
      have hc := initial_residual_one_eq_zero hN₀ hΛ (hw lam hlam hrange)
        p' hw' 0 F 0 0 rfl z (show q ∈ A.nonzeroAngularResonances from ⟨hangular, hs⟩)
      rwa [p'.profileResidualCoeff_one_apply_of_resonant 0 F 0 0 rfl z hs] at hc
  · exact indicator_of_notMem
      (show q ∉ {r | latticeInwardSymbol A.P A.d Λ r = 0} from hs) _

/-- Given a sequence of real, joint-supported backgrounds with polynomial
growth, construct the inward stages through order M + 1. At order n + 2 the
heat compatibility is imposed along histories of normalized stages linked
by the three inward updates. Its source uses the velocity truncated
strictly below n + 2. The last stage is
one rapid conjugate-symmetric potential family cancelling all residuals
through M + 1 and satisfying the joint heat equations with those final
velocities. Completed potentials, the top principal term, residuals,
and velocities are stable in every later stage. -/
theorem InitialProfile.inward_joint_iteration
    {N Λ M : ℕ} {a : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (p : InitialProfile a (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (ℓ : ℝ) {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (H : ℕ → SlowProfile a) :
    let A := incidentLabels hN hΛ
    let D := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 →
    (∀ j < M, ∀ (z : profileDomain a) q, q ≠ 0 → H j z q = 0) →
    (∀ j < M, HasPolynomialTimeGrowth (H j)) →
    (∀ j < M, ∀ z : profileDomain a, conj (H j z 0) = H j z 0) →
    (∀ n < M, ∀ stages : ℕ → ℕ → SlowProfile a,
      (∀ m ≤ n, InwardJointStage p ℓ (stages m) H Gb (m + 1)) →
      (∀ m < n, inward_joint_transition A (tsupport lam) ℓ (m + 2)
        (stages m) (stages (m + 1)) H Gb) →
      ∀ z : profileDomain a, inwardChartHeatOperator (fun w ↦ (H n).representative w 0) z =
        inwardJointHeatSource (n + 2) (profileVelocity D (stages n) H Gb)
          (profileVelocity D 0 0 Gb) z) →
    ∃ stages : ℕ → ℕ → SlowProfile a,
      (∀ n ≤ M, InwardJointStage p ℓ (stages n) H Gb (n + 1)) ∧
      (∀ n < M, inward_joint_transition A (tsupport lam) ℓ (n + 2)
        (stages n) (stages (n + 1)) H Gb) ∧
      (∀ n m, n ≤ m → m ≤ M →
          (∀ j ≤ n, stages m j = stages n j) ∧
          (∀ j ≤ n + 1,
            profileResidualCoeff D (kappa a) (ell a ℓ) j (stages m) H Gb =
              profileResidualCoeff D (kappa a) (ell a ℓ) j (stages n) H Gb ∧
            profileVelocity D (stages m) H Gb j = profileVelocity D (stages n) H Gb j) ∧
          profilePrincipal D (stages m (n + 1)) = profilePrincipal D (stages n (n + 1))) ∧
      (∀ n < M, ∀ z : profileDomain a,
        inwardChartHeatOperator (fun w ↦ (H n).representative w 0) z =
          inwardJointHeatSource (n + 2) (profileVelocity D (stages M) H Gb)
            (profileVelocity D 0 0 Gb) z) := by
  intro A D Gb hbase hHsupp hH hHreal hheat
  suffices h : ∀ k ≤ M, ∃ stages : ℕ → ℕ → SlowProfile a,
      (∀ n ≤ k, InwardJointStage p ℓ (stages n) H Gb (n + 1)) ∧
      (∀ n < k, inward_joint_transition A (tsupport lam) ℓ (n + 2)
        (stages n) (stages (n + 1)) H Gb) ∧
      ∀ n m, n ≤ m → m ≤ k →
        (∀ j ≤ n, stages m j = stages n j) ∧
        (∀ j ≤ n + 1,
          profileResidualCoeff D (kappa a) (ell a ℓ) j (stages m) H Gb =
            profileResidualCoeff D (kappa a) (ell a ℓ) j (stages n) H Gb ∧
          profileVelocity D (stages m) H Gb j = profileVelocity D (stages n) H Gb j) from by
    obtain ⟨stages, hstages, htransition, hstable⟩ := h M le_rfl
    refine ⟨stages, hstages, htransition, ?_, ?_⟩
    · intro n m hnm hm
      obtain ⟨hcoef, hrv⟩ := hstable n m hnm hm
      refine ⟨hcoef, hrv, ?_⟩
      have he := profileResidualCoeff_eq_add_of_agree_below D (kappa a) (ell a ℓ) H Gb
        (i := n + 1) (fun j hj ↦ hcoef j (Nat.le_of_lt_succ hj))
      rw [(hstages m hm).residual_zero (n + 1) (Nat.add_le_add_right hnm 1),
        (hstages n (hnm.trans hm)).residual_zero (n + 1) le_rfl, zero_add] at he
      exact sub_eq_zero.mp he.symm
    · intro n hn z
      have hsrc := inward_joint_heat_source_eq_of_agree_below
        (R := profileVelocity D (stages n) H Gb) (R' := profileVelocity D (stages M) H Gb)
        (Rb := profileVelocity D 0 0 Gb) (Rb' := profileVelocity D 0 0 Gb)
        (i := n + 2)
        (fun j hj ↦ ((hstable n M hn.le le_rfl).2 j (Nat.le_of_lt_succ hj)).2.symm)
        (fun _ _ ↦ rfl) z
      exact (hheat n hn stages (fun m hm ↦ hstages m (hm.trans hn.le))
        (fun m hm ↦ htransition m (hm.trans hn)) z).trans hsrc
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨F, hF⟩ := p.inward_joint_stage_one hbase ℓ H Gb
    exact ⟨fun _ ↦ F, fun n hn ↦ by simpa only [Nat.eq_zero_of_le_zero hn] using hF,
      fun n hn ↦ (Nat.not_lt_zero n hn).elim,
      fun _ _ _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨stages, hstages, htransition, hstable⟩ := ih (by omega)
    let F := stages k
    have hF : InwardJointStage p ℓ F H Gb (k + 1) := hstages k le_rfl
    obtain ⟨G, U, hupdate, hcancel, hpreserve, hagree, hU, hUreal, hUinit, hregular,
        htop, hjoint, htransport⟩ :=
      p.inward_joint_successor hN hΛ hlam hcompact hquarter ha ℓ hc hrec F H
        (i := k + 2) (by omega) hF.leading (fun j _ ↦ hF.joint_zero j)
        (fun j _ ↦ (hF.regular j).1) (fun j _ ↦ (hF.regular j).2)
        (fun j hj ↦ hHsupp j (by omega)) (fun j hj ↦ hH j (by omega))
        (fun j hj ↦ hHreal j (by omega))
        (by simpa only [Nat.add_sub_cancel] using hheat k (by omega) stages hstages htransition)
    have hearly (j : ℕ) (hj : j ≤ k) : G j = F j := hagree j (by omega) (by omega)
    have htail (j : ℕ) (hj : k + 2 < j) : G j = 0 :=
      (hagree j (by omega) (by omega)).trans (hF.tail_zero j (by omega))
    have hG : InwardJointStage p ℓ G H Gb (k + 2) := by
      refine ⟨(hearly 0 (Nat.zero_le _)).trans hF.leading, ?_, ?_, ?_, htop, htail⟩
      · intro j z
        rcases eq_or_ne j (k + 2) with rfl | hj
        · exact htop z 0 (inward_symbol_zero _ _ _)
        · exact (hjoint j hj z).trans (hF.joint_zero j z)
      · intro j
        by_cases hj : j ≤ k + 2
        · exact hregular j hj
        · rw [htail j (by omega)]
          exact regular_zero _ _
      · intro j hj
        rcases eq_or_lt_of_le hj with rfl | hj'
        · exact hcancel
        · exact (hpreserve j hj').1.trans (hF.residual_zero j (by omega))
    refine ⟨Function.update stages (k + 1) G, ?_, ?_, ?_⟩
    · intro n hn
      rcases eq_or_lt_of_le hn with rfl | hn'
      · rw [Function.update_self]
        exact hG
      · rw [Function.update_of_ne hn'.ne]
        exact hstages n (by omega)
    · intro n hn
      rw [Function.update_of_ne hn.ne]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hn'
      · rw [Function.update_self]
        exact ⟨U, hupdate, hU, hUreal, hUinit, htransport⟩
      · rw [Function.update_of_ne (show n + 1 ≠ k + 1 by omega)]
        exact htransition n hn'
    · intro n m hnm hm
      rcases eq_or_lt_of_le hm with rfl | hm'
      · rw [Function.update_self]
        rcases eq_or_lt_of_le hnm with rfl | hn'
        · rw [Function.update_self]
          exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
        · rw [Function.update_of_ne hn'.ne]
          obtain ⟨hcoef, hrv⟩ := hstable n k (by omega) le_rfl
          exact ⟨fun j hj ↦ (hearly j (by omega)).trans (hcoef j hj),
            fun j hj ↦ ⟨(hpreserve j (by omega)).1.trans (hrv j hj).1,
              (hpreserve j (by omega)).2.trans (hrv j hj).2⟩⟩
      · rw [Function.update_of_ne hm'.ne, Function.update_of_ne (lt_of_le_of_lt hnm hm').ne]
        exact hstable n m hnm (by omega)

end NLW
