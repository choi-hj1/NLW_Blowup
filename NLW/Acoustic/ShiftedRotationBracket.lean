module

public import NLW.Acoustic.ShiftedProjectedWordEnergy
public import NLW.Acoustic.TorusSphereProjectionSobolev
import all NLW.Acoustic.TorusSphereProjectionSobolev
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # Lie brackets of the shifted acoustic trial generators -/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators ContDiff

/-- Structure constants for the cyclic rotation fields in the order
`(0,1), (1,2), (2,0)`, before scaling by the inverse radius. -/
@[expose] def cyclicRotationBracket (i j k : Fin 3) : ℝ :=
  if j = i + 1 ∧ k = j + 1 then -1
  else if i = j + 1 ∧ k = i + 1 then 1 else 0

/-- Structure constants for rotations scaled by the inverse radius. -/
@[expose] noncomputable def shiftedAcousticRotationBracket (J : ℝ) (i j k : Fin 3) : ℝ :=
  J⁻¹ * cyclicRotationBracket i j k

private noncomputable def cyclicRotationField (i : Fin 3) : Space →L[ℝ] Space :=
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let p := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ)
  (p i).smulRight (b (i + 1)) - (p (i + 1)).smulRight (b i)

private theorem cyclicRotationField_apply (i : Fin 3) (x : Space) :
    cyclicRotationField i x =
      x i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        x (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i := rfl

private theorem cyclic_rotation_field_commutator (i j : Fin 3) (x : Space) :
    cyclicRotationField j (cyclicRotationField i x) -
      cyclicRotationField i (cyclicRotationField j x) =
      ∑ k, cyclicRotationBracket i j k • cyclicRotationField k x := by
  apply PiLp.ext
  intro l
  simp only [cyclicRotationField_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    norm_num [cyclicRotationBracket, Fin.reduceAdd]

/-- The rotation commutator on a smooth ambient representative. The order of
the two linear fields reverses when they act by differentiation. -/
theorem cyclic_angular_derivative_commutator {P : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (i j : Fin 3) (x : Space) :
    angularDerivative i (i + 1) (angularDerivative j (j + 1) P) x -
      angularDerivative j (j + 1) (angularDerivative i (i + 1) P) x =
      ∑ k, cyclicRotationBracket i j k * angularDerivative k (k + 1) P x := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ P) x := (ContDiff.differentiable hfd (by simp)) x
  have hsym := (hP.contDiffAt (x := x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ ∞)
  change fderiv ℝ (fun y => fderiv ℝ P y (cyclicRotationField j y)) x (cyclicRotationField i x) -
    fderiv ℝ (fun y => fderiv ℝ P y (cyclicRotationField i y)) x (cyclicRotationField j x) =
    ∑ k, cyclicRotationBracket i j k * fderiv ℝ P x (cyclicRotationField k x)
  rw [fderiv_clm_apply hdf (cyclicRotationField j).differentiableAt,
    fderiv_clm_apply hdf (cyclicRotationField i).differentiableAt]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.fderiv]
  rw [hsym.eq (cyclicRotationField i x) (cyclicRotationField j x)]
  rw [add_sub_add_right_eq_sub, ← map_sub, cyclic_rotation_field_commutator, map_sum]
  simp only [map_smul, smul_eq_mul]

local notation "ScalarSection" => Lp ℝ 2 outerTransverseMeasure
local notation "G" => torusSphereTrialGenerator
local notation "Letter" => ShiftedAcousticTangentialLetter

private def modePhase (a : Fin 2) : ℝ × ℝ :=
  if a = 0 then (1, 0) else (0, 1)

private def modeSign (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def modeFrequency (k : ℤ × ℤ) (a : Fin 2) : ℝ :=
  2 * Real.pi * ((k.1 : ℝ) * (modePhase a).1 + (k.2 : ℝ) * (modePhase a).2)

private def modeLetterBool (i : Letter) (b : Bool) : Bool :=
  i.elim (fun _ => !b) (fun _ => b)

private noncomputable def modeLetterScale (J : ℝ) (k : ℤ × ℤ) (b : Bool) (i : Letter) : ℝ :=
  i.elim (fun a => modeSign b * modeFrequency k a) (fun _ => J⁻¹)

private noncomputable abbrev modeLetterField (i : Letter) (P : Space → ℝ) : Space → ℝ :=
  i.elim (fun _ => P) (fun a => angularDerivative a (a + 1) P)

private theorem contDiff_modeLetterField (i : Letter) {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (modeLetterField i P) := by
  cases i with
  | inl a => exact hP
  | inr a => exact contDiff_angular_derivative hP a (a + 1)

private def restrictSmooth {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) : C(UnitSphere, ℝ) :=
  ⟨fun x => P x, hP.continuous.comp continuous_subtypeVal⟩

private theorem trial_mode_deriv {N : ℕ} (J : ℝ) (i : Letter)
    (k : ℤ × ℤ) (b : Bool) {P : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (u : torusSphereTrialL2 N) (c : ℝ)
    (hu : (u : ScalarSection) = c • modeL2 k b (restrictSmooth hP)) :
    (G N J i u : ScalarSection) =
      (c * modeLetterScale J k b i) •
        modeL2 k (modeLetterBool i b) (restrictSmooth (contDiff_modeLetterField i hP)) := by
  have h := hasDerivAt_torusSphereTrialGenerator N J i u
  rw [hu] at h
  apply h.unique
  cases i with
  | inl a =>
    simpa only [modeL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, modeLetterScale,
      modeLetterBool, modeLetterField, Sum.elim_inl, modeSign, modeFrequency, modePhase,
      shiftedAcousticTangentialPhase, shiftedAcousticTangentialRotation, map_smul, smul_smul] using
      (hasDerivAt_torusSphereMode_angle k b (modePhase a) (restrictSmooth hP)).fun_const_smul c
  | inr a =>
    simpa only [modeL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, modeLetterScale,
      modeLetterBool, Sum.elim_inr, restrictSmooth, modeLetterField,
      shiftedAcousticTangentialPhase, shiftedAcousticTangentialRotation, map_smul, smul_smul] using
      (hasDerivAt_torusSphereMode_rotation k b J a (a + 1) (ne_fin_three_succ a) hP).fun_const_smul c

private theorem trial_mode_commutator {N : ℕ} (J : ℝ) (i j : Letter)
    (k : ℤ × ℤ) (b : Bool) {P : Space → ℝ} (hP : ContDiff ℝ ∞ P)
    (u : torusSphereTrialL2 N) (hu : (u : ScalarSection) = modeL2 k b (restrictSmooth hP)) :
    (G N J i (G N J j u) : ScalarSection) - (G N J j (G N J i u) : ScalarSection) =
      ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l •
        (G N J l u : ScalarSection) := by
  have h₁ (i : Letter) := trial_mode_deriv J i k b hP u 1 (by simpa only [one_smul] using hu)
  simp only [one_mul] at h₁
  have h₂ (i j : Letter) :=
    trial_mode_deriv J i k (modeLetterBool j b) (contDiff_modeLetterField j hP)
      (G N J j u) (modeLetterScale J k b j) (h₁ j)
  simp_rw [h₂, h₁]
  cases i with
  | inl a =>
    cases j with
    | inl d =>
      simp only [shiftedAcousticTangentialBracket, zero_smul, Finset.sum_const_zero,
        modeLetterScale, modeLetterBool, modeLetterField, Sum.elim_inl, Bool.not_not, sub_eq_zero]
      congr 1
      ring
    | inr d =>
      simp only [shiftedAcousticTangentialBracket, zero_smul, Finset.sum_const_zero,
        modeLetterScale, modeLetterBool, modeLetterField, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
      rw [mul_comm J⁻¹]
  | inr a =>
    cases j with
    | inl d =>
      simp only [shiftedAcousticTangentialBracket, zero_smul, Finset.sum_const_zero,
        modeLetterScale, modeLetterBool, modeLetterField, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
      rw [mul_comm J⁻¹]
    | inr d =>
      rw [Fintype.sum_sum_type]
      simp only [shiftedAcousticTangentialBracket, zero_smul, Finset.sum_const_zero, zero_add,
        modeLetterScale, modeLetterBool, modeLetterField, Sum.elim_inr, shiftedAcousticRotationBracket]
      let q (a : Fin 3) := restrictSmooth (contDiff_angular_derivative hP a (a + 1))
      let q₂ (a d : Fin 3) := restrictSmooth
        (contDiff_angular_derivative (contDiff_angular_derivative hP d (d + 1)) a (a + 1))
      have hq : q₂ a d - q₂ d a = ∑ l, cyclicRotationBracket a d l • q l := by
        apply ContinuousMap.ext
        intro x
        simpa only [sub_apply, sum_apply, smul_apply, q, q₂, restrictSmooth,
          ContinuousMap.coe_mk, smul_eq_mul] using
          cyclic_angular_derivative_commutator hP a d (x : Space)
      have hscale (l : Fin 3) : J⁻¹ * cyclicRotationBracket a d l * J⁻¹ =
          J⁻¹ * J⁻¹ * cyclicRotationBracket a d l := mul_right_comm _ _ _
      simpa only [map_sub, map_sum, map_smul, smul_sub, Finset.smul_sum, smul_smul,
        hscale, mul_assoc, q, q₂] using
        congrArg (fun f => J⁻¹ • (J⁻¹ • modeL2 k b f)) hq

private theorem scalar_trial_commutator (N : ℕ) (J : ℝ) (i j : Letter)
    (u : torusSphereTrialL2 N) :
    G N J i (G N J j u) = G N J j (G N J i u) +
      ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l • G N J l u := by
  let V := torusSphereTrialL2 N
  let B : V →ₗ[ℝ] V :=
    (G N J i).comp (G N J j) - (G N J j).comp (G N J i) -
      ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l • G N J l
  have hB (v : V) : B v = 0 ↔
      (G N J i (G N J j v) : ScalarSection) - (G N J j (G N J i v) : ScalarSection) =
        ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l •
          (G N J l v : ScalarSection) := by
    rw [show B v = G N J i (G N J j v) - G N J j (G N J i v) -
      ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l •
        G N J l v by simp only [B, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.sum_apply, LinearMap.smul_apply], sub_eq_zero]
    rw [← SetLike.coe_eq_coe]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum]
  suffices h : B u = 0 by
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul]
    exact sub_eq_iff_eq_add'.mp ((hB u).mp h)
  let L : C(OuterTorus × UnitSphere, ℝ) →ₗ[ℝ] ScalarSection :=
    (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).toLinearMap
  let lift (g : C(OuterTorus × UnitSphere, ℝ)) (hg : g ∈ torusSphereTrial N) : V :=
    ⟨L g, ⟨g, hg, rfl⟩⟩
  have hz (g : C(OuterTorus × UnitSphere, ℝ)) (hg : g ∈ torusSphereTrial N) :
      B (lift g hg) = 0 := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, b, l, P, hP, _, _, _, rfl⟩ := hg
      exact (hB _).mpr (trial_mode_commutator J i j k b hP.contDiff _ rfl)
    | zero =>
      rw [show lift 0 (Submodule.zero_mem _) = 0 from Subtype.ext (map_zero L), map_zero]
    | add f g hf hg h₁ h₂ =>
      rw [show lift (f + g) (Submodule.add_mem _ hf hg) = lift f hf + lift g hg
        from Subtype.ext (map_add L f g), map_add, h₁, h₂, add_zero]
    | smul c f hf h =>
      rw [show lift (c • f) (Submodule.smul_mem _ c hf) = c • lift f hf
        from Subtype.ext (map_smul L c f), map_smul, h, smul_zero]
  obtain ⟨g, hg, he⟩ := u.property
  exact (Subtype.ext he : lift g hg = u) ▸ hz g hg

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "D" => shiftedAcousticTrialTangentialDeriv

private def trialComponent {N : ℕ} (a : Fin 6) (u : shiftedAcousticTrial N) :
    torusSphereTrialL2 N :=
  ⟨(u : H) a, (mem_shiftedAcousticTrial_iff N (u : H)).mp u.property a⟩

private theorem trialComponent_deriv {N : ℕ} (J : ℝ) (i : Letter)
    (a : Fin 6) (u : shiftedAcousticTrial N) :
    trialComponent a (D N J i u) = G N J i (trialComponent a u) := by
  apply Subtype.ext
  have h := hasShiftedAcousticTangentialDeriv_trial N J i u
  have hd := (PiLp.proj 2 (fun _ : Fin 6 => ScalarSection) (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt 0 h
  exact hd.unique (hasDerivAt_torusSphereTrialGenerator N J i (trialComponent a u))

/-- The concrete shifted Galerkin generators satisfy the rotation bracket
with the inverse-radius structure constants. Both torus generators commute
with every tangential generator. -/
theorem shiftedAcousticTrialTangentialDeriv_bracket (N : ℕ) (J : ℝ)
    (i j : Letter) (u : shiftedAcousticTrial N) :
    D N J i (D N J j u) = D N J j (D N J i u) +
      ∑ l, shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J) i j l • D N J l u := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  have h := congrArg Subtype.val (scalar_trial_commutator N J i j (trialComponent a u))
  simp_rw [← trialComponent_deriv] at h
  have hsum (f : Letter → H) : (∑ l, f l) a = ∑ l, f l a := by
    simpa only [PiLp.proj_apply] using
      map_sum (PiLp.proj 2 (fun _ : Fin 6 => ScalarSection) (𝕜 := ℝ) a) f Finset.univ
  simpa only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, PiLp.add_apply,
    PiLp.smul_apply, hsum, trialComponent] using h

end NLW
