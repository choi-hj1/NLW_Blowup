module

public import NLW.Acoustic.FiniteNonlinearGalerkin
public import NLW.Acoustic.ShiftedProjectedMassInversion

import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Acoustic.FiniteTrialSphereWords
import NLW.Acoustic.OuterTorusSquareSobolev
import NLW.Angular.RoundSlowTameMass
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial Sobolev embedding for finite acoustic trials -/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "L" => ShiftedAcousticTangentialLetter

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lpNorm_two_sq {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem norm_sq_lp_eq_integral {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} (g : Lp ℝ 2 μ) {f : Y → ℝ} (he : g =ᵐ[μ] f) :
    ‖g‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_two_sq (Lp.aestronglyMeasurable g)]
  exact integral_congr_ae (he.mono fun y hy => congrArg (fun a : ℝ => ‖a‖ ^ 2) hy)

private theorem hasDerivAt_trialLift_phase₀ (N : ℕ) (J : ℝ)
    (u : shiftedAcousticTrial N) (i : Fin 6) (s t : ℝ) (y : UnitSphere) :
    HasDerivAt (fun r : ℝ => shiftedAcousticTrialLift N i u ((↑r, ↑t), y))
      (shiftedAcousticTrialLift N i (D N J (Sum.inl 0) u) ((↑s, ↑t), y)) s := by
  let x : X := ((↑s, ↑t), y)
  have hd := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_shiftedAcousticTrialLift N J (Sum.inl 0) u i)
  have hs : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
  have hd' : HasDerivAt
      (fun r => shiftedAcousticTrialLift N i u
        (torusSphereTransform (shiftedAcousticTangentialPhase (Sum.inl 0) r)
          (shiftedAcousticTangentialRotation J (Sum.inl 0) r) x))
      (shiftedAcousticTrialLift N i (D N J (Sum.inl 0) u) x) (s - s) := by
    rw [sub_self]
    exact hd
  have hh := hd'.comp s (h := fun r : ℝ => r - s) hs
  convert hh using 1
  · funext r
    change shiftedAcousticTrialLift N i u ((↑r, ↑t), y) =
      shiftedAcousticTrialLift N i u
        (torusSphereTransform (shiftedAcousticTangentialPhase (Sum.inl 0) (r - s))
          (shiftedAcousticTangentialRotation J (Sum.inl 0) (r - s)) x)
    congr 1
    change ((↑r, ↑t), y) =
      (((↑s : UnitAddCircle), (↑t : UnitAddCircle)) + outerPhaseShift (1, 0) (r - s), y)
    simp only [outerPhaseShift, one_mul, zero_mul, AddCircle.coe_zero, Prod.mk_add_mk,
      add_zero, ← AddCircle.coe_add, add_comm s (r - s), sub_add_cancel]
  · simp only [x, mul_one]

private theorem hasDerivAt_trialLift_phase₁ (N : ℕ) (J : ℝ)
    (u : shiftedAcousticTrial N) (i : Fin 6) (s t : ℝ) (y : UnitSphere) :
    HasDerivAt (fun r : ℝ => shiftedAcousticTrialLift N i u ((↑s, ↑r), y))
      (shiftedAcousticTrialLift N i (D N J (Sum.inl 1) u) ((↑s, ↑t), y)) t := by
  let x : X := ((↑s, ↑t), y)
  have hd := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_shiftedAcousticTrialLift N J (Sum.inl 1) u i)
  have ht : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id t).sub_const t
  have hd' : HasDerivAt
      (fun r => shiftedAcousticTrialLift N i u
        (torusSphereTransform (shiftedAcousticTangentialPhase (Sum.inl 1) r)
          (shiftedAcousticTangentialRotation J (Sum.inl 1) r) x))
      (shiftedAcousticTrialLift N i (D N J (Sum.inl 1) u) x) (t - t) := by
    rw [sub_self]
    exact hd
  have hh := hd'.comp t (h := fun r : ℝ => r - t) ht
  convert hh using 1
  · funext r
    change shiftedAcousticTrialLift N i u ((↑s, ↑r), y) =
      shiftedAcousticTrialLift N i u
        (torusSphereTransform (shiftedAcousticTangentialPhase (Sum.inl 1) (r - t))
          (shiftedAcousticTangentialRotation J (Sum.inl 1) (r - t)) x)
    congr 1
    change ((↑s, ↑r), y) =
      (((↑s : UnitAddCircle), (↑t : UnitAddCircle)) + outerPhaseShift (0, 1) (r - t), y)
    simp only [outerPhaseShift, one_mul, zero_mul, AddCircle.coe_zero, Prod.mk_add_mk,
      add_zero, ← AddCircle.coe_add, add_comm t (r - t), sub_add_cancel]
  · simp only [x, mul_one]

private theorem integral_sq_trialLift (N : ℕ) (u : shiftedAcousticTrial N) (i : Fin 6) :
    (∫ x, ‖shiftedAcousticTrialLift N i u x‖ ^ 2 ∂outerTransverseMeasure) ≤ ‖u‖ ^ 2 := by
  have he := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    outerTransverseMeasure (shiftedAcousticTrialLift N i u)
  rw [toLp_shiftedAcousticTrialLift] at he
  rw [← norm_sq_lp_eq_integral _ he]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u : H) i) _

private theorem integrable_sq_trialLift (N : ℕ) (u : shiftedAcousticTrial N) (i : Fin 6) :
    Integrable (fun x => ‖shiftedAcousticTrialLift N i u x‖ ^ 2) outerTransverseMeasure :=
  ((shiftedAcousticTrialLift N i u).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem integral_torus_sq_trialLift_le (N : ℕ) (u : shiftedAcousticTrial N) (i : Fin 6) :
    (∫ y, ∫ θ, ‖shiftedAcousticTrialLift N i u (θ, y)‖ ^ 2 ∂outerTorusMeasure ∂sphereProb) ≤
      ‖u‖ ^ 2 := by
  have hi := integrable_sq_trialLift N u i
  change Integrable _ (outerTorusMeasure.prod sphereProb) at hi
  rw [← integral_prod_symm _ hi]
  exact integral_sq_trialLift N u i

private theorem integrate_torus_square_trialLift (N : ℕ) (J : ℝ)
    (u : shiftedAcousticTrial N) (i : Fin 6) (θ : OuterTorus) {B : ℝ}
    (h₀ : ‖u‖ ≤ B) (h₁ : ‖D N J (Sum.inl 0) u‖ ≤ B) (h₂ : ‖D N J (Sum.inl 1) u‖ ≤ B)
    (h₁₂ : ‖D N J (Sum.inl 0) (D N J (Sum.inl 1) u)‖ ≤ B) :
    (∫ y, ‖shiftedAcousticTrialLift N i u (θ, y)‖ ^ 2 ∂sphereProb) ≤ (4 * B) ^ 2 := by
  let u₁ := D N J (Sum.inl 0) u
  let u₂ := D N J (Sum.inl 1) u
  let u₁₂ := D N J (Sum.inl 0) u₂
  let F (v : shiftedAcousticTrial N) (y : UnitSphere) (q : OuterTorus) :=
    shiftedAcousticTrialLift N i v (q, y)
  let I (v : shiftedAcousticTrial N) (y : UnitSphere) :=
    ∫ q, ‖F v y q‖ ^ 2 ∂outerTorusMeasure
  have hcont (v : shiftedAcousticTrial N) (y : UnitSphere) : Continuous (F v y) :=
    (shiftedAcousticTrialLift N i v).continuous.comp (continuous_id.prodMk continuous_const)
  have hpoint (y : UnitSphere) :
      ‖F u y θ‖ ^ 2 ≤ 4 * (I u y + I u₁ y + I u₂ y + I u₁₂ y) := by
    have hs := norm_le_outer_torus_square_sobolev
      (hcont u y) (hcont u₁ y) (hcont u₂ y) (hcont u₁₂ y)
      (fun s t => hasDerivAt_trialLift_phase₀ N J u i s t y)
      (fun s t => hasDerivAt_trialLift_phase₁ N J u i s t y)
      (fun s t => hasDerivAt_trialLift_phase₀ N J u₂ i s t y) θ
    let a := lpNorm (F u y) 2 outerTorusMeasure
    let b := lpNorm (F u₁ y) 2 outerTorusMeasure
    let c := lpNorm (F u₂ y) 2 outerTorusMeasure
    let d := lpNorm (F u₁₂ y) 2 outerTorusMeasure
    change ‖F u y θ‖ ≤ a + b + c + d at hs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have habcd : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have hsquare (v : shiftedAcousticTrial N) : lpNorm (F v y) 2 outerTorusMeasure ^ 2 = I v y :=
      lpNorm_two_sq (hcont v y).aestronglyMeasurable
    simpa only [a, b, c, d, hsquare] using hsq.trans habcd
  have hi (v : shiftedAcousticTrial N) : Integrable (I v) sphereProb := by
    have hv := integrable_sq_trialLift N v i
    change Integrable _ (outerTorusMeasure.prod sphereProb) at hv
    exact hv.integral_prod_right
  have hleft : Integrable (fun y => ‖F u y θ‖ ^ 2) sphereProb :=
    (((shiftedAcousticTrialLift N i u).continuous.comp
      (continuous_const.prodMk continuous_id)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hleft
    ((((hi u).add (hi u₁)).add (hi u₂)).add (hi u₁₂) |>.const_mul 4) hpoint
  rw [integral_const_mul, integral_add' (((hi u).add (hi u₁)).add (hi u₂)) (hi u₁₂),
    integral_add' ((hi u).add (hi u₁)) (hi u₂), integral_add' (hi u) (hi u₁)] at h
  have hterm (v : shiftedAcousticTrial N) (hv : ‖v‖ ≤ B) :
      (∫ y, I v y ∂sphereProb) ≤ B ^ 2 :=
    (integral_torus_sq_trialLift_le N v i).trans (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  nlinarith only [h, hterm u h₀, hterm u₁ h₁, hterm u₂ h₂, hterm u₁₂ h₁₂]

private theorem trial_word_append (N : ℕ) (J : ℝ) (v w : List L) (u : shiftedAcousticTrial N) :
    graphTangentialWord (D N J) (v ++ w) u =
      graphTangentialWord (D N J) v (graphTangentialWord (D N J) w u) := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    simp only [List.cons_append, graphTangentialWord, ContinuousLinearMap.comp_apply, ih]

private theorem norm_trialLift_le_of_words (N : ℕ) {J : ℝ} (hJ : 4 ≤ J)
    (u : shiftedAcousticTrial N) (i : Fin 6) (x : X) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ v : List L, v.length ≤ 4 → ‖graphTangentialWord (D N J) v u‖ ≤ B) :
    ‖shiftedAcousticTrialLift N i u x‖ ≤ (536 * √(4 * Real.pi * J ^ 2)) * B := by
  obtain ⟨f, hf, he, hwords⟩ :=
    exists_contDiff_sphere_extension_with_words_of_mem_torusSphereTrial
      (shiftedAcousticTrialLift_mem N u i) x.1
  have hL2 (q : List (Fin 3 × Fin 3)) (hq : q.length ≤ 2) :
      roundPhysicalWordL2 J q hf ≤ √(4 * Real.pi * J ^ 2) * (4 * B) := by
    obtain ⟨c, v, hc, hv, heq⟩ := hwords J q
    let l : List L := v.map Sum.inr
    let z := graphTangentialWord (D N J) l u
    have hl : l.length ≤ 2 := (List.length_map _).le.trans (hv.trans hq)
    have hz (p : List L) (hp : p.length ≤ 2) :
        ‖graphTangentialWord (D N J) p z‖ ≤ B := by
      change ‖graphTangentialWord (D N J) p (graphTangentialWord (D N J) l u)‖ ≤ B
      rw [← trial_word_append]
      exact hw (p ++ l) (by rw [List.length_append]; omega)
    have hslice := integrate_torus_square_trialLift N J z i x.1
      (hz [] (by decide)) (hz [Sum.inl 0] (by decide)) (hz [Sum.inl 1] (by decide))
      (hz [Sum.inl 0, Sum.inl 1] (by decide))
    let g := scaledAngularWord J q f
    have hg : Continuous g := (contDiff_scaledAngularWord J q hf).continuous
    have heq' (y : UnitSphere) : g y = c * shiftedAcousticTrialLift N i z (x.1, y) :=
      (heq y).trans (congrArg (c * ·)
        (shiftedAcousticRepresentativeWord_trial N J l u i (x.1, y)))
    have hc' : ‖c‖ ≤ 1 := by
      rcases hc with rfl | rfl | rfl <;> simp
    have hsq : ‖roundSphereL2 hg‖ ^ 2 ≤ (4 * B) ^ 2 := by
      rw [norm_sq_lp_eq_integral _ (coe_roundSphereL2 hg)]
      refine le_trans (integral_mono ?_ ?_ (fun y => ?_)) hslice
      · exact ((hg.comp continuous_subtypeVal).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (((shiftedAcousticTrialLift N i z).continuous.comp
          (continuous_const.prodMk continuous_id)).norm.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      · apply pow_le_pow_left₀ (norm_nonneg _)
        rw [heq' y, norm_mul]
        exact (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hB)).mp hsq) (Real.sqrt_nonneg _)
  have h := norm_scaledAngularWord_le_roundPhysicalL2 hJ [] hf
    (fun q hq => hL2 q (by simpa only [List.length_nil, zero_add] using hq)) x.2
  change ‖f x.2‖ ≤ _ at h
  rw [he x.2, Prod.eta] at h
  exact h.trans_eq (by ring)

/-- Four tangential orders control the supremum norm of the undifferentiated
array lift, with a constant depending only on the sphere radius. -/
theorem norm_shiftedAcousticTrialArrayLift_le {N : ℕ} {J : ℝ} (hJ : 4 ≤ J)
    (u : shiftedAcousticTrial N) :
    ‖shiftedAcousticTrialArrayLift N u‖ ≤
      (536 * √(4 * Real.pi * J ^ 2)) * shiftedProjectedWordNorm J 4 u := by
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  change ‖shiftedAcousticTrialLift N i u x‖ ≤ _
  exact norm_trialLift_le_of_words N hJ u i x (Real.sqrt_nonneg _)
    (fun _ hv => norm_shifted_projected_word_le_word_norm hv u)

/-- The supremum norm of a lifted trial word costs four additional tangential
orders. The constant is independent of the cutoff and of the word. -/
theorem norm_shiftedAcousticTrialArrayLift_word_le {N : ℕ} {J : ℝ} (hJ : 4 ≤ J)
    (w : List L) (u : shiftedAcousticTrial N) :
    ‖shiftedAcousticTrialArrayLift N (graphTangentialWord (D N J) w u)‖ ≤
      (536 * √(4 * Real.pi * J ^ 2)) * shiftedProjectedWordNorm J (w.length + 4) u := by
  apply (ContinuousMap.norm_le _ (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  change ‖shiftedAcousticTrialLift N i (graphTangentialWord (D N J) w u) x‖ ≤ _
  apply norm_trialLift_le_of_words N hJ _ _ _ (Real.sqrt_nonneg _)
  intro v hv
  rw [← trial_word_append]
  exact norm_shifted_projected_word_le_word_norm (by rw [List.length_append]; omega) u

/-- The same cutoff-independent estimate at any point of the phase torus
and sphere. -/
theorem norm_shiftedAcousticTrialArrayLift_word_apply_le {N : ℕ} {J : ℝ} (hJ : 4 ≤ J)
    (w : List L) (u : shiftedAcousticTrial N) (x : X) :
    ‖shiftedAcousticTrialArrayLift N (graphTangentialWord (D N J) w u) x‖ ≤
      (536 * √(4 * Real.pi * J ^ 2)) * shiftedProjectedWordNorm J (w.length + 4) u :=
  ((shiftedAcousticTrialArrayLift N (graphTangentialWord (D N J) w u)).norm_coe_le_norm x).trans
    (norm_shiftedAcousticTrialArrayLift_word_le hJ w u)

end NLW
