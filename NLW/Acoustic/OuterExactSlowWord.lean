module

public import NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterSlowMixedWord
import all NLW.Acoustic.OuterExactModelCurrent
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed words of functions of finite regularity without torus dependence

Section 6.3, for the proof of (6.9). The solutions of Lemma 4.7 have finite regularity. For a
function of class `C^N` of the time and the sphere, the words through order `N` are again time
derivatives of words of the rotations, so that the mixed bounds of the lemma give the bounds of the
words in the letters (6.8).

The results summarized here hold under the hypotheses of `OuterSlowMixedAt.outerExact_wordsAt`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter
local notation "X" => OuterTorus × UnitSphere
local notation "ω" => mixedWordWeight

/-- Words of a function which does not depend on the angles do not depend on them. -/
private theorem word_angle {J : ℝ} {F : Phys → ℝ} (hF : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space),
    F (t, (θ, x)) = F (t, (θ', x))) (w : List MixedLetter) (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space) :
    dampingAmbientWord J F w (t, (θ, x)) = dampingAmbientWord J F w (t, (θ', x)) := by
  induction w generalizing t θ θ' x with
  | nil => exact hF t θ θ' x
  | cons j w ih =>
    let c : Phys := (0, (θ' - θ, 0))
    have h : (fun z ↦ dampingAmbientWord J F w (z + c)) = dampingAmbientWord J F w := by
      funext z
      have hz : z + c = (z.1, (z.2.1 + (θ' - θ), z.2.2)) := by
        refine Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))
      rw [hz]
      exact ih z.1 _ _ z.2.2
    have hp : ((t, (θ, x)) : Phys) + c = (t, (θ', x)) := by
      refine Prod.ext (add_zero _) (Prod.ext ?_ (add_zero _))
      exact add_sub_cancel θ θ'
    have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := dampingAmbientWord J F w) (x := ((t, (θ, x)) : Phys)) c
    rw [h, hp] at hd
    change fderiv ℝ (dampingAmbientWord J F w) (t, (θ, x)) _ = fderiv ℝ (dampingAmbientWord J F w) (t, (θ', x)) _
    rw [hd]
    rcases j with _ | (i | i) <;> rfl

private theorem word_torus {J : ℝ} {F : Phys → ℝ} (hF : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space),
    F (t, (θ, x)) = F (t, (θ', x))) (w : List MixedLetter) (i : Fin 2) :
    dampingAmbientWord J F (some (.inl i) :: w) = fun _ ↦ 0 := by
  funext z
  let H := dampingAmbientWord J F w
  change fderiv ℝ H z (0, (tracePhaseVelocity i, 0)) = 0
  by_cases hd : DifferentiableAt ℝ H z
  · have hl : HasDerivAt (fun r : ℝ ↦ z + r • ((0, (tracePhaseVelocity i, 0)) : Phys))
        (0, (tracePhaseVelocity i, 0)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, (tracePhaseVelocity i, 0)) : Phys)).const_add z
    have hf : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • ((0, (tracePhaseVelocity i, 0)) : Phys)) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    have hc : (H ∘ fun r : ℝ ↦ z + r • ((0, (tracePhaseVelocity i, 0)) : Phys)) = fun _ ↦ H z := by
      funext r
      have hz : z + r • ((0, (tracePhaseVelocity i, 0)) : Phys) =
          (z.1, (z.2.1 + r • tracePhaseVelocity i, z.2.2)) := by
        refine Prod.ext (by simp) (Prod.ext rfl (by simp))
      change H (z + r • _) = H z
      rw [hz]
      exact word_angle hF w z.1 _ _ z.2.2
    have h := hf.comp_hasDerivAt (0 : ℝ) hl
    rw [hc] at h
    exact h.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

private theorem word_zero (J : ℝ) (w : List MixedLetter) :
    dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
  induction w with
  | nil => rfl
  | cons j w ih => funext z; simp [dampingAmbientWord, ih]

/-- A word with a torus letter vanishes. -/
private theorem word_torus_mem {J : ℝ} {F : Phys → ℝ} (hF : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space),
    F (t, (θ, x)) = F (t, (θ', x))) {w : List MixedLetter} {i : Fin 2} (hw : some (.inl i) ∈ w) :
    dampingAmbientWord J F w = fun _ ↦ 0 := by
  induction w with
  | nil => exact absurd hw (by simp)
  | cons j w ih =>
    by_cases h : some (.inl i) ∈ w
    · have h' : dampingAmbientWord J F (j :: w) = dampingAmbientWord J (dampingAmbientWord J F w) [j] := rfl
      rw [h', ih h]
      exact word_zero J [j]
    · obtain rfl : some (.inl i) = j := (List.mem_cons.mp hw).resolve_right h
      exact word_torus hF w i

private theorem word_sort_finite {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F) (l : ShiftedAcousticTangentialLetter)
    (n : ℕ) (w : List MixedLetter) (h : n + w.length + 1 ≤ N) :
    dampingAmbientWord J F (some l :: (List.replicate n none ++ w)) =
      dampingAmbientWord J F (List.replicate n none ++ some l :: w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    have hc : ContDiff ℝ 2 (dampingAmbientWord J F (List.replicate n none ++ w)) :=
      contDiff_dampingAmbientWord J hF _ (by simp; omega)
    have h₁ : dampingAmbientWord J F (some l :: none :: (List.replicate n none ++ w)) =
        dampingAmbientWord J F (none :: some l :: (List.replicate n none ++ w)) :=
      funext fun z ↦ (word_none_comm (Q := J) hc l z).symm
    rw [h₁]
    funext q
    simp only [dampingAmbientWord] at ih ⊢
    rw [← ih (by omega)]

private theorem word_sorted_finite {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F)
    (w : List MixedLetter) (hN : w.length ≤ N)
    (hw : ∀ i, some (.inl i) ∉ w) : ∃ (n : ℕ) (r : List (Fin 3)), n + r.length = w.length ∧
      (∀ lam tau : ℝ, mixedWordWeight lam tau w = tau ^ n * lam ^ r.length) ∧
      dampingAmbientWord J F w =
        dampingAmbientWord J F (List.replicate n none ++ outerSlowRotationLetters r) := by
  induction w with
  | nil => exact ⟨0, [], rfl, fun _ _ ↦ by simp [mixedWordWeight], rfl⟩
  | cons j w ih =>
    simp only [List.length_cons] at hN
    obtain ⟨n, r, h₁, h₂, h₃⟩ := ih (by omega) fun i h ↦ hw i (List.mem_cons_of_mem _ h)
    have h₄ (j : MixedLetter) : dampingAmbientWord J F (j :: w) =
        dampingAmbientWord J F (j :: (List.replicate n none ++ outerSlowRotationLetters r)) := by
      funext q
      simp only [dampingAmbientWord, h₃]
    rcases j with _ | (i | i)
    · refine ⟨n + 1, r, by simp only [List.length_cons]; omega, fun lam tau ↦ ?_, h₄ _⟩
      rw [mixedWordWeight, h₂, pow_succ]
      ring
    · exact absurd List.mem_cons_self (hw i)
    · have hlen : (outerSlowRotationLetters r).length = r.length := List.length_map _
      refine ⟨n, i :: r, by simp only [List.length_cons]; omega, fun lam tau ↦ ?_,
        (h₄ _).trans (word_sort_finite hF _ n _ (by rw [hlen]; omega))⟩
      rw [mixedWordWeight, h₂, List.length_cons, pow_succ]
      ring

private theorem time_word_finite {J : ℝ} {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F) (n : ℕ)
    (w : List MixedLetter) (h : n + w.length ≤ N) (t : ℝ) (x : E) :
    dampingAmbientWord J F (List.replicate n none ++ w) (t, x) =
      iteratedDeriv n (fun s ↦ dampingAmbientWord J F w (s, x)) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, List.replicate_succ, List.cons_append]
    have h₁ : iteratedDeriv n (fun s ↦ dampingAmbientWord J F w (s, x)) =
        fun s ↦ dampingAmbientWord J F (List.replicate n none ++ w) (s, x) :=
      funext fun s ↦ (ih (by omega) s).symm
    rw [h₁]
    have hc : ContDiff ℝ 1 (dampingAmbientWord J F (List.replicate n none ++ w)) :=
      contDiff_dampingAmbientWord J hF _ (by simp; omega)
    have hd := (hc.differentiable (by simp) (t, x)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm

/-- One rotation on the sphere through the word of an ambient function of class `C¹`. -/
private theorem sphere_letter {J : ℝ} (hJ : 0 < J) {F : Phys → ℝ} (hF : ContDiff ℝ 1 F)
    (hFa : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space), F (t, (θ, x)) = F (t, (θ', x))) (i : Fin 3) (t : ℝ)
    (θ : ℝ × ℝ) (y : UnitSphere) :
    J⁻¹ * sphereAngularDerivative i (i + 1) (fun z ↦ F (t, (θ, (z : Space)))) y =
      dampingAmbientWord J F [some (.inr i)] (t, (θ, (y : Space))) := by
  have hFp : DampingPeriodic F := fun t θ y ↦ ⟨hFa _ _ _ _, hFa _ _ _ _⟩
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have h := hasMixedJets_dampingDescend J (t - 1) (t + 1) (k := 1) (by exact_mod_cast hF) hFp []
    (by simp) (some (.inr i)) t ⟨by linarith, by linarith⟩ x
  have hv : dampingDescend (dampingAmbientWord J F [some (.inr i)]) t x =
      dampingAmbientWord J F [some (.inr i)] (t, (θ, (y : Space))) := (hFp.word _).descend_eq t θ y
  have hfun : (fun r : ℝ ↦ dampingDescend (dampingAmbientWord J F []) (mixedCurve 1 J (some (.inr i)) t x r).1
      (mixedCurve 1 J (some (.inr i)) t x r).2) = fun r ↦ F (t, (θ, ((sphereMap (rotPlane i (i + 1)
        (ne_fin_three_succ i) (J⁻¹ * r)) y : UnitSphere) : Space))) := by
    funext r
    have hflow : (mixedCurve 1 J (some (.inr i)) t x r).2 = (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)),
        sphereMap (rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * r)) y) := by
      refine Prod.ext ?_ rfl
      simp [mixedCurve, finiteAcousticTangentialFlow, shiftedAcousticTangentialPhase, torusSphereTransform, x]
    rw [hflow]
    exact hFp.descend_eq t θ (sphereMap (rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * r)) y)
  replace h : HasDerivAt (fun r ↦ F (t, (θ, ((sphereMap (rotPlane i (i + 1)
      (ne_fin_three_succ i) (J⁻¹ * r)) y : UnitSphere) : Space))))
        (dampingAmbientWord J F [some (.inr i)] (t, (θ, (y : Space)))) 0 := by
    rw [← hfun, ← hv]
    exact h
  have h' : HasDerivAt (fun s : ℝ ↦ F (t, (θ, ((sphereMap (rotPlane i (i + 1)
      (ne_fin_three_succ i) s) y : UnitSphere) : Space))))
        (dampingAmbientWord J F [some (.inr i)] (t, (θ, (y : Space))) * J) 0 := by
    have hs : HasDerivAt (fun s : ℝ ↦ J * s) J 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul J
    have h₀ := HasDerivAt.comp (h₂ := fun r ↦ F (t, (θ, ((sphereMap (rotPlane i (i + 1)
      (ne_fin_three_succ i) (J⁻¹ * r)) y : UnitSphere) : Space)))) (h := fun s : ℝ ↦ J * s) (0 : ℝ)
        (by rw [mul_zero]; exact h) hs
    refine h₀.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [Function.comp_apply]
    rw [inv_mul_cancel_left₀ hJ.ne']
  rw [sphereAngularDerivative, dite_eq_left (ne_fin_three_succ i), h'.deriv]
  field_simp

private theorem rotation_word_finite {J : ℝ} (hJ : 0 < J) {F : Phys → ℝ} {N : ℕ} (hF : ContDiff ℝ N F)
    (hFa : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space), F (t, (θ, x)) = F (t, (θ', x)))
    (r : List (Fin 3)) (hr : r.length ≤ N) (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
    dampingAmbientWord J F (outerSlowRotationLetters r) (t, (θ, (y : Space))) =
      scaledSphereWord J (outerSlowRotationPlanes r) (fun z ↦ F (t, (θ, (z : Space)))) y := by
  induction r generalizing y with
  | nil => rfl
  | cons i r ih =>
    simp only [List.length_cons] at hr
    have hlen : (outerSlowRotationLetters r).length = r.length := List.length_map _
    have hc : ContDiff ℝ 1 (dampingAmbientWord J F (outerSlowRotationLetters r)) :=
      contDiff_dampingAmbientWord J hF _ (by rw [hlen]; omega)
    have h := sphere_letter hJ hc (word_angle hFa _) i t θ y
    change dampingAmbientWord J (dampingAmbientWord J F (outerSlowRotationLetters r)) [some (.inr i)] _ =
      J⁻¹ * sphereAngularDerivative i (i + 1)
        (scaledSphereWord J (outerSlowRotationPlanes r) (fun z ↦ F (t, (θ, (z : Space))))) y
    rw [← h]
    exact congrArg (fun f ↦ J⁻¹ * sphereAngularDerivative i (i + 1) f y) (funext fun z ↦ ih (by omega) z)

/-- The mixed bounds of Lemma 4.7 give the weighted word bounds, for a function of the time and the
sphere of class `C^n` only. -/
theorem OuterSlowMixedAt.outerExact_wordsAt {ε C₀ J s : ℝ} {n : ℕ} {v : ℝ × Space → ℝ} {y : UnitSphere}
    (h : OuterSlowMixedAt ε C₀ (ε * J) n v s y) (hv : ContDiff ℝ n v) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hJ : 0 < J) (hC₀ : 0 ≤ C₀) (hs : ε ^ 2 ≤ s) : OuterSlowWordsAt ε C₀ J n v s y := by
  intro θ w hw₀ hw
  have hτ : 0 < ε ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  let F : Phys → ℝ := fun z ↦ v (z.1, z.2.2)
  have hF : ContDiff ℝ n F := hv.comp (contDiff_fst.prodMk contDiff_snd.snd)
  have hFa : ∀ (t : ℝ) (θ θ' : ℝ × ℝ) (x : Space), F (t, (θ, x)) = F (t, (θ', x)) := fun _ _ _ _ ↦ rfl
  change ω _ _ w * |dampingAmbientWord J F w (s, (θ, (y : Space)))| ≤ _
  by_cases htor : ∃ i, some (.inl i) ∈ w
  · obtain ⟨i, hi⟩ := htor
    rw [word_torus_mem hFa hi, abs_zero, mul_zero]
    positivity
  obtain ⟨m, r, h₁, h₂, h₃⟩ := word_sorted_finite (J := J) hF w hw (not_exists.mp htor)
  have hlen : (outerSlowRotationPlanes r).length = r.length := List.length_map _
  have hlen' : (outerSlowRotationLetters r).length = r.length := List.length_map _
  rw [h₂, h₃, time_word_finite hF m _ (by rw [hlen']; omega)]
  have hsc : (fun t ↦ dampingAmbientWord J F (outerSlowRotationLetters r) (t, (θ, (y : Space)))) =
      fun t ↦ ε ^ r.length *
        scaledSphereWord (ε * J) (outerSlowRotationPlanes r) (fun x ↦ v (t, (x : Space))) y := by
    funext t
    rw [rotation_word_finite hJ hF hFa r (by omega) t θ y, word_scale hε.ne' J, hlen]
  rw [hsc, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
  have hb := h m (outerSlowRotationPlanes r) (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hsm : C₀ * ε ^ 2 / s ^ m ≤ C₀ * ε ^ 2 / (ε ^ 2) ^ m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (sq_nonneg ε) hs m)
  have hcast : (1 : ℝ) ≤ m + r.length := by exact_mod_cast (by omega : 1 ≤ m + r.length)
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr₀ : (0 : ℝ) ≤ r.length := Nat.cast_nonneg _
  have hpow : (ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
      (ε ^ r.length * (ε ^ 2 / (ε ^ 2) ^ m)) =
        ε ^ (9 / 4 * m + 1 / 2 * r.length + (r.length + (2 - 2 * m)) : ℝ) := by
    rw [Real.rpow_add hε, Real.rpow_add hε, Real.rpow_add hε, Real.rpow_sub hε, Real.rpow_mul hε.le,
      Real.rpow_mul hε.le, Real.rpow_mul hε.le]
    simp only [Real.rpow_natCast, Real.rpow_two]
  calc _ ≤ (ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
        (ε ^ r.length * (C₀ * ε ^ 2 / (ε ^ 2) ^ m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (hb.trans hsm) (by positivity)
    _ = C₀ * ((ε ^ (9 / 4 : ℝ)) ^ m * (ε ^ (1 / 2 : ℝ)) ^ r.length *
        (ε ^ r.length * (ε ^ 2 / (ε ^ 2) ^ m))) := by ring
    _ ≤ _ := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε₁ ?_) hC₀
        linarith only [hcast, hm₀, hr₀]

end NLW
