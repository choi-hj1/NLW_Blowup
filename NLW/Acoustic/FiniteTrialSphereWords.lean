module

public import NLW.Acoustic.FiniteNonlinearGalerkin
public import NLW.Angular.LowWords

import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import NLW.Angular.InverseEquation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-! # Ambient spherical words of finite acoustic trial representatives -/

public section

open scoped ContDiff

namespace NLW

/-- Each fixed torus slice of a finite trial representative has a smooth ambient extension. -/
theorem exists_contDiff_sphere_extension_of_mem_torusSphereTrial
    {N : ℕ} {g : C(OuterTorus × UnitSphere, ℝ)} (hg : g ∈ torusSphereTrial N)
    (θ : OuterTorus) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ ∀ x : UnitSphere, f x = g (θ, x) := by
  unfold torusSphereTrial at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, b, l, P, hP, _, _, _, rfl⟩ := hg
    exact ⟨fun x => realTorusFactor k b θ * P x, contDiff_const.mul hP.contDiff, fun _ => rfl⟩
  | zero =>
    exact ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
  | add g h _ _ hg hh =>
    obtain ⟨f, hf, he⟩ := hg
    obtain ⟨p, hp, hpe⟩ := hh
    exact ⟨fun x => f x + p x, hf.add hp, fun x => by
      change f x + p x = g (θ, x) + h (θ, x)
      rw [he x, hpe x]⟩
  | smul c g _ hg =>
    obtain ⟨f, hf, he⟩ := hg
    exact ⟨fun x => c * f x, contDiff_const.mul hf, fun x => by
      change c * f x = c * g (θ, x)
      rw [he x]⟩

private theorem scaledAngularWord_cyclic_cons {J : ℝ} {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) {g : OuterTorus × UnitSphere → ℝ} {θ : OuterTorus}
    {w : List (Fin 3 × Fin 3)} {v : List ShiftedAcousticTangentialLetter} {c : ℝ}
    (he : ∀ x : UnitSphere,
      scaledAngularWord J w f x = c * shiftedAcousticRepresentativeWord J v g (θ, x))
    (i : Fin 3) (x : UnitSphere) :
    scaledAngularWord J ((i, i + 1) :: w) f x =
      c * shiftedAcousticRepresentativeWord J (Sum.inr i :: v) g (θ, x) := by
  let Q (s : ℝ) := rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * s)
  have hs : HasDerivAt (fun s : ℝ => J⁻¹ * s) J⁻¹ 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id 0).const_mul J⁻¹
  have hd := (hasDerivAt_restrict_rotPlane (contDiff_scaledAngularWord J w hf)
    i (i + 1) (ne_fin_three_succ i) x (J⁻¹ * 0)).comp 0 hs
  have hscaled : HasDerivAt (fun s => scaledAngularWord J w f (sphereMap (Q s) x))
      (scaledAngularWord J ((i, i + 1) :: w) f x) 0 := by
    simpa only [Q, Function.comp_def, mul_zero, sphereMap, rot_plane_zero_apply, scaledAngularWord,
      mul_comm (angularDerivative i (i + 1) (scaledAngularWord J w f) (x : Space)) J⁻¹] using hd
  have hpath : (fun s => scaledAngularWord J w f (sphereMap (Q s) x)) =
      fun s => c * shiftedAcousticRepresentativeWord J v g
        (torusSphereTransform (shiftedAcousticTangentialPhase (Sum.inr i) s)
          (shiftedAcousticTangentialRotation J (Sum.inr i) s) (θ, x)) := by
    funext s
    change scaledAngularWord J w f (sphereMap (Q s) x) =
      c * shiftedAcousticRepresentativeWord J v g (θ + 0, sphereMap (Q s) x)
    rw [add_zero, he (sphereMap (Q s) x)]
  rw [hpath] at hscaled
  rw [← hscaled.deriv, deriv_const_mul_field]
  rfl

private theorem angularDerivative_swap (i j : Fin 3) (f : Space → ℝ) (x : Space) :
    angularDerivative i j f x = -angularDerivative j i f x := by
  unfold angularDerivative
  rw [← map_neg, neg_sub]

private theorem eq_or_cyclic (i j : Fin 3) :
    i = j ∨ j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- On a fixed torus slice, an angular word on any smooth ambient extension agrees
with a signed word of cyclic rotations on the representative. A zero coefficient
accounts for repeated coordinates. The same coefficient and word work on the whole sphere. -/
theorem exists_shiftedAcousticRepresentativeWord_eq_scaledAngularWord
    (J : ℝ) (w : List (Fin 3 × Fin 3)) {θ : OuterTorus}
    {g : OuterTorus × UnitSphere → ℝ} {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x : UnitSphere, f x = g (θ, x)) :
    ∃ (c : ℝ) (v : List (Fin 3)), (c = 0 ∨ c = 1 ∨ c = -1) ∧ v.length ≤ w.length ∧
      ∀ x : UnitSphere, scaledAngularWord J w f x =
        c * shiftedAcousticRepresentativeWord J (v.map Sum.inr) g (θ, x) := by
  induction w with
  | nil =>
    exact ⟨1, [], Or.inr (Or.inl rfl), Nat.le_refl 0, fun x => by
      simpa only [scaledAngularWord, List.map_nil, shiftedAcousticRepresentativeWord, one_mul]
        using he x⟩
  | cons ij w ih =>
    obtain ⟨i, j⟩ := ij
    obtain ⟨c, v, hc, hv, hword⟩ := ih
    rcases eq_or_cyclic i j with h | h | h
    · subst j
      exact ⟨0, [], Or.inl rfl, Nat.zero_le _, fun x => by
        simp only [scaledAngularWord, angularDerivative, sub_self, map_zero, mul_zero, zero_mul]⟩
    · subst j
      exact ⟨c, i :: v, hc, Nat.succ_le_succ hv,
        scaledAngularWord_cyclic_cons hf hword i⟩
    · subst i
      refine ⟨-c, j :: v, ?_, Nat.succ_le_succ hv, fun x => ?_⟩
      · rcases hc with rfl | rfl | rfl
        · exact Or.inl (neg_zero)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (neg_neg 1))
      · have hcyclic := scaledAngularWord_cyclic_cons hf hword j x
        change J⁻¹ * angularDerivative (j + 1) j (scaledAngularWord J w f) x =
          (-c) * shiftedAcousticRepresentativeWord J ((j :: v).map Sum.inr) g (θ, x)
        rw [angularDerivative_swap, mul_neg]
        simpa only [scaledAngularWord, List.map_cons, neg_mul] using congrArg Neg.neg hcyclic

/-- A finite trial slice has a single smooth ambient extension that realizes
all its scaled angular words by signed cyclic representative words. -/
theorem exists_contDiff_sphere_extension_with_words_of_mem_torusSphereTrial
    {N : ℕ} {g : C(OuterTorus × UnitSphere, ℝ)} (hg : g ∈ torusSphereTrial N)
    (θ : OuterTorus) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ (∀ x : UnitSphere, f x = g (θ, x)) ∧
      ∀ (J : ℝ) (w : List (Fin 3 × Fin 3)),
        ∃ (c : ℝ) (v : List (Fin 3)), (c = 0 ∨ c = 1 ∨ c = -1) ∧ v.length ≤ w.length ∧
          ∀ x : UnitSphere, scaledAngularWord J w f x =
            c * shiftedAcousticRepresentativeWord J (v.map Sum.inr) g (θ, x) := by
  obtain ⟨f, hf, he⟩ := exists_contDiff_sphere_extension_of_mem_torusSphereTrial hg θ
  exact ⟨f, hf, he, fun J w => exists_shiftedAcousticRepresentativeWord_eq_scaledAngularWord J w hf he⟩

end NLW
