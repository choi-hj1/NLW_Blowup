module

public import NLW.Acoustic.OuterSlowChain
public import NLW.Angular.InverseWords
public import NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mixed words of functions without torus dependence

Section 6.3, for the proof of (6.9). For a function of the time and of the sphere only, a word
containing a torus letter vanishes, and every other word is a number of time derivatives of a word
in the three rotations. The rotations of Section 6.2 are divided by `J'` and those of Lemma 4.7 by
`J = ε J'`. The resulting factor `ε` for each rotation is used in `OuterSlowEntries`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Word" => List (Fin 3 × Fin 3)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℝ}

/-- The time letter commutes with all others. -/
theorem outerSlowWord_comm {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (j : MixedLetter)
    (w : List MixedLetter) :
    dampingAmbientWord J F (j :: none :: w) = dampingAmbientWord J F (none :: j :: w) := by
  funext q
  set H := dampingAmbientWord J F w
  have hH : ContDiff ℝ ∞ H := contDiff_outerExactWord hF w
  have hH' : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hd := (hH'.differentiable (by simp) q).hasFDerivAt
  have hv := ((contDiff_dampingVelocity J j (n := ∞)).differentiable (by simp) q).hasFDerivAt
  have hv₀ : fderiv ℝ (dampingVelocity J j) q (1, 0) = 0 := by
    cases j with
    | none => exact congrFun (congrArg DFunLike.coe
        (fderiv_const_apply (𝕜 := ℝ) (x := q) ((1, 0) : ℝ × E))) (1, 0)
    | some l =>
      have h : HasFDerivAt (dampingVelocity J (some l)) ((0 : ℝ × E →L[ℝ] ℝ).prod
          ((fderiv ℝ (fun p : E ↦ flowVelocity J p l) q.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) q :=
        (hasFDerivAt_const _ _).prodMk
          (((contDiff_flowVelocity J l (n := ∞)).differentiable (by simp) q.2).hasFDerivAt.comp q
            hasFDerivAt_snd)
      rw [h.fderiv]
      simp
  have h₁ : HasFDerivAt (fun z ↦ fderiv ℝ H z (1, 0)) _ q :=
    hd.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × E) q)
  have h₂ : HasFDerivAt (fun z ↦ fderiv ℝ H z (dampingVelocity J j z)) _ q := hd.clm_apply hv
  have hsymm := (hH.contDiffAt.isSymmSndFDerivAt (x := q) (by simp)) (1, 0) (dampingVelocity J j q)
  change fderiv ℝ (fun z ↦ fderiv ℝ H z (1, 0)) q (dampingVelocity J j q) =
    fderiv ℝ (fun z ↦ fderiv ℝ H z (dampingVelocity J j z)) q (1, 0)
  rw [h₁.fderiv, h₂.fderiv]
  simp [hv₀, hsymm]

/-- The letters of a word of the three rotations. -/
@[expose] def outerSlowRotationLetters (r : List (Fin 3)) : List MixedLetter :=
  r.map fun i ↦ some (.inr i)

/-- The planes of a word of the three rotations. -/
@[expose] def outerSlowRotationPlanes (r : List (Fin 3)) : Word := r.map fun i ↦ (i, i + 1)

/-- All time letters of a word can be put in front. -/
private theorem word_sort {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (j : MixedLetter) (n : ℕ)
    (w : List MixedLetter) : dampingAmbientWord J F (j :: (List.replicate n none ++ w)) =
      dampingAmbientWord J F (List.replicate n none ++ j :: w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [outerSlowWord_comm hF]
    funext q
    simp only [dampingAmbientWord] at ih ⊢
    rw [← ih]

variable {g : ℝ × Space → ℝ}

/-- A function which does not depend on the torus. -/
private theorem word_read (hg : ContDiff ℝ ∞ g) (w : List MixedLetter) :
    ∃ h : ℝ × Space → ℝ, ContDiff ℝ ∞ h ∧
      dampingAmbientWord J (fun z : ℝ × E ↦ g (z.1, z.2.2)) w = fun z ↦ h (z.1, z.2.2) := by
  induction w with
  | nil => exact ⟨g, hg, rfl⟩
  | cons j w ih =>
    obtain ⟨h, hh, he⟩ := ih
    let P : ℝ × E →L[ℝ] ℝ × Space := (ContinuousLinearMap.fst ℝ ℝ E).prod
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
    have hd (z : ℝ × E) (v : ℝ × E) :
        fderiv ℝ (fun z : ℝ × E ↦ h (z.1, z.2.2)) z v = fderiv ℝ h (z.1, z.2.2) (v.1, v.2.2) := by
      have h₁ := ((hh.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h₁) v
    have hh' : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
    let v : ℝ × Space → ℝ × Space := fun p ↦
      ((dampingVelocity J j (p.1, ((0, 0), p.2))).1, (dampingVelocity J j (p.1, ((0, 0), p.2))).2.2)
    have hv : ContDiff ℝ ∞ v := by
      have h₁ : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ dampingVelocity J j (p.1, (((0 : ℝ), (0 : ℝ)), p.2))) :=
        (contDiff_dampingVelocity J j).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
      exact h₁.fst.prodMk h₁.snd.snd
    refine ⟨fun p ↦ fderiv ℝ h p (v p), hh'.clm_apply hv, ?_⟩
    funext z
    simp only [dampingAmbientWord, he, hd]
    refine congrArg _ ?_
    rcases j with _ | (i | i) <;> rfl

private theorem word_torus_zero (hg : ContDiff ℝ ∞ g) {w : List MixedLetter} {i : Fin 2}
    (hw : some (.inl i) ∈ w) :
    dampingAmbientWord J (fun z : ℝ × E ↦ g (z.1, z.2.2)) w = fun _ ↦ 0 := by
  induction w with
  | nil => exact absurd hw (by simp)
  | cons j w ih =>
    by_cases h : some (.inl i) ∈ w
    · funext z
      simp only [dampingAmbientWord, ih h, fderiv_fun_const]
      rfl
    · obtain rfl : some (.inl i) = j := (List.mem_cons.mp hw).resolve_right h
      obtain ⟨h, hh, he⟩ := word_read (J := J) hg w
      funext z
      simp only [dampingAmbientWord, he]
      let P : ℝ × E →L[ℝ] ℝ × Space := (ContinuousLinearMap.fst ℝ ℝ E).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
      have h₁ := ((hh.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
      refine (congrFun (congrArg DFunLike.coe h₁) _).trans ?_
      change fderiv ℝ h (P z) (0, 0) = 0
      exact map_zero _

/-- A word without torus letters is a permutation of time letters and rotations, sorted with
the time letters in front. -/
private theorem word_sorted {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (w : List MixedLetter)
    (hw : ∀ i, some (.inl i) ∉ w) : ∃ (n : ℕ) (r : List (Fin 3)), n + r.length = w.length ∧
      (∀ lam tau : ℝ, mixedWordWeight lam tau w = tau ^ n * lam ^ r.length) ∧
      dampingAmbientWord J F w =
        dampingAmbientWord J F (List.replicate n none ++ outerSlowRotationLetters r) := by
  induction w with
  | nil => exact ⟨0, [], rfl, fun _ _ ↦ by simp [mixedWordWeight], rfl⟩
  | cons j w ih =>
    obtain ⟨n, r, h₁, h₂, h₃⟩ := ih fun i h ↦ hw i (List.mem_cons_of_mem _ h)
    have h₄ (j : MixedLetter) : dampingAmbientWord J F (j :: w) =
        dampingAmbientWord J F (j :: (List.replicate n none ++ outerSlowRotationLetters r)) := by
      funext q
      simp only [dampingAmbientWord, h₃]
    rcases j with _ | (i | i)
    · refine ⟨n + 1, r, by simp only [List.length_cons]; omega, fun lam tau ↦ ?_, h₄ _⟩
      rw [mixedWordWeight, h₂, pow_succ]
      ring
    · exact absurd List.mem_cons_self (hw i)
    · refine ⟨n, i :: r, by simp only [List.length_cons]; omega, fun lam tau ↦ ?_,
        (h₄ _).trans (word_sort hF _ n _)⟩
      rw [mixedWordWeight, h₂, List.length_cons, pow_succ]
      ring

private theorem rotation_word (hg : ContDiff ℝ ∞ g) (r : List (Fin 3)) (z : ℝ × E) :
    dampingAmbientWord J (fun z : ℝ × E ↦ g (z.1, z.2.2)) (outerSlowRotationLetters r) z =
      scaledAngularWord J (outerSlowRotationPlanes r) (fun x ↦ g (z.1, x)) z.2.2 := by
  induction r generalizing z with
  | nil => rfl
  | cons i r ih =>
    obtain ⟨h, hh, he⟩ := word_read (J := J) hg (outerSlowRotationLetters r)
    have h₁ (z : ℝ × E) : h (z.1, z.2.2) =
        scaledAngularWord J (outerSlowRotationPlanes r) (fun x ↦ g (z.1, x)) z.2.2 := by
      rw [← ih, he]
    have h₂ (x : Space) : scaledAngularWord J (outerSlowRotationPlanes r) (fun x ↦ g (z.1, x)) x =
        h (z.1, x) := (h₁ (z.1, ((0, 0), x))).symm
    change fderiv ℝ (dampingAmbientWord J _ (outerSlowRotationLetters r)) z _ =
      J⁻¹ * fderiv ℝ (scaledAngularWord J (outerSlowRotationPlanes r) (fun x ↦ g (z.1, x))) z.2.2 _
    rw [he, funext h₂]
    let P : ℝ × E →L[ℝ] ℝ × Space := (ContinuousLinearMap.fst ℝ ℝ E).prod
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
    have h₃ := ((hh.differentiable (by simp) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
    have h₄ := ((hh.differentiable (by simp) (P z)).hasFDerivAt.comp z.2.2
      ((hasFDerivAt_const z.1 z.2.2).prodMk (hasFDerivAt_id z.2.2))).fderiv
    refine (congrFun (congrArg DFunLike.coe h₃) _).trans ?_
    have h₅ := congrFun (congrArg DFunLike.coe h₄)
      (z.2.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        z.2.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i)
    refine Eq.trans ?_ (congrArg (J⁻¹ * ·) h₅).symm
    change fderiv ℝ h (P z) (0, J⁻¹ • _) = J⁻¹ * fderiv ℝ h (P z) (0, _)
    rw [show ∀ v : Space, ((0 : ℝ), J⁻¹ • v) = J⁻¹ • ((0 : ℝ), v) from fun v ↦ by simp, map_smul,
      smul_eq_mul]
    rfl

private theorem time_word {F : ℝ × E → W} (hF : ContDiff ℝ ∞ F) (n : ℕ) (w : List MixedLetter)
    (t : ℝ) (x : E) : dampingAmbientWord J F (List.replicate n none ++ w) (t, x) =
      iteratedDeriv n (fun s ↦ dampingAmbientWord J F w (s, x)) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, List.replicate_succ, List.cons_append]
    have h₁ : iteratedDeriv n (fun s ↦ dampingAmbientWord J F w (s, x)) =
        fun s ↦ dampingAmbientWord J F (List.replicate n none ++ w) (s, x) :=
      funext fun s ↦ (ih s).symm
    rw [h₁]
    have hd := ((contDiff_outerExactWord (J := J) hF (List.replicate n none ++ w)).differentiable
      (by simp) (t, x)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm

/-- The mixed words of a smooth function of the time and the sphere. A word either vanishes,
as a word with a torus letter does, or it is `n` time derivatives of the word of its rotations, and the
weight of the word is `tau ^ n * lam ^ r.length`. -/
theorem outerSlowWord_eq (hg : ContDiff ℝ ∞ g) (w : List MixedLetter) :
    dampingAmbientWord J (fun z : ℝ × E ↦ g (z.1, z.2.2)) w = (fun _ ↦ 0) ∨
    ∃ (n : ℕ) (r : List (Fin 3)), n + r.length = w.length ∧
      (∀ lam tau : ℝ, mixedWordWeight lam tau w = tau ^ n * lam ^ r.length) ∧
      ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
        dampingAmbientWord J (fun z : ℝ × E ↦ g (z.1, z.2.2)) w (t, (θ, (y : Space))) =
          iteratedDeriv n (fun s ↦ scaledSphereWord J (outerSlowRotationPlanes r)
            (fun x ↦ g (s, (x : Space))) y) t := by
  by_cases hw : ∃ i, some (.inl i) ∈ w
  · obtain ⟨i, hi⟩ := hw
    exact Or.inl (word_torus_zero hg hi)
  · have hG : ContDiff ℝ ∞ (fun z : ℝ × E ↦ g (z.1, z.2.2)) :=
      hg.comp (contDiff_fst.prodMk contDiff_snd.snd)
    obtain ⟨n, r, h₁, h₂, h₃⟩ := word_sorted (J := J) hG w (not_exists.mp hw)
    refine Or.inr ⟨n, r, h₁, h₂, fun t θ y ↦ ?_⟩
    rw [h₃, time_word hG]
    refine congrArg (fun f ↦ iteratedDeriv n f t) (funext fun s ↦ ?_)
    rw [rotation_word hg]
    have h₄ : ContDiff ℝ ∞ (fun x : Space ↦ g (s, x)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    exact (congrFun (scaledSphereWord_restrict J (outerSlowRotationPlanes r) h₄) y).symm

end NLW
