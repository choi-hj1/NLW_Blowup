module

public import NLW.Acoustic.OuterExactWords
public import NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Tactic.Positivity

/-! # Words of a composition near a point

Section 6.3, for the proof of (6.9). The words of derivatives of a composition at a point are the
composition words of the words of the inner function there. All statements are local: the inner
function is smooth near the point, and the outer function near its value. Words of an affine
function of a scalar are words of the scalar.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {J : ℝ}

/-- Smoothness near a point passes to the words of derivatives. -/
theorem contDiffAt_outerSlowWord {F : ℝ × E → W} {q : ℝ × E} (hF : ContDiffAt ℝ ∞ F q)
    (w : List MixedLetter) : ContDiffAt ℝ ∞ (dampingAmbientWord J F w) q := by
  induction w with
  | nil => exact hF
  | cons j w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_dampingVelocity J j).contDiffAt

/-- One term of a composition word, as a function of the point. -/
private noncomputable def chainTerm (J : ℝ) (f : W → W') (F : ℝ × E → W) (p : MixedChainTerm)
    (z : ℝ × E) : W' :=
  iteratedFDeriv ℝ p.arity f (F z) fun i ↦ dampingAmbientWord J F (p.word i) z

/-- One derivative of one term of a composition word. -/
private theorem fderiv_chainTerm {f : W → W'} {F : ℝ × E → W} {q : ℝ × E}
    (hF : ContDiffAt ℝ ∞ F q) (hf : ContDiffAt ℝ ∞ f (F q)) (p : MixedChainTerm) (j : MixedLetter) :
    ∃ D : ℝ × E →L[ℝ] W', HasFDerivAt (chainTerm J f F p) D q ∧ D (dampingVelocity J j q) =
      chainTerm J f F (p.extend j) q + ∑ i, chainTerm J f F (p.update j i) q := by
  classical
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ p.arity f) (F q) :=
    (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hc := hd.hasFDerivAt.comp q (hF.differentiableAt (by simp)).hasFDerivAt
  have hw (i : Fin p.arity) := ((contDiffAt_outerSlowWord (J := J) hF (p.word i)).differentiableAt
    (by simp)).hasFDerivAt
  refine ⟨_, hc.continuousMultilinearMap_apply hw, ?_⟩
  simp [ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine congrArg (iteratedFDeriv ℝ p.arity f (F q)) (funext fun k ↦ ?_)
  by_cases h : k = i
  · subst h
    simp [MixedChainTerm.update]
    rfl
  · simp [MixedChainTerm.update, h]

/-- The chain rule for words near a point: if `F` is smooth at all points near `q` and `f` at
their values, the word of `f ∘ F` at `q` is the composition word of the words of `F` at `q`. -/
theorem outerSlowWord_comp {f : W → W'} {F : ℝ × E → W} {q : ℝ × E}
    (h₀ : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ f (F z)) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ f (F z)) w q =
      dampingChain f (fun p ↦ dampingAmbientWord J F p q) w := by
  suffices h : ∀ w : List MixedLetter, dampingAmbientWord J (fun z ↦ f (F z)) w =ᶠ[𝓝 q]
      fun z ↦ ((mixedChainTerms w).map fun p ↦ chainTerm J f F p z).sum from (h w).eq_of_nhds
  intro w
  induction w with
  | nil =>
    refine Eventually.of_forall fun z ↦ ?_
    simp [mixedChainTerms, chainTerm, dampingAmbientWord, iteratedFDeriv_zero_apply]
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ), h₀] with z hz h₁
    have hterm (p : MixedChainTerm) := fderiv_chainTerm (J := J) h₁.1 h₁.2 p j
    choose D hD hDv using hterm
    simp only [dampingAmbientWord, hz]
    rw [(hasFDerivAt_list_sum (mixedChainTerms w) fun p _ ↦ hD p).fderiv, list_sum_apply]
    simp only [mixedChainTerms, List.map_flatMap, sum_flatMap_eq, List.map_cons, List.sum_cons]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    rw [hDv]
    refine congrArg _ ?_
    simpa only [List.map_map, Function.comp_def, Finset.sum, Finset.toList] using
      (Multiset.sum_map_toList (Finset.univ : Finset (Fin p.arity)).val
        (fun i ↦ chainTerm J f F (p.update j i) z)).symm

/-- Words of an affine function of a scalar which is smooth at all points near the point. -/
theorem outerSlowWord_affine {A : ℝ × E → ℝ} {q : ℝ × E}
    (h₀ : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ A z) (Q₀ Q : W) (w : List MixedLetter) : dampingAmbientWord J (fun z ↦ Q₀ + A z • Q) w q =
      (if w = [] then Q₀ else 0) + dampingAmbientWord J A w q • Q := by
  suffices h : ∀ w : List MixedLetter, dampingAmbientWord J (fun z ↦ Q₀ + A z • Q) w =ᶠ[𝓝 q]
      fun z ↦ (if w = [] then Q₀ else 0) + dampingAmbientWord J A w z • Q from (h w).eq_of_nhds
  intro w
  induction w with
  | nil => exact Eventually.of_forall fun z ↦ by simp [dampingAmbientWord]
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ), h₀] with z hz h₁
    have hd := ((contDiffAt_outerSlowWord (J := J) h₁ w).differentiableAt (by simp)).hasFDerivAt
    simp only [dampingAmbientWord, hz]
    rw [((hd.smul_const Q).const_add _).fderiv, ite_eq_right (List.cons_ne_nil j w), zero_add]
    rfl

/-- Words are additive near a point where both functions are smooth. -/
theorem outerSlowWord_add {F G : ℝ × E → W} {q : ℝ × E}
    (h₀ : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ F z ∧ ContDiffAt ℝ ∞ G z) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ F z + G z) w q =
      dampingAmbientWord J F w q + dampingAmbientWord J G w q := by
  suffices h : ∀ w : List MixedLetter, dampingAmbientWord J (fun z ↦ F z + G z) w =ᶠ[𝓝 q]
      fun z ↦ dampingAmbientWord J F w z + dampingAmbientWord J G w z from (h w).eq_of_nhds
  intro w
  induction w with
  | nil => exact Eventually.of_forall fun z ↦ rfl
  | cons j w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ), h₀] with z hz h₁
    have hd := ((contDiffAt_outerSlowWord (J := J) h₁.1 w).differentiableAt (by simp)).hasFDerivAt
    have hd' := ((contDiffAt_outerSlowWord (J := J) h₁.2 w).differentiableAt (by simp)).hasFDerivAt
    simp only [dampingAmbientWord, hz]
    rw [(hd.fun_add hd').fderiv]
    rfl

/-- Words of an affine function of three scalars which are smooth near the point. -/
theorem outerSlowWord_affine₃ {A c r : ℝ × E → ℝ} {q : ℝ × E}
    (hA : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ A z) (hc : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ c z)
    (hr : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ r z) (Q₀ Q₁ Q₂ Q₃ : W) (w : List MixedLetter) :
    dampingAmbientWord J (fun z ↦ Q₀ + A z • Q₁ + (0 + c z • Q₂) + (0 + r z • Q₃)) w q =
      (if w = [] then Q₀ else 0) + dampingAmbientWord J A w q • Q₁ +
        dampingAmbientWord J c w q • Q₂ + dampingAmbientWord J r w q • Q₃ := by
  have h (Q Q' : W) {f : ℝ × E → ℝ} {z : ℝ × E} (hf : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ (fun z ↦ Q + f z • Q') z := contDiffAt_const.add (hf.smul contDiffAt_const)
  rw [outerSlowWord_add (F := fun z ↦ Q₀ + A z • Q₁ + (0 + c z • Q₂)) (G := fun z ↦ 0 + r z • Q₃)
      ((hA.and (hc.and hr)).mono fun z hz ↦ ⟨(h _ _ hz.1).add (h _ _ hz.2.1), h _ _ hz.2.2⟩),
    outerSlowWord_add (F := fun z ↦ Q₀ + A z • Q₁) (G := fun z ↦ 0 + c z • Q₂)
      ((hA.and hc).mono fun z hz ↦ ⟨h _ _ hz.1, h _ _ hz.2⟩),
    outerSlowWord_affine hA, outerSlowWord_affine hc, outerSlowWord_affine hr, ite_self, zero_add,
    zero_add]

end NLW
