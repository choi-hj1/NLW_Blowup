module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.OuterDampingSmoothing
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactOutgoing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smooth references for solutions of finite regularity

Section 6.3, the comparison functions. The solutions of the leading equation have finite regularity,
and the comparison functions are smooth. At fixed `ε` and `J` a periodic function of class `C^k` is
replaced by a smooth one, with an arbitrarily small error in all words through order `k` at the
points of the graphs of the evolution interval. Independence of the time angles is kept.

The results summarized here hold under the hypotheses of `exists_outerExact_smooth_reference`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The projection which puts the angles equal to zero. -/
private noncomputable def dropAngles : Phys →L[ℝ] Phys :=
  (ContinuousLinearMap.fst ℝ ℝ (Angles × Space)).prod
    ((0 : Phys →L[ℝ] Angles).prod ((ContinuousLinearMap.snd ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))))

private theorem dropAngles_apply (κ : ℝ) (θ : Angles) (x : Space) :
    dropAngles (κ, (θ, x)) = (κ, (0, x)) := rfl

private theorem norm_dropAngles_le : ‖dropAngles‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
  rw [one_mul]
  refine norm_prod_le_iff.mpr ⟨norm_fst_le q, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · change ‖(0 : Angles)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg _
  · exact (norm_snd_le q.2).trans (norm_snd_le q)

/-- The integral translates of the angles do not change the words of a periodic function. -/
private theorem periodic_fract {f : Phys → ℝ} (hf : DampingPeriodic f) (t : ℝ) (θ : Angles) (x : Space) :
    f (t, (θ, x)) = f (t, ((Int.fract θ.1, Int.fract θ.2), x)) := by
  have h₁ : Function.Periodic (fun s : ℝ ↦ f (t, ((s, θ.2), x))) 1 := fun s ↦ (hf t (s, θ.2) x).1
  have h₂ : Function.Periodic (fun s : ℝ ↦ f (t, ((Int.fract θ.1, s), x))) 1 :=
    fun s ↦ (hf t (Int.fract θ.1, s) x).2
  have e₁ := h₁.sub_int_mul_eq (x := θ.1) ⌊θ.1⌋
  have e₂ := h₂.sub_int_mul_eq (x := θ.2) ⌊θ.2⌋
  simp only [mul_one] at e₁ e₂
  exact e₁.symm.trans e₂.symm

/-- Smooth references. Let `G` be periodic of class `C^k` and `height` continuous and periodic. For
every `η > 0` there is a smooth periodic function `f` whose difference to `G` has all words through
order `k` at most `η` at the points of the graphs with parameters in `[a, b]`. If `G` does not depend on
the angles, neither does `f`. The size of the derivatives of `f` of higher order is not controlled. -/
theorem exists_outerExact_smooth_reference {k : ℕ} {G height : Phys → ℝ} (hG : ContDiff ℝ k G)
    (hGp : AcousticPhysicalPeriodic G) (hh : Continuous height) (hhp : AcousticPhysicalPeriodic height)
    (J a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ f : Phys → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧
      ((∀ (κ : ℝ) (θ θ' : Angles) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x))) →
        ∀ (κ : ℝ) (θ θ' : Angles) (x : Space), f (κ, (θ, x)) = f (κ, (θ', x))) ∧
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter), v.length ≤ k →
        ‖dampingAmbientWord J (fun x ↦ f x - G x) v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ η := by
  classical
  let _ : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let lift : Phys → Phys := fun q ↦ (height q, q.2)
  have hlift : Continuous lift := hh.prodMk continuous_snd
  let S₀ : Set Phys := Icc a b ×ˢ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : Space) 1)
  have hS₀ : IsCompact S₀ := isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _))
  let S₁ : Set Phys := lift '' S₀
  let S : Set Phys := S₁ ∪ dropAngles '' S₁
  have hS₁ : IsCompact S₁ := hS₀.image hlift
  have hS : IsCompact S := hS₁.union (hS₁.image dropAngles.continuous)
  obtain ⟨C, hC, hword⟩ := exists_norm_dampingAmbientWord_le (W := ℝ) J hS k
  obtain ⟨f, hf, hfp, hclose⟩ := exists_smooth_periodic_approximation hG hGp hS
    (show 0 < η / (C + 1) by positivity)
  have hC₁ : C * (η / (C + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hη, hC]
  -- From the fundamental domain to all angles.
  have hreduce {u : Phys → ℝ} (hu : AcousticPhysicalPeriodic u) (hbound : ∀ q ∈ S₁, ∀ v : List MixedLetter,
      v.length ≤ k → ‖dampingAmbientWord J u v q‖ ≤ η) :
      ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter), v.length ≤ k →
        ‖dampingAmbientWord J u v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ η := by
    intro t ht θ y v hv
    let θ' : Angles := (Int.fract θ.1, Int.fract θ.2)
    have h₁ : height (t, (θ, (y : Space))) = height (t, (θ', (y : Space))) :=
      periodic_fract (outerExact_dampingPeriodic hhp) t θ y
    have h₂ : dampingAmbientWord J u v (height (t, (θ, (y : Space))), (θ, (y : Space))) =
        dampingAmbientWord J u v (height (t, (θ', (y : Space))), (θ', (y : Space))) := by
      rw [h₁]
      exact periodic_fract ((outerExact_dampingPeriodic hu).word v) _ θ y
    rw [h₂]
    exact hbound _ ⟨(t, (θ', (y : Space))), ⟨ht, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, y.property⟩, rfl⟩ v hv
  have hsubp {u : Phys → ℝ} (hu : AcousticPhysicalPeriodic u) :
      AcousticPhysicalPeriodic fun x ↦ u x - G x := fun i x ↦ congrArg₂ (· - ·) (hu i x) (hGp i x)
  have hfk : ContDiff ℝ k f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  by_cases hind : ∀ (κ : ℝ) (θ θ' : Angles) (x : Space), G (κ, (θ, x)) = G (κ, (θ', x))
  · let g : Phys → ℝ := fun q ↦ f (dropAngles q)
    have hg : ContDiff ℝ ∞ g := hf.comp dropAngles.contDiff
    have hgi (κ : ℝ) (θ θ' : Angles) (x : Space) : g (κ, (θ, x)) = g (κ, (θ', x)) := rfl
    have hgp : AcousticPhysicalPeriodic g := by
      intro i q
      change f (dropAngles (q + acousticPhysicalAnglePeriod i)) = f (dropAngles q)
      rw [map_add]
      have : dropAngles (acousticPhysicalAnglePeriod i) = 0 := rfl
      rw [this, add_zero]
    refine ⟨g, hg, hgp, fun _ ↦ hgi, hreduce (hsubp hgp) fun q hq v hv ↦ ?_⟩
    have hdiff : (fun x ↦ g x - G x) = (fun x ↦ f x - G x) ∘ dropAngles := by
      funext x
      exact congrArg (f (dropAngles x) - ·) (hind x.1 x.2.1 0 x.2.2)
    have hd : ContDiff ℝ k (fun x ↦ f x - G x) := hfk.sub hG
    refine (hword (hdiff ▸ hd.comp dropAngles.contDiff) q (Or.inl hq) (by positivity : 0 ≤ η / (C + 1))
      (fun i hi ↦ ?_) v hv).trans hC₁
    rw [hdiff, dropAngles.iteratedFDeriv_comp_right hd q (by exact_mod_cast hi)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) norm_dropAngles_le)).trans ?_
    exact hclose _ (Or.inr ⟨q, hq, rfl⟩) i hi
  · refine ⟨f, hf, hfp, fun h ↦ absurd h hind, hreduce (hsubp hfp) fun q hq v hv ↦ ?_⟩
    exact (hword (hfk.sub hG) q (Or.inl hq) (by positivity) (fun i hi ↦ hclose q (Or.inl hq) i hi) v hv).trans hC₁

end NLW
