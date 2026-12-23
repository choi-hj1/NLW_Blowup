module

public import NLW.Radial.WaveActualCoefficientJet
public import NLW.Angular.InwardSpherePatch

import NLW.Angular.NormalExtension
import NLW.Acoustic.SeedTaperCover
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial projection to a large sphere in the scaled variables

Corollary 4.4. The layer potential is extended from the sphere to be constant along the radii. In
the variables `(x, R y, θ)` the radial projection `Y ↦ R Y / |Y|` has bounded derivatives of
positive order at `|Y| = R ≥ 1`, so that this extension keeps the bounds of the derivatives.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The radial projection of the space variable to the sphere of radius `R`. -/
@[expose] noncomputable def waveActualProject (R : ℝ) (w : InwardSpherePoint) : InwardSpherePoint :=
  (w.1, R • (sphereNormalize (R⁻¹ • w.2.1) : Space), w.2.2)

section General

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem comp_right_le {f : E → G} {w : F} {T : F →L[ℝ] E} (hf : ContDiffAt ℝ ∞ f (T w))
    (j : ℕ) : ‖iteratedFDeriv ℝ j (f ∘ T) w‖ ≤ ‖T‖ ^ j * ‖iteratedFDeriv ℝ j f (T w)‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  have hp : IsOpen (T ⁻¹' U) := ho.preimage T.continuous
  have h := T.iteratedFDerivWithin_comp_right (hfs.mono hU) ho.uniqueDiffOn hp.uniqueDiffOn
    (x := w) hx (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hp hx, iteratedFDerivWithin_of_isOpen _ ho hx] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

private theorem comp_le {g : F → ℝ} {f : E → F} {x : E} {n : ℕ} {C B : ℝ}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * B ^ n := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨V, hV, hVo, hVx⟩ := mem_nhds_iff.mp ht
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, hUo, hUx⟩ := mem_nhds_iff.mp
    (inter_mem hs (hf.continuousAt.preimage_mem_nhds (hVo.mem_nhds hVx)))
  have h := norm_iteratedFDerivWithin_comp_le (hgt.mono hV) (hfs.mono (hU.trans inter_subset_left))
    le_rfl hVo.uniqueDiffOn hUo.uniqueDiffOn (fun y hy => (hU hy).2) hUx (C := C) (D := B)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen _ hVo hVx]; exact hC i hi)
    fun i hi hin => by rw [iteratedFDerivWithin_of_isOpen _ hUo hUx]; exact hB i hi hin
  rwa [iteratedFDerivWithin_of_isOpen _ hUo hUx] at h

end General

/-- The derivatives of the projection `y ↦ y / |y|` at the unit sphere. -/
private theorem exists_normalize_jets (n : ℕ) : ∃ C ≥ (1 : ℝ), ∀ j ≤ n, ∀ y : Space, ‖y‖ = 1 →
    ‖iteratedFDeriv ℝ j (fun y : Space => (sphereNormalize y : Space)) y‖ ≤ C := by
  have h (j : ℕ) : ∃ C : ℝ, ∀ y ∈ Metric.sphere (0 : Space) 1,
      ‖iteratedFDeriv ℝ j (fun y : Space => (sphereNormalize y : Space)) y‖ ≤ C := by
    refine (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn fun y hy => ?_
    have hy₀ : y ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hy
      exact zero_ne_one hy
    exact ((contDiffAt_sphereNormalize hy₀).iteratedFDeriv_right (m := 0) (i := j)
      (by simp)).continuousAt.continuousWithinAt
  choose C hC using h
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |C j|, le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun j hj y hy => ?_⟩
  refine ((hC j y (mem_sphere_zero_iff_norm.2 hy)).trans (le_abs_self _)).trans ?_
  refine (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range_succ_iff.2 hj)).trans (le_add_of_nonneg_left zero_le_one)

private noncomputable def space : InwardSpherePoint →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)

private noncomputable def incl : Space →L[ℝ] InwardSpherePoint :=
  (ContinuousLinearMap.inr ℝ ℝ (Space × (ℝ × ℝ))).comp (ContinuousLinearMap.inl ℝ Space (ℝ × ℝ))

private noncomputable def rest : InwardSpherePoint →L[ℝ] InwardSpherePoint :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod ((0 : InwardSpherePoint →L[ℝ] Space).prod
    ((ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

private theorem norm_space_le : ‖space‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    exact (norm_fst_le w.2).trans (norm_snd_le w)

private theorem norm_incl_le : ‖incl‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]
    change ‖((0, y, 0) : InwardSpherePoint)‖ ≤ ‖y‖
    simp only [Prod.norm_def, norm_zero]
    exact max_le (norm_nonneg _) (max_le le_rfl (norm_nonneg _))

private theorem norm_rest_le : ‖rest‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]
    change ‖((w.1, 0, w.2.2) : InwardSpherePoint)‖ ≤ ‖w‖
    simp only [Prod.norm_def, norm_zero]
    exact max_le (le_max_left _ _) (max_le (norm_nonneg w)
      ((le_max_right _ _).trans (le_max_right _ _)))

private theorem project_eq (R : ℝ) : waveActualProject R = fun w => rest w +
    (incl.comp (R • ContinuousLinearMap.id ℝ Space)) (((fun y : Space =>
      (sphereNormalize y : Space)) ∘ (R⁻¹ • space)) w) := by
  funext w
  change _ = ((w.1 + 0, 0 + R • (sphereNormalize (R⁻¹ • w.2.1) : Space), w.2.2 + 0) :
    InwardSpherePoint)
  rw [add_zero, zero_add, add_zero]
  rfl

private theorem norm_linear_jet_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) {j : ℕ} (hj : 1 ≤ j) (z : E) :
    ‖iteratedFDeriv ℝ j P z‖ ≤ ‖P‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  cases j with
  | zero => rw [zero_add, norm_iteratedFDeriv_one, P.fderiv]
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (P : E → F) = fun _ => P from funext fun _ => P.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- A function of the projection to the sphere of radius `R ≥ 1` has the same bounds of its
derivatives at the points of this sphere as the function itself, up to a constant which depends on
the order only. -/
theorem exists_waveActualJet_comp_project (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R →
    ∀ {f : InwardSpherePoint → ℝ} {w : InwardSpherePoint} {B : ℝ}, ‖w.2.1‖ = R →
      WaveActualJet n f w B → WaveActualJet n (fun w => f (waveActualProject R w)) w (C * B) := by
  obtain ⟨A, hA, h⟩ := exists_normalize_jets n
  have hA₀ := zero_le_one.trans hA
  refine ⟨n.factorial * (1 + A) ^ n, by positivity, fun {R} hR {f w B} hw hf => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hB := hf.nonneg
  let T : InwardSpherePoint →L[ℝ] Space := R⁻¹ • space
  let I : Space →L[ℝ] InwardSpherePoint := incl.comp (R • ContinuousLinearMap.id ℝ Space)
  let g : Space → Space := fun y => (sphereNormalize y : Space)
  have hTw : ‖T w‖ = 1 := by
    change ‖R⁻¹ • w.2.1‖ = 1
    rw [norm_smul, hw, norm_inv, Real.norm_of_nonneg hR₀.le, inv_mul_cancel₀ hR₀.ne']
  have hTw₀ : T w ≠ 0 := norm_ne_zero_iff.1 (hTw.trans_ne one_ne_zero)
  have hg : ContDiffAt ℝ ∞ g (T w) := contDiffAt_sphereNormalize hTw₀
  have hT : ‖T‖ ≤ R⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₀.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hR₀.le) norm_space_le
  have hI : ‖I‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR₀.le fun y => ?_
    refine ((incl.le_opNorm (R • y)).trans (mul_le_of_le_one_left (norm_nonneg _)
      norm_incl_le)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hR₀.le]
  have hgT : ContDiffAt ℝ ∞ (g ∘ T) w := hg.comp w T.contDiff.contDiffAt
  have hN : ContDiffAt ℝ ∞ (waveActualProject R) w := by
    rw [project_eq]
    exact rest.contDiff.contDiffAt.add (I.contDiff.contDiffAt.comp w hgT)
  have hNw : waveActualProject R w = w := by
    have h₁ : (sphereNormalize (R⁻¹ • w.2.1) : Space) = R⁻¹ • w.2.1 := by
      change (sphereNormalize (T w) : Space) = T w
      rw [coe_sphereNormalize_of_ne_zero hTw₀, hTw, inv_one, one_smul]
    rw [waveActualProject, h₁, smul_inv_smul₀ hR₀.ne']
  have hjet (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (waveActualProject R) w‖ ≤ (1 + A) ^ i := by
    have h₁ : ‖iteratedFDeriv ℝ i (I ∘ (g ∘ T)) w‖ ≤ A := by
      refine (I.norm_iteratedFDeriv_comp_left hgT (by simp)).trans ?_
      refine (mul_le_mul hI ((comp_right_le hg i).trans (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) hT i) (h i hin (T w) hTw) (norm_nonneg _)
          (by positivity))) (norm_nonneg _) hR₀.le).trans ?_
      have h₂ : R * (R⁻¹ ^ i * A) ≤ R * (R⁻¹ ^ 1 * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hR) hi) hA₀) hR₀.le
      refine h₂.trans_eq ?_
      rw [pow_one, mul_inv_cancel_left₀ hR₀.ne']
    have h₃ : waveActualProject R = rest + (I ∘ (g ∘ T)) := project_eq R
    rw [h₃, iteratedFDeriv_add_apply (rest.contDiff (n := (i : ℕ∞ω))).contDiffAt
      (ContDiffAt.of_le (n := ∞) (I.contDiff.contDiffAt.comp w hgT) (by simp))]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_linear_jet_le rest hi w).trans
      norm_rest_le) h₁).trans ?_)
    exact le_self_pow₀ (le_add_of_nonneg_right hA₀) (by omega)
  refine ⟨?_, fun k hk => ?_⟩
  · have h₁ : ∀ᶠ u in 𝓝 w, ContDiffAt ℝ ∞ f (waveActualProject R u) :=
      hN.continuousAt.eventually (by rw [hNw]; exact hf.1)
    have h₂ : ∀ᶠ u in 𝓝 w, T u ≠ 0 := T.continuous.continuousAt.eventually
      (isOpen_ne.mem_nhds hTw₀)
    filter_upwards [h₁, h₂] with u hu hu'
    refine ContDiffAt.comp u hu ?_
    rw [project_eq]
    exact rest.contDiff.contDiffAt.add (I.contDiff.contDiffAt.comp u
      ((contDiffAt_sphereNormalize hu').comp u T.contDiff.contDiffAt))
  · have h₁ := comp_le (g := f) (f := waveActualProject R) (x := w) (n := k) (C := B) (B := 1 + A)
      (by rw [hNw]; exact hf.contDiffAt) hN (fun i hi => by rw [hNw]; exact hf.2 i (hi.trans hk))
      fun i hi hik => hjet i hi (hik.trans hk)
    refine h₁.trans ?_
    have h₂ : (1 : ℝ) ≤ 1 + A := le_add_of_nonneg_right hA₀
    calc
      _ = (k.factorial : ℝ) * (1 + A) ^ k * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
        (pow_le_pow_right₀ h₂ hk) (by positivity) (by positivity)) hB

end NLW
