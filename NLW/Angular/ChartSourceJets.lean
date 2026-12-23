module

public import NLW.Angular.FrameChart
public import NLW.Angular.IncidentSource
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

/-! # Mixed jets of the incident source in ambient unit coordinates

Time derivatives insert unit time directions in the joint jets. The scaled frame
projection contributes one factor of the radius per spatial derivative.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The ambient frame projection as a continuous linear map to planar pairs. -/
@[expose] noncomputable def frameProjectionCLM (p : UnitSphere) : Space →L[ℝ] ℝ × ℝ :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 0).prod
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 1)).comp
      (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap

/-- The linear projection agrees with the chart's planar coordinate map. -/
@[simp] theorem frameProjectionCLM_apply (p : UnitSphere) (x : Space) :
    frameProjectionCLM p x = frameProjection p x := rfl

/-- The frame projection is contractive for the default norm on planar pairs. -/
theorem norm_frameProjectionCLM_le_one (p : UnitSphere) : ‖frameProjectionCLM p‖ ≤ 1 := by
  refine (frameProjectionCLM p).opNorm_le_bound zero_le_one fun x => ?_
  simpa only [dist_eq_norm, ← frameProjectionCLM_apply, map_zero, sub_zero,
    NNReal.coe_one, one_mul] using (lipschitzWith_frameProjection p).dist_le_mul x 0

private theorem time_slice_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × E => iteratedDeriv m (fun r => f (r, q.2)) q.1) ∧
      ∀ (n : ℕ) (q : ℝ × E),
        ‖iteratedFDeriv ℝ n (fun z : ℝ × E => iteratedDeriv m (fun r => f (r, z.2)) z.1) q‖ ≤
          ‖iteratedFDeriv ℝ (n + m) f q‖ := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero, Prod.eta, Nat.add_zero] using
      (show ContDiff ℝ ∞ f ∧ ∀ (n : ℕ) (q : ℝ × E),
        ‖iteratedFDeriv ℝ n f q‖ ≤ ‖iteratedFDeriv ℝ n f q‖ from ⟨hf, fun _ _ => le_rfl⟩)
  | succ m ih =>
    let F := fun q : ℝ × E => iteratedDeriv m (fun r => f (r, q.2)) q.1
    let u : ℝ × E := (1, 0)
    have hF : ContDiff ℝ ∞ F := ih.1
    have hDF : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
    have heq : (fun q : ℝ × E => iteratedDeriv (m + 1) (fun r => f (r, q.2)) q.1) =
        fun q => fderiv ℝ F q u := by
      funext q
      rw [iteratedDeriv_succ]
      have hline : HasDerivAt (fun r : ℝ => (r, q.2)) u q.1 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
      have hcomp := ((hF.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.1 hline
      simpa only [Function.comp_def, F, Prod.eta] using hcomp.deriv
    rw [heq]
    refine ⟨hDF.clm_apply contDiff_const, fun n q => ?_⟩
    have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
    have hstep : ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ F z u) q‖ ≤
        ‖iteratedFDeriv ℝ (n + 1) F q‖ := by
      simpa only [hu, one_mul, norm_iteratedFDeriv_fderiv] using
        norm_iteratedFDeriv_clm_apply_const (c := u) (x := q)
          hDF.contDiffAt (show (n : ℕ∞ω) ≤ ∞ by simp)
    refine hstep.trans ?_
    rw [show n + (m + 1) = (n + 1) + m by omega]
    exact ih.2 (n + 1) q

private theorem norm_iteratedFDeriv_comp_add_clm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (a : F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun z => f (L z + a)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (L x + a)‖ * ‖L‖ ^ n := by
  have hshift : ContDiff ℝ ∞ (fun z : F => f (z + a)) :=
    hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ n ((fun z : F => f (z + a)) ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hshift x (by simp), iteratedFDeriv_comp_add_right]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x + a)).norm_compContinuousLinearMap_le (fun _ => L)

/-- The mixed jet is bounded by the joint jet of total order at the projected point.
The spatial arguments contribute the radius factor, while the time arguments have unit norm. -/
theorem norm_iteratedFDeriv_iteratedDeriv_frameProjection_le
    {g : ℝ → (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2))
    (p : UnitSphere) {J : ℝ} (hJ : 0 ≤ J) (n m : ℕ) (t : ℝ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun z : Space =>
        iteratedDeriv m (fun r => g r (frameProjection p (J • z))) t) x‖ ≤
      ‖iteratedFDeriv ℝ (n + m) (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2)
        (t, frameProjection p (J • x))‖ * J ^ n := by
  let L := (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (J • frameProjectionCLM p)
  have hL : ‖L‖ ≤ J := by
    calc
      ‖L‖ ≤ ‖ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)‖ * ‖J • frameProjectionCLM p‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (J * 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJ]
        exact mul_le_mul (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
          (mul_le_mul_of_nonneg_left (norm_frameProjectionCLM_le_one p) hJ)
          (mul_nonneg hJ (norm_nonneg _)) zero_le_one
      _ = J := by rw [one_mul, mul_one]
  have happly (z : Space) : L z + (t, 0) = (t, frameProjection p (J • z)) := by
    change (0, J • frameProjectionCLM p z) + (t, 0) = _
    rw [Prod.mk_add_mk, zero_add, add_zero, ← map_smul, frameProjectionCLM_apply]
  obtain ⟨hsmooth, hjets⟩ := time_slice_jets hg m
  have h := norm_iteratedFDeriv_comp_add_clm_le hsmooth L (t, 0) n x
  simp only [happly] at h
  refine h.trans (mul_le_mul (hjets n (t, frameProjection p (J • x)))
    (pow_le_pow_left₀ (norm_nonneg _) hL _) (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

/-- Uniform exponential bounds on joint jets transfer to ordinary time derivatives
followed by ambient spatial Fréchet derivatives, with the same jet constants. -/
theorem norm_iteratedFDeriv_iteratedDeriv_frameProjection_le_exp
    {g : ℝ → (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2))
    {s : Set ℝ} {C : ℕ → ℝ} {d : ℝ}
    (hjet : ∀ k t, t ∈ s → ∀ y,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) (t, y)‖ ≤
        C k * Real.exp (-d * t))
    (p : UnitSphere) {J : ℝ} (hJ : 0 ≤ J) (n m : ℕ) {t : ℝ} (ht : t ∈ s) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun z : Space =>
        iteratedDeriv m (fun r => g r (frameProjection p (J • z))) t) x‖ ≤
      C (n + m) * J ^ n * Real.exp (-d * t) := by
  refine (norm_iteratedFDeriv_iteratedDeriv_frameProjection_le hg p hJ n m t x).trans ?_
  rw [mul_right_comm (C (n + m))]
  exact mul_le_mul_of_nonneg_right (hjet (n + m) t ht _) (pow_nonneg hJ n)

/-- The slow source at the incident profile has exponentially decaying mixed jets
in ambient unit coordinates, uniformly over the frame and the radius.
The envelope bounds are needed only through order `n + m + 1`. -/
theorem exists_bound_mixed_jets_slowIncidentSource_frameProjection {N Λ : ℕ}
    (hN : 1 ≤ N) {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (n m : ℕ) {d M : ℝ} (hd : d < (Λ : ℝ) ^ 2 / 128)
    (hjet : ∀ j ≤ n + m + 1, ∀ y, ‖iteratedFDeriv ℝ j lam y‖ ≤ M) :
    ∃ C ≥ 0, ∀ (p : UnitSphere) (J : ℝ), 0 ≤ J → ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
      ‖iteratedFDeriv ℝ n (fun z : Space => iteratedDeriv m (fun r =>
        slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) r (frameProjection p (J • z))) t) x‖ ≤
        C * J ^ n * Real.exp (-d * t) := by
  have hamp_eq : incidentAmplitude N Λ lam =
      fun y => (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) • lam y := by
    funext y
    rw [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
  have hamp : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    rw [hamp_eq]
    exact (contDiff_const (c := (245760 : ℝ) / ((Λ : ℝ) ^ 2 * (N : ℝ)))).smul hlam
  have hamp_jet : ∃ A, ∀ j ≤ n + m + 1, ∀ y,
      ‖iteratedFDeriv ℝ j (incidentAmplitude N Λ lam) y‖ ≤ A := by
    refine ⟨‖(245760 : ℝ) / ((Λ : ℝ) ^ 2 * (N : ℝ))‖ * M, fun j hj y => ?_⟩
    rw [hamp_eq, iteratedFDeriv_const_smul_apply' (hlam.of_le (by simp)).contDiffAt, norm_smul]
    exact mul_le_mul_of_nonneg_left (hjet j hj y) (norm_nonneg _)
  have hdamp (i : AngularIndex N) : d < 2 * angularDamping N Λ i := by
    linarith only [hd, (angular_damping_bounds hN (Λ : ℝ) i).1]
  obtain ⟨C, hC₀, hC⟩ := exists_bound_iteratedFDeriv_slowIncidentSource
    (s := (Finset.univ : Finset (AngularIndex N))) (a := fun _ => incidentAmplitude N Λ lam)
    (fun _ _ => hamp) (incidentVelocity N Λ) (angularDamping N Λ)
    (fun i _ => hdamp i) (n + m) 0 (fun _ _ => hamp_jet)
  have hs := contDiff_slowIncidentSource
    (s := (Finset.univ : Finset (AngularIndex N))) (fun _ _ => hamp)
    (incidentVelocity N Λ) (angularDamping N Λ)
  refine ⟨C, hC₀, fun p J hJ t ht x => ?_⟩
  refine (norm_iteratedFDeriv_iteratedDeriv_frameProjection_le hs p hJ n m t x).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [pow_zero, one_mul] using hC (t, frameProjection p (J • x)) ht)
    (pow_nonneg hJ n)

/-- On the common closed incident slab the same estimate holds for the actual
heat source at every fixed radial phase, uniformly in that phase. -/
theorem exists_bound_mixed_jets_incidentHeatSource_frameProjection_common_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (n m : ℕ) {d M : ℝ}, d < (Λ : ℝ) ^ 2 / 128 →
          (∀ j ≤ n + m + 1, ∀ y, ‖iteratedFDeriv ℝ j lam y‖ ≤ M) →
          ∃ C ≥ 0, ∀ (p : UnitSphere) (J : ℝ), 0 ≤ J → ∀ t : ℝ, 1 - δ ≤ t →
            ∀ (x : Space) (phase : ℝ),
              ‖iteratedFDeriv ℝ n (fun z : Space => iteratedDeriv m (fun r =>
                incidentHeatSource N Λ lam r (frameProjection p (J • z)) phase) t) x‖ ≤
                C * J ^ n * Real.exp (-d * t) := by
  obtain ⟨δ, hδ, hδ₁, heq⟩ := exists_incident_heat_source_eventuallyEq_common_slab hN hΛ
  refine ⟨δ, hδ, hδ₁, fun lam hlam hrange n m d M hd hjet => ?_⟩
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  obtain ⟨C, hC₀, hC⟩ :=
    exists_bound_mixed_jets_slowIncidentSource_frameProjection hN₁ hlam n m hd hjet
  refine ⟨C, hC₀, fun p J hJ t ht x phase => ?_⟩
  have htime (z : Space) :
      iteratedDeriv m (fun r => incidentHeatSource N Λ lam r (frameProjection p (J • z)) phase) t =
        iteratedDeriv m (fun r => slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
          (incidentVelocity N Λ) (angularDamping N Λ) r (frameProjection p (J • z))) t := by
    let y := frameProjection p (J • z)
    have hline : Tendsto (fun r : ℝ => ((r, y), phase)) (𝓝 t) (𝓝 ((t, y), phase)) :=
      (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
    exact ((heq lam hlam hrange ((t, y), phase) ht).comp_tendsto hline).iteratedDeriv_eq m
  rw [funext htime]
  exact hC p J hJ t ((sub_nonneg.mpr hδ₁).trans ht) x

end NLW
