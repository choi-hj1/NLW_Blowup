module

public import NLW.Angular.IncidentSquare
public import NLW.Angular.SlowSource

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The first incident heat source

The angular mean of the squared incident field gives the slow heat source,
independently of the radial phase. The local identity also transfers joint
regularity and weighted estimates from the diagonal formula.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

/-- The first chart heat source, with the radial phase held fixed when taking
the slow time derivative. -/
@[expose] noncomputable def incidentHeatSource (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (t : ℝ) (y : ℝ × ℝ) (x : ℝ) : ℝ :=
  (1 / 4) * deriv (fun r : ℝ => r ^ 2 *
    angularMean (fun θ => qIn N Λ lam r y θ x ^ 2)) t

/-- One positive width, chosen before the envelope, gives local equality of the
actual and diagonal sources around every point of the closed slab, jointly
in time, chart position, and radial phase. -/
theorem exists_incident_heat_source_eventuallyEq_common_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ p : (ℝ × (ℝ × ℝ)) × ℝ, 1 - δ ≤ p.1.1 →
          (fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
            incidentHeatSource N Λ lam q.1.1 q.1.2 q.2) =ᶠ[𝓝 p]
            (fun q => slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
              (incidentVelocity N Λ) (angularDamping N Λ) q.1.1 q.1.2) := by
  obtain ⟨δ₀, hδ₀, hsquare⟩ := exists_incident_square_common_slab hN hΛ
  let δ := min (δ₀ / 2) (1 / 2)
  have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  refine ⟨δ, lt_min (half_pos hδ₀) (by norm_num), (min_le_right _ _).trans (by norm_num),
    fun lam hlam hrange p hp => ?_⟩
  have hleft : 1 - δ₀ < p.1.1 := (sub_lt_sub_left hδlt 1).trans_le hp
  have hnear : ∀ᶠ q : (ℝ × (ℝ × ℝ)) × ℝ in 𝓝 p, 1 - δ₀ < q.1.1 :=
    continuousAt_const.eventually_lt (continuous_fst.comp continuous_fst).continuousAt hleft
  filter_upwards [hnear] with q hq
  have hweighted :
      (fun r : ℝ => r ^ 2 * angularMean (fun θ => qIn N Λ lam r q.1.2 θ q.2 ^ 2)) =ᶠ[𝓝 q.1.1]
        (fun r => r ^ 2 *
          (∑ i : AngularIndex N,
            (incidentAmplitude N Λ lam (q.1.2 - (r - 1) • incidentVelocity N Λ i) *
              Real.exp (-angularDamping N Λ i * (r - 1))) ^ 2) / 2) := by
    filter_upwards [eventually_gt_nhds hq] with r hr
    rw [hsquare lam hlam hrange r hr.le q.1.2 q.2]
    ring
  simp only [incidentHeatSource, slowIncidentSource, hweighted.deriv_eq]

private theorem incidentAmplitude_eq_const_smul (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) :
    incidentAmplitude N Λ lam = fun y => (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) • lam y := by
  funext y
  rw [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]

private theorem norm_iteratedFDeriv_comp_phase_projection_le
    {f : ℝ × (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (p : ℝ × (ℝ × ℝ)) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun q : (ℝ × (ℝ × ℝ)) × ℝ => f q.1) (p, x)‖ ≤
      ‖iteratedFDeriv ℝ n f p‖ := by
  let P := ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) ℝ
  change ‖iteratedFDeriv ℝ n (f ∘ P) (p, x)‖ ≤ _
  rw [P.iteratedFDeriv_comp_right hf (p, x) (by simp)]
  change ‖(iteratedFDeriv ℝ n f p).compContinuousLinearMap (fun _ => P)‖ ≤ _
  refine ((iteratedFDeriv ℝ n f p).norm_compContinuousLinearMap_le (fun _ => P)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun q => ?_
    change ‖q.1‖ ≤ 1 * ‖q‖
    rw [one_mul]
    exact norm_fst_le q
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hP)

/-- On one common closed slab, the first heat source agrees pointwise with
the slow source and is jointly smooth at every slab point. Each derivative
of order `n`, with any polynomial time weight `k`, decays uniformly in chart
position and radial phase, both with the phase fixed and with it included
as a variable. The estimate uses one uniform envelope jet bound through
order `n + 1`, scaled by the incident amplitude factor. Any positive rate
below `Λ² / 128` is allowed. -/
theorem exists_incident_heat_source_common_slab {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
        (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (p : ℝ × (ℝ × ℝ)) (x : ℝ), 1 - δ ≤ p.1 →
          incidentHeatSource N Λ lam p.1 p.2 x =
            slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
              (incidentVelocity N Λ) (angularDamping N Λ) p.1 p.2 ∧
          ContDiffAt ℝ ∞
            (fun q : ℝ × (ℝ × ℝ) => incidentHeatSource N Λ lam q.1 q.2 x) p ∧
          ContDiffAt ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
            incidentHeatSource N Λ lam q.1.1 q.1.2 q.2) (p, x)) ∧
        ∀ (n k : ℕ) {d M : ℝ}, 0 < d → d < (Λ : ℝ) ^ 2 / 128 →
          (∀ j ≤ n + 1, ∀ y, ‖iteratedFDeriv ℝ j lam y‖ ≤ M) →
          ∃ C ≥ 0, ∀ (p : ℝ × (ℝ × ℝ)) (x : ℝ), 1 - δ ≤ p.1 →
            (1 + p.1) ^ k *
              ‖iteratedFDeriv ℝ n
                (fun q : ℝ × (ℝ × ℝ) => incidentHeatSource N Λ lam q.1 q.2 x) p‖ ≤
              C * Real.exp (-d * p.1) ∧
            (1 + p.1) ^ k *
              ‖iteratedFDeriv ℝ n (fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
                incidentHeatSource N Λ lam q.1.1 q.1.2 q.2) (p, x)‖ ≤
              C * Real.exp (-d * p.1) := by
  obtain ⟨δ, hδ, hδ₁, heq⟩ := exists_incident_heat_source_eventuallyEq_common_slab hN hΛ
  refine ⟨δ, hδ, hδ₁, fun lam hlam hrange => ?_⟩
  have hamp : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    rw [incidentAmplitude_eq_const_smul]
    exact (contDiff_const (c := (245760 : ℝ) / ((Λ : ℝ) ^ 2 * (N : ℝ)))).smul hlam
  let source := fun q : ℝ × (ℝ × ℝ) =>
    slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
      (incidentVelocity N Λ) (angularDamping N Λ) q.1 q.2
  have hs : ContDiff ℝ ∞ source :=
    contDiff_slowIncidentSource (fun _ _ => hamp) (incidentVelocity N Λ) (angularDamping N Λ)
  have hlocal (p : ℝ × (ℝ × ℝ)) (x : ℝ) (hp : 1 - δ ≤ p.1) :
      (fun q : ℝ × (ℝ × ℝ) => incidentHeatSource N Λ lam q.1 q.2 x) =ᶠ[𝓝 p] source := by
    have hline : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q, x)) (𝓝 p) (𝓝 (p, x)) :=
      continuousAt_id.prodMk continuousAt_const
    simpa only [Function.comp_def] using (heq lam hlam hrange (p, x) hp).comp_tendsto hline
  constructor
  · intro p x hp
    refine ⟨(hlocal p x hp).eq_of_nhds, hs.contDiffAt.congr_of_eventuallyEq (hlocal p x hp), ?_⟩
    have hfull : ContDiffAt ℝ ∞ (fun q : (ℝ × (ℝ × ℝ)) × ℝ => source q.1) (p, x) :=
      (hs.comp contDiff_fst).contDiffAt
    exact hfull.congr_of_eventuallyEq (heq lam hlam hrange (p, x) hp)
  · intro n k d M _ hd hM
    have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
    have hdamp (i : AngularIndex N) :
        d < 2 * angularDamping N Λ i := by
      have h := (angular_damping_bounds hN₁ (Λ : ℝ) i).1
      linarith only [hd, h]
    have hjet : ∃ A, ∀ j ≤ n + 1, ∀ y,
        ‖iteratedFDeriv ℝ j (incidentAmplitude N Λ lam) y‖ ≤ A := by
      refine ⟨‖(245760 : ℝ) / ((Λ : ℝ) ^ 2 * (N : ℝ))‖ * M, fun j hj y => ?_⟩
      rw [incidentAmplitude_eq_const_smul,
        iteratedFDeriv_const_smul_apply' (hlam.of_le (by simp)).contDiffAt, norm_smul]
      exact mul_le_mul_of_nonneg_left (hM j hj y) (norm_nonneg _)
    obtain ⟨C, hC₀, hC⟩ := exists_bound_iteratedFDeriv_slowIncidentSource
      (s := (Finset.univ : Finset (AngularIndex N)))
      (a := fun _ => incidentAmplitude N Λ lam) (fun _ _ => hamp)
      (incidentVelocity N Λ) (angularDamping N Λ) (fun i _ => hdamp i) n k (fun _ _ => hjet)
    refine ⟨C, hC₀, fun p x hp => ?_⟩
    have ht := (sub_nonneg.mpr hδ₁).trans hp
    constructor
    · rw [((hlocal p x hp).iteratedFDeriv ℝ n).eq_of_nhds]
      exact hC p ht
    · rw [((heq lam hlam hrange (p, x) hp).iteratedFDeriv ℝ n).eq_of_nhds]
      change (1 + p.1) ^ k *
        ‖iteratedFDeriv ℝ n (fun q : (ℝ × (ℝ × ℝ)) × ℝ => source q.1) (p, x)‖ ≤ _
      have hproj := norm_iteratedFDeriv_comp_phase_projection_le hs n p x
      exact (mul_le_mul_of_nonneg_left hproj (pow_nonneg (add_nonneg zero_le_one ht) k)).trans
        (hC p ht)

end NLW
