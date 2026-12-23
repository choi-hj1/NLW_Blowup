module

public import NLW.Acoustic.VanishCloseSymbolsDescent
public import NLW.Acoustic.GraphHighTransportParameters
public import NLW.Acoustic.GraphSignedNullArc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The smoothed trial phase on the embedded slow torus

Section 6.6 and Sections 8.8 and 8.10. The phase `ψ_h` of the approximate wave is a sum `∑ H ^ i
S_√H f_i` of smoothed coefficients, where `H` is the `h` of the paper, periodic in the two slow
angles. `GraphHighTransportParameters` expresses its first jet in the coordinates `(√H, torus point,
y)` once a lift of the torus to the angles is given; no continuous lift exists on the whole torus.
Here the phase itself is descended.

* `periodic_trialGraphCoefficient_of_smoothedGraph`: the realized trial data state periodicity
  only for the smoothed sum at positive scales. Since the kernel cancels moments through order
  `800`, every coefficient is periodic. Hence the phase is periodic at every signed radius.
* `graphJoinTorusPhase`: the descended phase, of the regularity of the coefficients.
* `graphJoinTorusPhase_sin_cos`: its values at the torus point of a pair of angles.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

private theorem coeff_eq_zero_of_pow_bound {s : Finset ℕ} {n : ℕ} (hs : ∀ i ∈ s, i < n)
    {c : ℕ → ℝ} {C : ℝ} (h : ∀ H ∈ Ioc (0 : ℝ) 1, |∑ i ∈ s, H ^ i * c i| ≤ C * H ^ n) :
    ∀ i ∈ s, c i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    let f (H : ℝ) := ∑ j ∈ s, if j < i then 0 else H ^ (j - i) * c j
    have hf : Continuous f := by
      refine continuous_finsetSum _ fun j _ ↦ ?_
      split
      · exact continuous_const
      · exact (continuous_id.pow _).mul continuous_const
    have hf₀ : f 0 = c i := by
      simp only [f]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        by_cases hj : j < i
        · simp [hj]
        · have hne : j - i ≠ 0 := by omega
          simp [hj, hne]
      · exact fun h ↦ absurd hi h
    have hfac (H : ℝ) : ∑ j ∈ s, H ^ j * c j = H ^ i * f H := by
      simp only [f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs with hji
      · rw [ih j hji hj, mul_zero, mul_zero]
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.mp hji)]
    have hbound : ∀ᶠ H : ℝ in 𝓝[>] 0, |f H| ≤ C * H ^ (n - i) := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with H hH
      have hp : 0 < H ^ i := pow_pos hH.1 i
      have hb := h H hH
      rw [hfac, abs_mul, abs_of_pos hp, ← Nat.add_sub_cancel' (hs i hi).le, pow_add] at hb
      refine le_of_mul_le_mul_left (hb.trans_eq ?_) hp
      ring
    have hl : Tendsto (fun H ↦ |f H|) (𝓝[>] (0 : ℝ)) (𝓝 |c i|) := by
      have ht := (hf.abs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hf₀] at ht
    have hr : Tendsto (fun H : ℝ ↦ C * H ^ (n - i)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun H : ℝ ↦ C * H ^ (n - i)) :=
        continuous_const.mul (continuous_id.pow _)
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hne : n - i ≠ 0 := by have := hs i hi; omega
      simpa only [zero_pow hne, mul_zero] using ht
    exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hl hr hbound) (abs_nonneg _))

section Phase

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- Periodicity of the smoothed graph at all positive scales, as stated in the realized trial
data, gives periodicity of each coefficient: the smoothing error has order `H ^ 400` while the
coefficients have degree at most `199`. -/
theorem periodic_trialGraphCoefficient_of_smoothedGraph {base : G → ℝ} {corr : ℕ → G → ℝ} {a : G}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (801 : ℕ) (trialGraphCoefficient base corr i))
    (hb : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ 801 (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hper : ∀ H > 0, Periodic (trialSmoothedGraph base corr H) a) :
    ∀ i ∈ insert 0 (Finset.Icc 2 199), Periodic (trialGraphCoefficient base corr i) a := by
  obtain ⟨C, _, hC⟩ := exists_trialSmoothedSum_error_bound (insert 0 (Finset.Icc 2 199)) id
    (trialGraphCoefficient base corr) 0 0 hf hb
  intro i hi x
  have key := coeff_eq_zero_of_pow_bound (s := insert 0 (Finset.Icc 2 199)) (n := 400)
    (c := fun i ↦ trialGraphCoefficient base corr i (x + a) - trialGraphCoefficient base corr i x)
    (C := 2 * C) (fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · norm_num
      · have := (Finset.mem_Icc.mp hi).2; omega) ?_ i hi
  · exact sub_eq_zero.mp key
  · intro H hH
    have h₁ := hC H hH (x + a)
    have h₂ := hC H hH x
    simp only [iterate_zero, id_eq, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁ h₂
    have hp : trialSmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
        H (x + a) = trialSmoothedSum (insert 0 (Finset.Icc 2 199)) id
          (trialGraphCoefficient base corr) H x := hper H hH.1 x
    rw [hp] at h₁
    have hd : (∑ i ∈ insert 0 (Finset.Icc 2 199), H ^ i *
        (trialGraphCoefficient base corr i (x + a) - trialGraphCoefficient base corr i x)) =
        trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
          H (x + a) - trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id
            (trialGraphCoefficient base corr) H x := by
      simp only [trialUnsmoothedSum, id_eq, mul_sub, Finset.sum_sub_distrib]
    rw [hd, abs_le]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Periodic coefficients give a periodic phase at every signed radius. -/
theorem graphHighRadiusPhase_add_period {base : G → ℝ} {corr : ℕ → G → ℝ} {a : G}
    (h : ∀ i ∈ insert 0 (Finset.Icc 2 199), Periodic (trialGraphCoefficient base corr i) a)
    (ρ : ℝ) (x : G) :
    graphHighRadiusPhase base corr (ρ, x + a) = graphHighRadiusPhase base corr (ρ, x) := by
  unfold graphHighRadiusPhase
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  exact periodic_trialSmooth (h i hi) (trialKernel volume) ρ x

local notation "PhaseChart" => ℝ × (TorusPhase × Space)

/-- The phase as a function of the normalized angles of period `2π`, the signed radius and the
spatial point. -/
@[expose] def graphJoinAnglePhase (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (L₁ L₂ : ℝ) (base : G → ℝ)
    (corr : ℕ → G → ℝ) (q : (ℝ × ℝ) × (ℝ × Space)) : ℝ :=
  graphHighRadiusPhase base corr
    (q.2.1, eG.symm ((L₁ / (2 * Real.pi) * q.1.1, L₂ / (2 * Real.pi) * q.1.2), q.2.2))

/-- The smoothed trial phase in signed radius, ambient torus coordinates and space. Unlike
`graphHighTorusPhase`, it uses no lift of the torus to the angles. -/
@[expose] def graphJoinTorusPhase (eG : G ≃L[ℝ] (ℝ × ℝ) × Space) (L₁ L₂ : ℝ) (base : G → ℝ)
    (corr : ℕ → G → ℝ) (q : PhaseChart) : ℝ :=
  torusDescent (graphJoinAnglePhase eG L₁ L₂ base corr) (q.2.1, (q.1, q.2.2))

variable {eG : G ≃L[ℝ] (ℝ × ℝ) × Space} {L₁ L₂ : ℝ} {base : G → ℝ} {corr : ℕ → G → ℝ}

private theorem graphJoinAnglePhase_periodic
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0))) :
    (∀ s t x, graphJoinAnglePhase eG L₁ L₂ base corr ((s + 2 * Real.pi, t), x) =
      graphJoinAnglePhase eG L₁ L₂ base corr ((s, t), x)) ∧
    ∀ s t x, graphJoinAnglePhase eG L₁ L₂ base corr ((s, t + 2 * Real.pi), x) =
      graphJoinAnglePhase eG L₁ L₂ base corr ((s, t), x) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  constructor
  · intro s t x
    simp only [graphJoinAnglePhase]
    refine Eq.trans ?_ (graphHighRadiusPhase_add_period h₁ _ _)
    rw [← map_add]
    congr 3
    simp only [Prod.mk_add_mk, add_zero, mul_add, div_mul_cancel₀ _ hpi]
  · intro s t x
    simp only [graphJoinAnglePhase]
    refine Eq.trans ?_ (graphHighRadiusPhase_add_period h₂ _ _)
    rw [← map_add]
    congr 3
    simp only [Prod.mk_add_mk, add_zero, mul_add, div_mul_cancel₀ _ hpi]

/-- The descended phase has the finite regularity of the trial coefficients. -/
theorem contDiff_graphJoinTorusPhase {k : ℕ}
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ k (trialGraphCoefficient base corr i))
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0))) :
    ContDiff ℝ k (graphJoinTorusPhase eG L₁ L₂ base corr) := by
  obtain ⟨hp₁, hp₂⟩ := graphJoinAnglePhase_periodic h₁ h₂
  have ha : ContDiff ℝ k (graphJoinAnglePhase eG L₁ L₂ base corr) :=
    (contDiff_graphHighRadiusPhase hf).comp (contDiff_snd.fst.prodMk
      (eG.symm.contDiff.comp (((contDiff_const.mul contDiff_fst.fst).prodMk
        (contDiff_const.mul contDiff_fst.snd)).prodMk contDiff_snd.snd)))
  exact (contDiff_torusDescent (by exact_mod_cast le_top) ha hp₁ hp₂).comp
    (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd))

/-- On the embedded torus the descended phase is the trial phase at the corresponding angles,
for every signed radius. -/
theorem graphJoinTorusPhase_sin_cos (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
    (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
      Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
    (ρ : ℝ) (θ : ℝ × ℝ) (y : Space) :
    graphJoinTorusPhase eG L₁ L₂ base corr
      (ρ, ((Real.sin (2 * Real.pi / L₁ * θ.1), Real.cos (2 * Real.pi / L₁ * θ.1)),
        (Real.sin (2 * Real.pi / L₂ * θ.2), Real.cos (2 * Real.pi / L₂ * θ.2))), y) =
      graphHighRadiusPhase base corr (ρ, eG.symm (θ, y)) := by
  obtain ⟨hp₁, hp₂⟩ := graphJoinAnglePhase_periodic h₁ h₂
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e₁ : L₁ / (2 * Real.pi) * (2 * Real.pi / L₁ * θ.1) = θ.1 := by field_simp
  have e₂ : L₂ / (2 * Real.pi) * (2 * Real.pi / L₂ * θ.2) = θ.2 := by field_simp
  simp only [graphJoinTorusPhase]
  rw [torusDescent_sin_cos hp₁ hp₂]
  simp only [graphJoinAnglePhase, e₁, e₂]

end Phase

end NLW
