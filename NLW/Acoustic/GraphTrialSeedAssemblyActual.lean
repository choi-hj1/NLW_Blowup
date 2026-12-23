module

public import NLW.Acoustic.GraphTrialSeedFamilyAssembly
public import NLW.Acoustic.GraphTrialSeedSlots
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Concrete seed inverse and ball readout

The interior seed of Proposition 6.1 is constructed by solving on joined derivative slots, and the
operator of the damping is added. This module builds the frozen inverse from concrete jet recovery,
constructs the similarity chart cutoffs, extends first-derivative readout linearly from compatible
jets, and identifies the Cartesian equation using continuous projected readback.
-/

public section

noncomputable section

open Filter Function Metric Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NLW

section FrozenInverseBuilders

variable {S I T Lo G Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- Uniform operator-norm bound on `seedJoinedTrialBall` from a Lipschitz
estimate in the localized low norm and the operator norm at `0`. -/
theorem seedJoined_opNorm_le_of_lipschitz
    (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (ref_norm : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    {radius : ℝ} (hr : 0 ≤ radius)
    (lowNorm : Lo → ℝ) {comparison : ℝ} (hcomp : 0 ≤ comparison)
    (lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖)
    (op : Slots → Slots →L[ℝ] Q) {lip : ℝ} (hlip : 0 ≤ lip)
    (h_lip :
      ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
        ‖(op w - op v) u‖ ≤ lip * lowNorm (forget (v - w)) * ‖u‖)
    {v : Slots} (hv : v ∈ seedJoinedTrialBall forget dirichlet tests weight radius) :
    ‖op v‖ ≤ ‖op 0‖ + lip * (comparison * ‖forget‖ * radius) := by
  have hzero : (0 : Slots) ∈ seedJoinedTrialBall forget dirichlet tests weight radius :=
    zero_mem_seedJoinedTrialBall forget dirichlet tests weight hr
  have hvr : ‖v‖ ≤ radius :=
    (norm_le_seedJoinedCenterNorm_of_ref weight ref ref_norm v).trans (hv.2.2 ref)
  have hfv : ‖forget (0 - v)‖ ≤ ‖forget‖ * radius := by
    rw [zero_sub, map_neg, norm_neg]
    exact (forget.le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hvr (ContinuousLinearMap.opNorm_nonneg forget))
  have hNfv : lowNorm (forget (0 - v)) ≤ comparison * ‖forget‖ * radius := by
    calc
      lowNorm (forget (0 - v)) ≤ comparison * ‖forget (0 - v)‖ := lowNorm_le_norm _
      _ ≤ comparison * (‖forget‖ * radius) := mul_le_mul_of_nonneg_left hfv hcomp
      _ = comparison * ‖forget‖ * radius := (mul_assoc _ _ _).symm
  refine ContinuousLinearMap.opNorm_le_bound (op v)
    (add_nonneg (ContinuousLinearMap.opNorm_nonneg (op 0))
      (mul_nonneg hlip (mul_nonneg (mul_nonneg hcomp (ContinuousLinearMap.opNorm_nonneg forget)) hr))) ?_
  intro u
  have hdiff : ‖(op v - op 0) u‖ ≤ lip * (comparison * ‖forget‖ * radius) * ‖u‖ :=
    (h_lip 0 hzero v hv u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNfv hlip) (norm_nonneg u))
  have h0u : ‖op 0 u‖ ≤ ‖op 0‖ * ‖u‖ := (op 0).le_opNorm u
  calc
    ‖op v u‖ = ‖(op v - op 0) u + op 0 u‖ := by simp
    _ ≤ ‖(op v - op 0) u‖ + ‖op 0 u‖ := norm_add_le _ _
    _ ≤ lip * (comparison * ‖forget‖ * radius) * ‖u‖ + ‖op 0‖ * ‖u‖ :=
      add_le_add hdiff h0u
    _ = (‖op 0‖ + lip * (comparison * ‖forget‖ * radius)) * ‖u‖ := by ring

/-- Pointwise bound on `‖op v w‖` over `seedJoinedTrialBall`. -/
theorem seedJoined_apply_norm_le_of_lipschitz
    (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (ref_norm : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    {radius : ℝ} (hr : 0 ≤ radius)
    (lowNorm : Lo → ℝ) {comparison : ℝ} (hcomp : 0 ≤ comparison)
    (lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖)
    (op : Slots → Slots →L[ℝ] Q) {lip : ℝ} (hlip : 0 ≤ lip)
    (h_lip :
      ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
        ‖(op w - op v) u‖ ≤ lip * lowNorm (forget (v - w)) * ‖u‖)
    {v w : Slots}
    (hv : v ∈ seedJoinedTrialBall forget dirichlet tests weight radius)
    (hw : w ∈ seedJoinedTrialBall forget dirichlet tests weight radius) :
    ‖op v w‖ ≤ (‖op 0‖ + lip * (comparison * ‖forget‖ * radius)) * radius := by
  have hwr : ‖w‖ ≤ radius :=
    (norm_le_seedJoinedCenterNorm_of_ref weight ref ref_norm w).trans (hw.2.2 ref)
  have hop := seedJoined_opNorm_le_of_lipschitz forget dirichlet tests weight ref ref_norm hr
    lowNorm hcomp lowNorm_le_norm op hlip h_lip hv
  calc
    ‖op v w‖ ≤ ‖op v‖ * ‖w‖ := (op v).le_opNorm w
    _ ≤ (‖op 0‖ + lip * (comparison * ‖forget‖ * radius)) * radius :=
      mul_le_mul hop hwr (norm_nonneg w)
        (add_nonneg (ContinuousLinearMap.opNorm_nonneg (op 0))
          (mul_nonneg hlip
            (mul_nonneg (mul_nonneg hcomp (ContinuousLinearMap.opNorm_nonneg forget)) hr)))

/-- Construct the damping cap and Neumann bounds from operator norm and
Lipschitz estimates. -/
def seedAssemblyFrozenInverse_of_lipschitz
    (forget : Slots →L[ℝ] Lo) (dirichlet : Submodule ℝ Lo)
    (closed_dirichlet : IsClosed (dirichlet : Set Lo)) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (ref_norm : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖)
    (radius : ℝ) (radius_pos : 0 < radius)
    (lowNorm : Lo → ℝ) (comparison : ℝ) (hcomp : 0 ≤ comparison)
    (norm_le_lowNorm : ∀ z, ‖z‖ ≤ lowNorm z)
    (lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖)
    (lowNorm_add : ∀ x y, lowNorm (x + y) ≤ lowNorm x + lowNorm y)
    (injectSource : G →L[ℝ] Q)
    (frozen : Slots →ₗ[ℝ] Q)
    (trial damping : Slots → Slots →L[ℝ] Q)
    (inverse : Q →L[ℝ] Slots)
    (source chirp : G)
    (high low trialLip dampingLip : ℝ)
    (high_nonneg : 0 ≤ high) (low_nonneg : 0 ≤ low)
    (trialLip_nonneg : 0 ≤ trialLip) (dampingLip_nonneg : 0 ≤ dampingLip)
    (source_small : high * (2 * ‖injectSource‖) * ‖source‖ ≤ radius / 2)
    (trial_small : 2 * low * (trialLip * radius) ≤ 1 / 4)
    (invBound : ℝ) (inverse_norm_le : ‖inverse‖ ≤ invBound)
    (trial_op_small :
      (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) * invBound ≤ 1 / 4)
    (right_inverse : ∀ y, frozen (inverse y) = y)
    (inverse_dirichlet : ∀ y, forget (inverse y) ∈ dirichlet)
    (inverse_test : ∀ y t, tests t (inverse y) = 0)
    (inverse_high : ∀ i y, seedJoinedCenterNorm weight i (inverse y) ≤ high * ‖y‖)
    (frozen_low : ∀ u, lowNorm (forget u) ≤ low * ‖frozen u‖)
    (trial_lipschitz :
      ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
        ‖(trial w - trial v) u‖ ≤ trialLip * lowNorm (forget (v - w)) * ‖u‖)
    (damping_lipschitz :
      ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius,
      ∀ w ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
        ‖(damping w - damping v) u‖ ≤ dampingLip * lowNorm (forget (v - w)) * ‖u‖)
    (perturbation_low :
      ∀ δ : ℝ,
        |δ| ≤ (4 * ((‖damping 0‖ + dampingLip * (comparison * ‖forget‖ * radius)) *
          invBound + 1))⁻¹ →
        ∀ v ∈ seedJoinedTrialBall forget dirichlet tests weight radius, ∀ u,
          low * ‖(trial v + δ • damping v) u‖ ≤ lowNorm (forget u) / 2)
    (tests_separate : ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0) :
    SeedAssemblyFrozenInverse E μ ν T Lo G Q :=
  let dampingOp := ‖damping 0‖ + dampingLip * (comparison * ‖forget‖ * radius)
  let cap := (4 * (dampingOp * invBound + 1))⁻¹
  have hdampingOp_nonneg : 0 ≤ dampingOp :=
    add_nonneg (ContinuousLinearMap.opNorm_nonneg (damping 0))
      (mul_nonneg dampingLip_nonneg
        (mul_nonneg (mul_nonneg hcomp (ContinuousLinearMap.opNorm_nonneg forget))
          radius_pos.le))
  have hinv_nonneg : 0 ≤ invBound := (norm_nonneg inverse).trans inverse_norm_le
  have hden_pos : 0 < 4 * (dampingOp * invBound + 1) := by
    have : 0 ≤ dampingOp * invBound := mul_nonneg hdampingOp_nonneg hinv_nonneg
    linarith
  { forget := forget
    dirichlet := dirichlet
    closed_dirichlet := closed_dirichlet
    tests := tests
    weight := weight
    ref := ref
    ref_norm := ref_norm
    radius := radius
    radius_pos := radius_pos
    lowNorm := lowNorm
    comparison := comparison
    norm_le_lowNorm := norm_le_lowNorm
    lowNorm_le_norm := lowNorm_le_norm
    lowNorm_add := lowNorm_add
    injectSource := injectSource
    frozen := frozen
    trial := trial
    damping := damping
    inverse := inverse
    source := source
    chirp := chirp
    cap := cap
    high := high
    low := low
    trialLip := trialLip
    dampingLip := dampingLip
    dampingBound := dampingOp * radius
    cap_pos := inv_pos.mpr hden_pos
    high_nonneg := high_nonneg
    low_nonneg := low_nonneg
    trialLip_nonneg := trialLip_nonneg
    dampingLip_nonneg := dampingLip_nonneg
    dampingBound_nonneg := mul_nonneg hdampingOp_nonneg radius_pos.le
    source_small := source_small
    trial_small := trial_small
    right_inverse := right_inverse
    inverse_dirichlet := inverse_dirichlet
    inverse_test := inverse_test
    inverse_high := inverse_high
    neumann_small := fun δ hδ v hv ↦ by
      have htv := seedJoined_opNorm_le_of_lipschitz forget dirichlet tests weight ref ref_norm
        radius_pos.le lowNorm hcomp lowNorm_le_norm trial trialLip_nonneg trial_lipschitz hv
      have hdv := seedJoined_opNorm_le_of_lipschitz forget dirichlet tests weight ref ref_norm
        radius_pos.le lowNorm hcomp lowNorm_le_norm damping dampingLip_nonneg damping_lipschitz hv
      have hsum_op : ‖trial v + δ • damping v‖ ≤ ‖trial v‖ + |δ| * ‖damping v‖ :=
        ContinuousLinearMap.opNorm_le_bound _
          (add_nonneg (ContinuousLinearMap.opNorm_nonneg (trial v))
            (mul_nonneg (abs_nonneg δ) (ContinuousLinearMap.opNorm_nonneg (damping v))))
          fun u ↦ by
            calc
              ‖(trial v + δ • damping v) u‖ = ‖trial v u + δ • damping v u‖ := rfl
              _ ≤ ‖trial v u‖ + ‖δ • damping v u‖ := norm_add_le _ _
              _ = ‖trial v u‖ + |δ| * ‖damping v u‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖trial v‖ * ‖u‖ + |δ| * (‖damping v‖ * ‖u‖) :=
                add_le_add ((trial v).le_opNorm u)
                  (mul_le_mul_of_nonneg_left ((damping v).le_opNorm u) (abs_nonneg δ))
              _ = (‖trial v‖ + |δ| * ‖damping v‖) * ‖u‖ := by ring
      have hcap_le : cap * (dampingOp * invBound) ≤ 1 / 4 := by
        dsimp only [cap]
        rw [inv_mul_le_iff₀ hden_pos]
        linarith
      have hstep : ‖(trial v + δ • damping v).comp inverse‖ ≤
          (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) * ‖inverse‖ +
            |δ| * (dampingOp * ‖inverse‖) := by
        calc
          ‖(trial v + δ • damping v).comp inverse‖
              ≤ ‖trial v + δ • damping v‖ * ‖inverse‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖trial v‖ + |δ| * ‖damping v‖) * ‖inverse‖ :=
                mul_le_mul_of_nonneg_right hsum_op (ContinuousLinearMap.opNorm_nonneg inverse)
          _ = ‖trial v‖ * ‖inverse‖ + |δ| * (‖damping v‖ * ‖inverse‖) := by ring
          _ ≤ (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) * ‖inverse‖ +
                |δ| * (dampingOp * ‖inverse‖) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right htv (ContinuousLinearMap.opNorm_nonneg inverse))
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hdv (ContinuousLinearMap.opNorm_nonneg inverse))
                    (abs_nonneg δ))
      have hTnn : 0 ≤ ‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius) :=
        add_nonneg (ContinuousLinearMap.opNorm_nonneg (trial 0))
          (mul_nonneg trialLip_nonneg
            (mul_nonneg (mul_nonneg hcomp (ContinuousLinearMap.opNorm_nonneg forget))
              radius_pos.le))
      have h1 : (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) * ‖inverse‖ ≤
          (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) * invBound :=
        mul_le_mul_of_nonneg_left inverse_norm_le hTnn
      have h2 : |δ| * (dampingOp * ‖inverse‖) ≤ |δ| * (dampingOp * invBound) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inverse_norm_le hdampingOp_nonneg)
          (abs_nonneg δ)
      have hd_le : |δ| * (dampingOp * invBound) ≤ cap * (dampingOp * invBound) :=
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hdampingOp_nonneg hinv_nonneg)
      linarith only [hstep, h1, h2, trial_op_small, hd_le, hcap_le]
    frozen_low := frozen_low
    perturbation_low := perturbation_low
    trial_lipschitz := trial_lipschitz
    damping_lipschitz := damping_lipschitz
    damping_bound := fun v hv w hw ↦
      seedJoined_apply_norm_le_of_lipschitz forget dirichlet tests weight ref ref_norm
        radius_pos.le lowNorm hcomp lowNorm_le_norm damping dampingLip_nonneg damping_lipschitz hv hw
    tests_separate := tests_separate }

/-- The low-norm estimate of the contraction in Section 6.1, required on the ambient space, forces
both perturbations to vanish on the kernel of the low readback when the low constant is positive. -/
theorem SeedAssemblyFrozenInverse.trial_damping_eq_zero_of_forget_eq_zero
    (f : SeedAssemblyFrozenInverse E μ ν T Lo G Q) (hlow : 0 < f.low)
    {v u : Slots} (hv : v ∈ f.ball) (hu : f.forget u = 0) :
    f.trial v u = 0 ∧ f.damping v u = 0 := by
  have hzero : f.lowNorm (f.forget u) ≤ 0 := by
    rw [hu]
    simpa only [norm_zero, mul_zero] using f.lowNorm_le_norm (0 : Lo)
  have h (δ : ℝ) (hδ : |δ| ≤ f.cap) : (f.trial v + δ • f.damping v) u = 0 := by
    apply norm_le_zero_iff.mp
    exact nonpos_of_mul_nonpos_right
      ((f.perturbation_low δ hδ v hv u).trans
        (div_nonpos_of_nonpos_of_nonneg hzero zero_le_two)) hlow
  have ht : f.trial v u = 0 := by
    simpa only [zero_smul, add_zero] using h 0 (by simpa only [abs_zero] using f.cap_pos.le)
  have hd := h f.cap (by rw [abs_of_pos f.cap_pos])
  change f.trial v u + f.cap • f.damping v u = 0 at hd
  rw [ht, zero_add] at hd
  exact ⟨ht, (smul_eq_zero.mp hd).resolve_left f.cap_pos.ne'⟩

end FrozenInverseBuilders

section UnperturbedWitness

/-- Identity example on the unweighted joined slots. -/
def seedAssemblyFrozenInverse_unperturbed
    {S : Type*} [Fintype S] {X : S → Type*} [∀ i, MeasurableSpace (X i)]
    (E : S → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (μ : (i : S) → Measure (X i))
    (source chirp : SeedJoinedSlots E μ)
    (radius : ℝ) (radius_pos : 0 < radius)
    (source_small : Real.sqrt (Fintype.card S) *
        (2 * ‖ContinuousLinearMap.id ℝ (SeedJoinedSlots E μ)‖) * ‖source‖ ≤
      radius / 2) :
    SeedAssemblyFrozenInverse E μ (fun (_ : Unit) ↦ μ) Empty
      (SeedJoinedSlots E μ) (SeedJoinedSlots E μ) (SeedJoinedSlots E μ) :=
  seedAssemblyFrozenInverse_of_lipschitz
    (ContinuousLinearMap.id ℝ (SeedJoinedSlots E μ))
    ⊤
    isClosed_univ
    (fun (t : Empty) ↦ t.elim)
    (fun (_ : Unit) j ↦ ContinuousLinearMap.id ℝ (Lp (E j) 2 (μ j)))
    ()
    (fun _ _ ↦ rfl)
    radius
    radius_pos
    norm
    1
    zero_le_one
    (fun _ ↦ le_rfl)
    (fun _ ↦ by rw [one_mul])
    norm_add_le
    (ContinuousLinearMap.id ℝ (SeedJoinedSlots E μ))
    LinearMap.id
    (fun _ ↦ 0)
    (fun _ ↦ 0)
    (ContinuousLinearMap.id ℝ (SeedJoinedSlots E μ))
    source
    chirp
    (Real.sqrt (Fintype.card S)) 1 0 0
    (Real.sqrt_nonneg _) zero_le_one le_rfl le_rfl
    source_small
    (by norm_num)
    ‖ContinuousLinearMap.id ℝ (SeedJoinedSlots E μ)‖ le_rfl
    (by rw [ContinuousLinearMap.opNorm_zero, zero_mul]; norm_num)
    (fun _ ↦ rfl)
    (fun _ ↦ trivial)
    (fun _ t ↦ t.elim)
    (fun _ y ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
        (fun _ : S ↦ (1 : ℝ)) (fun j : S ↦ ‖y j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have hsq : ∑ j : S, ‖y j‖ ^ 2 = ‖y‖ ^ 2 := by
        simpa using (PiLp.norm_sq_eq_of_L2 (fun j : S ↦ Lp (E j) 2 (μ j)) y).symm
      rw [hsq] at hcs
      change (∑ j : S, ‖y j‖) ^ 2 ≤ (Real.sqrt (Fintype.card S) * ‖y‖) ^ 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hcs)
    (fun u ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ u ↦ Eq.trans_le (b := 0) (by simp) (by positivity))
    (fun _ h _ ↦ by simpa only [ContinuousLinearMap.id_apply] using h)

end UnperturbedWitness

/-- Extract the time derivative on the clock orbit at order one. -/
theorem seedAssemblyBallTrace_timeDeriv_le_of_charts {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {L₁ L₂ α L K ε : ℝ}
    {Ω : ℝ × ℝ} {tested : Set U}
    {read : U →ₗ[ℝ] ((AddCircle L₁ × AddCircle L₂) × Space → ℝ)}
    (h : SeedAssemblyBallCharts α L K ε Ω tested read) :
    ∃ M ≥ (0 : ℝ), ∀ u ∈ tested, ∀ z : ℝ × Space,
      ‖z.2‖ ≤ interiorSimilarityRadius α L K →
      |fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z (1, 0)| ≤ M * ‖u‖ := by
  obtain ⟨M, hM, hb⟩ := h.exists_deriv_bound
  refine ⟨M, hM, fun u hu z hz ↦ ?_⟩
  have h1 := hb u hu 1 (by decide) z hz
  rw [norm_iteratedFDeriv_one] at h1
  have hnorm : ‖((1 : ℝ), (0 : Space))‖ = 1 := by simp
  calc
    |fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z (1, 0)|
        = ‖fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z (1, 0)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z‖ * ‖((1 : ℝ), (0 : Space))‖ :=
          (fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z).le_opNorm _
    _ = ‖fderiv ℝ (seedAssemblyBallTrace ε Ω read u) z‖ := by rw [hnorm, mul_one]
    _ ≤ M * ‖u‖ := h1

section ConcreteJets

variable {S T V X Ix J G : Type*} [Fintype S] [Fintype T] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {R a b S₀ εc s t : ℝ} {Ωc : ℝ × ℝ}
  {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
  [NormedAddCommGroup G] [NormedSpace ℝ G]

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Collar" => JoinedCollarEquationTest εc Ωc s t
local notation "CSlots" => JoinedChartSlots S μ
local notation "unitWeight" => fun (_ : Unit) (_ : S) ↦ ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)

/-- Section 5.6 and Section 6.1. The inverse on concrete `L²` slots follows from the normal jet
recurrence and dense source recovery. -/
noncomputable def seedAssemblyFrozenInverse_of_concreteJets (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (Hlift : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (hweak : ∀ f q, lhs q (Hlift f : Energy) + rhs q (P (Hlift f)) = rhs q f)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ))
    (toSrc : JoinedChartSlots T μ →L[ℝ] Src)
    (forget : CSlots →L[ℝ] Energy) (tests : Ix → CSlots →L[ℝ] ℝ)
    (hmatch : ∀ v, forget (joinedConcreteJet μ rep v) =
      (Hlift (toSrc (joinedConcreteJet μ srcRep v)) : Energy))
    (htest : ∀ v k, tests k (joinedConcreteJet μ rep v) = 0)
    (order : S → ℕ) (tan : S → JoinedChartSlots T μ →L[ℝ] Lp ℝ 2 μ)
    (htan : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ rep v j = tan j (joinedConcreteJet μ srcRep v))
    (σ : S → T) (prin : S → X → ℝ) (c : S → S → X → ℝ) {p₀ Mc Ct : ℝ}
    (hp₀ : 0 < p₀) (hMc : 0 ≤ Mc) (hprin : ∀ j x, p₀ ≤ prin j x)
    (hc : ∀ j k x, |c j k x| ≤ Mc) (hCt : ∀ j, ‖tan j‖ ≤ Ct)
    (heq : ∀ j, 0 < order j → ∀ v x, prin j x * rep j v x = srcRep (σ j) v x -
      ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j), c j k x * rep k v x)
    (frozenOp : CSlots →ₗ[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSrc (frozenOp u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hsep : Function.Injective
      (fun f : joinedHigherSource (joinedConcreteJet μ srcRep) ↦ fun q ↦ rhs q (toSrc f)))
    (radius : ℝ) (radius_pos : 0 < radius)
    (lowNorm : Energy → ℝ) (comparison : ℝ) (hcomp : 0 ≤ comparison)
    (norm_le_lowNorm : ∀ z, ‖z‖ ≤ lowNorm z)
    (lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖)
    (lowNorm_add : ∀ x y, lowNorm (x + y) ≤ lowNorm x + lowNorm y)
    (injectSource : G →L[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (trial damping : CSlots → CSlots →L[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (source chirp : G) (low trialLip dampingLip : ℝ)
    (low_nonneg : 0 ≤ low) (trialLip_nonneg : 0 ≤ trialLip)
    (dampingLip_nonneg : 0 ≤ dampingLip)
    (source_small : seedJoinedRecoveryConstant order (max Ct p₀⁻¹) (p₀⁻¹ * Mc) *
      (2 * ‖injectSource‖) * ‖source‖ ≤ radius / 2)
    (trial_small : 2 * low * (trialLip * radius) ≤ 1 / 4)
    (trial_op_small : (‖trial 0‖ + trialLip * (comparison * ‖forget‖ * radius)) *
      seedJoinedRecoveryConstant order (max Ct p₀⁻¹) (p₀⁻¹ * Mc) ≤ 1 / 4)
    (frozen_low : ∀ u, lowNorm (forget u) ≤ low * ‖frozenOp u‖)
    (trial_lipschitz :
      ∀ v ∈ seedJoinedTrialBall forget (joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
        tests unitWeight radius,
      ∀ w ∈ seedJoinedTrialBall forget (joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
        tests unitWeight radius, ∀ u,
        ‖(trial w - trial v) u‖ ≤ trialLip * lowNorm (forget (v - w)) * ‖u‖)
    (damping_lipschitz :
      ∀ v ∈ seedJoinedTrialBall forget (joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
        tests unitWeight radius,
      ∀ w ∈ seedJoinedTrialBall forget (joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
        tests unitWeight radius, ∀ u,
        ‖(damping w - damping v) u‖ ≤ dampingLip * lowNorm (forget (v - w)) * ‖u‖)
    (perturbation_low :
      ∀ δ : ℝ,
        |δ| ≤ (4 * ((‖damping 0‖ + dampingLip * (comparison * ‖forget‖ * radius)) *
          seedJoinedRecoveryConstant order (max Ct p₀⁻¹) (p₀⁻¹ * Mc) + 1))⁻¹ →
        ∀ v ∈ seedJoinedTrialBall forget
          (joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) tests unitWeight radius,
        ∀ u, low * ‖(trial v + δ • damping v) u‖ ≤ lowNorm (forget u) / 2)
    (tests_separate : ∀ u, forget u = 0 → (∀ k, tests k u = 0) → u = 0) :
    SeedAssemblyFrozenInverse (X := fun _ : S ↦ X) (fun _ : S ↦ ℝ) (fun _ ↦ μ)
      (fun (_ : Unit) _ ↦ μ) Ix Energy G (joinedHigherSource (joinedConcreteJet μ srcRep)) :=
  have hex := exists_seedJoinedFrozenInverse_of_lowerRecovery
    (X := fun _ : S ↦ X) (E := fun _ : S ↦ ℝ) (μ := fun _ ↦ μ) (ν := fun (_ : Unit) _ ↦ μ)
    hab test lhs rhs Hlift P hweak
    (toSrc.comp (joinedHigherSource (joinedConcreteJet μ srcRep)).subtypeL)
    forget tests unitWeight () (fun _ _ ↦ rfl)
    (joinedHigherSourceOf (joinedConcreteJet μ srcRep)) (joinedConcreteJet μ rep)
    (denseRange_joinedHigherSourceOf _) hmatch htest order
    (le_max_of_le_right (inv_nonneg.2 hp₀.le)) (mul_nonneg (inv_nonneg.2 hp₀.le) hMc)
    (fun _ v j ↦ norm_joinedConcreteJet_le_lower order rep srcRep tan htan σ prin c hp₀ hMc
      hprin hc hCt heq v j) frozenOp hOp hsep
  have hGi := Classical.choose_spec hex
  seedAssemblyFrozenInverse_of_lipschitz forget
    (joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (isClosed_joinedDirichletEnergy _ _) tests unitWeight () (fun _ _ ↦ rfl)
    radius radius_pos lowNorm comparison hcomp norm_le_lowNorm lowNorm_le_norm lowNorm_add
    injectSource frozenOp trial damping (Classical.choose hex) source chirp
    (seedJoinedRecoveryConstant order (max Ct p₀⁻¹) (p₀⁻¹ * Mc)) low trialLip dampingLip
    (seedJoinedRecoveryConstant_nonneg order (le_max_of_le_right (inv_nonneg.2 hp₀.le))
      (mul_nonneg (inv_nonneg.2 hp₀.le) hMc))
    low_nonneg trialLip_nonneg dampingLip_nonneg source_small trial_small
    (seedJoinedRecoveryConstant order (max Ct p₀⁻¹) (p₀⁻¹ * Mc)) hGi.1 trial_op_small
    hGi.2.2.1 hGi.2.2.2.1 hGi.2.2.2.2.1 hGi.2.2.2.2.2 frozen_low trial_lipschitz
    damping_lipschitz perturbation_low tests_separate

end ConcreteJets

section ChartConstruction

local notation "ST" => ℝ × Space
local notation "Slow" => (ℝ × ℝ) × Space
local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "TorusBall[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂) × Space

/-- The similarity chart tapered in a collar strictly inside the unit ball. -/
@[expose] def seedAssemblySimilarityExtension {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (y : Space) : Space :=
  let b : ContDiffBump (0 : Space) := ⟨r, s, hr, hrs⟩
  b y • similarityToHyperboloid y

theorem contDiff_seedAssemblySimilarityExtension {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (hs : s < 1) :
    ContDiff ℝ ∞ (seedAssemblySimilarityExtension hr hrs) := by
  let b : ContDiffBump (0 : Space) := ⟨r, s, hr, hrs⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < 1
  · exact b.contDiff.contDiffAt.smul (contDiffAt_similarityToHyperboloid_of_norm_lt_one hy)
  · have hlt : s < ‖y‖ := hs.trans_le (le_of_not_gt hy)
    have hn : ∀ᶠ z : Space in 𝓝 y, s < ‖z‖ :=
      continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)
    have he : seedAssemblySimilarityExtension hr hrs =ᶠ[𝓝 y] fun _ ↦ (0 : Space) := by
      filter_upwards [hn] with z hz
      change b z • similarityToHyperboloid z = 0
      have hb : b z = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using hz.le)
      rw [hb, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem seedAssemblySimilarityExtension_eventuallyEq {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) {y : Space} (hy : ‖y‖ < r) :
    seedAssemblySimilarityExtension hr hrs =ᶠ[𝓝 y] similarityToHyperboloid := by
  let b : ContDiffBump (0 : Space) := ⟨r, s, hr, hrs⟩
  have hy' : y ∈ Metric.ball (0 : Space) b.rIn := by
    simpa only [mem_ball_iff_norm, sub_zero] using hy
  filter_upwards [b.eventuallyEq_one_of_mem_ball hy'] with z hz
  change b z • similarityToHyperboloid z = similarityToHyperboloid z
  change b z = 1 at hz
  rw [hz, one_smul]

/-- Section 6.1, Sobolev readout of the ball estimate. A smooth torus lift with square bounds in the
tapered similarity coordinates gives actual five-dimensional charts with uniformly bounded
translated cutoffs. -/
theorem nonempty_seedAssemblyBallCharts_of_similarity_readout {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {L₁ L₂ α L K ε : ℝ}
    (Ω : ℝ × ℝ) (tested : Set U) (read : U →ₗ[ℝ] (TorusBall[L₁,L₂] → ℝ))
    (e : Slow ≃L[ℝ] E5) {r s d M : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1)
    (hR : interiorSimilarityRadius α L K < r) (hd : 0 < d) (hM : 0 ≤ M)
    (hSmooth : ∀ u ∈ tested, ContDiff ℝ (51 : ℕ) (graphTrialSeedLift (read u)))
    (hL2 : ∀ z : ST, ∀ u ∈ tested, ∀ i ≤ (51 : ℕ),
      ∫ x in Metric.ball (e (z.1 • (ε⁻¹ • Ω), z.2)) (3 * d),
        ‖iteratedFDeriv ℝ i (fun q : E5 ↦
          Complex.ofRealCLM (graphTrialSeedLift (read u)
            ((e.symm q).1, seedAssemblySimilarityExtension hr hrs (e.symm q).2))) x‖ ^ 2
        ≤ (M * ‖u‖) ^ 2) :
    Nonempty (SeedAssemblyBallCharts α L K ε Ω tested read) := by
  let orbit : ST →L[ℝ] Slow :=
    ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (ε⁻¹ • Ω)).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)
  let coordinate := e.toContinuousLinearMap.comp orbit
  let center : ST → E5 := coordinate
  let F (u : U) (q : E5) : ℂ :=
    Complex.ofRealCLM (graphTrialSeedLift (read u)
      ((e.symm q).1, seedAssemblySimilarityExtension hr hrs (e.symm q).2))
  have hF (u : U) (hu : u ∈ tested) : ContDiff ℝ (51 : ℕ) (F u) := by
    have hsp : ContDiff ℝ (51 : ℕ) (seedAssemblySimilarityExtension hr hrs) :=
      (contDiff_seedAssemblySimilarityExtension hr hrs hs).of_le (by simp)
    have hp : ContDiff ℝ (51 : ℕ)
        (fun q : Slow ↦ (q.1, seedAssemblySimilarityExtension hr hrs q.2)) :=
      contDiff_fst.prodMk (hsp.comp contDiff_snd)
    exact Complex.ofRealCLM.contDiff.comp (((hSmooth u hu).comp hp).comp e.symm.contDiff)
  let b : ContDiffBump (0 : E5) := ⟨d, 2 * d, hd, by linarith only [hd]⟩
  let cutoff (z : ST) (x : E5) := b (x - center z)
  have hsupport (z : ST) : Function.support (cutoff z) = Metric.ball (center z) (2 * d) := by
    ext x
    change x - center z ∈ Function.support b ↔ x ∈ Metric.ball (center z) (2 * d)
    rw [b.support_eq, mem_ball_iff_norm, mem_ball_iff_norm, sub_zero]
  have hts (z : ST) : tsupport (cutoff z) = Metric.closedBall (center z) (2 * d) := by
    rw [tsupport, hsupport, closure_ball _ (mul_pos zero_lt_two hd).ne']
  obtain ⟨C, hC, hCb⟩ := HasCompactSupport.exists_bound_iteratedFDeriv
    b.hasCompactSupport b.contDiff 51
  refine ⟨{
    coordinate := coordinate
    center := center
    innerRadius := d
    outerRadius := 3 * d
    cutoffBound := C
    l2Bound := M
    cutoff_nonneg := hC
    l2_nonneg := hM
    cutoff := cutoff
    values := fun _ ↦ F
    cover := fun _ _ ↦ mem_ball_self hd
    cutoff_smooth := fun _ ↦ b.contDiff.comp (contDiff_id.sub contDiff_const)
    cutoff_compact := fun z ↦ by
      rw [HasCompactSupport, hts]
      exact isCompact_closedBall _ _
    cutoff_support := fun z ↦ by
      rw [hts]
      exact closedBall_subset_ball (by linarith only [hd])
    cutoff_one := ?_
    cutoff_deriv := ?_
    values_smooth := fun _ ↦ hF
    values_agree := ?_
    values_integrable := ?_
    values_l2 := fun z u hu i hi ↦ hL2 z u hu i hi }⟩
  · intro z x hx
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_iff_norm, sub_zero]
    exact (mem_ball_iff_norm.mp hx).le
  · intro z i hi x
    change ‖iteratedFDeriv ℝ i (fun q : E5 ↦ b (q - center z)) x‖ ≤ C
    rw [iteratedFDeriv_comp_sub]
    exact hCb i hi _
  · intro z hz u _
    have he := seedAssemblySimilarityExtension_eventuallyEq hr hrs (hz.trans_lt hR)
    have hlim : Tendsto (Prod.snd : ST → Space) (𝓝 z) (𝓝 z.2) :=
      continuous_snd.continuousAt
    filter_upwards [hlim.eventually he] with w hw
    change graphTrialSeedLift (read u) (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) =
      Complex.reCLM (F u (e (orbit w)))
    simp only [F, e.symm_apply_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re]
    change graphTrialSeedLift (read u) (w.1 • (ε⁻¹ • Ω), similarityToHyperboloid w.2) =
      graphTrialSeedLift (read u)
        (w.1 • (ε⁻¹ • Ω), seedAssemblySimilarityExtension hr hrs w.2)
    rw [hw]
  · intro z u hu i hi
    have hc := ((hF u hu).continuous_iteratedFDeriv (by exact_mod_cast hi)).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (center z) (3 * d))).mono_set
      ball_subset_closedBall

end ChartConstruction

section LinearReadout

local notation "Slow" => (ℝ × ℝ) × Space
local notation "ST" => ℝ × Space
local notation "TorusBall[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂) × Space

/-- Section 6.1, first-derivative readout. Complete the values and first derivatives in each compact
chart, glue by dense agreement, and extend linearly to every ambient slot vector by orthogonal
projection. The gain controls the two physical first derivatives at every angle. -/
theorem exists_seedAssemblyLinearReadout_of_chart_bounds {V W I : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (jet : V →ₗ[ℝ] W) (Kc : I → Set Slow) [∀ i, CompactSpace (Kc i)]
    (val : (i : I) → V →ₗ[ℝ] C(Kc i, ℝ))
    (der : (i : I) → V →ₗ[ℝ] C(Kc i, Slow →L[ℝ] ℝ))
    {L₁ L₂ α L K ε R C D : ℝ} (Ω : ℝ × ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hval : ∀ i v, ‖val i v‖ ≤ C * ‖jet v‖) (hder : ∀ i v, ‖der i v‖ ≤ D * ‖jet v‖)
    (hdiff : ∀ i v z, z ∈ interior (Kc i) →
      HasFDerivAt (seedChartExtend (val i v)) (seedChartExtend (der i v) z) z)
    (hover : ∀ i j (x : Kc i) (y : Kc j), seedBallQuotient L₁ L₂ x = seedBallQuotient L₁ L₂ y →
      ∀ v, val i v x = val j v y)
    (hcover : ∀ θ y, ‖y‖ ≤ interiorSimilarityRadius α L K →
      ∃ i, (θ, similarityToHyperboloid y) ∈ interior (Kc i))
    (hR : ∀ y, ‖y‖ ≤ interiorSimilarityRadius α L K → ‖similarityToHyperboloid y‖ ≤ R) :
    ∃ read : W →ₗ[ℝ] (TorusBall[L₁,L₂] → ℝ),
      (∀ i v (x : Kc i), read (jet v) (seedBallQuotient L₁ L₂ x) = val i v x) ∧
      ∀ u θ y, ‖y‖ ≤ interiorSimilarityRadius α L K →
        let corr := fun z : ST ↦ graphTrialSeedLift (read u) (z.1 • (ε⁻¹ • Ω) + θ, z.2)
        let x := similarityToHyperboloid y
        let B := (max (1 + R) ‖ε⁻¹ • Ω‖ * D) * ‖u‖
        ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ B ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ B := by
  classical
  let graphTrialSeedAssemblyActualComplete : CompleteSpace (joinedHigherSource jet) :=
    IsClosed.completeSpace_coe (hs := by
      rw [joinedHigherSource, Submodule.topologicalClosure_coe]
      exact isClosed_closure)
  let P := (joinedHigherSource jet).orthogonalProjectionOnto
  have hchart i := exists_seedChart_fderiv_readout_of_bounds jet (val i) (der i)
    hC hD (hval i) (hder i) (hdiff i)
  choose r d _ hd hr hdiff' using hchart
  let proj (s : Σ i, Kc i) := seedBallQuotient L₁ L₂ s.2
  let eval (q : TorusBall[L₁,L₂]) : joinedHigherSource jet →ₗ[ℝ] ℝ :=
    if h : ∃ s, proj s = q then
      ((ContinuousMap.evalCLM ℝ h.choose.2).comp (r h.choose.1)).toLinearMap
    else 0
  let read : W →ₗ[ℝ] (TorusBall[L₁,L₂] → ℝ) :=
    LinearMap.pi fun q ↦ (eval q).comp P.toLinearMap
  have hagree (u : W) (i : I) (x : Kc i) :
      read u (seedBallQuotient L₁ L₂ x) = r i (P u) x := by
    have hm : ∃ s, proj s = seedBallQuotient L₁ L₂ x := ⟨⟨i, x⟩, rfl⟩
    change eval (seedBallQuotient L₁ L₂ x) (P u) = _
    dsimp only [eval]
    rw [dite_eq_left hm]
    change r hm.choose.1 (P u) hm.choose.2 = r i (P u) x
    have he := seedChart_readout_overlap jet (r i) (r hm.choose.1) x hm.choose.2 1 (by
      intro v
      rw [one_mul, (hr i v).1, (hr hm.choose.1 v).1]
      exact hover _ _ _ _ hm.choose_spec v) (P u)
    simpa only [one_mul] using he
  refine ⟨read, ?_, ?_⟩
  · intro i v x
    rw [hagree]
    have hv : P (jet v) = joinedHigherSourceOf jet v :=
      (joinedHigherSource jet).orthogonalProjectionOnto_mem_subspace_eq_self
        (joinedHigherSourceOf jet v)
    rw [hv, (hr i v).1]
  · intro u θ y hy
    obtain ⟨i, hi⟩ := hcover θ y hy
    have he : graphTrialSeedLift (read u) =ᶠ[𝓝 (θ, similarityToHyperboloid y)]
        seedChartExtend (r i (P u)) := by
      filter_upwards [isOpen_interior.mem_nhds hi] with z hz
      have hz' := interior_subset hz
      change read u (seedBallQuotient L₁ L₂ z) = _
      rw [hagree u i ⟨z, hz'⟩]
      exact (seedChartExtend_apply _ ⟨z, hz'⟩).symm
    have hf := (hdiff' i (P u) _ hi).congr_of_eventuallyEq he
    have hn : ‖seedChartExtend (d i (P u)) (θ, similarityToHyperboloid y)‖ ≤ D * ‖u‖ := by
      rw [show seedChartExtend (d i (P u)) (θ, similarityToHyperboloid y) =
        d i (P u) ⟨_, interior_subset hi⟩ from seedChartExtend_apply _ ⟨_, interior_subset hi⟩]
      exact (((d i (P u)).norm_coe_le_norm _).trans (hd i (P u))).trans
        (mul_le_mul_of_nonneg_left ((joinedHigherSource jet).norm_orthogonalProjectionOnto_apply_le u)
          hD)
    have hb := seedBall_readout_budget_of_fderiv (ε := ε) (read u) Ω θ (similarityToHyperboloid y)
      (hR y hy) (mul_nonneg hD (norm_nonneg u)) hf.differentiableAt (hf.fderiv ▸ hn)
    simpa only [mul_assoc] using hb

end LinearReadout

section ResidualReadback

local notation "ST" => ℝ × Space

/-- Proposition 6.1. Extend the two projected slot readback identities from the dense smooth core.
At an uncut point their equality gives the Cartesian residual of the affine seed graph. -/
theorem seedBallGraph_residual_zero_of_dense_readback
    {V W Q X : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (jet : V →ₗ[ℝ] W) (π : Q → Lp ℝ 2 μ)
    (lhs rhs : joinedHigherSource jet → Q)
    (op src : joinedHigherSource jet → C(X, ℝ))
    (hlhs : Continuous (π ∘ lhs)) (hrhs : Continuous (π ∘ rhs))
    (hop : Continuous op) (hsrc : Continuous src)
    (hOpCore : ∀ v, π (lhs (joinedHigherSourceOf jet v)) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (op (joinedHigherSourceOf jet v)))
    (hSrcCore : ∀ v, π (rhs (joinedHigherSourceOf jet v)) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (src (joinedHigherSourceOf jet v)))
    (b : OrthonormalBasis (Fin 3) ℝ Space) (z : X → ST) (gb : Space → ℝ)
    (corr : joinedHigherSource jet → X → ST → ℝ) (χo χs : X → ℝ)
    {α ε δ B w₀ W₀ : ℝ} (hc : α * ε / 2 ≠ 0)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (hwBudget : |α * ε / 2| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|α * ε / 2| * B) + (|α * ε / 2| * B) ^ 2 ≤ W₀ / 2) :
    let c := α * ε / 2
    let p := fun x ↦ acousticInteriorCartesianFirst b (fun q : ST ↦ gb q.2) (z x)
    let H := fun x ↦ acousticInteriorCartesianSecond b (fun q : ST ↦ gb q.2) (z x)
    let v := fun u x ↦ acousticInteriorCartesianFirst b (corr u x) (z x)
    let K := fun u x ↦ acousticInteriorCartesianSecond b (corr u x) (z x)
    ∀ u x, lhs u = rhs u →
      op u x = χo x * (seedTrialOperator α c (p x) (v u x) (v u x) (H x) (K u x) +
        δ * seedChirpCoefficient (interiorSeedChirp α) c 1 1 (p x) (v u x) (v u x)) →
      src u x = χs x * (-seedResidual α (p x) (H x) / c +
        δ * seedChirpSource (interiorSeedChirp α) 1 (1 / c) (p x)) →
      χo x = 1 → χs x = 1 →
      ContDiffAt ℝ 2 (fun q : ST ↦ gb q.2) (z x) → ContDiffAt ℝ 2 (corr u x) (z x) →
      w₀ ≤ seedSlope (p x) → W₀ ≤ seedSpacelike (p x) →
      |(v u x).1| ≤ B → (∑ i, (v u x).2 i ^ 2) ≤ B ^ 2 →
      acousticInteriorResidual α δ
        (acousticInteriorCartesianFirst b (seedBallGraph α ε gb (corr u x)) (z x))
        (acousticInteriorCartesianSecond b (seedBallGraph α ε gb (corr u x)) (z x)) = 0 := by
  intro c p H v K u x hEq hOpEval hSrcEval hχo hχs hg hu hw hW ht hx
  have hOp := seedSlot_projection_eq_of_core jet (π ∘ lhs) op hlhs hop hOpCore u
  have hSrc := seedSlot_projection_eq_of_core jet (π ∘ rhs) src hrhs hsrc hSrcCore u
  have hLp : ContinuousMap.toLp (E := ℝ) 2 μ ℝ (op u) =
      ContinuousMap.toLp (E := ℝ) 2 μ ℝ (src u) := by
    rw [← hOp, ← hSrc]
    exact congrArg π hEq
  have he := congrArg (fun f : C(X, ℝ) ↦ f x) (eq_of_seedChart_toLp_eq hLp)
  change op u x = src u x at he
  rw [hOpEval, hSrcEval, hχo, hχs, one_mul, one_mul] at he
  have hzero := (acousticInteriorResidual_zero_iff_seedTrialChirp (H x) (K u x)
    hc hw hW hwpos hWpos hB ht hx hwBudget hWBudget).mp he
  have hf := acousticInteriorCartesianFirst_seed_segment b
    (hg.differentiableAt (by simp)) (hu.differentiableAt (by simp)) c 1
  rw [one_mul] at hf
  have hess := acousticInteriorCartesianSecond_seed_add b hg hu c
  change acousticInteriorResidual α δ
    (acousticInteriorCartesianFirst b (fun q ↦ gb q.2 + c * corr u x q) (z x))
    (acousticInteriorCartesianSecond b (fun q ↦ gb q.2 + c * corr u x q) (z x)) = 0
  rw [hf, hess]
  exact hzero

end ResidualReadback

end NLW
