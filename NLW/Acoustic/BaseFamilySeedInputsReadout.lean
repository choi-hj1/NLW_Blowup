module

public import NLW.Acoustic.GraphTrialSeedReadout
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A global regular readout of the completed seed slots

Section 6.1. The Sobolev estimate bounds the derivatives of a smooth field on a ball of the
hyperboloid by its joined slots. Here that bound is passed to the completion of the smooth slots.
The readout is one linear map on all slot vectors. Its values are functions of the angles and of the
hyperboloid coordinate with `n` continuous derivatives, and every pointwise derivative bound on the
smooth core persists.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

section Completion

variable {V W X Y : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [Module ℝ V] in
/-- A vector is a rapidly convergent sum of elements of a dense range. -/
private theorem exists_series {F : Type*} [NormedAddCommGroup F] (e : V →+ F)
    (he : DenseRange e) (u : F) :
    ∃ v : ℕ → V, (∀ k, ‖e (v k)‖ ≤ 2 * ‖u‖ * (1 / 2) ^ k) ∧
      Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), e (v i)) atTop (𝓝 u) := by
  by_cases hu : u = 0
  · refine ⟨fun _ ↦ 0, fun k ↦ ?_, ?_⟩
    · simp only [map_zero, norm_zero, hu, mul_zero, zero_mul, le_refl]
    · simp only [map_zero, Finset.sum_const_zero, hu, tendsto_const_nhds]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have happ (k : ℕ) : ∃ w : V, ‖u - e w‖ < ‖u‖ / 2 * (1 / 2) ^ k := by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp (he u) (‖u‖ / 2 * (1 / 2) ^ k)
      (by positivity)
    exact ⟨w, by rwa [dist_eq_norm] at hw⟩
  choose w hw using happ
  let v : ℕ → V := fun k ↦ w k - Nat.casesOn k 0 w
  have hsum (n : ℕ) : ∑ i ∈ Finset.range (n + 1), e (v i) = e (w n) := by
    induction n with
    | zero =>
      rw [zero_add, Finset.sum_range_one]
      exact congrArg e (sub_zero (w 0))
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change e (w n) + e (w (n + 1) - w n) = _
      rw [map_sub, add_sub_cancel]
  refine ⟨v, fun k ↦ ?_, ?_⟩
  · cases k with
    | zero =>
      change ‖e (w 0 - 0)‖ ≤ _
      have h1 := hw 0
      have h2 := norm_sub_le u (u - e (w 0))
      rw [sub_sub_cancel] at h2
      rw [sub_zero]
      simp only [pow_zero, mul_one] at h1 ⊢
      linarith only [h1, h2, hn]
    | succ k =>
      change ‖e (w (k + 1) - w k)‖ ≤ _
      have h1 := hw (k + 1)
      have h3 := hw k
      have h2 := norm_sub_le (u - e (w k)) (u - e (w (k + 1)))
      rw [sub_sub_sub_cancel_left] at h2
      rw [map_sub]
      have h4 : 0 ≤ ‖u‖ * (1 / 2 : ℝ) ^ k := by positivity
      rw [pow_succ] at h1 ⊢
      linarith only [h1, h2, h3, h4]
  · simp only [hsum]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ ‖u‖ / 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (‖u‖ / 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rw [norm_sub_rev]
    exact (hw k).le

/-- Section 6.1, completion of the smooth jets. Derivative bounds of order at most `n` by the slots
give one linear readout on all slot vectors, with `n` continuous derivatives. A bound for one
derivative at one point on the smooth core holds for all slot vectors with the same constant. -/
theorem exists_seedInputs_readout_of_bound (jet : V →ₗ[ℝ] W) (π : X → Y) (hπ : Surjective π)
    (val : V →ₗ[ℝ] (Y → ℝ)) (n : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ v, ContDiff ℝ n (val v ∘ π))
    (hb : ∀ v, ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (val v ∘ π) x‖ ≤ D * ‖jet v‖) :
    ∃ rd : W →ₗ[ℝ] (Y → ℝ), (∀ v, rd (jet v) = val v) ∧
      (∀ u, ∃ w ∈ joinedHigherSource jet, ‖w‖ ≤ ‖u‖ ∧ rd w = rd u) ∧
      (∀ u, ContDiff ℝ n (rd u ∘ π)) ∧
      ∀ i ≤ n, ∀ x, ∀ C ≥ (0 : ℝ),
        (∀ v, ‖iteratedFDeriv ℝ i (val v ∘ π) x‖ ≤ C * ‖jet v‖) →
        ∀ u, ‖iteratedFDeriv ℝ i (rd u ∘ π) x‖ ≤ C * ‖u‖ := by
  classical
  let baseFamilySeedInputsReadoutComplete : CompleteSpace (joinedHigherSource jet) :=
    IsClosed.completeSpace_coe (hs := by
      rw [joinedHigherSource, Submodule.topologicalClosure_coe]
      exact isClosed_closure)
  let P := (joinedHigherSource jet).orthogonalProjectionOnto
  have hev (y : Y) : ∃ r : joinedHigherSource jet →L[ℝ] ℝ,
      ‖r‖ ≤ D ∧ ∀ v, r (joinedHigherSourceOf jet v) = val v y := by
    obtain ⟨x, rfl⟩ := hπ y
    refine exists_seedJet_readout_of_bound jet ((LinearMap.proj (π x)).comp val) hD fun v ↦ ?_
    have h := hb v 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at h
  choose r _ hr using hev
  let rd : W →ₗ[ℝ] (Y → ℝ) := LinearMap.pi fun y ↦ (r y).toLinearMap.comp P.toLinearMap
  have hrd (u : W) (y : Y) : rd u y = r y (P u) := rfl
  have hPjet (v : V) : P (jet v) = joinedHigherSourceOf jet v :=
    (joinedHigherSource jet).orthogonalProjectionOnto_mem_subspace_eq_self
      (joinedHigherSourceOf jet v)
  have hval (v : V) : rd (jet v) = val v := by
    funext y
    rw [hrd, hPjet, hr]
  have hPn (u : W) : ‖P u‖ ≤ ‖u‖ :=
    (joinedHigherSource jet).norm_orthogonalProjectionOnto_apply_le u
  -- Smoothness and a uniform bound from the series.
  have hmain (u : W) : ContDiff ℝ n (rd u ∘ π) ∧ ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i (rd u ∘ π) x‖ ≤ (4 * D) * ‖P u‖ := by
    obtain ⟨v, hv, hlim⟩ := exists_series (joinedHigherSourceOf jet).toAddMonoidHom
      (denseRange_joinedHigherSourceOf jet) (P u)
    have hv (k : ℕ) : ‖jet (v k)‖ ≤ 2 * ‖P u‖ * (1 / 2) ^ k := hv k
    have hlim : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), joinedHigherSourceOf jet (v i))
      atTop (𝓝 (P u)) := hlim
    let b : ℕ → ℝ := fun k ↦ D * (2 * ‖P u‖) * (1 / 2) ^ k
    have hbs : Summable b :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbb (i : ℕ) (k : ℕ) (x : X) (hi : i ≤ n) :
        ‖iteratedFDeriv ℝ i (val (v k) ∘ π) x‖ ≤ b k := by
      refine (hb (v k) i hi x).trans ?_
      simp only [b, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hv k) hD
    have he : rd u ∘ π = fun x ↦ ∑' k, (val (v k) ∘ π) x := by
      funext x
      have hsx : Summable fun k ↦ (val (v k) ∘ π) x := by
        refine Summable.of_norm_bounded hbs fun k ↦ ?_
        simpa only [norm_iteratedFDeriv_zero] using hbb 0 k x (Nat.zero_le _)
      have h1 := (tendsto_add_atTop_iff_nat 1).mpr hsx.hasSum.tendsto_sum_nat
      have h2 := ((r (π x)).continuous.tendsto (P u)).comp hlim
      refine tendsto_nhds_unique h2 (h1.congr fun m ↦ ?_)
      simp only [Function.comp_apply, map_sum, hr]
    have hcd := contDiff_tsum (𝕜 := ℝ) (N := (n : ℕ∞)) (v := fun _ ↦ b) (fun k ↦ hs (v k))
      (fun _ _ ↦ hbs) (fun i k x hi ↦ hbb i k x (by exact_mod_cast hi))
    refine ⟨he ▸ hcd, fun i hi x ↦ ?_⟩
    rw [he, iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (n : ℕ∞)) (v := fun _ ↦ b) (fun k ↦ hs (v k))
      (fun _ _ ↦ hbs) (fun i k x hi ↦ hbb i k x (by exact_mod_cast hi)) (by exact_mod_cast hi)]
    refine (tsum_of_norm_bounded hbs.hasSum fun k ↦ hbb i k x hi).trans_eq ?_
    simp only [b, tsum_mul_left, tsum_geometric_two]
    ring
  have hproj (u : W) : rd (P u : W) = rd u := by
    funext y
    rw [hrd, hrd]
    exact congrArg (r y) ((joinedHigherSource jet).orthogonalProjectionOnto_mem_subspace_eq_self
      (P u))
  refine ⟨rd, hval, fun u ↦ ⟨P u, (P u).2, hPn u, hproj u⟩, fun u ↦ (hmain u).1,
    fun i hi x C hC hCb u ↦ ?_⟩
  -- Pass a pointwise bound to the completion.
  refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
  let η : ℝ := τ / (C + 4 * D + 1)
  have hη : 0 < η := by positivity
  obtain ⟨w, ⟨v, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
    (denseRange_joinedHigherSourceOf jet (P u)) η hη
  rw [dist_eq_norm] at hw
  have hsplit : rd u ∘ π = (rd (u - jet v) ∘ π) + (val v ∘ π) := by
    funext x
    simp only [map_sub, hval, Function.comp_apply, Pi.sub_apply, Pi.add_apply, sub_add_cancel]
  have hi' : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
  rw [hsplit, iteratedFDeriv_add_apply ((hmain _).1.of_le hi').contDiffAt
    ((hs v).of_le hi').contDiffAt]
  have h1 := (hmain (u - jet v)).2 i hi x
  rw [map_sub P, hPjet] at h1
  have h2 := hCb v
  have h3 : ‖jet v‖ ≤ ‖u‖ + η := by
    have h := norm_sub_le (P u) (P u - joinedHigherSourceOf jet v)
    rw [sub_sub_cancel] at h
    change ‖joinedHigherSourceOf jet v‖ ≤ _
    linarith only [h, hw, hPn u]
  have h4 : 4 * D * ‖P u - joinedHigherSourceOf jet v‖ ≤ 4 * D * η :=
    mul_le_mul_of_nonneg_left hw.le (by positivity)
  have h5 : C * ‖jet v‖ ≤ C * (‖u‖ + η) := mul_le_mul_of_nonneg_left h3 hC
  have h6 : (C + 4 * D + 1) * η = τ := mul_div_cancel₀ _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  nlinarith only [h1, h2, h4, h5, h6, hη]

end Completion

section Cutoff

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The projection of the angle cover onto the torus. -/
@[expose] def seedInputsQuotient (L₁ L₂ : ℝ) (z : Slow) : Torus[L₁,L₂] × Space :=
  (((z.1.1 : AddCircle L₁), (z.1.2 : AddCircle L₂)), z.2)

theorem surjective_seedInputsQuotient (L₁ L₂ : ℝ) : Surjective (seedInputsQuotient L₁ L₂) := by
  rintro ⟨⟨a, b⟩, x⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact ⟨((a, b), x), rfl⟩

/-- Section 6.1, Sobolev readout. Let the derivatives of order at most `n` of a smooth field on the
ball of radius `ρ'` be bounded by its slots. Then there is one linear readout on all slot vectors.
Its values have `n` continuous derivatives everywhere, it agrees with the smooth fields for `‖x‖ ≤ ρ
< ρ'`, its derivatives are bounded by the slots, and at every point with `‖x‖ < ρ` each derivative
bound of the smooth core persists with its constant. The readout of a slot vector is that of a
compatible one of at most the same norm. -/
theorem exists_seedInputs_global_readout {L₁ L₂ : ℝ} (jet : V →ₗ[ℝ] W)
    (val : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (n : ℕ) {ρ ρ' C₀ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (hC₀ : 0 ≤ C₀) (hs : ∀ v, ContDiff ℝ n (graphTrialSeedLift (val v)))
    (hb : ∀ v, ∀ i ≤ n, ∀ z : Slow, ‖z.2‖ ≤ ρ' →
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (val v)) z‖ ≤ C₀ * ‖jet v‖) :
    ∃ (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (C : ℝ), 0 ≤ C ∧
      (∀ v, ∀ z : Slow, ‖z.2‖ ≤ ρ →
        graphTrialSeedLift (rd (jet v)) z = graphTrialSeedLift (val v) z) ∧
      (∀ u, ∃ w ∈ joinedHigherSource jet, ‖w‖ ≤ ‖u‖ ∧ rd w = rd u) ∧
      (∀ u, ContDiff ℝ n (graphTrialSeedLift (rd u))) ∧
      (∀ u, ∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
      ∀ i ≤ n, ∀ z : Slow, ‖z.2‖ < ρ → ∀ M ≥ (0 : ℝ),
        (∀ v, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (val v)) z‖ ≤ M * ‖jet v‖) →
        ∀ u, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ M * ‖u‖ := by
  let χ : ContDiffBump (0 : Space) := ⟨ρ, ρ', hρ, hρ'⟩
  have hχc : ContDiff ℝ n χ := χ.contDiff
  let X : Slow → ℝ := fun z ↦ χ z.2
  have hX : ContDiff ℝ n X := hχc.comp contDiff_snd
  obtain ⟨A, hA, hAb⟩ : ∃ A ≥ (0 : ℝ), ∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i X z‖ ≤ A := by
    have h1 (i : ℕ) (hi : i ≤ n) : ∃ A, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ A :=
      (χ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
        (hχc.continuous_iteratedFDeriv (by exact_mod_cast hi))
    choose! A hA using h1
    refine ⟨∑ i ∈ Finset.range (n + 1), |A i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    intro i hi z
    have hc := (ContinuousLinearMap.snd ℝ Angles Space).iteratedFDeriv_comp_right hχc z
      (i := i) (by exact_mod_cast hi)
    change iteratedFDeriv ℝ i X z = _ at hc
    rw [hc]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : ∏ _j : Fin i, ‖ContinuousLinearMap.snd ℝ Angles Space‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ Angles Space)
    calc
      _ ≤ A i * 1 := mul_le_mul (hA i hi _) hp (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        ((norm_nonneg _).trans (hA i hi z.2))
      _ ≤ |A i| := by rw [mul_one]; exact le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun i ↦ |A i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  let cut : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ) :=
    { toFun := fun v q ↦ χ q.2 * val v q
      map_add' := fun v w ↦ by
        funext q
        simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun a v ↦ by
        funext q
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hcut (v : V) : cut v ∘ seedInputsQuotient L₁ L₂ =
      fun z ↦ X z * graphTrialSeedLift (val v) z := rfl
  let D : ℝ := 2 ^ n * (A * C₀)
  have hD : 0 ≤ D := by positivity
  have hcb (v : V) (i : ℕ) (hi : i ≤ n) (z : Slow) :
      ‖iteratedFDeriv ℝ i (cut v ∘ seedInputsQuotient L₁ L₂) z‖ ≤ D * ‖jet v‖ := by
    rw [hcut]
    by_cases hz : ‖z.2‖ ≤ ρ'
    · have hb' (j : ℕ) (hj : j ∈ Finset.range (i + 1)) :
          (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j X z‖ *
            ‖iteratedFDeriv ℝ (i - j) (graphTrialSeedLift (val v)) z‖ ≤
          (i.choose j : ℝ) * (A * (C₀ * ‖jet v‖)) := by
        have hj' := Finset.mem_range.mp hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hAb j (by omega) z)
          (hb v (i - j) (by omega) z hz) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      refine (norm_iteratedFDeriv_mul_le hX (hs v) z (by exact_mod_cast hi)).trans
        ((Finset.sum_le_sum hb').trans ?_)
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      have hp : ((2 ^ i : ℕ) : ℝ) ≤ 2 ^ n := by
        push_cast
        exact pow_le_pow_right₀ one_le_two hi
      calc
        _ ≤ 2 ^ n * (A * (C₀ * ‖jet v‖)) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ = _ := by simp only [D]; ring
    · have h0 : (fun z ↦ X z * graphTrialSeedLift (val v) z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have ho : IsOpen {w : Slow | ρ' < ‖w.2‖} :=
          isOpen_lt continuous_const continuous_snd.norm
        filter_upwards [ho.mem_nhds (not_le.mp hz)] with w hw
        have : χ w.2 = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hw)
        simp only [X, this, zero_mul]
      rw [(h0.iteratedFDeriv ℝ i).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero, norm_zero]
      positivity
  obtain ⟨rd, hrd, hrp, hrs, hrb⟩ :=exists_seedInputs_readout_of_bound jet
    (seedInputsQuotient L₁ L₂) (surjective_seedInputsQuotient L₁ L₂) cut n hD
    (fun v ↦ by rw [hcut]; exact hX.mul (hs v)) hcb
  refine ⟨rd, D, hD, ?_, hrp, hrs,fun u i hi z ↦ hrb i hi z D hD (fun v ↦ hcb v i hi z) u, ?_⟩
  · intro v z hz
    change rd (jet v) (seedInputsQuotient L₁ L₂ z) = _
    rw [hrd]
    change χ z.2 * graphTrialSeedLift (val v) z = _
    rw [χ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff]), one_mul]
  · intro i hi z hz M hM hMb u
    refine hrb i hi z M hM (fun v ↦ ?_) u
    have he : cut v ∘ seedInputsQuotient L₁ L₂ =ᶠ[𝓝 z] graphTrialSeedLift (val v) := by
      have ho : IsOpen {w : Slow | ‖w.2‖ < ρ} := isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [ho.mem_nhds hz] with w hw
      change χ w.2 * graphTrialSeedLift (val v) w = _
      rw [χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact le_of_lt hw), one_mul]
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hMb v

end Cutoff

end NLW
