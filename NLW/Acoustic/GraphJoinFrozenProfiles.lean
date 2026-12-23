module

public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Scalar.AdjointCoercivity
public import NLW.Scalar.LevelPhysicalTests
public import NLW.Scalar.SourceSchedule

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scale profiles of absolute-time frozen graph coefficients -/

public section

noncomputable section

open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Circle" => AddCircle (2 * Real.pi)

/-- Recover absolute time from the scale of an orbit with initial scale `h`. -/
@[expose] def graphJoinFrozenTime (h δ H : ℝ) : ℝ :=
  Real.log (h / H) / δ

/-- Running the same frozen profile at a different positive scale translates its time. -/
theorem graph_join_frozen_time_carrierScale {h k δ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hδ : δ ≠ 0) (a : ℝ) :
    graphJoinFrozenTime h δ (carrierScale k δ a) = a + Real.log (h / k) / δ := by
  rw [graphJoinFrozenTime, carrierScale, Real.log_div hh.ne' (mul_ne_zero hk.ne' (Real.exp_ne_zero _)),
    Real.log_mul hk.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_div hh.ne' hk.ne']
  field_simp
  ring

/-- The exponential scale recovers the input of the absolute-time inverse. -/
theorem carrierScale_graph_join_frozen_time {h δ H : ℝ} (hh : 0 < h) (hH : 0 < H)
    (hδ : δ ≠ 0) : carrierScale h δ (graphJoinFrozenTime h δ H) = H := by
  rw [carrierScale, graphJoinFrozenTime, show -δ * (Real.log (h / H) / δ) =
    -Real.log (h / H) by field_simp, Real.exp_neg, Real.exp_log (div_pos hh hH)]
  field_simp

/-- Freeze the physical coefficient family at `h` and encode its time dependence by
the inverse scale. The two slow angles do not enter this construction. -/
@[expose] def graphJoinFrozenProfiles (δ h : ℝ) (B : Fin 3 → ST → ℝ)
    (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ) :
    AdjointProfiles 3 (2 * Real.pi) where
  drift H _ x i := B i (graphJoinFrozenTime h δ H, (levelPhysicalCoordinates (0, x)).2)
  metric H _ x i j := d i j (graphJoinFrozenTime h δ H, (levelPhysicalCoordinates (0, x)).2)
  slowPotential H _ x := W (graphJoinFrozenTime h δ H, (levelPhysicalCoordinates (0, x)).2)
  rapidPotential := V

variable {δ h k : ℝ} {B : Fin 3 → ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
  {W : ST → ℝ} {V : ℝ → ℝ} (Ω : Fin 2 → ℝ) (ε : ℝ) (θ : Fin 2 → Circle)

local notation "F" => graphJoinFrozenProfiles δ h B d W V

/-- All evaluations at `k` use the same translated physical time, for arbitrary angles. -/
theorem graph_join_frozen_profiles_translate (hh : 0 < h) (hk : 0 < k) (hδ : δ ≠ 0) :
    let e := fun q : CT ↦ levelPhysicalCoordinates q + (Real.log (h / k) / δ, 0)
    (∀ q i, (F).B δ Ω ε k θ i q = B i (e q)) ∧
    (∀ q i j, (F).b δ Ω ε k θ i j q = d i j (e q)) ∧
    (∀ a, (F).V₀ δ k a = V (1 / (δ * sourceScheduleScale h δ (a + Real.log (h / k) / δ)))) ∧
    (∀ q, (F).W₀ δ Ω ε k θ q = W (e q)) := by
  have he (q : CT) :
      (graphJoinFrozenTime h δ (carrierScale k δ q.1), (levelPhysicalCoordinates (0, q.2)).2) =
        levelPhysicalCoordinates q + (Real.log (h / k) / δ, 0) := by
    rw [graph_join_frozen_time_carrierScale hh hk hδ]
    refine Prod.ext rfl ?_
    change (levelPhysicalCoordinates q).2 = (levelPhysicalCoordinates q).2 + 0
    exact (add_zero _).symm
  refine ⟨fun q i ↦ congrArg (B i) (he q), fun q i j ↦ congrArg (d i j) (he q),
    fun a ↦ ?_, fun q ↦ congrArg W (he q)⟩
  change V (1 / (δ * carrierScale k δ a)) =
    V (1 / (δ * carrierScale h δ (a + Real.log (h / k) / δ)))
  have hka : 0 < carrierScale k δ a := mul_pos hk (Real.exp_pos _)
  rw [← graph_join_frozen_time_carrierScale hh hk hδ a,
    carrierScale_graph_join_frozen_time hh hka hδ]

/-- On the original orbit the frozen profiles reproduce the physical coefficients
globally, including their early-time extensions. -/
theorem graph_join_frozen_profiles_match (hh : 0 < h) (hδ : δ ≠ 0) :
    (∀ q i, (F).B δ Ω ε h θ i q = B i (levelPhysicalCoordinates q)) ∧
    (∀ q i j, (F).b δ Ω ε h θ i j q = d i j (levelPhysicalCoordinates q)) ∧
    (∀ a, (F).V₀ δ h a = V (1 / (δ * sourceScheduleScale h δ a))) ∧
    (∀ q, (F).W₀ δ Ω ε h θ q = W (levelPhysicalCoordinates q)) := by
  simpa only [div_self hh.ne', Real.log_one, zero_div, Prod.mk_zero_zero, add_zero] using
    (graph_join_frozen_profiles_translate (B := B) (d := d) (W := W) (V := V) Ω ε θ hh hh hδ)

/-- Uniform physical bounds give the same energy budget at every positive
evaluation scale. The divergence uses the physical images of the coordinate
directions and is unaffected by time translation. -/
theorem graph_join_frozen_profiles_energyBounds (hh : 0 < h) (hδ : δ ≠ 0) {J : ℝ}
    (hJ : 0 ≤ J) (hBs : ∀ i, ContDiff ℝ ∞ (B i)) (hds : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hVs : Continuous V) (hWs : Continuous W)
    (hB : ∀ i z, |B i z| ≤ J)
    (hdiv : ∀ z, |(∑ i, fderiv ℝ (B i) z (levelPhysicalCoordinates (scalarSpatialDirection i))) / 2| ≤ J)
    (hd : ∀ i j z, |d i j z| ≤ J) (hV : ∀ a, |V a| ≤ J) (hW : ∀ z, |W z| ≤ J) :
    (F).EnergyBounds δ Ω ε J := by
  let e (k : ℝ) (q : CT) : ST := levelPhysicalCoordinates q + (Real.log (h / k) / δ, 0)
  have hes (k : ℝ) : ContDiff ℝ ∞ (e k) :=
    levelPhysicalCoordinates.contDiff.add contDiff_const
  have hB' k (hk : 0 < k) θ i : (F).B δ Ω ε k θ i = B i ∘ e k :=
    funext fun q ↦ (graph_join_frozen_profiles_translate Ω ε θ hh hk hδ).1 q i
  have hd' k (hk : 0 < k) θ i j : (F).b δ Ω ε k θ i j = d i j ∘ e k :=
    funext fun q ↦ (graph_join_frozen_profiles_translate Ω ε θ hh hk hδ).2.1 q i j
  have hW' k (hk : 0 < k) θ : (F).W₀ δ Ω ε k θ = W ∘ e k :=
    funext fun q ↦ (graph_join_frozen_profiles_translate Ω ε θ hh hk hδ).2.2.2 q
  refine ⟨hJ, ?_, ?_, ?_, ?_, ?_, hVs, ?_, hV, ?_⟩
  · intro k hk θ i
    rw [hB' k hk θ i]
    exact (hBs i).comp (hes k)
  · intro k hk θ i j
    rw [hd' k hk θ i j]
    exact (hds i j).comp (hes k)
  · intro k hk θ i q
    rw [hB' k hk θ i]
    exact hB i (e k q)
  · intro k hk θ q
    have he' : fderiv ℝ (e k) q = levelPhysicalCoordinates.toContinuousLinearMap := by
      unfold e
      rw [fderiv_add_const]
      exact levelPhysicalCoordinates.toContinuousLinearMap.fderiv
    have hBi i : fderiv ℝ ((F).B δ Ω ε k θ i) q (scalarSpatialDirection i) =
        fderiv ℝ (B i) (e k q) (levelPhysicalCoordinates (scalarSpatialDirection i)) := by
      rw [hB' k hk θ i, fderiv_comp q ((hBs i).differentiable (by simp) _)
        ((hes k).differentiable (by simp) q), he']
      rfl
    simp_rw [hBi]
    exact hdiv (e k q)
  · intro k hk θ i j q
    rw [hd' k hk θ i j]
    exact hd i j (e k q)
  · intro k hk θ
    rw [hW' k hk θ]
    exact hWs.comp (hes k).continuous
  · intro k hk θ q
    rw [hW' k hk θ]
    exact hW (e k q)


private theorem frozen_profile_spatial_derivative {f : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : Space) (i : Fin 3) :
    fderiv ℝ f (a, x) (levelPhysicalCoordinates (scalarSpatialDirection i)) =
      fderiv ℝ (fun y ↦ f (a, y)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hL : HasFDerivAt (fun y : Space ↦ (a, y)) L x := by
    simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      using (L.hasFDerivAt.const_add (a, 0))
  have hcomp : fderiv ℝ (fun y ↦ f (a, y)) x = (fderiv ℝ f (a, x)).comp L :=
    ((hf.differentiable (by simp) (a, x)).hasFDerivAt.comp x hL).fderiv
  rw [hcomp,
    ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  rfl

/-- The graph time extension preserves the unweighted spatial budgets used
in the frozen energy estimate. A bound `2 * J / 3` for each first spatial
drift derivative suffices for the half divergence in dimension three. -/
theorem graph_join_frozen_profiles_energyBounds_of_graph {t₀ η r R J : ℝ}
    (hδ : δ ≠ 0) (hh : 0 < h) (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ Φ : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Set.Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Set.Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hgap : ∀ z ∈ Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hJ : 0 ≤ J) (hVs : Continuous V) (hV : ∀ a, |V a| ≤ J)
    (hB : ∀ i a, t₀ < a → ∀ x, |graphAdjointExtendedDrift t₀ hr hrR ψ i (a, x)| ≤ J)
    (hB₁ : ∀ i a, t₀ < a → ∀ x,
      ‖fderiv ℝ (fun y ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i (a, y)) x‖ ≤ 2 * J / 3)
    (hd : ∀ i j a, t₀ < a → ∀ x, |graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)| ≤ J)
    (hW : ∀ a, t₀ < a → ∀ x, |graphAdjointExtendedPotential t₀ hr hrR p ψ Φ H P (a, x)| ≤ J) :
    (graphJoinFrozenProfiles δ h (fun i z ↦ graphGlobalDrift t₀ η hr hrR ψ z i)
      (graphGlobalMatrix t₀ η hr hrR ψ) (graphGlobalPotential t₀ η hr hrR p ψ Φ H P) V).EnergyBounds δ Ω ε J := by
  obtain ⟨hsB, hsd⟩ := contDiffOn_graph_adjoint_extended_metric hr hrR hψ hw hgap
  have hs (i : Fin 3) : ContDiff ℝ ∞ (fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i) := by
    simp only [graph_global_drift_apply]
    exact contDiff_graph_coefficient_time_extend hη (hsB i)
  have hsW := contDiff_graph_global_potential hη hr hrR p hψ hΦ hH hP hHne hw hgap
  refine graph_join_frozen_profiles_energyBounds Ω ε hh hδ hJ hs (fun i j ↦ contDiff_graph_coefficient_time_extend hη (hsd i j)) hVs hsW.continuous
    (fun i z ↦ ?_) (fun z ↦ ?_) (fun i j z ↦ ?_) hV (fun z ↦ ?_)
  · rw [graph_global_drift_apply]
    exact hB i _ (lt_graph_coefficient_time hη z.1) z.2
  · obtain ⟨a, x⟩ := z
    have hterm (i : Fin 3) :
        |fderiv ℝ (fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i) (a, x)
          (levelPhysicalCoordinates (scalarSpatialDirection i))| ≤ 2 * J / 3 := by
      rw [frozen_profile_spatial_derivative (hs i) a x i]
      simp only [graph_global_drift_apply, graphCoefficientTimeExtend]
      let e := EuclideanSpace.basisFun (Fin 3) ℝ i
      let D := fderiv ℝ (fun y ↦ graphAdjointExtendedDrift t₀ hr hrR ψ i
        (graphCoefficientTime t₀ η a, y)) x
      change |D e| ≤ 2 * J / 3
      rw [← Real.norm_eq_abs]
      exact (D.le_opNorm e).trans (by
        rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i, mul_one]
        exact hB₁ i _ (lt_graph_coefficient_time hη a) x)
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
    calc
      |∑ i, fderiv ℝ (fun z ↦ graphGlobalDrift t₀ η hr hrR ψ z i) (a, x)
          (levelPhysicalCoordinates (scalarSpatialDirection i))| ≤
          ∑ i : Fin 3, (2 * J / 3) := by
        grw [Finset.abs_sum_le_sum_abs]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ = J * 2 := by simp; ring
  · exact hd i j _ (lt_graph_coefficient_time hη z.1) z.2
  · exact hW _ (lt_graph_coefficient_time hη z.1) z.2


/-- The unweighted jets of the spatial extensions and a continuous periodic
oscillator furnish a finite energy constant for a frozen graph. -/
theorem exists_graph_join_frozen_profiles_energyBounds_of_jets {t₀ η r R : ℝ}
    (hδ : δ ≠ 0) (hh : 0 < h) (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    (p : ℕ) {ψ Φ : ST → ℝ} {H P : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hH : ContDiffOn ℝ ∞ H (Set.Ioi t₀)) (hP : ContDiffOn ℝ ∞ P (Set.Ioi t₀))
    (hHne : ∀ a > t₀, H a ≠ 0)
    (hw : ∀ z ∈ Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hgap : ∀ z ∈ Set.Ioi t₀ ×ˢ Metric.ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (hVs : Continuous V) (hVper : Function.Periodic V (2 * Real.pi))
    (hB : ∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 1 (graphAdjointExtendedDrift t₀ hr hrR ψ i))
    (hd : ∀ i j, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 0 (graphAdjointExtendedMatrix t₀ hr hrR ψ i j))
    (hW : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 0 (graphAdjointExtendedPotential t₀ hr hrR p ψ Φ H P)) :
    ∃ J, (graphJoinFrozenProfiles δ h (fun i z ↦ graphGlobalDrift t₀ η hr hrR ψ z i)
      (graphGlobalMatrix t₀ η hr hrR ψ) (graphGlobalPotential t₀ η hr hrR p ψ Φ H P) V).EnergyBounds δ Ω ε J := by
  choose CB hCB hBb using fun i ↦ (hB i).bounds
  choose Cd hCd hdb using fun i j ↦ (hd i j).bounds
  obtain ⟨CW, hCW, hWb⟩ := hW.bounds
  obtain ⟨CV, hCV⟩ :=
    (hVper.isBounded_of_continuous (mul_ne_zero (by norm_num) Real.pi_ne_zero) hVs).exists_norm_le
  let B₀ := ∑ i, CB i 0
  let B₁ := ∑ i, CB i 1
  let d₀ := ∑ i, ∑ j, Cd i j 0
  let J := max (max B₀ (3 * B₁ / 2)) (max d₀ (max (CW 0) CV))
  have hJB₀ : B₀ ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have hJB₁ : 3 * B₁ / 2 ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have hJd₀ : d₀ ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJW : CW 0 ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJV : CV ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨J, graph_join_frozen_profiles_energyBounds_of_graph Ω ε hδ hh hη hr hrR p
    hψ hΦ hH hP hHne hw hgap ((hCW 0).trans hJW) hVs
    (fun s ↦ ?_) (fun i a ha x ↦ ?_) (fun i a ha x ↦ ?_)
    (fun i j a ha x ↦ ?_) (fun a ha x ↦ ?_)⟩
  · simpa only [Real.norm_eq_abs] using (hCV _ (Set.mem_range_self s)).trans hJV
  · have hb := (hBb i 0 (by decide) a ha x).trans
      (by simpa only [pow_zero, mul_one] using
        (Finset.single_le_sum (f := fun l ↦ CB l 0) (fun l _ ↦ hCB l 0)
          (Finset.mem_univ i)).trans hJB₀)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb
  · have hb := (hBb i 1 (by decide) a ha x).trans
      (by simpa only [one_pow, mul_one] using
        (Finset.single_le_sum (f := fun l ↦ CB l 1) (fun l _ ↦ hCB l 1)
          (Finset.mem_univ i)).trans (show B₁ ≤ 2 * J / 3 by linarith only [hJB₁]))
    simpa only [norm_iteratedFDeriv_one] using hb
  · have hm : Cd i j 0 ≤ d₀ :=
      (Finset.single_le_sum (fun l _ ↦ hCd i l 0) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg (fun m _ ↦ hCd l m 0))
          (Finset.mem_univ i))
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using
      (hdb i j 0 (by decide) a ha x).trans (by simpa only [pow_zero, mul_one] using hm.trans hJd₀)
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] using
      (hWb 0 (by decide) a ha x).trans (by simpa only [pow_zero, mul_one] using hJW)

end NLW
