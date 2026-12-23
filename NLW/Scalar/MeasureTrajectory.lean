module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import NLW.Scalar.MixtureProjection
import NLW.Scalar.MixtureStationary
import NLW.Scalar.ShrinkingMollifier
import NLW.Scalar.StationaryTrajectory

/-! # Complete trajectories from ambient weak stationarity

Shrinking mollifiers and an auxiliary density turn one stationary probability
measure into smooth stationary laws. The compact control graph supplies a
common Lipschitz bound, and the auxiliary mass is chosen using the path penalty
budget so that the limit stays in the state set and obeys the joint inclusion.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

/-- A stationary probability measure on a compact set in finite real coordinate
space generates a complete Lipschitz state-action path. Its joint derivative
belongs almost everywhere to the prescribed convex fiber, its action starts at
zero, and it satisfies the logarithmic upper bound at every signed integer and
the nonpositive upper action rates in both orientations. -/
theorem exists_trajectory_of_ambient_weak_stationarity
    {n : ℕ} {K : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → Set ((Fin n → ℝ) × ℝ)}
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {Z : (Fin n → ℝ) → (Fin n → ℝ)} {q : (Fin n → ℝ) → ℝ}
    (hK : IsCompact K)
    (hgraph : IsCompact {p : (Fin n → ℝ) × ((Fin n → ℝ) × ℝ) |
      p.1 ∈ K ∧ p.2 ∈ F p.1})
    (hconvex : ∀ x ∈ K, Convex ℝ (F x))
    (hμ : ∀ᵐ x ∂μ, x ∈ K ∧ (Z x, q x) ∈ F x)
    (hZ : AEStronglyMeasurable Z μ) (hq : AEStronglyMeasurable q μ)
    (hweak : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (Z x) + q x * f x ∂μ) = 0) :
    ∃ (L : ℝ≥0) (X : ℝ → (Fin n → ℝ)) (I : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (X t, I t)) ∧ MapsTo X univ K ∧ I 0 = 0 ∧
      (∀ k : ℤ, I k ≤ Real.log (16 * (1 + |(k : ℝ)|) ^ 2)) ∧
      (∀ᵐ t ∂volume, ∃ v ∈ F (X t), HasDerivAt (fun s ↦ (X s, I s)) v t) ∧
      limsup (fun t ↦ I t / t) atTop ≤ 0 ∧ limsup (fun t ↦ I (-t) / t) atTop ≤ 0 := by
  have hμK : ∀ᵐ x ∂μ, x ∈ K := hμ.mono fun _ hx ↦ hx.1
  have hKne : K.Nonempty := hμK.exists
  obtain ⟨M, hM⟩ := (hgraph.image (continuous_norm.comp continuous_snd)).bddAbove
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hpair : ∀ᵐ x ∂μ, ‖(Z x, q x)‖ ≤ (L : ℝ) :=
    hμ.mono fun x hx ↦ (hM ⟨(x, (Z x, q x)), hx, rfl⟩).trans (le_max_left _ _)
  have hZb : ∀ᵐ x ∂μ, ‖Z x‖ ≤ (L : ℝ) :=
    hpair.mono fun x hx ↦ (norm_fst_le (Z x, q x)).trans hx
  have hqb : ∀ᵐ x ∂μ, ‖q x‖ ≤ (L : ℝ) :=
    hpair.mono fun x hx ↦ (norm_snd_le (Z x, q x)).trans hx
  have hZi : Integrable Z μ := (integrable_const (L : ℝ)).mono' hZ hZb
  have hqi : Integrable q μ := (integrable_const (L : ℝ)).mono' hq hqb
  let radius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)
  obtain ⟨η, hη⟩ := exists_shrinking_mollifiers n
  simp only [forall_and] at hη
  obtain ⟨hηs, hηc, hη₀, hηm, hηsupport⟩ := hη
  have hs (j : ℕ) : support (η j) ⊆ ball 0 (radius j) :=
    (subset_tsupport _).trans (hηsupport j)
  obtain ⟨b, hb, hbc, hb₀, hbm, hbpos⟩ :=
    exists_smooth_probability_density_pos_on_cthickening_pi (r := 1) hK
  have hbpos' (j : ℕ) (x : Fin n → ℝ) (hx : x ∈ cthickening (radius j) K) : 0 < b x := by
    have hdenom : (1 : ℝ) ≤ (j : ℝ) + 2 :=
      one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg j))
    have hr : radius j ≤ 1 := (div_le_one₀ (zero_lt_one.trans_le hdenom)).mpr hdenom
    exact hbpos x (cthickening_mono hr K hx)
  let T (j : ℕ) : ℝ := j
  let τ (j : ℕ) : ℝ := pathPenaltyBudget (L : ℝ) (T j)
  have hτ (j : ℕ) : 0 < τ j := pathPenaltyBudget_pos (L : ℝ) (Nat.cast_nonneg j)
  let ν (j : ℕ) := mollifiedMixtureMeasure μ (η j) b (τ j)
  let Zj (j : ℕ) := normalizedMollifiedWeighted μ (η j) b (τ j) Z
  let qj (j : ℕ) := normalizedMollifiedWeighted μ (η j) b (τ j) q
  let θ (j : ℕ) := normalizedMollifiedWeighted μ (η j) b (τ j) (fun _ ↦ (1 : ℝ))
  have (j : ℕ) : IsProbabilityMeasure (ν j) :=
    isProbabilityMeasure_mollifiedMixtureMeasure (hηs j) (hηc j) (hη₀ j) (hηm j)
      hb hbc hb₀ hbm (hτ j).le
  have hν (j : ℕ) : ∀ᵐ x ∂ν j, x ∈ tsupport b :=
    (compact_concentration_mollifiedMixtureMeasure
      hμK (hηs j) (hηc j) (hs j) hb hbc (hbpos' j)).2
  have hZs (j : ℕ) : ContDiff ℝ ∞ (Zj j) :=
    contDiff_normalizedMollifiedWeighted hμK (hηs j) (hηc j) (hs j) (hη₀ j)
      hb (hbpos' j) (hτ j) hZi
  have hqs (j : ℕ) : ContDiff ℝ ∞ (qj j) :=
    contDiff_normalizedMollifiedWeighted hμK (hηs j) (hηc j) (hs j) (hη₀ j)
      hb (hbpos' j) (hτ j) hqi
  have hweak' (j : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
      (∫ x, fderiv ℝ f x (Zj j x) + qj j x * f x ∂ν j) = 0 :=
    integral_stationary_withDensity_of_coordinateDivergence
      (contDiff_mollifiedMixtureDensity (hηs j) (hηc j) hb)
      (hasCompactSupport_mollifiedMixtureDensity hK hμK (hs j) hbc)
      (mollifiedMixtureDensity_nonneg (hη₀ j) hb₀ (hτ j).le) (hZs j) (hqs j)
      (coordinateDivergence_normalizedMollifiedWeighted hμK (hηs j) (hηc j) (hs j) (hη₀ j)
        (hbpos' j) (hτ j) hZi hqi (fun g hg _ ↦ hweak g hg)) f hf
  have hθm (j : ℕ) : Measurable (θ j) :=
    (contDiff_normalizedMollifiedWeighted hμK (hηs j) (hηc j) (hs j) (hη₀ j)
      hb (hbpos' j) (hτ j) (integrable_const (1 : ℝ))).continuous.measurable
  have hbudget (j : ℕ) : (∫ x, 1 - θ j x ∂ν j) ≤ pathPenaltyBudget (L : ℝ) (T j) := by
    change (∫ x, 1 - θ j x ∂ν j) ≤ τ j
    rw [(integral_mollifiedMixtureMeasure_penalty (hηs j) (hηc j) (hη₀ j)
      hb hbc hb₀ hbm (hτ j).le).2]
    exact div_le_self (hτ j).le (le_add_of_nonneg_right (hτ j).le)
  obtain ⟨_, _, X, I, _, _, hlip, _, hmem, hI₀, hInt, hinc, hforward, hbackward⟩ :=
    exists_trajectory_limit_of_weak_stationarity hK hKne hbc hgraph hconvex hν hZs
      (fun j ↦ hasCompactSupport_normalizedMollifiedWeighted hK hμK (hs j)) hqs
      (fun j x ↦ norm_normalizedMollifiedWeighted_le (hηs j).continuous (hηc j)
        (hη₀ j) hb₀ (hτ j).le hZi L.coe_nonneg hZb x)
      (fun j x ↦ by
        rw [← Real.norm_eq_abs]
        exact norm_normalizedMollifiedWeighted_le (hηs j).continuous (hηc j)
          (hη₀ j) hb₀ (hτ j).le hqi L.coe_nonneg hqb x)
      hweak' tendsto_shrinking_mollifier_radii tendsto_shrinking_mollifier_radii
      tendsto_natCast_atTop_atTop (fun j ↦ Nat.cast_nonneg j) hθm
      (fun j ↦ normalizedMollifiedWeighted_one_mem_Icc (hη₀ j) hb₀ (hτ j).le)
      (fun j ↦ normalizedMollifiedWeighted_one_eq_zero_of_le_infDist hμK (hs j))
      (fun j ↦ normalizedMollifiedWeighted_pair_projection_le hgraph hμ hZ hq
        (hηs j).continuous (hη₀ j) (hs j) hb₀ (hτ j).le)
      hbudget
  exact ⟨L, X, I, hlip, hmem, hI₀, hInt, hinc, hforward, hbackward⟩

end NLW
