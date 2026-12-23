module

public import NLW.Acoustic.TimeLineFromPaired
public import NLW.Acoustic.ShiftedActualSolver
public import NLW.Acoustic.TorusPerturbationInsertion

import all NLW.Acoustic.TimeLineFromPaired
import all NLW.Acoustic.TorusPerturbationInsertion

/-! # Ingredients for the time-line right inverse from the a priori form of (5.40)

Section 5.4, (5.40) gives an a priori estimate on a dense set of sources. Continuity extends it to
every source, and the resulting bound is equivalent to the paired predicate for the unsigned product
of norms.

For Theorem 3(ii), the inserted coefficient is measurable and essentially bounded on the core of
each injective chart, given the coefficient extension and continuous difference specified below. The
bound is chartwise.

A profile given on the open cylinder may have discontinuous values outside
it, so its raw coefficient minus a continuous extension can be
discontinuous at the boundary. A construction from interior data would use
a continuous extension of the interior coefficients in the setup of
`TimeLineFromPaired`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section BasicB

variable {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Section 5.4, (5.40) for the tube problem, in the a priori form of the conclusion of
`joined_basic_B_of_integrated_wave_test`. For every regularization index and every source in the
dense set `D` there are a radial slot `U`, a shell source `hx` and numbers `E₀`, `Sb` satisfying the
displayed inequalities. The source in the bound is the source of the full regularized operator. -/
def TubeBasicB (H : Type*) [NormedAddCommGroup H] (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S)
    (D : Set S) (ε k Cb s ρ σ : ℝ) : Prop :=
  ∀ i g, g ∈ D → ∃ (U hx : H) (E₀ Sb : ℝ),
    ‖G g‖ ≤ ρ * ‖U‖ ∧ ε * ‖U‖ ^ 2 ≤ E₀ ∧ ‖hx‖ ≤ σ * ‖g + P i (G g)‖ ∧
    Cb * Sb ≤ s * ‖hx‖ ∧
    ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k * ‖hx‖ + Cb * Sb) / (1 / 32)

/-- (5.40) on a dense set gives the a priori bound for every source. -/
theorem TubeBasicB.norm_le {H : Type*} [NormedAddCommGroup H] {G : S →L[ℝ] E}
    {P : ι → E →L[ℝ] S} {D : Set S} {ε k Cb s ρ σ : ℝ}
    (h : TubeBasicB H G P D ε k Cb s ρ σ) (hD : Dense D) (hε : 0 < ε) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (i : ι) (g : S) :
    ‖G g‖ ≤ ρ * (32 * (k + s) / ε) * σ * ‖g + P i (G g)‖ := by
  have hκ : 0 ≤ 32 * (k + s) / ε := by positivity
  have hdense : ∀ f ∈ D, ‖G f‖ ≤ ρ * (32 * (k + s) / ε) * σ * ‖f + P i (G f)‖ := by
    intro f hf
    obtain ⟨U, hx, E₀, Sb, hGU, hE, hhx, hS, hB⟩ := h i f hf
    have hU := le_of_joinedBasicB_conclusion hε (norm_nonneg U) hE hS hB
    calc ‖G f‖ ≤ ρ * ‖U‖ := hGU
      _ ≤ ρ * (32 * (k + s) / ε * ‖hx‖) := mul_le_mul_of_nonneg_left hU hρ
      _ ≤ ρ * (32 * (k + s) / ε * (σ * ‖f + P i (G f)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhx hκ) hρ
      _ = _ := by ring
  have hcl : IsClosed {f : S | ‖G f‖ ≤ ρ * (32 * (k + s) / ε) * σ * ‖f + P i (G f)‖} :=
    isClosed_le G.continuous.norm
      (continuous_const.mul (continuous_id.add ((P i).continuous.comp G.continuous)).norm)
  exact closure_minimal (fun f hf ↦ hdense f hf) hcl (hD g)

/-- Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). The a priori norm bound is equivalent to the
paired inequality for the unsigned product of source and energy norms. -/
theorem pairedEnergyInequality_of_norm_le {G : S →L[ℝ] E} {P : ι → E →L[ℝ] S} {K : ℝ}
    (hK : 0 < K) :
    (∀ i g, ‖G g‖ ≤ K * ‖g + P i (G g)‖) ↔
      PairedEnergyInequality G P (fun _ f u ↦ ‖f‖ * ‖u‖) (1 / K) 1 := by
  constructor
  · intro h
    refine ⟨by positivity, zero_le_one,
      fun _ f u ↦ (by ring : ‖f‖ * ‖u‖ = 1 * ‖f‖ * ‖u‖).le, ?_⟩
    intro i g
    have h1 := mul_le_mul_of_nonneg_right (h i g) (norm_nonneg (G g))
    show 1 / K * ‖G g‖ ^ 2 ≤ ‖g + P i (G g)‖ * ‖G g‖
    rw [one_div, inv_mul_le_iff₀ hK]
    calc ‖G g‖ ^ 2 = ‖G g‖ * ‖G g‖ := sq _
      _ ≤ K * ‖g + P i (G g)‖ * ‖G g‖ := h1
      _ = _ := mul_assoc ..
  · intro h i g
    by_cases hz : ‖G g‖ = 0
    · rw [hz]
      exact mul_nonneg hK.le (norm_nonneg _)
    · have hp : 1 / K * ‖G g‖ ^ 2 ≤ ‖g + P i (G g)‖ * ‖G g‖ :=
        h.2.2.2 i g
      rw [one_div, inv_mul_le_iff₀ hK, pow_two, ← mul_assoc] at hp
      have hpos : 0 < ‖G g‖ :=
        lt_of_le_of_ne (norm_nonneg (G g)) (fun hzero ↦ hz hzero.symm)
      exact le_of_mul_le_mul_right hp hpos

end BasicB

section Coefficients

/-- The masked coefficient as an element of `L^∞`, with zero as the fallback
when the masked function fails the `MemLp` condition. -/
noncomputable def timeLineCoreCoefficientLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (core : Set X) (a : X → ℝ) : Lp ℝ ∞ μ :=
  open Classical in
  if h : MemLp (core.indicator a) ∞ μ then h.toLp _ else 0

theorem coeFn_timeLineCoreCoefficientLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {core : Set X} {a : X → ℝ} (h : MemLp (core.indicator a) ∞ μ) :
    (timeLineCoreCoefficientLp μ core a : X → ℝ) =ᵐ[μ] core.indicator a := by
  simp only [timeLineCoreCoefficientLp, h, ↓reduceDIte]
  exact h.coeFn_toLp

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)

/-- Section 6.5. On the core of an injective chart the inserted tube coefficient is measurable and
essentially bounded, given a coefficient extension continuous on closed cylinders and a continuous
difference. -/
theorem memLp_core_indicator_acousticTubeCoefficientWithInsertion
    {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ} (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r})
    {a₀ : Q → Tube → ℝ} {d : Q → ST → ℝ} (q : Q) (ha₀ : Measurable (a₀ q))
    (hcont : ContinuousOn (a₀ q)
      ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ))
    (hd : Continuous (d q)) (ν : Measure ℝ) [SFinite ν] :
    MemLp ({z : Tube | |z.2| < r / 2}.indicator
      (acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀ d q)) ∞
      ((volume.restrict (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R)).prod
        ν) := by
  have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmeas := measurable_acoustic_tube_coefficient_with_insertion hT hr hi q ha₀ hd
  have hcore : MeasurableSet {z : Tube | |z.2| < r / 2} :=
    measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_const
  let K : Set Tube := (Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ
    Metric.closedBall 0 r
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hp : Continuous (fun z : Tube ↦ ((z.1.1, z.2), z.1.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)
  have hins : Continuous (fun z : Tube ↦
      torusCoefficientInsertion v e ((n : ℝ) + 1) r (d q) (torusTube v e (z.1.1, z.2)) z.1.2) :=
    (contDiff_torus_coefficient_insertion_cover hT hr hi (n := 0)
      (contDiff_zero.mpr hd)).continuous.comp hp
  have hcK : ContinuousOn (acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r a₀ d q) K := by
    unfold acousticTubeCoefficientWithInsertion
    exact (hcont.mono fun z (hz : z ∈ K) ↦ ⟨hz.1, mem_univ _⟩).add hins.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcK
  refine memLp_top_of_bound ((hmeas.indicator hcore).aestronglyMeasurable) (max M 0) ?_
  have hbase : ∀ᵐ x ∂volume.restrict
      (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R),
      x ∈ Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R :=
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
  have hfst : ∀ᵐ z ∂(volume.restrict
      (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R)).prod ν,
      z.1 ∈ Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R :=
    Measure.quasiMeasurePreserving_fst.ae hbase
  filter_upwards [hfst] with z hz
  by_cases hc : |z.2| < r / 2
  · rw [indicator_of_mem hc]
    refine (hM z ⟨⟨Metric.ball_subset_closedBall hz.1, Metric.ball_subset_closedBall hz.2⟩,
      ?_⟩).trans (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith
  · rw [indicator_of_notMem hc, norm_zero]
    exact le_max_right _ _

end Coefficients

end NLW
