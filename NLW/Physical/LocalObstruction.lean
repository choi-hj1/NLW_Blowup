module

public import NLW.Physical.Propagation
import NLW.Physical.Endpoint
import NLW.Physical.Localization
import NLW.Physical.Mixed

/-! # Compactly supported data from a singular local wave -/

public section

open Function Metric Set
open scoped ContDiff

namespace NLW

/-- A smooth solution on a neighborhood of a punctured cone with unbounded axis
values determines compactly supported Cauchy data. Any forward solution with
these data has lifespan at most the cone height. A solution reaching that
height has infinite spatial supremum limsup and admits no smooth extension. -/
theorem exists_compactly_supported_data_with_lifespan_le_of_local_wave
    {p : ℕ} {T : ℝ} {f : ℝ → Space → ℝ} {U : Set (ℝ × Space)}
    (hT : 0 < T) (hU : IsOpen U)
    (hcone : {y : ℝ × Space | y.1 ∈ Ico 0 T ∧ ‖y.2‖ ≤ T - y.1} ⊆ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U)
    (hfPDE : ∀ t ∈ Ioo 0 T, ∀ x, ‖x‖ < T - t →
      deriv (fun s ↦ deriv (f · x) s) t - Laplacian.laplacian (f t) x + f t x ^ p = 0)
    (hunbounded : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 T, T - δ < t ∧ M < |f t 0|) :
    ∃ u₀ u₁ : Space → ℝ,
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      EqOn u₀ (f 0) (closedBall 0 T) ∧
      EqOn u₁ (fun x ↦ deriv (f · x) 0) (closedBall 0 T) ∧
      (∀ (S : ℝ) (u : ℝ → Space → ℝ), IsForwardSolution p u₀ u₁ S u → S ≤ T) ∧
      (∀ u : ℝ → Space → ℝ, IsForwardSolution p u₀ u₁ T u →
        (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
          T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
            ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
        (∀ M δ : ℝ, 0 < δ →
          ∃ t ∈ Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x|)) := by
  have hcone₀ : closedTruncatedCone T 0 ⊆ U := by
    intro y hy
    have ht : y.1 ∈ Icc (0 : ℝ) 0 := hy.1
    exact hcone ⟨⟨ht.1, ht.2.trans_lt hT⟩, hy.2⟩
  obtain ⟨g, hg, _, hgf⟩ := exists_smooth_extension_near_closedTruncatedCone hU hcone₀ hf
  have hembed : ContDiff ℝ ∞ (fun x : Space ↦ ((0 : ℝ), x)) :=
    contDiff_const.prodMk contDiff_id
  have hg₀ : ContDiff ℝ ∞ (g 0) := hg.comp hembed
  have hgt : ContDiff ℝ ∞ (fun z : ℝ × Space ↦ deriv (g · z.2) z.1) := by
    refine contDiff_iff_contDiffAt.mpr ?_
    rintro ⟨t, x⟩
    exact contDiffAt_time_deriv (u := g) hg.contDiffAt
  have hg₁ : ContDiff ℝ ∞ (fun x ↦ deriv (g · x) 0) := hgt.comp hembed
  obtain ⟨_, _, _, _, _, u₀, u₁, _, _, hu₀, hu₁, hc₀, hc₁, _, _, he₀, he₁⟩ :=
    exists_smooth_compactly_supported_cauchy_data (c := (0 : Space))
      hT (lt_add_of_pos_right T zero_lt_one) hg₀.contDiffOn hg₁.contDiffOn
  have hdata₀ : EqOn u₀ (f 0) (closedBall 0 T) := by
    intro x hx
    have hp : (0, x) ∈ closedTruncatedCone T 0 :=
      ⟨⟨le_rfl, le_rfl⟩, by simpa only [sub_zero] using mem_closedBall_zero_iff.mp hx⟩
    exact (he₀ hx).trans (wave_derivatives_eq_of_eventuallyEq (hgf _ hp)).1
  have hdata₁ : EqOn u₁ (fun x ↦ deriv (f · x) 0) (closedBall 0 T) := by
    intro x hx
    have hp : (0, x) ∈ closedTruncatedCone T 0 :=
      ⟨⟨le_rfl, le_rfl⟩, by simpa only [sub_zero] using mem_closedBall_zero_iff.mp hx⟩
    exact (he₁ hx).trans (wave_derivatives_eq_of_eventuallyEq (hgf _ hp)).2.1
  have haxis {S : ℝ} {u : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
      (hTS : T ≤ S) : ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 T, T - δ < t ∧ M < |u t 0| := by
    have hagree := finite_propagation_on_punctured_cone hu hTS hU hcone hf hfPDE
      (fun x hx ↦ (hdata₀ (mem_closedBall_zero_iff.mpr hx.le)).symm)
      (fun x hx ↦ (hdata₁ (mem_closedBall_zero_iff.mpr hx.le)).symm)
    intro M δ hδ
    obtain ⟨t, ht, hnear, hlarge⟩ := hunbounded M δ hδ
    have hzero : ‖(0 : Space)‖ < T - t := (norm_zero (E := Space)) ▸ sub_pos.mpr ht.2
    exact ⟨t, ht, hnear, (hagree t ht 0 hzero).symm ▸ hlarge⟩
  refine ⟨u₀, u₁, hu₀, hc₀, hu₁, hc₁, hdata₀, hdata₁, ?_, ?_⟩
  · intro S u hu
    apply le_of_not_gt
    intro hTS
    have hno := no_forward_extension_of_unbounded_axis (p := p) (u₀ := u₀) (u₁ := u₁)
      hT (haxis hu hTS.le)
    exact hno ⟨S, u, hTS, hu, fun _ _ _ ↦ rfl⟩
  · intro u hu
    have hunboundedU := haxis hu le_rfl
    exact ⟨no_forward_extension_of_unbounded_axis hT hunboundedU,
      spatial_limsup_of_unbounded_axis hunboundedU⟩

end NLW
