module

public import NLW.Statement
import NLW.Cauchy.Alternative
import NLW.Physical.Uniqueness

/-! # Continuation and the spatial blowup criterion at a finite endpoint -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- A forward solution with smooth compactly supported data that admits no
extension has arbitrarily large spatial values arbitrarily close to its endpoint. -/
theorem spatial_limsup_of_no_forward_extension {p : ℕ} (hp : 1 ≤ p)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁)
    {T : ℝ} {u : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ T u)
    (hmax : ¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
      T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) :
    ∀ M δ : ℝ, 0 < δ → ∃ t ∈ Ico 0 T, T - δ < t ∧ ∃ x, M < |u t x| := by
  have hT : 0 < T := hu.1
  have hTplus : T < T + 1 := lt_add_of_pos_right T zero_lt_one
  rcases forward_solution_or_finite_time_blowup hp (hT.trans hTplus) hu₀ hu₁ hs₀ hs₁ with
    ⟨v, hv⟩ | ⟨S, v, _, _, hv, hmaxv, hlimsup⟩
  · exact (not_lt_of_ge (hu.lifespan_le_of_no_extension hv hmax) hTplus).elim
  · have hST : S ≤ T := hu.lifespan_le_of_no_extension hv hmax
    have hTS : T ≤ S := hv.lifespan_le_of_no_extension hu hmaxv
    have heq : S = T := le_antisymm hST hTS
    subst S
    intro M δ hδ
    obtain ⟨t, ht, hnear, x, hx⟩ := hlimsup M δ hδ
    exact ⟨t, ht, hnear, x, by rwa [hu.eq_on_overlap hv t ht ht x]⟩

/-- A uniform spatial bound on a final time window allows smooth continuation
past the endpoint, with agreement on the entire original time slab. -/
theorem exists_forward_extension_of_bounded_near_endpoint {p : ℕ} (hp : 1 ≤ p)
    {u₀ u₁ : Space → ℝ} (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hs₀ : HasCompactSupport u₀) (hs₁ : HasCompactSupport u₁)
    {T : ℝ} {u : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ T u)
    {M δ : ℝ} (hδ : 0 < δ)
    (hbounded : ∀ t ∈ Ico 0 T, T - δ < t → ∀ x, |u t x| ≤ M) :
    ∃ (S : ℝ) (v : ℝ → Space → ℝ), T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
      ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x := by
  by_contra hmax
  obtain ⟨t, ht, hnear, x, hx⟩ :=
    spatial_limsup_of_no_forward_extension hp hu₀ hu₁ hs₀ hs₁ hu hmax M δ hδ
  exact (not_lt_of_ge (hbounded t ht hnear x)) hx

end NLW
