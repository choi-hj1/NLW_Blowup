module

public import NLW.Acoustic.FinitePhysicalMassLimit

public section

open Filter
open scoped BigOperators Topology

namespace NLW

theorem tendsto_of_finite_mass_limit
    {ι W E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : Filter ι} [l.NeBot] (F : Finset W)
    {x : ι → W → E} {y : W → E}
    {A : ι → E →L[ℝ] E} {B : E →L[ℝ] E}
    {R c D : ℝ} {L : ι → ℝ}
    (hA : Tendsto A l (𝓝 B))
    (hx : ∀ w ∈ F, ∀ z : E,
      Tendsto (fun i => inner ℝ (x i w) z) l (𝓝 (inner ℝ (y w) z)))
    (hbound : ∀ᶠ i in l, ∀ w ∈ F, ‖x i w‖ ≤ R)
    (hsym : ∀ u v : E, inner ℝ u (B v) = inner ℝ v (B u))
    (hc : ∀ u : E, c * ‖u‖ ^ 2 ≤ inner ℝ u (B u))
    (hcost : Tendsto L l (𝓝 D))
    (henergy : ∀ᶠ i in l,
      (∑ w ∈ F, inner ℝ (x i w) (A i (x i w))) ≤ L i)
    (hpos : 0 < c)
    (hD : D ≤ ∑ w ∈ F, inner ℝ (y w) (B (y w))) :
    ∀ w ∈ F, Tendsto (fun i => x i w) l (𝓝 (y w)) := by
  intro w hw
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hhalf : 0 < ε / 2 := div_pos hε two_pos
  have htol : 0 < c * (ε / 2) ^ 2 := mul_pos hpos (pow_pos hhalf 2)
  refine (finite_mass_limit_le_of_weak F hA hx hbound hsym hc hcost henergy
    (c * (ε / 2) ^ 2) htol).mono ?_
  intro i hi
  have hscaled : c * (∑ v ∈ F, ‖x i v - y v‖ ^ 2) ≤ c * (ε / 2) ^ 2 := by
    apply le_of_add_le_add_left (a := D)
    exact (add_le_add hD le_rfl).trans hi
  have hsum : (∑ v ∈ F, ‖x i v - y v‖ ^ 2) ≤ (ε / 2) ^ 2 :=
    (mul_le_mul_iff_right₀ hpos).mp hscaled
  have hsingle : ‖x i w - y w‖ ^ 2 ≤ ∑ v ∈ F, ‖x i v - y v‖ ^ 2 :=
    Finset.single_le_sum (f := fun v => ‖x i v - y v‖ ^ 2)
      (fun v _ => sq_nonneg ‖x i v - y v‖) hw
  have hsq := hsingle.trans hsum
  have hnorm : ‖x i w - y w‖ ≤ ε / 2 := by
    apply le_of_not_gt
    intro hn
    have hlt : (ε / 2) * (ε / 2) < ‖x i w - y w‖ * ‖x i w - y w‖ :=
      (mul_lt_mul_of_pos_right hn hhalf).trans_le
        (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _))
    exact (not_lt_of_ge hsq) (by simpa only [pow_two] using hlt)
  rw [dist_eq_norm]
  exact hnorm.trans_lt (half_lt_self hε)

end NLW
