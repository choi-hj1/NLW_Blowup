module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith

public section

open Filter
open scoped BigOperators Topology

namespace NLW

theorem finite_mass_limit_le_of_weak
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
      (∑ w ∈ F, inner ℝ (x i w) (A i (x i w))) ≤ L i) :
    ∀ ε > 0, ∀ᶠ i in l,
      (∑ w ∈ F, inner ℝ (y w) (B (y w))) +
        c * (∑ w ∈ F, ‖x i w - y w‖ ^ 2) ≤ D + ε := by
  classical
  have sum_tendsto (s : Finset W) (f : ι → W → ℝ) (g : W → ℝ)
      (hf : ∀ w ∈ s, Tendsto (fun i => f i w) l (𝓝 (g w))) :
      Tendsto (fun i => ∑ w ∈ s, f i w) l (𝓝 (∑ w ∈ s, g w)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
    | @insert w s hw ih =>
        simp only [Finset.sum_insert hw]
        exact (hf w (Finset.mem_insert_self w s)).add
          (ih (fun v hv => hf v (Finset.mem_insert_of_mem hv)))
  let e : ι → W → ℝ := fun i w =>
    2 * (inner ℝ (y w) (B (y w)) - inner ℝ (x i w) (B (y w)))
  have he : Tendsto (fun i => ∑ w ∈ F, e i w) l (𝓝 (0 : ℝ)) := by
    have hew : ∀ w ∈ F, Tendsto (fun i => e i w) l (𝓝 (0 : ℝ)) := by
      intro w hw
      have hy : Tendsto (fun _ : ι => inner ℝ (y w) (B (y w))) l
          (𝓝 (inner ℝ (y w) (B (y w)))) := tendsto_const_nhds
      have htwo : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
      simpa only [e, sub_self, mul_zero] using
        htwo.mul (hy.sub (hx w hw (B (y w))))
    simpa only [Finset.sum_const_zero] using sum_tendsto F e (fun _ => 0) hew
  have hn : Tendsto (fun i => ‖A i - B‖) l (𝓝 (0 : ℝ)) := by
    have hB : Tendsto (fun _ : ι => B) l (𝓝 B) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hA.sub hB).norm
  have hcard : Tendsto (fun _ : ι => (F.card : ℝ)) l (𝓝 (F.card : ℝ)) :=
    tendsto_const_nhds
  have hR2 : Tendsto (fun _ : ι => R ^ 2) l (𝓝 (R ^ 2)) := tendsto_const_nhds
  have hp : Tendsto (fun i => (F.card : ℝ) * ‖A i - B‖ * R ^ 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hcard.mul hn).mul hR2
  have hlim : Tendsto
      (fun i => L i + (F.card : ℝ) * ‖A i - B‖ * R ^ 2 + (∑ w ∈ F, e i w))
      l (𝓝 D) := by
    simpa only [add_zero] using (hcost.add hp).add he
  intro ε hε
  have hsmall : ∀ᶠ i in l,
      L i + (F.card : ℝ) * ‖A i - B‖ * R ^ 2 + (∑ w ∈ F, e i w) < D + ε :=
    hlim (Iio_mem_nhds (show D < D + ε by linarith only [hε]))
  filter_upwards [hbound, henergy, hsmall] with i hiR hiL hiε
  have hterm (w : W) (hw : w ∈ F) :
      inner ℝ (y w) (B (y w)) + c * ‖x i w - y w‖ ^ 2 ≤
        inner ℝ (x i w) (A i (x i w)) + ‖A i - B‖ * R ^ 2 + e i w := by
    have hco := hc (x i w - y w)
    simp only [map_sub, inner_sub_left, inner_sub_right] at hco
    rw [hsym (y w) (x i w)] at hco
    have hnorm : ‖inner ℝ (x i w) ((A i - B) (x i w))‖ ≤ ‖A i - B‖ * R ^ 2 := by
      calc
        _ ≤ ‖x i w‖ * ‖(A i - B) (x i w)‖ := norm_inner_le_norm _ _
        _ ≤ ‖x i w‖ * (‖A i - B‖ * ‖x i w‖) :=
          mul_le_mul_of_nonneg_left ((A i - B).le_opNorm (x i w)) (norm_nonneg _)
        _ = ‖A i - B‖ * (‖x i w‖ * ‖x i w‖) := mul_left_comm _ _ _
        _ ≤ ‖A i - B‖ * R ^ 2 := by
          rw [pow_two]
          have hwR := hiR w hw
          have hR0 : 0 ≤ R := (norm_nonneg (x i w)).trans hwR
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hwR hwR (norm_nonneg _) hR0) (norm_nonneg _)
    have hpert : -inner ℝ (x i w) ((A i - B) (x i w)) ≤ ‖A i - B‖ * R ^ 2 :=
      (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hnorm)
    rw [show (A i - B) (x i w) = A i (x i w) - B (x i w) from rfl, inner_sub_right] at hpert
    dsimp only [e]
    linarith only [hco, hpert]
  calc
    (∑ w ∈ F, inner ℝ (y w) (B (y w))) + c * (∑ w ∈ F, ‖x i w - y w‖ ^ 2)
        = ∑ w ∈ F, (inner ℝ (y w) (B (y w)) + c * ‖x i w - y w‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ w ∈ F, (inner ℝ (x i w) (A i (x i w)) + ‖A i - B‖ * R ^ 2 + e i w) :=
      Finset.sum_le_sum hterm
    _ = (∑ w ∈ F, inner ℝ (x i w) (A i (x i w))) +
          (F.card : ℝ) * ‖A i - B‖ * R ^ 2 + (∑ w ∈ F, e i w) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ L i + (F.card : ℝ) * ‖A i - B‖ * R ^ 2 + (∑ w ∈ F, e i w) :=
      add_le_add (add_le_add hiL le_rfl) le_rfl
    _ ≤ D + ε := le_of_lt hiε

end NLW
