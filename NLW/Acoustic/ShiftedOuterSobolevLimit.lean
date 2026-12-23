module

public import NLW.Acoustic.ShiftedTorusContinuation
public import NLW.Angular.SymmetricTruncation
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strong limits for the shifted outer evolution

The Galerkin residual is the discarded part of the full equation. The estimates
below concern closed normal intervals and keep the endpoints in the limit.
-/

public section

namespace NLW

open Filter Set MeasureTheory
open scoped BigOperators NNReal Topology

section Projection

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- A projected equation has ambient residual given by the complementary
projection of its full mass, flux, source and lower-order expressions. -/
theorem graph_galerkin_defect_eq_discarded (V : Submodule ℝ H) [V.HasOrthogonalProjection]
    (A Q : H →L[ℝ] H) (S : ι → H →L[ℝ] H) (v u f : H) (y : ι → H)
    (h : V.orthogonalProjectionOnto (A v + ∑ i, S i (y i)) =
      V.orthogonalProjectionOnto (Q u + f)) :
    A v + (∑ i, S i (y i)) - (Q u + f) =
      (ContinuousLinearMap.id ℝ H - V.starProjection)
        (A v + (∑ i, S i (y i)) - (Q u + f)) := by
  have hp : V.starProjection (A v + (∑ i, S i (y i)) - (Q u + f)) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  change _ = _ - V.starProjection (A v + (∑ i, S i (y i)) - (Q u + f))
  rw [hp, sub_zero]
  rfl

/-- Coercivity of the uncompressed mass controls differences of normal velocities. -/
theorem mul_norm_le_of_mass_coercive (A : H →L[ℝ] H) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (x : H) : c * ‖x‖ ≤ ‖A x‖ := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, norm_zero, mul_zero, le_refl]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  calc
    ‖x‖ * (c * ‖x‖) = c * ‖x‖ ^ 2 := by ring
    _ ≤ inner ℝ x (A x) := hc x
    _ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm _ _

end Projection

section ModalEstimates

variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

local notation "Modes" => lp (fun _ : ι => H) 2

/-- One derivative in modal coordinates bounds the discarded part by the
reciprocal of the smallest discarded frequency. -/
theorem norm_sub_galerkinProjection_le_of_frequency (S : Finset ι) (x y : Modes)
    (w : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hw : ∀ i ∉ S, R ≤ w i) (hy : ∀ i, y i = w i • x i) :
    ‖x - galerkinProjection S x‖ ≤ R⁻¹ * ‖y‖ := by
  rw [← norm_smul_of_nonneg (inv_nonneg.mpr hR.le)]
  apply lp.norm_mono (by simp)
  intro i
  classical
  change ‖x i - galerkinProjection S x i‖ ≤ ‖R⁻¹ • y i‖
  rw [galerkinProjection_apply, hy, smul_smul, norm_smul, Real.norm_eq_abs]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, sub_self, norm_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · rw [ite_eq_right hi, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hR.le)
      (hR.le.trans (hw i hi)))]
    have hmul : 1 ≤ R⁻¹ * w i := by
      rw [← inv_mul_cancel₀ hR.ne']
      exact mul_le_mul_of_nonneg_left (hw i hi) (inv_nonneg.mpr hR.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (norm_nonneg (x i))

/-- Retained modes cost at most the largest retained frequency when gaining
one derivative. The discarded modes are estimated with the next order. -/
theorem norm_weighted_modes_le_of_split (S : Finset ι) (x y z : Modes) (w : ι → ℝ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (hl : ∀ i ∈ S, |w i| ≤ L) (hr : ∀ i ∉ S, R ≤ w i)
    (hy : ∀ i, y i = w i • x i) (hz : ∀ i, z i = w i • y i) :
    ‖y‖ ≤ L * ‖x‖ + R⁻¹ * ‖z‖ := by
  have hret : ‖galerkinProjection S y‖ ≤ L * ‖x‖ := by
    rw [← norm_smul_of_nonneg hL]
    apply lp.norm_mono (by simp)
    intro i
    classical
    change ‖galerkinProjection S y i‖ ≤ ‖L • x i‖
    rw [galerkinProjection_apply, norm_smul_of_nonneg hL]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, hy, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hl i hi) (norm_nonneg _)
    · rw [ite_eq_right hi, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
  calc
    ‖y‖ = ‖galerkinProjection S y + (y - galerkinProjection S y)‖ := by
      rw [add_comm (galerkinProjection S y), sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add hret (norm_sub_galerkinProjection_le_of_frequency S y z w hR hr hz))

/-- The discarded part of a projected mass and flux equation is small in a
modal norm whenever the full expression is bounded one derivative higher. -/
theorem norm_galerkin_equation_defect_le_of_frequency {κ : Type*} [Fintype κ]
    (S : Finset ι) (A Q : Modes →L[ℝ] Modes) (F : κ → Modes →L[ℝ] Modes)
    (u v f z : Modes) (y : κ → Modes) (w : ι → ℝ) {R B : ℝ}
    (hR : 0 < R) (hw : ∀ i ∉ S, R ≤ w i)
    (he : galerkinProjection S (A v + ∑ i, F i (y i)) =
      galerkinProjection S (Q u + f))
    (hz : ∀ i, z i = w i • (A v + (∑ j, F j (y j)) - (Q u + f)) i)
    (hB : ‖z‖ ≤ B) :
    ‖A v + (∑ i, F i (y i)) - (Q u + f)‖ ≤ R⁻¹ * B := by
  let r := A v + (∑ i, F i (y i)) - (Q u + f)
  have hp : galerkinProjection S r = 0 := by
    dsimp only [r]
    rw [map_sub, he, sub_self]
  have htail := norm_sub_galerkinProjection_le_of_frequency S r z w hR hw hz
  rw [hp, sub_zero] at htail
  exact htail.trans (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hR.le))

end ModalEstimates

section UniformLimit

variable {H T : Type*} [MetricSpace H] [CompleteSpace H]

/-- Uniform Cauchy bounds on a set give strong convergence of the full sequence on that set. -/
theorem exists_tendstoUniformlyOn_of_pairwise_dist {s : Set T} (u : ℕ → T → H)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, dist (u n t) (u m t) < ε) :
    ∃ v : T → H, TendstoUniformlyOn u v atTop s := by
  classical
  by_cases hs : s.Nonempty
  · have hc (t : s) : CauchySeq (fun n => u n t) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn m hm => hN n hn m hm t t.property⟩
    choose v hv using fun t : s => cauchySeq_tendsto_of_complete (hc t)
    let v' (t : T) := if ht : t ∈ s then v ⟨t, ht⟩ else v ⟨hs.choose, hs.choose_spec⟩
    refine ⟨v', Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    rw [show v' t = v ⟨t, ht⟩ from dite_eq_left ht]
    have hd : dist (u n t) (v ⟨t, ht⟩) ≤ ε / 2 :=
      le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp (hv ⟨t, ht⟩))
        ((eventually_ge_atTop N).mono fun m hm => (hN n hn m hm t ht).le)
    exact (by simpa only [dist_comm] using hd.trans_lt (half_lt_self hε))
  · exact ⟨u 0, Metric.tendstoUniformlyOn_iff.mpr fun _ _ =>
      Eventually.of_forall fun _ t ht => (hs ⟨t, ht⟩).elim⟩

end UniformLimit

section Energy

/-- An absolute energy differential inequality propagates in both directions
from any initial section of a closed interval. -/
theorem le_exp_mul_of_abs_deriv_le_on_Icc {a b K δ : ℝ} {e e' : ℝ → ℝ}
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ e t)
    (hb : ∀ t ∈ Ioo a b, |e' t| ≤ K * e t + δ)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    e t ≤ Real.exp ((K + 1) * (b - a)) * (e s + δ) := by
  let L := K + 1
  let F (t : ℝ) := e t + δ
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hF (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ F t := add_nonneg (hn t ht) hδ
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) : |e' t| ≤ L * F t := by
    have he₀ := hn t (Ioo_subset_Icc_self ht)
    have hKδ := mul_nonneg hK hδ
    dsimp [L, F]
    nlinarith only [hb t ht, he₀, hKδ]
  have hdplus (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => Real.exp (L * x) * F x)
        (Real.exp (L * t) * (L * F t + e' t)) t := by
    convert (((hasDerivAt_id' t).const_mul L).exp.mul ((hd t ht).add_const δ)) using 1
    ring
  have hdminus (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => Real.exp (-L * x) * F x)
        (Real.exp (-L * t) * (e' t - L * F t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-L)).exp.mul ((hd t ht).add_const δ)) using 1
    ring
  have hFc : ContinuousOn F (Icc a b) := he.add continuousOn_const
  have hplus : MonotoneOn (fun x => Real.exp (L * x) * F x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hFc)
    · rw [interior_Icc]
      exact fun x hx => (hdplus x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change 0 ≤ deriv (fun y => Real.exp (L * y) * F y) x
      rw [(hdplus x hx).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith only [(neg_le_abs _).trans (hbound x hx)])
  have hminus : AntitoneOn (fun x => Real.exp (-L * x) * F x) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hFc)
    · rw [interior_Icc]
      exact fun x hx => (hdminus x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change deriv (fun y => Real.exp (-L * y) * F y) x ≤ 0
      rw [(hdminus x hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr ((le_abs_self _).trans (hbound x hx)))
  have hconclude (x y : ℝ) (hxy : y - x ≤ b - a)
      (h : Real.exp (L * x) * F t ≤ Real.exp (L * y) * F s) :
      F t ≤ Real.exp (L * (b - a)) * F s := by
    calc
      F t = Real.exp (-(L * x)) * (Real.exp (L * x) * F t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(L * x)) * (Real.exp (L * y) * F s) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp (L * (y - x)) * F s := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (L * (b - a)) * F s := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hL)) (hF s hs)
  apply (le_add_of_nonneg_right hδ : e t ≤ F t).trans
  rcases le_total t s with hts | hst
  · exact hconclude t s (by linarith only [hs.2, ht.1]) (hplus ht hs hts)
  · apply hconclude (-t) (-s) (by linarith only [ht.2, hs.1])
    simpa only [mul_neg, neg_mul] using hminus hs ht hst

end Energy

section Interface

/-- The two normalizations represent the same physical trace at
`r = R₀` and `s = ε² R₀`. The gradient here is already weighted by `J₁`. -/
theorem shifted_outer_trace_rescale {ε : ℝ} (hε : ε ≠ 0)
    (potential velocity : ℝ) (gradient : Fin 4 → ℝ) :
    -potential / ε = -(ε ^ 3) * (potential / ε ^ 4) ∧
    velocity = -(ε ^ 2) * (-velocity / ε ^ 2) ∧
    velocity + FiniteGraphNormalization.outgoing.eta ε * (-gradient 0 / ε) =
      -(ε ^ 2) * (-velocity / ε ^ 2 +
        FiniteGraphNormalization.transition.eta ε * (gradient 0 / ε ^ 4)) ∧
    ∀ i, finiteGraphWeight ε i * (-gradient i / ε) =
      -(ε ^ 3) * (finiteGraphWeight ε i * (gradient i / ε ^ 4)) := by
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · field_simp [hε]
  · field_simp [hε]
  · simp only [FiniteGraphNormalization.eta]
    field_simp [hε]
    ring
  · field_simp [hε]

end Interface

section NormalLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Convergence of the mass images gives uniform convergence of the normal
velocities, including the endpoints. The limit satisfies the normal integral equation. -/
theorem exists_normal_integral_limit_of_mass
    {a b c : ℝ} {A : ℝ → H →L[ℝ] H} {u v : ℕ → ℝ → H} {U F : ℝ → H}
    (hc : 0 < c) (hA : ∀ t ∈ Icc a b, ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    (hv : ∀ n, ContinuousOn (v n) (Icc a b))
    (hd : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (hu : TendstoUniformlyOn u U atTop (Icc a b))
    (hF : TendstoUniformlyOn (fun n t => A t (v n t)) F atTop (Icc a b)) :
    ∃ V : ℝ → H, ContinuousOn V (Icc a b) ∧ TendstoUniformlyOn v V atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, A t (V t) = F t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x := by
  have hpair (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ t ∈ Icc a b, dist (v n t) (v m t) < ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hF (c * ε / 2) (half_pos (mul_pos hc hε)))
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    have h₁ := hN n hn t ht
    have h₂ := hN m hm t ht
    have htri := dist_triangle (A t (v n t)) (F t) (A t (v m t))
    rw [dist_comm (A t (v n t)) (F t)] at htri
    have hnorm := mul_norm_le_of_mass_coercive (A t) (hA t ht) (v n t - v m t)
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at hnorm
    apply (mul_lt_mul_iff_right₀ hc).mp
    rw [mul_comm]
    linarith only [h₁, h₂, htri, hnorm]
  obtain ⟨V, hV⟩ := exists_tendstoUniformlyOn_of_pairwise_dist v hpair
  have hVc := hV.continuousOn (Eventually.of_forall hv).frequently
  refine ⟨V, hVc, hV, fun t ht => ?_, fun s hs t ht => ?_⟩
  · exact tendsto_nhds_unique ((A t).continuous.continuousAt.tendsto.comp (hV.tendsto_at ht))
      (hF.tendsto_at ht)
  · have hsub : uIcc s t ⊆ Icc a b := by
      intro x hx
      exact ⟨(le_min hs.1 ht.1).trans hx.1, hx.2.trans (max_le hs.2 ht.2)⟩
    have hi (n : ℕ) := ((hv n).mono hsub).intervalIntegrable (μ := volume)
    have hI := (hVc.mono hsub).intervalIntegrable (μ := volume)
    have hconv : Tendsto (fun n => ∫ x in s..t, v n x) atTop (𝓝 (∫ x in s..t, V x)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hpos : 0 < |t - s| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hV _ (div_pos hε hpos)] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi n) hI]
      calc
        _ ≤ (ε / (|t - s| + 1)) * |t - s| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          simpa only [dist_comm, dist_eq_norm] using (hn x (hsub (uIoc_subset_uIcc hx))).le
        _ < (ε / (|t - s| + 1)) * (|t - s| + 1) :=
          mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (div_pos hε hpos)
        _ = ε := div_mul_cancel₀ _ hpos.ne'
    have heq (n : ℕ) : u n t = u n s + ∫ x in s..t, v n x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hd n x (hsub hx)) (hi n)]
      abel
    exact tendsto_nhds_unique (hu.tendsto_at ht)
      (((hu.tendsto_at hs).add hconv).congr (fun n => (heq n).symm))

/-- Inside the closed interval, the normal integral equation differentiates
to the strong normal equation. -/
theorem hasDerivAt_of_normal_integral
    {a b : ℝ} {U V : ℝ → H}
    (hV : ContinuousOn V (Icc a b))
    (hUV : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt U (V t) t := by
  have hs : a ∈ Icc a b := ⟨le_rfl, ht.1.le.trans ht.2.le⟩
  have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hVc := (hV t (Ioo_subset_Icc_self ht)).continuousAt hnhds
  have hint : IntervalIntegrable V volume a t :=
    (hV.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hm : StronglyMeasurableAtFilter V (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hV.mono Ioo_subset_Icc_self) t ht
  apply ((intervalIntegral.integral_hasDerivAt_right hint hm hVc).const_add (U a)).congr_of_eventuallyEq
  filter_upwards [hnhds] with x hx
  exact hUV a hs x hx

end NormalLimit

section WordEnergy

variable {H ι ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [Fintype ω]

/-- Closed-interval stability for commuted symmetric words with an additive
defect, suitable for the difference of two Galerkin paths. -/
theorem symmetric_word_stability_on_Icc
    {D : Submodule ℝ H} {Y : ι → D →ₗ[ℝ] H}
    {a b c K L d : ℝ} {J : ι → ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : ι → ℝ → H →L[ℝ] H}
    {u v f g : ω → ℝ → H} {w : ω → ℝ → D}
    (hc : 0 < c) (hK : 0 ≤ K) (hJ : ∀ i, 0 ≤ J i) (hd : 0 ≤ d)
    (hAc : ContinuousOn A (Icc a b)) (huc : ∀ j, ContinuousOn (u j) (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hu : ∀ t ∈ Ioo a b, ∀ j, HasDerivAt (u j) (v j t) t)
    (hmass : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hsym : ∀ t ∈ Ioo a b, ∀ i, (S i t : H →ₗ[ℝ] H).IsSymmetric)
    (hw : ∀ t ∈ Ioo a b, ∀ j, (w j t : H) = u j t)
    (hflux : ∀ t ∈ Ioo a b, ∀ i j, S i t (w j t) ∈ D)
    (hskew : ∀ i (x y : D), inner ℝ (Y i x) (y : H) = -inner ℝ (x : H) (Y i y))
    (hprod : ∀ t (ht : t ∈ Ioo a b) i j,
      Y i ⟨S i t (w j t), hflux t ht i j⟩ = S i t (Y i (w j t)) + S' i t (u j t))
    (heq : ∀ t ∈ Ioo a b, ∀ j,
      A t (v j t) + (∑ i, S i t (Y i (w j t))) = f j t + g j t)
    (hAt : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSt : ∀ t ∈ Ioo a b, ∀ i, ‖S' i t‖ ≤ J i)
    (hf : ∀ t ∈ Ioo a b, (∑ j, ‖f j t‖ ^ 2) ≤ L ^ 2 * ∑ j, ‖u j t‖ ^ 2)
    (hg : ∀ t ∈ Ioo a b, (∑ j, ‖g j t‖ ^ 2) ≤ d)
    (hcoer : ∀ t ∈ Icc a b, ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    c * (∑ j, ‖u j t‖ ^ 2) ≤
      Real.exp (((K + (∑ i, J i) + 1 + 2 * L ^ 2) / c + 1) * (b - a)) *
        (‖A s‖ * (∑ j, ‖u j s‖ ^ 2) + 2 * d) := by
  let U (x : ℝ) := ∑ j, ‖u j x‖ ^ 2
  let e (x : ℝ) := ∑ j, inner ℝ (u j x) (A x (u j x))
  let e' (j : ω) (x : ℝ) := inner ℝ (u j x) (A' x (u j x)) +
    (∑ i, inner ℝ (u j x) (S' i x (u j x))) + 2 * inner ℝ (u j x) (f j x + g j x)
  let B := K + (∑ i, J i) + 1 + 2 * L ^ 2
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (add_nonneg hK (Finset.sum_nonneg fun i _ => hJ i)) zero_le_one)
    (mul_nonneg zero_le_two (sq_nonneg L))
  have hlo (x : ℝ) (hx : x ∈ Icc a b) : c * U x ≤ e x := by
    dsimp only [U, e]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcoer x hx _
  have hhi : e s ≤ ‖A s‖ * U s := by
    dsimp only [U, e]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ ‖u j s‖ * ‖A s (u j s)‖ := real_inner_le_norm _ _
      _ ≤ ‖u j s‖ * (‖A s‖ * ‖u j s‖) := mul_le_mul_of_nonneg_left
        ((A s).le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have henergy (x : ℝ) (hx : x ∈ Ioo a b) (j : ω) :=
    hasDerivWithinAt_commuted_symmetric_energy
      ((hA x hx).hasDerivWithinAt (s := univ)) ((hu x hx j).hasDerivWithinAt (s := univ))
      (hmass x hx) (hsym x hx) (w j x) (hw x hx j) (fun i => hflux x hx i j)
      hskew (fun i => hprod x hx i j) (heq x hx j)
      ((A' x).le_of_opNorm_le (hAt x hx) _)
      (fun i => (S' i x).le_of_opNorm_le (hSt x hx i) _)
  have hrate (x : ℝ) (hx : x ∈ Ioo a b) :=
    hasDerivWithinAt_sum_symmetric_word_energy (M := 1)
      (fun j => (henergy x hx j).1)
      (fun j => by simpa only [mul_one] using (henergy x hx j).2)
  have hmajor (x : ℝ) (hx : x ∈ Ioo a b) : |∑ j, e' j x| ≤ (B / c) * e x + 2 * d := by
    have hsum : (∑ j, ‖f j x + g j x‖ ^ 2) ≤ 2 * (L ^ 2 * U x) + 2 * d := by
      calc
        _ ≤ ∑ j, (2 * ‖f j x‖ ^ 2 + 2 * ‖g j x‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
            (by nlinarith only [sq_nonneg (‖f j x‖ - ‖g j x‖)])
        _ = 2 * (∑ j, ‖f j x‖ ^ 2) + 2 * ∑ j, ‖g j x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hf x hx) zero_le_two)
          (mul_le_mul_of_nonneg_left (hg x hx) zero_le_two)
    have hbound := (hrate x hx).2
    rw [one_pow, one_mul] at hbound
    change |∑ j, e' j x| ≤ (K + (∑ i, J i) + 1) * U x +
      (∑ j, ‖f j x + g j x‖ ^ 2) at hbound
    have hmain := mul_le_mul_of_nonneg_left (hlo x (Ioo_subset_Icc_self hx))
      (div_nonneg hB hc.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hmain
    dsimp only [B] at hmain
    linarith only [hbound, hsum, hmain]
  have hec : ContinuousOn e (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => (huc j).inner (hAc.clm_apply (huc j))
  have hnon (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ e x :=
    (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hlo x hx)
  have he := le_exp_mul_of_abs_deriv_le_on_Icc (div_nonneg hB hc.le)
    (mul_nonneg zero_le_two hd) hec
    (fun x hx => hasDerivWithinAt_univ.mp (hrate x hx).1) hnon hmajor hs ht
  exact (hlo t ht).trans (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add hhi le_rfl) (Real.exp_pos _).le))

end WordEnergy

section StrongModalLimit

variable {ι H T : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

local notation "Modes" => lp (fun _ : ι => H) 2

/-- Uniform convergence through order `k-2` and a uniform order `k` bound
give full sequence convergence through order `k-1` by splitting the modes. -/
theorem exists_tendstoUniformlyOn_of_modal_split {s : Set T}
    (u v z : ℕ → T → Modes) (U : T → Modes) (w : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ R : ℝ, ∃ S : Finset ι, ∀ i ∉ S, R ≤ w i)
    (hv : ∀ n t i, v n t i = w i • u n t i)
    (hz : ∀ n t i, z n t i = w i • v n t i)
    (hb : ∀ n t, t ∈ s → ‖z n t‖ ≤ B)
    (hu : TendstoUniformlyOn u U atTop s) :
    ∃ V : T → Modes, TendstoUniformlyOn v V atTop s := by
  classical
  apply exists_tendstoUniformlyOn_of_pairwise_dist
  intro ε hε
  let R := 4 * B / ε + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (by norm_num) hB) hε.le)
    zero_lt_one
  obtain ⟨S, hS⟩ := hcut R
  let L := (∑ i ∈ S, |w i|) + 1
  have hL : 0 < L := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have htail : R⁻¹ * (2 * B) < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hR]
    have he : R * ε = 4 * B + ε := by
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    nlinarith only [he, hε]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hu (ε / (4 * L))
      (div_pos hε (mul_pos (by norm_num) hL)))
  refine ⟨N, fun n hn m hm t ht => ?_⟩
  have htri := dist_triangle (u n t) (U t) (u m t)
  rw [dist_comm (u n t) (U t)] at htri
  have hlow : L * ‖u n t - u m t‖ < ε / 2 := by
    rw [← dist_eq_norm]
    have h := mul_lt_mul_of_pos_left
      (htri.trans_lt (add_lt_add (hN n hn t ht) (hN m hm t ht))) hL
    have he : L * (ε / (4 * L) + ε / (4 * L)) = ε / 2 := by
      field_simp [hL.ne']
      ring
    rwa [he] at h
  have hhigh : ‖z n t - z m t‖ ≤ 2 * B := by
    exact (norm_sub_le _ _).trans ((add_le_add (hb n t ht) (hb m t ht)).trans_eq (by ring))
  have hspl := norm_weighted_modes_le_of_split S (u n t - u m t) (v n t - v m t)
    (z n t - z m t) w hL.le hR
    (fun i hi => (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) hi).trans
      (le_add_of_nonneg_right zero_le_one)) hS
    (fun i => by change v n t i - v m t i = _; rw [hv, hv, ← smul_sub]; rfl)
    (fun i => by change z n t i - z m t i = _; rw [hz, hz, ← smul_sub]; rfl)
  rw [dist_eq_norm]
  exact hspl.trans_lt ((add_lt_add hlow
    ((mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hR.le)).trans_lt htail)).trans_eq
      (add_halves _))

end StrongModalLimit

section ShiftedAcousticLimit

local notation "Transverse" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

private theorem tendstoUniformlyOn_clm_apply
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set ℝ} {A : ℝ → H →L[ℝ] H} {u : ℕ → ℝ → H} {U : ℝ → H}
    (hA : ∀ t ∈ s, ‖A t‖ ≤ C) (hu : TendstoUniformlyOn u U atTop s) :
    TendstoUniformlyOn (fun n t => A t (u n t)) (fun t => A t (U t)) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (div_pos hε hB)] with n hn t ht
  rw [dist_eq_norm, ← map_sub]
  calc
    _ ≤ B * ‖U t - u n t‖ := (A t).le_of_opNorm_le ((hA t ht).trans (le_max_left _ _)) _
    _ < B * (ε / B) := mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hn t ht) hB
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hB.ne']

private theorem tendstoUniformlyOn_pointwise_add
    {H : Type*} [NormedAddCommGroup H] {s : Set ℝ}
    {u v : ℕ → ℝ → H} {U V : ℝ → H}
    (hu : TendstoUniformlyOn u U atTop s) (hv : TendstoUniformlyOn v V atTop s) :
    TendstoUniformlyOn (fun n t => u n t + v n t) (fun t => U t + V t) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hv _ (half_pos hε)] with n hn hm t ht
  have he : U t + V t - (u n t + v n t) = (U t - u n t) + (V t - v n t) := by abel
  rw [dist_eq_norm, he]
  rw [← add_halves ε]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add (by simpa only [dist_eq_norm] using hn t ht)
      (by simpa only [dist_eq_norm] using hm t ht))

private theorem tendstoUniformlyOn_pointwise_neg
    {H : Type*} [NormedAddCommGroup H] {s : Set ℝ}
    {u : ℕ → ℝ → H} {U : ℝ → H} (hu : TendstoUniformlyOn u U atTop s) :
    TendstoUniformlyOn (fun n t => -u n t) (fun t => -U t) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn t ht
  simpa only [dist_neg_neg] using hn t ht

/-- For the shifted acoustic Galerkin equation, uniform tangential convergence
and decay of the discarded part pass the normal equation to the limit. -/
theorem exists_shifted_acoustic_normal_limit
    (P : FiniteGraphOverlapCoefficients Transverse)
    {a b c : ℝ} (hc : 0 < c)
    (Y : ∀ N, Fin 4 → shiftedAcousticTrial N →L[ℝ] SectionL2)
    (Q : ℝ → SectionL2 →L[ℝ] SectionL2) (f : ℝ → SectionL2)
    (u v : (N : ℕ) → ℝ → shiftedAcousticTrial N)
    (U : ℝ → SectionL2) (W : Fin 4 → ℝ → SectionL2)
    (hcoer : ∀ t ∈ Icc a b, ∀ x : SectionL2, c * ‖x‖ ^ 2 ≤ inner ℝ x (P.mass t x))
    (hS : ∀ i, ContinuousOn (P.flux (ν := outerTransverseMeasure) i) (Icc a b))
    (hQ : ContinuousOn Q (Icc a b))
    (hv : ∀ n, ContinuousOn (v n) (Icc a b))
    (hd : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (he : ∀ n t, t ∈ Icc a b →
      (shiftedAcousticTrial n).orthogonalProjectionOnto
        (P.mass t (v n t) + ∑ i, P.flux i t (Y n i (u n t))) =
      (shiftedAcousticTrial n).orthogonalProjectionOnto (Q t (u n t) + f t))
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a b))
    (hY : ∀ i, TendstoUniformlyOn (fun n t => Y n i (u n t)) (W i) atTop (Icc a b))
    (hr : TendstoUniformlyOn
      (fun n t => (ContinuousLinearMap.id ℝ SectionL2 - (shiftedAcousticTrial n).starProjection)
        (P.mass t (v n t) + (∑ i, P.flux i t (Y n i (u n t))) - (Q t (u n t) + f t)))
      (fun _ => 0) atTop (Icc a b)) :
    ∃ V : ℝ → SectionL2, ContinuousOn V (Icc a b) ∧
      TendstoUniformlyOn (fun n t => (v n t : SectionL2)) V atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, P.mass t (V t) + (∑ i, P.flux i t (W i t)) = Q t (U t) + f t) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x := by
  let F (t : ℝ) := Q t (U t) + f t - ∑ i, P.flux i t (W i t)
  let Z (n : ℕ) (t : ℝ) := ∑ i, P.flux i t (Y n i (u n t))
  let r (n : ℕ) (t : ℝ) :=
    (ContinuousLinearMap.id ℝ SectionL2 - (shiftedAcousticTrial n).starProjection)
      (P.mass t (v n t) + Z n t - (Q t (u n t) + f t))
  have hflux (i : Fin 4) : TendstoUniformlyOn (fun n t => P.flux i t (Y n i (u n t)))
      (fun t => P.flux i t (W i t)) atTop (Icc a b) := by
    obtain ⟨_, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS i)
    exact tendstoUniformlyOn_clm_apply hbound (hY i)
  have hzero (g : ℝ → SectionL2) : TendstoUniformlyOn (fun _ : ℕ => g) g atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun _ hε =>
      Eventually.of_forall fun _ t _ => by rwa [dist_self]
  have hsum (m : Finset (Fin 4)) :
      TendstoUniformlyOn (fun n t => ∑ i ∈ m, P.flux i t (Y n i (u n t)))
        (fun t => ∑ i ∈ m, P.flux i t (W i t)) atTop (Icc a b) := by
    classical
    induction m using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero (fun _ => 0)
    | insert i m hi ih =>
      simpa only [Finset.sum_insert hi] using tendstoUniformlyOn_pointwise_add (hflux i) ih
  obtain ⟨_, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  have hQconv := tendstoUniformlyOn_clm_apply hbound hu
  have happrox : TendstoUniformlyOn (fun n t => Q t (u n t) + f t - Z n t + r n t)
      F atTop (Icc a b) := by
    have hqf := tendstoUniformlyOn_pointwise_add hQconv (hzero f)
    have hneg := tendstoUniformlyOn_pointwise_neg (hsum Finset.univ)
    have hr' : TendstoUniformlyOn r (fun _ => 0) atTop (Icc a b) := hr
    simpa only [F, Z, add_zero, sub_eq_add_neg] using
      tendstoUniformlyOn_pointwise_add (tendstoUniformlyOn_pointwise_add hqf hneg) hr'
  have hF : TendstoUniformlyOn (fun n t => P.mass t (v n t)) F atTop (Icc a b) :=
    happrox.congr (Eventually.of_forall fun n t ht => by
      have h := graph_galerkin_defect_eq_discarded (shiftedAcousticTrial n)
        (P.mass t) (Q t) (fun i => P.flux i t) (v n t) (u n t) (f t)
        (fun i => Y n i (u n t)) (he n t ht)
      change Q t (u n t) + f t - Z n t + r n t = P.mass t (v n t)
      rw [show r n t = P.mass t (v n t) + Z n t - (Q t (u n t) + f t) from h.symm]
      abel)
  have hdc (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => (u n x : SectionL2)) (v n t : SectionL2) t :=
    (shiftedAcousticTrial n).subtypeL.hasFDerivAt.comp_hasDerivAt t (hd n t ht)
  obtain ⟨V, hVc, hV, heq, hi⟩ := exists_normal_integral_limit_of_mass hc hcoer
    (fun n => (shiftedAcousticTrial n).subtypeL.continuous.comp_continuousOn (hv n)) hdc hu hF
  refine ⟨V, hVc, hV, fun t ht => ?_, hi⟩
  rw [heq t ht]
  exact sub_add_cancel _ _

end ShiftedAcousticLimit

section GermUniqueness

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Two inhomogeneous solutions with the same trace and source have the same
germ on the entire open overlap. -/
theorem eqOn_of_symmetric_system_same_trace
    {D : Submodule ℝ H} {Y : ι → D →ₗ[ℝ] H} {a b s c K L : ℝ}
    {J : ι → ℝ} {A A' Q : ℝ → H →L[ℝ] H}
    {S S' : ι → ℝ → H →L[ℝ] H}
    {u v f : ℝ → H} {w z : ℝ → D} {du dv : ℝ → H}
    (hs : s ∈ Ioo a b) (hc : 0 < c)
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (du t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (dv t) t)
    (hm : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hS : ∀ t ∈ Ioo a b, ∀ i, (S i t : H →ₗ[ℝ] H).IsSymmetric)
    (hw : ∀ t ∈ Ioo a b, (w t : H) = u t)
    (hz : ∀ t ∈ Ioo a b, (z t : H) = v t)
    (hstable : ∀ t ∈ Ioo a b, ∀ i (x : D), S i t x ∈ D)
    (hskew : ∀ i (x y : D), inner ℝ (Y i x) (y : H) = -inner ℝ (x : H) (Y i y))
    (hprod : ∀ t (ht : t ∈ Ioo a b) i (x : D),
      Y i ⟨S i t x, hstable t ht i x⟩ = S i t (Y i x) + S' i t x)
    (heu : ∀ t ∈ Ioo a b, A t (du t) + (∑ i, S i t (Y i (w t))) = Q t (u t) + f t)
    (hev : ∀ t ∈ Ioo a b, A t (dv t) + (∑ i, S i t (Y i (z t))) = Q t (v t) + f t)
    (hK : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hJ : ∀ t ∈ Ioo a b, ∀ i, ‖S' i t‖ ≤ J i)
    (hL : ∀ t ∈ Ioo a b, ‖Q t‖ ≤ L)
    (hcA : ∀ t ∈ Ioo a b, ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    (htrace : u s = v s) : EqOn u v (Ioo a b) := by
  have hKn : 0 ≤ K := (norm_nonneg _).trans (hK s hs)
  have hJn : ∀ i, 0 ≤ J i := fun i => (norm_nonneg _).trans (hJ s hs i)
  have hLn : 0 ≤ L := (norm_nonneg _).trans (hL s hs)
  have hnon : 0 ≤ K + (∑ i, J i) + 2 * L :=
    add_nonneg (add_nonneg hKn (Finset.sum_nonneg fun i _ => hJn i))
      (mul_nonneg zero_le_two hLn)
  have hwe (t : ℝ) (ht : t ∈ Ioo a b) : ((w t - z t : D) : H) = u t - v t := by
    change (w t : H) - (z t : H) = _
    rw [hw t ht, hz t ht]
  have he (t : ℝ) (ht : t ∈ Ioo a b) :
      A t (du t - dv t) + (∑ i, S i t (Y i (w t - z t))) = Q t (u t - v t) := by
    simp only [map_sub, Finset.sum_sub_distrib]
    exact (by
      calc
        A t (du t) - A t (dv t) +
            ((∑ i, S i t (Y i (w t))) - ∑ i, S i t (Y i (z t))) =
            (A t (du t) + ∑ i, S i t (Y i (w t))) -
              (A t (dv t) + ∑ i, S i t (Y i (z t))) := by abel
        _ = _ := by rw [heu t ht, hev t ht]; abel)
  have hzero := symmetric_system_eq_zero_on_overlap
    (Y := Y) (J := J) (T := K) (L := L)
    (u := fun t => u t - v t) (v := fun t => du t - dv t)
    (g := fun t => Q t (u t - v t)) (w := fun t => w t - z t)
    (C := fun i t => S' i t (u t - v t))
    hs hc hA (fun t ht => (hu t ht).sub (hv t ht)) hm hS hwe
    (fun t ht i => hstable t ht i (w t - z t)) hskew
    (fun t ht i => by rw [hprod t ht i, hwe t ht]) he
    (fun t ht => (A' t).le_of_opNorm_le (hK t ht) _)
    (fun t ht i => (S' i t).le_of_opNorm_le (hJ t ht i) _)
    (fun t ht => (Q t).le_of_opNorm_le (hL t ht) _) hnon
    (fun t ht => hcA t ht _) (sub_eq_zero.mpr htrace)
  exact fun t ht => sub_eq_zero.mp (hzero ht)

end GermUniqueness

section GradientConstraint

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing R] [Algebra ℝ R]

/-- A compatible gradient trace has zero curl in the angle direction. Only
tangential derivatives of the trace are used. -/
theorem finite_graph_curl_trace_eq_zero
    (ev : ℝ × E → R →ₐ[ℝ] ℝ) (Y : Fin 4 → Derivation ℝ R R)
    (h : R) (p : Fin 4 → R) (i : Fin 4) (r : ℝ) (d : Fin 4 → E)
    (hcomm : Function.Commute (Y i : R → R) (Y 0 : R → R))
    (hdiff : ∀ (f : R) x, DifferentiableAt ℝ (fun q => ev q f) (r, x))
    (hd : ∀ (f : R) x j, fderiv ℝ (fun q => ev q f) (r, x) (0, d j) = ev (r, x) (Y j f))
    (htrace : ∀ j x, ev (r, x) (p j) = ev (r, x) (Y j h)) (x : E) :
    ev (r, x) (Y 0 (p i) - Y i (p 0)) = 0 := by
  have hderiv (f : R) (j : Fin 4) :
      HasDerivAt (fun t : ℝ => ev (r, x + t • d j) f) (ev (r, x) (Y j f)) 0 := by
    have hline : HasDerivAt (fun t : ℝ => (r, x + t • d j)) (0, d j) 0 := by
      simpa only [one_smul] using
        HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) r)
          (((hasDerivAt_id' (0 : ℝ)).smul_const (d j)).const_add x)
    have hx : (r, x + (0 : ℝ) • d j) = (r, x) := by rw [zero_smul, add_zero]
    have hf := (hdiff f x).hasFDerivAt
    rw [← hx] at hf
    have hh := hf.comp_hasDerivAt 0 hline
    rw [hx, hd] at hh
    exact hh
  have hcross (j l : Fin 4) : ev (r, x) (Y j (p l)) = ev (r, x) (Y j (Y l h)) :=
    by
      have hh := hderiv (p l) j
      have heq : (fun t : ℝ => ev (r, x + t • d j) (p l)) =
          fun t : ℝ => ev (r, x + t • d j) (Y l h) :=
        funext fun t => htrace l (x + t • d j)
      rw [heq] at hh
      exact hh.unique (hderiv (Y l h) j)
  rw [map_sub, hcross 0 i, hcross i 0, hcomm h, sub_self]

/-- Recover gradient compatibility throughout the outer interval from the
potential trace and its tangential derivatives at one section. -/
theorem finite_graph_eq_gradient_of_compatible_section
    {a T ε η : ℝ} {B L : ℝ≥0}
    (ev : ℝ × E → R →ₐ[ℝ] ℝ)
    (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (p : Fin 4 → R) (d : Fin 4 → E) (hε : ε ≠ 0)
    (htY : ∀ j, Function.Commute (Dₜ : R → R) (Y j : R → R))
    (hY : ∀ j, Function.Commute (Y j : R → R) (Y 0 : R → R))
    (ht : Dₜ h = b * u)
    (hgradient :
      let v := u + η • p 0
      let q := fun j => finiteGraphWeight ε j • p j
      ∀ j, Dₜ (q j) + η • (b * Y 0 (q j)) - b * (finiteGraphWeight ε j • Y j v) =
        (finiteGraphWeight ε j • Y j b) * u)
    (hb : FiniteConstraintCoefficient a T (d 0) (fun q => ev q b) B L)
    (hc : ContinuousOn (fun q => fderiv ℝ (fun v => ev v b) q (0, d 0))
      (Icc a T ×ˢ (univ : Set E)))
    (hdiff : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x, DifferentiableAt ℝ (fun q => ev q f) (t, x))
    (htime : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (1, 0) = ev (t, x) (Dₜ f))
    (hangle : ∀ (f : R), ∀ t ∈ Icc a T, ∀ x,
      fderiv ℝ (fun q => ev q f) (t, x) (0, d 0) = ev (t, x) (Y 0 f))
    (r s : Icc a T) (hrs : (r : ℝ) ≤ s)
    (htraceDeriv : ∀ (f : R) x j,
      fderiv ℝ (fun q => ev q f) (r, x) (0, d j) = ev (r, x) (Y j f))
    (htrace : ∀ j x, ev (r, x) (p j) = ev (r, x) (Y j h))
    (i : Fin 4) (x : E) : ev (s, x) (p i) = ev (s, x) (Y i h) :=
  finite_graph_eq_potential_gradient_from_section ev Dₜ Y b u h p i hε htY hY ht
    hgradient hb hc hdiff htime hangle r s hrs
    (finite_graph_curl_trace_eq_zero ev Y h p i r d (hY i)
      (fun f => hdiff f r r.property) htraceDeriv htrace) (htrace i) x

end GradientConstraint

section Cutoff

/-- Increasing the rectangular frequency and full spherical-degree cutoff
preserves all previously retained modes. -/
theorem monotone_torusSphereTrial : Monotone torusSphereTrial := by
  intro n m hnm
  have hcast : (n : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hnm
  unfold torusSphereTrial
  apply Submodule.span_mono
  rintro g ⟨k, im, l, P, hP, hk₁, hk₂, hl, hg⟩
  exact ⟨k, im, l, P, hP, ⟨(neg_le_neg hcast).trans hk₁.1, hk₁.2.trans hcast⟩,
    ⟨(neg_le_neg hcast).trans hk₂.1, hk₂.2.trans hcast⟩, hl.trans hnm, hg⟩

/-- The augmented Hilbert trial spaces are nested. -/
theorem monotone_shiftedAcousticTrial : Monotone shiftedAcousticTrial := by
  have hscalar : Monotone torusSphereTrialL2 := by
    intro n m hnm
    unfold torusSphereTrialL2
    exact Submodule.map_mono (monotone_torusSphereTrial hnm)
  intro n m hnm x hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨fun i => ⟨q i, hscalar hnm (q i).property⟩, rfl⟩

/-- The concrete projected trace converges to every trace in the closure of
the retained acoustic modes. -/
theorem tendsto_shiftedAcousticProjectedTrace
    {x : L2Array (Fin 6) outerTransverseMeasure}
    (hx : x ∈ (⨆ n, shiftedAcousticTrial n).topologicalClosure) :
    Tendsto (fun n => (shiftedAcousticTrial n).starProjection x) atTop (𝓝 x) := by
  have h := Submodule.starProjection_tendsto_closure_iSup
    shiftedAcousticTrial monotone_shiftedAcousticTrial x
  rwa [Submodule.starProjection_eq_self_iff.mpr hx] at h

end Cutoff

section StabilityLimit

variable {H T : Type*} [NormedAddCommGroup H] [CompleteSpace H]

/-- A squared energy stability bound turns convergence of the traces and
uniformly vanishing squared defects into strong convergence on the full set. -/
theorem exists_tendstoUniformlyOn_of_squared_stability {s : Set T} {t₀ : T}
    (u : ℕ → T → H) (u₀ : H) (d : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hu₀ : Tendsto (fun n => u n t₀) atTop (𝓝 u₀))
    (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ n m t, t ∈ s →
      dist (u n t) (u m t) ^ 2 ≤ C * (dist (u n t₀) (u m t₀) ^ 2 + d n + d m)) :
    ∃ U : T → H, TendstoUniformlyOn u U atTop s := by
  refine exists_tendstoUniformlyOn_of_pairwise_dist u fun ε hε => ?_
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let δ := ε ^ 2 / (4 * B)
  have hδ : 0 < δ := div_pos (pow_pos hε _) (mul_pos (by norm_num) hB)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hu₀ (Real.sqrt δ / 2) (half_pos (Real.sqrt_pos.2 hδ)))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hδ))
  refine ⟨max N M, fun n hn m hm t ht => ?_⟩
  have hnm := (dist_triangle (u n t₀) u₀ (u m t₀)).trans_lt
    (add_lt_add (hN n ((le_max_left _ _).trans hn))
      (by simpa only [dist_comm] using hN m ((le_max_left _ _).trans hm)))
  rw [add_halves] at hnm
  have hd₀ : dist (u n t₀) (u m t₀) ^ 2 < δ :=
    (pow_lt_pow_left₀ hnm dist_nonneg (by norm_num : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt hδ.le)
  have hnM := hM n ((le_max_right _ _).trans hn)
  have hmM := hM m ((le_max_right _ _).trans hm)
  have hsmall : dist (u n t₀) (u m t₀) ^ 2 + d n + d m < 4 * δ := by
    have hnδ : d n < δ := hnM
    have hmδ : d m < δ := hmM
    linarith only [hd₀, hnδ, hmδ, hδ]
  have he : B * (4 * δ) = ε ^ 2 := by
    dsimp only [δ]
    field_simp [hB.ne']
  have hstrict : C * (dist (u n t₀) (u m t₀) ^ 2 + d n + d m) < ε ^ 2 := by
    calc
      _ ≤ B * (max 0 (dist (u n t₀) (u m t₀) ^ 2 + d n + d m)) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_left _ _))
      _ < B * (4 * δ) := mul_lt_mul_of_pos_left
        (max_lt (mul_pos (by norm_num) hδ) hsmall) hB
      _ = _ := he
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h n m t ht).trans_lt hstrict)

end StabilityLimit

section CommutedLimit

variable {H ι ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι] [Fintype ω]

local notation "Words" => PiLp 2 (fun _ : ω => H)

/-- A family solving the same commuted symmetric system with decaying additive
defects converges strongly in its finite word norm, on a full closed interval. -/
theorem exists_commuted_symmetric_limit
    {D : Submodule ℝ H} {Y : ι → D →ₗ[ℝ] H}
    {a b s c K L : ℝ} {J : ι → ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : ι → ℝ → H →L[ℝ] H}
    {Q : ℝ → Words →L[ℝ] Words}
    {w : ℕ → ω → ℝ → D} {u v g : ℕ → ω → ℝ → H} {f : ω → ℝ → H}
    {u₀ : Words} {d : ℕ → ℝ}
    (hs : s ∈ Icc a b) (hc : 0 < c) (hK : 0 ≤ K) (hJ : ∀ i, 0 ≤ J i)
    (hAc : ContinuousOn A (Icc a b)) (huc : ∀ n j, ContinuousOn (u n j) (Icc a b))
    (hA : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hu : ∀ n t, t ∈ Ioo a b → ∀ j, HasDerivAt (u n j) (v n j t) t)
    (hmass : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hsym : ∀ t ∈ Ioo a b, ∀ i, (S i t : H →ₗ[ℝ] H).IsSymmetric)
    (hw : ∀ n t, t ∈ Ioo a b → ∀ j, (w n j t : H) = u n j t)
    (hflux : ∀ t ∈ Ioo a b, ∀ i (x : D), S i t x ∈ D)
    (hskew : ∀ i (x y : D), inner ℝ (Y i x) (y : H) = -inner ℝ (x : H) (Y i y))
    (hprod : ∀ t (ht : t ∈ Ioo a b) i (x : D),
      Y i ⟨S i t x, hflux t ht i x⟩ = S i t (Y i x) + S' i t x)
    (heq : ∀ n t, t ∈ Ioo a b → ∀ j,
      A t (v n j t) + (∑ i, S i t (Y i (w n j t))) =
        Q t (WithLp.toLp 2 (fun j => u n j t)) j + f j t + g n j t)
    (hAt : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSt : ∀ t ∈ Ioo a b, ∀ i, ‖S' i t‖ ≤ J i)
    (hQ : ∀ t ∈ Ioo a b, ‖Q t‖ ≤ L)
    (hcoer : ∀ t ∈ Icc a b, ∀ x, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    (hu₀ : Tendsto (fun n => WithLp.toLp 2 (fun j => u n j s)) atTop (𝓝 u₀))
    (hg : ∀ n t, t ∈ Icc a b → (∑ j, ‖g n j t‖ ^ 2) ≤ d n)
    (hd : Tendsto d atTop (𝓝 0)) :
    ∃ U : ℝ → Words, TendstoUniformlyOn (fun n t => WithLp.toLp 2 (fun j => u n j t))
      U atTop (Icc a b) := by
  let z (n : ℕ) (t : ℝ) : Words := WithLp.toLp 2 (fun j => u n j t)
  let E := Real.exp (((K + (∑ i, J i) + 1 + 2 * L ^ 2) / c + 1) * (b - a))
  let B := max ‖A s‖ 4
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_left _ _)
  have hE : 0 < E := Real.exp_pos _
  refine exists_tendstoUniformlyOn_of_squared_stability z u₀ d
    (C := E / c * B) (mul_nonneg (div_nonneg hE.le hc.le) hB) hu₀ hd ?_
  intro n m t ht
  have hwd (x : ℝ) (hx : x ∈ Ioo a b) (j : ω) :
      ((w n j x - w m j x : D) : H) = u n j x - u m j x := by
    change (w n j x : H) - (w m j x : H) = _
    rw [hw n x hx, hw m x hx]
  have hdist (x : ℝ) : dist (z n x) (z m x) ^ 2 = ∑ j, ‖u n j x - u m j x‖ ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    simp only [z, dist_eq_norm]
  have hforce (x : ℝ) (hx : x ∈ Ioo a b) :
      (∑ j, ‖Q x (z n x - z m x) j‖ ^ 2) ≤ L ^ 2 * ∑ j, ‖u n j x - u m j x‖ ^ 2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) ((Q x).le_of_opNorm_le (hQ x hx) (z n x - z m x)) 2
    simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, z, PiLp.toLp_apply] using hh
  have hdef (x : ℝ) (hx : x ∈ Ioo a b) :
      (∑ j, ‖g n j x - g m j x‖ ^ 2) ≤ 2 * (d n + d m) := by
    calc
      _ ≤ ∑ j, (2 * ‖g n j x‖ ^ 2 + 2 * ‖g m j x‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
          (by nlinarith only [sq_nonneg (‖g n j x‖ - ‖g m j x‖)])
      _ = 2 * ((∑ j, ‖g n j x‖ ^ 2) + ∑ j, ‖g m j x‖ ^ 2) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (hg n x (Ioo_subset_Icc_self hx)) (hg m x (Ioo_subset_Icc_self hx))) zero_le_two
  have hd0 (l : ℕ) : 0 ≤ d l := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hg l s hs)
  have hdiff (x : ℝ) (hx : x ∈ Ioo a b) (j : ω) :
      A x (v n j x - v m j x) + (∑ i, S i x (Y i (w n j x - w m j x))) =
        Q x (z n x - z m x) j + (g n j x - g m j x) := by
    simp only [map_sub, Finset.sum_sub_distrib, PiLp.sub_apply]
    change _ = (Q x (WithLp.toLp 2 (fun j => u n j x))) j -
      (Q x (WithLp.toLp 2 (fun j => u m j x))) j + _
    rw [show A x (v n j x) - A x (v m j x) +
          ((∑ i, S i x (Y i (w n j x))) - ∑ i, S i x (Y i (w m j x))) =
        (A x (v n j x) + ∑ i, S i x (Y i (w n j x))) -
          (A x (v m j x) + ∑ i, S i x (Y i (w m j x))) by abel, heq n x hx j, heq m x hx j]
    abel
  have hh := symmetric_word_stability_on_Icc (Y := Y) (J := J) (L := L)
    (A' := A') (S := S) (S' := S')
    (u := fun j x => u n j x - u m j x) (v := fun j x => v n j x - v m j x)
    (w := fun j x => w n j x - w m j x) (g := fun j x => g n j x - g m j x)
    (f := fun j x => Q x (z n x - z m x) j) hc hK hJ
    (mul_nonneg zero_le_two (add_nonneg (hd0 n) (hd0 m))) hAc
    (fun j => (huc n j).sub (huc m j)) hA (fun x hx j => (hu n x hx j).sub (hu m x hx j))
    hmass hsym hwd (fun x hx i j => hflux x hx i _) hskew
    (fun x hx i j => by rw [hprod x hx i, hwd x hx j]) hdiff
    hAt hSt hforce hdef hcoer hs ht
  rw [← hdist t, ← hdist s] at hh
  have hterm : ‖A s‖ * dist (z n s) (z m s) ^ 2 + 2 * (2 * (d n + d m)) ≤
      B * (dist (z n s) (z m s) ^ 2 + d n + d m) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_left ‖A s‖ 4) (sq_nonneg (dist (z n s) (z m s)))
    have h₂ := mul_le_mul_of_nonneg_right (le_max_right ‖A s‖ 4) (add_nonneg (hd0 n) (hd0 m))
    dsimp only [B]
    linarith only [h₁, h₂]
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ E * (‖A s‖ * dist (z n s) (z m s) ^ 2 + 2 * (2 * (d n + d m))) := hh
    _ ≤ E * (B * (dist (z n s) (z m s) ^ 2 + d n + d m)) :=
      mul_le_mul_of_nonneg_left hterm hE.le
    _ = _ := by
      have hcancel : c * (E / c) = E := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
      calc
        E * (B * (dist (z n s) (z m s) ^ 2 + d n + d m)) =
            (c * (E / c)) * (B * (dist (z n s) (z m s) ^ 2 + d n + d m)) := by rw [hcancel]
        _ = _ := by ring

end CommutedLimit

section ShiftedTrace

local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- Change from the transition normalization to the outgoing normalization.
Coordinate one is the shifted velocity. The other coordinates are the potential
and the four weighted gradients. -/
noncomputable def shiftedOuterTraceMap (ε : ℝ) : SectionL2 →L[ℝ] SectionL2 :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure)
  (e.symm : (Fin 6 → Lp ℝ 2 outerTransverseMeasure) →L[ℝ] SectionL2).comp
    (ContinuousLinearMap.pi fun i =>
      (if i = 1 then -(ε ^ 2) else -(ε ^ 3)) • PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure) i)

/-- The change of normalization acts diagonally on the six fields. -/
theorem shiftedOuterTraceMap_apply (ε : ℝ) (x : SectionL2) (i : Fin 6) :
    shiftedOuterTraceMap ε x i = (if i = 1 then -(ε ^ 2) else -(ε ^ 3)) • x i := by
  rfl

/-- Normalization changes preserve the concrete acoustic trial spaces. -/
theorem shiftedOuterTraceMap_mem_trial {N : ℕ} {x : SectionL2}
    (hx : x ∈ shiftedAcousticTrial N) (ε : ℝ) :
    shiftedOuterTraceMap ε x ∈ shiftedAcousticTrial N := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨fun i => (if i = 1 then -(ε ^ 2) else -(ε ^ 3)) • q i, ?_⟩
  apply PiLp.ext
  intro i
  rw [shiftedOuterTraceMap_apply]
  rfl

/-- The rescaled right trace of the transition limit equals the left trace of
the outgoing limit at the same physical section. The outgoing finite paths may
be initialized by projecting the rescaled transition trace. -/
theorem shifted_outer_limits_match_at_section {ε R₀ a b : ℝ}
    {u v : (N : ℕ) → ℝ → shiftedAcousticTrial N} {U V : ℝ → SectionL2}
    (ha : a ≤ R₀) (hb : ε ^ 2 * R₀ ≤ b)
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a R₀))
    (hv : TendstoUniformlyOn (fun n t => (v n t : SectionL2)) V atTop (Icc (ε ^ 2 * R₀) b))
    (htrace : ∀ n, v n (ε ^ 2 * R₀) = (shiftedAcousticTrial n).orthogonalProjectionOnto
      (shiftedOuterTraceMap ε (u n R₀))) :
    V (ε ^ 2 * R₀) = shiftedOuterTraceMap ε (U R₀) := by
  have hlim := (shiftedOuterTraceMap ε).continuous.continuousAt.tendsto.comp
    (hu.tendsto_at ⟨ha, le_rfl⟩)
  refine tendsto_nhds_unique (hv.tendsto_at ⟨le_rfl, hb⟩) (hlim.congr fun n => ?_)
  have hm := shiftedOuterTraceMap_mem_trial (u n R₀).property ε
  change shiftedOuterTraceMap ε (u n R₀) = (v n (ε ^ 2 * R₀) : SectionL2)
  rw [htrace n, ← Submodule.starProjection_apply]
  exact (Submodule.starProjection_eq_self_iff.mpr hm).symm

end ShiftedTrace

end NLW
