module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compactness of time-dependent weighted Fourier coefficients

Finite time and value nets give compactness for each coefficient curve. A countable
product yields one subsequence for all modes, and the stronger squared norm controls
the tails in the weaker squared norm.
-/

public section

namespace NLW

open Filter Set
open scoped BigOperators Topology BoundedContinuousFunction ENNReal

private theorem isCompact_closure_range_coefficient {T E : Type*} [MetricSpace T]
    [CompactSpace T] [MetricSpace E] [ProperSpace E] (g : ℕ → T →ᵇ E)
    {K : Set E} (hK : IsCompact K) (hmem : ∀ n t, g n t ∈ K)
    (he : UniformEquicontinuous fun n t => g n t) :
    IsCompact (closure (range g)) := by
  classical
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp he (ε / 8) (by positivity)
  obtain ⟨S, _, hS, hcover⟩ := (isCompact_univ (X := T)).finite_cover_balls hδ
  obtain ⟨V, _, hV, hvalues⟩ := hK.finite_cover_balls (show 0 < ε / 8 by positivity)
  let := hS.fintype
  let := hV.fintype
  have hcode (f : range g) (s : S) : ∃ v : V, dist (f.val s) v < ε / 8 := by
    have hf : f.val s ∈ K := by
      obtain ⟨n, hn⟩ := f.property
      rw [← hn]
      exact hmem n s
    obtain ⟨v, hv, hd⟩ := mem_iUnion₂.mp (hvalues hf)
    exact ⟨⟨v, hv⟩, hd⟩
  choose code hcode using hcode
  refine ⟨S → V, inferInstance, code, ?_⟩
  rintro ⟨f, n, rfl⟩ ⟨f', n', rfl⟩ heq
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le
    (show 0 ≤ ε / 2 by positivity)).mpr fun t => ?_) (by linarith)
  obtain ⟨s, hs, ht⟩ := mem_iUnion₂.mp (hcover (mem_univ t))
  have ht' : dist t s < δ := ht
  let x : S := ⟨s, hs⟩
  have hc := congrFun heq x
  have h₁ := hmod t s ht' n
  have h₂ := hmod t s ht' n'
  have h₃ := hcode ⟨g n, mem_range_self n⟩ x
  have h₄ := hcode ⟨g n', mem_range_self n'⟩ x
  change code ⟨g n, mem_range_self n⟩ x = code ⟨g n', mem_range_self n'⟩ x at hc
  rw [← hc] at h₄
  have hcenter := dist_triangle_right (g n s) (g n' s) (↑(code ⟨g n, mem_range_self n⟩ x))
  calc
    dist (g n t) (g n' t) ≤
        dist (g n t) (g n s) + dist (g n' t) (g n' s) + dist (g n s) (g n' s) :=
      dist_triangle4_right _ _ _ _
    _ ≤ ε / 2 := by
      change dist (g n' s) (↑(code ⟨g n, mem_range_self n⟩ x)) < ε / 8 at h₄
      change dist (g n s) (↑(code ⟨g n, mem_range_self n⟩ x)) < ε / 8 at h₃
      linarith only [h₁, h₂, h₃, h₄, hcenter]

/-- One subsequence converges uniformly in time in each of countably many modes.
Each mode has its own uniform modulus of continuity and its own bound. -/
theorem exists_subseq_tendstoUniformly_coefficients {ι T E : Type*} [Countable ι]
    [MetricSpace T] [CompactSpace T] [NormedAddCommGroup E] [ProperSpace E]
    (u : ℕ → T → ι → E) (B : ι → ℝ)
    (hb : ∀ n t k, ‖u n t k‖ ≤ B k)
    (he : ∀ k, UniformEquicontinuous (fun n t => u n t k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : T → ι → E,
      (∀ k, Continuous (fun t => v t k)) ∧
      ∀ k, TendstoUniformly (fun n t => u (φ n) t k) (fun t => v t k) atTop := by
  let g (k : ι) (n : ℕ) : T →ᵇ E :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t => u n t k, (he k).uniformContinuous n |>.continuous⟩
  have hcompact (k : ι) : IsCompact (closure (range (g k))) :=
    isCompact_closure_range_coefficient (g k) (isCompact_closedBall 0 (B k))
      (fun n t => by rw [Metric.mem_closedBall, dist_zero_right]; exact hb n t k) (he k)
  let (k : ι) : CompactSpace (closure (range (g k))) :=
    isCompact_iff_compactSpace.mp (hcompact k)
  let seq (n : ℕ) (k : ι) : closure (range (g k)) :=
    ⟨g k n, subset_closure (mem_range_self n)⟩
  obtain ⟨f, φ, hφ, hconv⟩ := CompactSpace.tendsto_subseq seq
  refine ⟨φ, hφ, fun t k => (f k).val t, fun k => (f k).val.continuous, fun k => ?_⟩
  have hk := (tendsto_pi_nhds.mp hconv) k
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (continuous_subtypeVal.continuousAt.tendsto.comp hk)

private theorem weighted_dist_sq_le (w : ℝ) (hw : 0 ≤ w) {E : Type*}
    [NormedAddCommGroup E] (x y : E) :
    w * dist x y ^ 2 ≤ 2 * (w * ‖x‖ ^ 2 + w * ‖y‖ ^ 2) := by
  have h := norm_sub_le x y
  rw [dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left _ hw).trans_eq
      (show w * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) =
        2 * (w * ‖x‖ ^ 2 + w * ‖y‖ ^ 2) by ring)
  calc
    ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)]

private theorem sum_weighted_dist_sq_le {ι E : Type*} [NormedAddCommGroup E]
    [DecidableEq ι] {w gap : ι → ℝ} {x y : ι → E} {C R : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hgap : ∀ k, 0 ≤ gap k)
    (hx : ∀ S : Finset ι, ∑ k ∈ S, (gap k * w k) * ‖x k‖ ^ 2 ≤ C)
    (hy : ∀ S : Finset ι, ∑ k ∈ S, (gap k * w k) * ‖y k‖ ^ 2 ≤ C)
    (hR : 0 < R) (L S : Finset ι) (hL : ∀ k, k ∉ L → R ≤ gap k) :
    ∑ k ∈ S, w k * dist (x k) (y k) ^ 2 ≤
      (∑ k ∈ L, w k * dist (x k) (y k) ^ 2) + (2 / R) * (C + C) := by
  have htail : ∑ k ∈ S \ L, w k * dist (x k) (y k) ^ 2 ≤ (2 / R) * (C + C) := by
    calc
      ∑ k ∈ S \ L, w k * dist (x k) (y k) ^ 2 ≤ ∑ k ∈ S \ L,
          (2 / R) * ((gap k * w k) * ‖x k‖ ^ 2 +
            (gap k * w k) * ‖y k‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkgap := hL k (Finset.mem_sdiff.mp hk).2
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]
        calc
          (w k * dist (x k) (y k) ^ 2) * R ≤ (w k * dist (x k) (y k) ^ 2) * gap k :=
            mul_le_mul_of_nonneg_left hkgap (mul_nonneg (hw k) (sq_nonneg _))
          _ = (gap k * w k) * dist (x k) (y k) ^ 2 := by ring
          _ ≤ _ := weighted_dist_sq_le _ (mul_nonneg (hgap k) (hw k)) _ _
      _ ≤ (2 / R) * (C + C) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (hx _) (hy _)) (by positivity)
  calc
    ∑ k ∈ S, w k * dist (x k) (y k) ^ 2 =
        (∑ k ∈ S \ L, w k * dist (x k) (y k) ^ 2) +
          ∑ k ∈ S ∩ L, w k * dist (x k) (y k) ^ 2 :=
      (Finset.sum_sdiff (Finset.inter_subset_left (s₂ := L))).symm.trans
        (by rw [Finset.sdiff_inter_self_left])
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun k _ _ => mul_nonneg (hw k) (sq_nonneg _))) htail

private theorem cutoff_gap {ι : Type*} {gap : ι → ℝ} {R : ℝ} (h : {k | gap k ≤ R}.Finite)
    (k : ι) (hk : k ∉ h.toFinset) : R ≤ gap k :=
  le_of_lt (lt_of_not_ge fun hk' => hk (h.mem_toFinset.mpr hk'))

private theorem exists_tail_cutoff {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (2 / R) * (C + C) ≤ ε / 2 := by
  let R := 1 + 8 * C / ε
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hR]
  have hR' : R * ε = ε + 8 * C := by dsimp [R]; field_simp
  linarith only [hR', hε, show ε / 2 * R = R * ε / 2 by ring]

/-- Compactness with a proper weight gap. The high-order input and inherited estimates
are expressed on arbitrary finite truncations. The weak convergence is uniform in time
and is expressed by a summable series of squared coefficient distances. -/
theorem exists_subseq_weighted_sq_tendstoUniformly {ι T E : Type*} [Countable ι]
    [MetricSpace T] [CompactSpace T] [NormedAddCommGroup E] [ProperSpace E]
    (u : ℕ → T → ι → E) (w gap : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k, 0 < w k) (hgap : ∀ k, 0 < gap k)
    (hproper : ∀ R : ℝ, {k | gap k ≤ R}.Finite)
    (hb : ∀ n t (S : Finset ι), ∑ k ∈ S, (gap k * w k) * ‖u n t k‖ ^ 2 ≤ C)
    (he : ∀ k, UniformEquicontinuous (fun n t => u n t k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : T → ι → E,
      (∀ k, Continuous (fun t => v t k)) ∧
      (∀ t, Summable (fun k => (gap k * w k) * ‖v t k‖ ^ 2) ∧
        (∑' k, (gap k * w k) * ‖v t k‖ ^ 2) ≤ C) ∧
      (∀ n t, Summable (fun k => w k * dist (u (φ n) t k) (v t k) ^ 2)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t,
        (∑' k, w k * dist (u (φ n) t k) (v t k) ^ 2) < ε := by
  classical
  have hweight (k : ι) : 0 < gap k * w k := mul_pos (hgap k) (hw k)
  have hcoordBound (n : ℕ) (t : T) (k : ι) :
      ‖u n t k‖ ≤ Real.sqrt (C / (gap k * w k)) := by
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hC (hweight k).le)).mpr
    apply (le_div_iff₀ (hweight k)).mpr
    simpa only [Finset.sum_singleton, mul_comm (gap k * w k)] using hb n t {k}
  obtain ⟨φ, hφ, v, hcont, hmode⟩ :=
    exists_subseq_tendstoUniformly_coefficients u _ hcoordBound he
  have hv (t : T) (S : Finset ι) : ∑ k ∈ S, (gap k * w k) * ‖v t k‖ ^ 2 ≤ C := by
    apply le_of_tendsto (x := atTop) (f := fun n => ∑ k ∈ S, (gap k * w k) * ‖u (φ n) t k‖ ^ 2)
      _ (Eventually.of_forall fun n => hb (φ n) t S)
    apply tendsto_finsetSum
    intro k _
    exact tendsto_const_nhds.mul (((hmode k).tendsto_at t).norm.pow 2)
  have hpos (t : T) (k : ι) : 0 ≤ (gap k * w k) * ‖v t k‖ ^ 2 :=
    mul_nonneg (hweight k).le (sq_nonneg _)
  let d (n : ℕ) (t : T) (k : ι) := w k * dist (u (φ n) t k) (v t k) ^ 2
  have hd (n : ℕ) (t : T) : 0 ≤ d n t :=
    fun k => mul_nonneg (hw k).le (sq_nonneg _)
  have hsplit (n : ℕ) (t : T) (R : ℝ) (hR : 0 < R) (L S : Finset ι)
      (hL : ∀ k, k ∉ L → R ≤ gap k) :
      ∑ k ∈ S, d n t k ≤ (∑ k ∈ L, d n t k) + (2 / R) * (C + C) :=
    sum_weighted_dist_sq_le (fun k => (hw k).le) (fun k => (hgap k).le)
      (hb (φ n) t) (hv t) hR L S hL
  refine ⟨φ, hφ, v, hcont, fun t =>
    ⟨summable_of_sum_le (hpos t) (hv t), Real.tsum_le_of_sum_le (hpos t) (hv t)⟩, ?_, ?_⟩
  · intro n t
    exact summable_of_sum_le (hd n t) fun S =>
      hsplit n t 1 zero_lt_one _ S (cutoff_gap (hproper 1))
  · intro ε hε
    obtain ⟨R, hR, htail⟩ := exists_tail_cutoff hC hε
    let L := (hproper R).toFinset
    let a : ℝ := ε / (4 * (L.card + 1))
    have ha : 0 < a := by dsimp [a]; positivity
    have hsmall (k : ι) : ∀ᶠ n in atTop, ∀ t, d n t k ≤ a := by
      have ha' : 0 < Real.sqrt (a / w k) := Real.sqrt_pos.2 (div_pos ha (hw k))
      filter_upwards [Metric.tendstoUniformly_iff.mp (hmode k) _ ha'] with n hn t
      have ht := hn t
      rw [dist_comm] at ht
      have hsq := (Real.le_sqrt dist_nonneg (div_nonneg ha.le (hw k).le)).mp ht.le
      simpa only [d, mul_comm (w k)] using (le_div_iff₀ (hw k)).mp hsq
    filter_upwards [L.eventually_all.mpr fun k _ => hsmall k] with n hn t
    have hlow : ∑ k ∈ L, d n t k ≤ ε / 4 := by
      calc
        ∑ k ∈ L, d n t k ≤ ∑ _k ∈ L, a := Finset.sum_le_sum fun k hk => hn k hk t
        _ = (L.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ε / 4 := by
          dsimp [a]
          rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * ((L.card : ℝ) + 1))]
          linarith only [hε, show ε / 4 * (4 * ((L.card : ℝ) + 1)) =
            (L.card : ℝ) * ε + ε by ring]
    apply lt_of_le_of_lt (Real.tsum_le_of_sum_le (hd n t) fun S => hsplit n t R hR L S (cutoff_gap (hproper R)))
    linarith only [hlow, htail, hε]

section WeightedLp

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_sqrt_smul_sq {w : ℝ} (hw : 0 ≤ w) (x : E) :
    ‖Real.sqrt w • x‖ ^ (2 : ℝ) = w * ‖x‖ ^ 2 := by
  rw [Real.rpow_two, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hw]

/-- A coefficient vector with finite squared weighted norm, realized in Mathlib's
`lp` by multiplying each coefficient by the square root of its weight. -/
@[expose] noncomputable def weightedL2 (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (x : ι → E)
    (hx : Summable (fun k => w k * ‖x k‖ ^ 2)) : lp (fun _ : ι => E) 2 :=
  ⟨fun k => Real.sqrt (w k) • x k,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, norm_sqrt_smul_sq (hw _)] using hx)⟩

/-- The (k)-th component of the weighted realization. -/
@[simp] theorem weightedL2_apply (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (x : ι → E)
    (hx : Summable (fun k => w k * ‖x k‖ ^ 2)) (k : ι) :
    weightedL2 w hw x hx k = Real.sqrt (w k) • x k := rfl

/-- The squared `lp` distance is exactly the weighted sum of squared distances. -/
theorem weightedL2_dist_sq (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (x y : ι → E)
    (hx : Summable (fun k => w k * ‖x k‖ ^ 2))
    (hy : Summable (fun k => w k * ‖y k‖ ^ 2)) :
    dist (weightedL2 w hw x hx) (weightedL2 w hw y hy) ^ 2 =
      ∑' k, w k * dist (x k) (y k) ^ 2 := by
  rw [dist_eq_norm]
  calc
    ‖weightedL2 w hw x hx - weightedL2 w hw y hy‖ ^ 2 =
        ∑' k, ‖(weightedL2 w hw x hx - weightedL2 w hw y hy) k‖ ^ (2 : ℝ) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.norm_rpow_eq_tsum (p := 2) (by simp)
          (weightedL2 w hw x hx - weightedL2 w hw y hy)
    _ = _ := by
      simp only [FunLike.coe_sub, Pi.sub_apply, weightedL2_apply, ← smul_sub,
        norm_sqrt_smul_sq (hw _), dist_eq_norm]

omit [NormedSpace ℝ E] in
private theorem summable_weighted_sq_of_sum_le {w gap : ι → ℝ} {x : ι → E} {C : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hgap : ∀ k, 0 ≤ gap k) (hC : 0 ≤ C)
    (hproper : {k | gap k ≤ 1}.Finite)
    (hx : ∀ S : Finset ι, ∑ k ∈ S, (gap k * w k) * ‖x k‖ ^ 2 ≤ C) :
    Summable (fun k => w k * ‖x k‖ ^ 2) := by
  classical
  have hzero (S : Finset ι) : ∑ k ∈ S, (gap k * w k) * ‖(0 : E)‖ ^ 2 ≤ C := by
    simpa using hC
  refine summable_of_sum_le (fun k => mul_nonneg (hw k) (sq_nonneg _))
    (c := (∑ k ∈ hproper.toFinset, w k * ‖x k‖ ^ 2) + (2 / 1) * (C + C)) fun S => ?_
  simpa only [dist_zero_right] using sum_weighted_dist_sq_le
    (y := fun _ => (0 : E)) hw hgap hx hzero zero_lt_one hproper.toFinset S (cutoff_gap hproper)

private theorem continuous_weightedL2 {T : Type*} [TopologicalSpace T]
    {w gap : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k, 0 ≤ w k) (hgap : ∀ k, 0 ≤ gap k)
    (hproper : ∀ R : ℝ, {k | gap k ≤ R}.Finite) (f : T → ι → E)
    (hcoef : ∀ k, Continuous (fun t => f t k))
    (hb : ∀ t (S : Finset ι), ∑ k ∈ S, (gap k * w k) * ‖f t k‖ ^ 2 ≤ C)
    (hf : ∀ t, Summable (fun k => w k * ‖f t k‖ ^ 2)) :
    Continuous (fun t => weightedL2 w hw (f t) (hf t)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR, htail⟩ := exists_tail_cutoff hC (sq_pos_of_pos hε)
  let L := (hproper R).toFinset
  let F (s : T) := ∑ k ∈ L, w k * dist (f s k) (f t k) ^ 2
  have hF : Continuous F :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (((hcoef k).dist continuous_const).pow 2)
  have hzero : F t = 0 := by simp [F]
  have hlow : ∀ᶠ s in 𝓝 t, F s < ε ^ 2 / 2 := by
    have ht : Tendsto F (𝓝 t) (𝓝 0) := hzero ▸ hF.continuousAt
    exact ht.eventually_lt_const (by positivity)
  filter_upwards [hlow] with s hs
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [weightedL2_dist_sq]
  have h := Real.tsum_le_of_sum_le (fun k => mul_nonneg (hw k) (sq_nonneg _))
    (fun S => sum_weighted_dist_sq_le hw hgap (hb t) (hb s) hR L S (cutoff_gap (hproper R)))
  have hsym (k : ι) : dist (f t k) (f s k) = dist (f s k) (f t k) := dist_comm _ _
  simp_rw [hsym] at h
  exact (show _ ≤ F s + (2 / R) * (C + C) from h).trans_lt (by linarith only [hs, htail])

/-- Uniform convergence in the weighted `lp` norm on a compact time domain, with
continuous curves in that norm and the original stronger estimate at every time. -/
theorem exists_subseq_weightedL2_tendstoUniformly {T : Type*} [MetricSpace T]
    [CompactSpace T] [Countable ι] [ProperSpace E] (u : ℕ → T → ι → E) (w gap : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ k, 0 < w k) (hgap : ∀ k, 0 < gap k)
    (hproper : ∀ R : ℝ, {k | gap k ≤ R}.Finite)
    (hb : ∀ n t (S : Finset ι), ∑ k ∈ S, (gap k * w k) * ‖u n t k‖ ^ 2 ≤ C)
    (he : ∀ k, UniformEquicontinuous (fun n t => u n t k)) :
    ∃ (φ : ℕ → ℕ) (v : T → ι → E) (U : ℕ → T → lp (fun _ : ι => E) 2)
      (V : T → lp (fun _ : ι => E) 2),
      StrictMono φ ∧ (∀ n, Continuous (U n)) ∧ Continuous V ∧
      (∀ n t k, U n t k = Real.sqrt (w k) • u n t k) ∧
      (∀ t k, V t k = Real.sqrt (w k) • v t k) ∧
      (∀ t, Summable (fun k => (gap k * w k) * ‖v t k‖ ^ 2) ∧
        (∑' k, (gap k * w k) * ‖v t k‖ ^ 2) ≤ C) ∧
      TendstoUniformly (fun n => U (φ n)) V atTop := by
  obtain ⟨φ, hφ, v, hvcont, hv, _, hconv⟩ :=
    exists_subseq_weighted_sq_tendstoUniformly u w gap hC hw hgap hproper hb he
  have hw' (k : ι) := (hw k).le
  have hgap' (k : ι) := (hgap k).le
  have hv' (t : T) (S : Finset ι) : ∑ k ∈ S, (gap k * w k) * ‖v t k‖ ^ 2 ≤ C :=
    ((hv t).1.sum_le_tsum S (fun k _ => mul_nonneg (mul_nonneg (hgap' k) (hw' k))
      (sq_nonneg _))).trans (hv t).2
  have huL2 (n : ℕ) (t : T) : Summable (fun k => w k * ‖u n t k‖ ^ 2) :=
    summable_weighted_sq_of_sum_le hw' hgap' hC (hproper 1) (hb n t)
  have hvL2 (t : T) : Summable (fun k => w k * ‖v t k‖ ^ 2) :=
    summable_weighted_sq_of_sum_le hw' hgap' hC (hproper 1) (hv' t)
  let U (n : ℕ) (t : T) := weightedL2 w hw' (u n t) (huL2 n t)
  let V (t : T) := weightedL2 w hw' (v t) (hvL2 t)
  have hU (n : ℕ) : Continuous (U n) :=
    continuous_weightedL2 hC hw' hgap' hproper _ (fun k => ((he k).uniformContinuous n).continuous)
      (hb n) (huL2 n)
  have hV : Continuous V := continuous_weightedL2 hC hw' hgap' hproper _ hvcont hv' hvL2
  refine ⟨φ, v, U, V, hφ, hU, hV, fun n t k => weightedL2_apply _ _ _ _ _,
    fun t k => weightedL2_apply _ _ _ _ _, hv, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hconv (ε ^ 2) (sq_pos_of_pos hε)] with n hn t
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [weightedL2_dist_sq]
  exact hn t

end WeightedLp

/-- Bounded coefficient derivatives on a closed interval give a common modulus of
continuity for each mode. The derivative and its bound may vary with the mode. -/
theorem uniformEquicontinuous_coefficients_of_hasDerivWithinAt {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (u du : ℕ → ℝ → ι → E) (D : ι → ℝ)
    (hderiv : ∀ n k t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => u n s k) (du n t k) (Icc a b) t)
    (hbound : ∀ n k t, t ∈ Icc a b → ‖du n t k‖ ≤ D k) (k : ι) :
    UniformEquicontinuous (fun (n : ℕ) (t : Icc a b) => u n t k) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  let L := max (D k) 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨ε / L, div_pos hε hL, fun t s hts n => ?_⟩
  have hc : Convex ℝ (Icc a b) := convex_Icc a b
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (hderiv n k) (fun r hr => (hbound n k r hr).trans (le_max_left (D k) 1))
    hc s.property t.property
  calc
    dist (u n t k) (u n s k) ≤ L * dist t s := by
      simpa only [dist_eq_norm, Subtype.dist_eq] using h
    _ < ε := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp hts

/-- A bounded sequence of Fourier coefficient curves on a closed time interval
has a subsequence converging uniformly in `ℓ²_{m-1}`, with a continuous limit in that
space and the original `ℓ²_m` bound at every time. Here `weight` is the base for the
squared Sobolev norms, such as `1 + |k|²`. Coefficients can be scalar or vector-valued
in any finite-dimensional real normed space. -/
theorem exists_subseq_sobolev_tendstoUniformlyOn_Icc {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ}
    (u du : ℕ → ℝ → ι → E) (weight D : ι → ℝ) (m : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ k, 0 < weight k) (hproper : ∀ R : ℝ, {k | weight k ≤ R}.Finite)
    (hb : ∀ n t, t ∈ Icc a b → Summable (fun k => weight k ^ m * ‖u n t k‖ ^ 2) ∧
      (∑' k, weight k ^ m * ‖u n t k‖ ^ 2) ≤ C)
    (hderiv : ∀ n k t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => u n s k) (du n t k) (Icc a b) t)
    (hbound : ∀ n k t, t ∈ Icc a b → ‖du n t k‖ ≤ D k) :
    ∃ (φ : ℕ → ℕ) (v : Icc a b → ι → E) (U : ℕ → Icc a b → lp (fun _ : ι => E) 2)
      (V : Icc a b → lp (fun _ : ι => E) 2),
      StrictMono φ ∧ (∀ n, Continuous (U n)) ∧ Continuous V ∧
      (∀ n t k, U n t k = Real.sqrt (weight k ^ (m - 1)) • u n t k) ∧
      (∀ t k, V t k = Real.sqrt (weight k ^ (m - 1)) • v t k) ∧
      (∀ t, Summable (fun k => weight k ^ m * ‖v t k‖ ^ 2) ∧
        (∑' k, weight k ^ m * ‖v t k‖ ^ 2) ≤ C) ∧
      TendstoUniformly (fun n => U (φ n)) V atTop := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hpow (k : ι) : weight k * weight k ^ (m - 1) = weight k ^ m := by
    conv_lhs => lhs; rw [← Real.rpow_one (weight k)]
    rw [← Real.rpow_add (hweight k), show (1 : ℝ) + (m - 1) = m by ring]
  have hb' (n : ℕ) (t : Icc a b) (S : Finset ι) :
      ∑ k ∈ S, (weight k * weight k ^ (m - 1)) * ‖u n t k‖ ^ 2 ≤ C := by
    simp_rw [hpow]
    exact ((hb n t t.property).1.sum_le_tsum S (fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hweight k).le _) (sq_nonneg _))).trans
      (hb n t t.property).2
  simpa only [hpow] using
    exists_subseq_weightedL2_tendstoUniformly (fun n (t : Icc a b) k => u n t k)
      (fun k => weight k ^ (m - 1)) weight hC (fun k => Real.rpow_pos_of_pos (hweight k) _)
      hweight hproper hb'
      (uniformEquicontinuous_coefficients_of_hasDerivWithinAt u du D hderiv hbound)

end NLW
