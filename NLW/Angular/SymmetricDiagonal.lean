module

public import NLW.Angular.SymmetricCompact
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Simultaneous Sobolev compactness on a time interval

Apply coefficient compactness to the countable family of chart-mode pairs. At each
Sobolev order, compactness of further subsequences and pointwise uniqueness identify
the weighted limit with the already extracted coefficient family.
-/

public section

namespace NLW

open Filter Set
open scoped BigOperators Topology BoundedContinuousFunction ENNReal

/-- A coefficientwise uniform limit of a sequence with the stronger weighted bound
is also its uniform weighted `lp` limit. The stronger bound passes to the limit. -/
theorem weightedL2_tendstoUniformly_of_coefficients {ι T E : Type*} [Countable ι]
    [MetricSpace T] [CompactSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (u : ℕ → T → ι → E) (v : T → ι → E) (w gap : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ k, 0 < w k) (hgap : ∀ k, 0 < gap k)
    (hproper : ∀ R : ℝ, {k | gap k ≤ R}.Finite)
    (hb : ∀ n t (S : Finset ι), ∑ k ∈ S, (gap k * w k) * ‖u n t k‖ ^ 2 ≤ C)
    (he : ∀ k, UniformEquicontinuous (fun n t => u n t k))
    (hmode : ∀ k, TendstoUniformly (fun n t => u n t k) (fun t => v t k) atTop) :
    ∃ (U : ℕ → T → lp (fun _ : ι => E) 2) (V : T → lp (fun _ : ι => E) 2),
      (∀ n, Continuous (U n)) ∧ Continuous V ∧
      (∀ n t k, U n t k = Real.sqrt (w k) • u n t k) ∧
      (∀ t k, V t k = Real.sqrt (w k) • v t k) ∧
      (∀ t, Summable (fun k => (gap k * w k) * ‖v t k‖ ^ 2) ∧
        (∑' k, (gap k * w k) * ‖v t k‖ ^ 2) ≤ C) ∧
      TendstoUniformly U V atTop := by
  let L := lp (fun _ : ι => E) 2
  have identify (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
      (A : ℕ → T → L) (B : T → L)
      (hA : ∀ n t k, A n t k = Real.sqrt (w k) • u (σ n) t k)
      (hAB : TendstoUniformly A B atTop) (t : T) (k : ι) :
      B t k = Real.sqrt (w k) • v t k := by
    have h₁ : Tendsto (fun n => A n t k) atTop (𝓝 (B t k)) :=
      (lp.lipschitzWith_one_eval 2 k).continuous.continuousAt.tendsto.comp (hAB.tendsto_at t)
    have h₂ := (tendsto_const_nhds (x := Real.sqrt (w k))).smul
      (((hmode k).tendsto_at t).comp hσ)
    simp_rw [hA] at h₁
    exact tendsto_nhds_unique h₁ h₂
  obtain ⟨φ, v', U, V, hφ, hU, hV, hUcoef, hVcoef, hv', hconv⟩ :=
    exists_subseq_weightedL2_tendstoUniformly u w gap hC hw hgap hproper hb he
  have hVv (t : T) (k : ι) : V t k = Real.sqrt (w k) • v t k :=
    identify φ hφ.tendsto_atTop (fun n => U (φ n)) V (fun n => hUcoef (φ n)) hconv t k
  have hv_eq : v' = v := by
    funext t k
    apply smul_right_injective E (Real.sqrt_pos.2 (hw k)).ne'
    exact (hVcoef t k).symm.trans (hVv t k)
  refine ⟨U, V, hU, hV, hUcoef, hVv, hv_eq ▸ hv', ?_⟩
  let F (n : ℕ) : T →ᵇ L := BoundedContinuousFunction.mkOfCompact ⟨U n, hU n⟩
  let G : T →ᵇ L := BoundedContinuousFunction.mkOfCompact ⟨V, hV⟩
  change TendstoUniformly (fun n => F n) G atTop
  apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
  apply Filter.tendsto_of_subseq_tendsto
  intro σ hσ
  have heσ (k : ι) : UniformEquicontinuous (fun n t => u (σ n) t k) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp (he k) ε hε
    exact ⟨δ, hδ, fun t s hts n => hmod t s hts (σ n)⟩
  obtain ⟨ψ, _, A, B, hψ, _, _, hA, _, _, hAB⟩ :=
    exists_subseq_weightedL2_tendstoUniformly (fun n => u (σ n)) w gap
      hC hw hgap hproper (fun n => hb (σ n)) heσ
  have hAeq (n : ℕ) (t : T) : A n t = U (σ n) t :=
    lp.ext (funext fun k => (hA n t k).trans (hUcoef (σ n) t k).symm)
  have hBeq (t : T) : B t = V t :=
    lp.ext (funext fun k =>
      (identify (σ ∘ ψ) (hσ.comp hψ.tendsto_atTop) (fun n => A (ψ n)) B
        (fun n => hA (ψ n)) hAB t k).trans (hVv t k).symm)
  refine ⟨ψ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr ?_⟩
  change TendstoUniformly (fun n => U (σ (ψ n))) V atTop
  simpa only [fun n => funext (hAeq n), funext hBeq] using hAB

/-- On one closed interval, a single subsequence converges in every chart and at
every Sobolev order `order m - 1`. The charts and each chart's modes are countable.
The order family can be arbitrary, including all integer or all real orders.
Each chart has its own positive proper weight, derivative bounds, and stronger
weighted bounds. The weighted limits realize the same coefficient family, which
retains each stronger bound. -/
theorem exists_subseq_sobolev_tendstoUniformlyOn_Icc_all
    {J M E : Type*} {ι : J → Type*} [Countable J] [∀ j, Countable (ι j)] [Nonempty M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ}
    (u du : (j : J) → ℕ → ℝ → ι j → E) (weight D : (j : J) → ι j → ℝ)
    (order : M → ℝ) (C : J → M → ℝ) (hC : ∀ j m, 0 ≤ C j m)
    (hweight : ∀ j k, 0 < weight j k)
    (hproper : ∀ j (R : ℝ), {k | weight j k ≤ R}.Finite)
    (hb : ∀ j m n t, t ∈ Icc a b →
      Summable (fun k => weight j k ^ order m * ‖u j n t k‖ ^ 2) ∧
        (∑' k, weight j k ^ order m * ‖u j n t k‖ ^ 2) ≤ C j m)
    (hderiv : ∀ j n k t, t ∈ Icc a b →
      HasDerivWithinAt (fun s => u j n s k) (du j n t k) (Icc a b) t)
    (hbound : ∀ j n k t, t ∈ Icc a b → ‖du j n t k‖ ≤ D j k) :
    ∃ (φ : ℕ → ℕ) (v : (j : J) → Icc a b → ι j → E),
      StrictMono φ ∧
      (∀ j k, Continuous (fun t => v j t k)) ∧
      (∀ j k, TendstoUniformly (fun n (t : Icc a b) => u j (φ n) t k)
        (fun t => v j t k) atTop) ∧
      ∀ j m, ∃ (U : ℕ → Icc a b → lp (fun _ : ι j => E) 2)
          (V : Icc a b → lp (fun _ : ι j => E) 2),
        (∀ n, Continuous (U n)) ∧ Continuous V ∧
        (∀ n t k, U n t k = Real.sqrt (weight j k ^ (order m - 1)) • u j (φ n) t k) ∧
        (∀ t k, V t k = Real.sqrt (weight j k ^ (order m - 1)) • v j t k) ∧
        (∀ t, Summable (fun k => weight j k ^ order m * ‖v j t k‖ ^ 2) ∧
          (∑' k, weight j k ^ order m * ‖v j t k‖ ^ 2) ≤ C j m) ∧
        TendstoUniformly U V atTop := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let uσ (n : ℕ) (t : Icc a b) (k : Sigma ι) := u k.1 n t k.2
  have he (j : J) (k : ι j) :
      UniformEquicontinuous (fun n (t : Icc a b) => u j n t k) :=
    uniformEquicontinuous_coefficients_of_hasDerivWithinAt (u j) (du j) (D j)
      (hderiv j) (hbound j) k
  let m₀ : M := Classical.choice ‹Nonempty M›
  have hcoef (n : ℕ) (t : Icc a b) (k : Sigma ι) :
      ‖uσ n t k‖ ≤ Real.sqrt (C k.1 m₀ / weight k.1 k.2 ^ order m₀) := by
    have hw := Real.rpow_pos_of_pos (hweight k.1 k.2) (order m₀)
    have h := ((hb k.1 m₀ n t t.property).1.sum_le_tsum {k.2}
      (fun l _ => mul_nonneg (Real.rpow_nonneg (hweight k.1 l).le _) (sq_nonneg _))).trans
      (hb k.1 m₀ n t t.property).2
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg (hC k.1 m₀) hw.le)).mpr
    apply (le_div_iff₀ hw).mpr
    simpa only [Finset.sum_singleton, mul_comm (weight k.1 k.2 ^ order m₀), uσ] using h
  obtain ⟨φ, hφ, v, hvcont, hmode⟩ :=
    exists_subseq_tendstoUniformly_coefficients uσ _ hcoef (fun k => he k.1 k.2)
  refine ⟨φ, fun j t k => v t ⟨j, k⟩, hφ, fun j k => hvcont ⟨j, k⟩,
    fun j k => hmode ⟨j, k⟩, ?_⟩
  intro j m
  have hpow (k : ι j) :
      weight j k * weight j k ^ (order m - 1) = weight j k ^ order m := by
    conv_lhs => lhs; rw [← Real.rpow_one (weight j k)]
    rw [← Real.rpow_add (hweight j k), add_comm, sub_add_cancel]
  have hb' (n : ℕ) (t : Icc a b) (S : Finset (ι j)) :
      ∑ k ∈ S, (weight j k * weight j k ^ (order m - 1)) * ‖u j (φ n) t k‖ ^ 2 ≤ C j m := by
    simp_rw [hpow]
    exact ((hb j m (φ n) t t.property).1.sum_le_tsum S (fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hweight j k).le _) (sq_nonneg _))).trans
      (hb j m (φ n) t t.property).2
  simpa only [hpow] using
    weightedL2_tendstoUniformly_of_coefficients (fun n (t : Icc a b) k => u j (φ n) t k)
      (fun t k => v t ⟨j, k⟩) (fun k => weight j k ^ (order m - 1)) (weight j)
      (hC j m) (fun k => Real.rpow_pos_of_pos (hweight j k) _) (hweight j)
      (hproper j) hb'
      (uniformEquicontinuous_coefficients_of_hasDerivWithinAt
        (fun n => u j (φ n)) (fun n => du j (φ n)) (D j)
        (fun n => hderiv j (φ n)) (fun n => hbound j (φ n)))
      (fun k => hmode ⟨j, k⟩)

end NLW
