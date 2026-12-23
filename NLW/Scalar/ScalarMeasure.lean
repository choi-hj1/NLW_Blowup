module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith

/-! # Scalar measure extraction

Uniform bounds in the test-space norm give a pointwise convergent subsequence.
Positivity of its limit and the constant test then give the supremum-norm bound
needed for Riesz–Markov–Kakutani representation.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactlySupported Topology

/-- A uniformly bounded sequence of real linear functionals on a separable normed
space has a subsequence converging on every test to a linear functional with the
same bound. -/
theorem exists_linearMap_subseq_tendsto
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]
    (L : ℕ → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n v, ‖L n v‖ ≤ M * ‖v‖) :
    ∃ (σ : ℕ → ℕ) (Λ : V →ₗ[ℝ] ℝ), StrictMono σ ∧
      (∀ v, Tendsto (fun n ↦ L (σ n) v) atTop (𝓝 (Λ v))) ∧
      ∀ v, ‖Λ v‖ ≤ M * ‖v‖ := by
  obtain ⟨d, hd⟩ := exists_dense_seq (α := V)
  let sequence (n : ℕ) (j : ℕ) : ℝ := L n (d j)
  have hcompact : IsCompact (Set.pi univ (fun j : ℕ ↦ Icc (-(M * ‖d j‖)) (M * ‖d j‖))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem (n : ℕ) : sequence n ∈ Set.pi univ
      (fun j : ℕ ↦ Icc (-(M * ‖d j‖)) (M * ‖d j‖)) := by
    intro j _
    exact abs_le.mp (hbound n (d j))
  obtain ⟨a, _, σ, hσ, ha⟩ := hcompact.tendsto_subseq hmem
  have hdlim (j : ℕ) : Tendsto (fun n ↦ L (σ n) (d j)) atTop (𝓝 (a j)) :=
    tendsto_pi_nhds.mp ha j
  have hdist (n : ℕ) (v w : V) : dist (L n v) (L n w) ≤ M * dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound n (v - w)
  have hlim (v : V) : ∃ l : ℝ, Tendsto (fun n ↦ L (σ n) v) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hMpos : 0 < M + 1 := by linarith
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd v (ε / 3 / (M + 1))
      (div_pos (div_pos hε (by norm_num)) hMpos)
    rw [dist_comm] at hj
    have hnear : M * dist (d j) v < ε / 3 := calc
      _ ≤ (M + 1) * dist (d j) v :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ε / 3 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hMpos).mp hj
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hdlim j).cauchySeq (ε / 3)
      (div_pos hε (by norm_num))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' := (hdist (σ m) (d j) v).trans_lt hnear
    have hn' := (hdist (σ n) (d j) v).trans_lt hnear
    have htri := dist_triangle4 (L (σ m) v) (L (σ m) (d j)) (L (σ n) (d j)) (L (σ n) v)
    rw [dist_comm (L (σ m) v) (L (σ m) (d j))] at htri
    linarith only [htri, hm', hn', hN m hm n hn]
  choose l hl using hlim
  let Λ : V →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun v w ↦ tendsto_nhds_unique (hl (v + w)) (by
        simpa only [map_add] using (hl v).add (hl w))
      map_smul' := fun r v ↦ tendsto_nhds_unique (hl (r • v)) (by
        simpa only [map_smul, RingHom.id_apply] using tendsto_const_nhds.smul (hl v)) }
  exact ⟨σ, Λ, hσ, hl, fun v ↦ le_of_tendsto' (hl v).norm (fun n ↦ hbound (σ n) v)⟩

/-- A positive linear functional on a dense real test space containing the unit
is represented by a finite regular measure. Its bound in the supremum norm
follows from positivity and its value on the unit. -/
theorem exists_measure_of_positive_linearMap
    {X V : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddCommGroup V] [Module ℝ V]
    (i : V →ₗ[ℝ] C(X, ℝ)) (hi : DenseRange i) (u : V) (hu : i u = 1)
    (Λ : V →ₗ[ℝ] ℝ) (hpos : ∀ v, (∀ x, 0 ≤ i v x) → 0 ≤ Λ v) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ v, (∫ x, i v x ∂μ) = Λ v) ∧ μ.real univ = Λ u := by
  have shift_nonneg {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (v : V) :
      0 ≤ Λ v + ‖i v - f‖ * Λ u := by
    have h := hpos (v + ‖i v - f‖ • u) fun x ↦ by
      have hnorm := (i v - f).neg_norm_le_apply x
      rw [sub_apply] at hnorm
      simp only [map_add, map_smul, hu, add_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
      linarith only [hnorm, hf x]
    simpa only [map_add, map_smul, smul_eq_mul] using h
  have hsup (v : V) : ‖Λ v‖ ≤ Λ u * ‖i v‖ := by
    have h₁ := shift_nonneg (f := 0) (fun _ ↦ le_rfl) v
    have h₂ := shift_nonneg (f := 0) (fun _ ↦ le_rfl) (-v)
    simp only [sub_zero, map_neg, norm_neg] at h₁ h₂
    rw [Real.norm_eq_abs, abs_le, mul_comm]
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  let F := Λ.extendOfNorm i
  have hF (v : V) : F (i v) = Λ v :=
    LinearMap.extendOfNorm_eq hi ⟨Λ u, hsup⟩ v
  have hFpos (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ F f := by
    have hclosed : IsClosed {g : C(X, ℝ) | 0 ≤ F g + ‖g - f‖ * Λ u} :=
      isClosed_le continuous_const
        (F.continuous.add (((continuous_id.sub continuous_const).norm).mul continuous_const))
    have h : 0 ≤ F f + ‖f - f‖ * Λ u :=
      hi.induction_on (p := fun g ↦ 0 ≤ F g + ‖g - f‖ * Λ u) f hclosed fun v ↦ by
        rw [hF]
        exact shift_nonneg hf v
    simpa only [sub_self, norm_zero, zero_mul, add_zero] using h
  let toContinuous : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := CompactlySupportedContinuousMap.toContinuousMap
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ rfl
      map_smul' := fun r f ↦ ContinuousMap.ext fun x ↦ rfl }
  let P : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (F.toLinearMap.comp toContinuous)
      (fun f hf ↦ hFpos f.toContinuousMap fun x ↦ hf x)
  let μ := RealRMK.rieszMeasure P
  have hrep (v : V) : (∫ x, i v x ∂μ) = Λ v := by
    let g : C_c(X, ℝ) := ⟨i v, HasCompactSupport.of_compactSpace (i v)⟩
    calc
      (∫ x, i v x ∂μ) = P g := RealRMK.integral_rieszMeasure P g
      _ = F (i v) := rfl
      _ = Λ v := hF v
  refine ⟨μ, inferInstance, inferInstance, hrep, ?_⟩
  simpa only [hu, one_apply, integral_const, smul_eq_mul, mul_one]
    using hrep u

/-- Uniformly test-norm-bounded scalar functionals that are asymptotically nonnegative
on nonnegative tests converge along a subsequence to integration against a finite
regular measure. Its real total mass is the subsequential limit on the unit. -/
theorem exists_subseq_scalar_riesz_measure
    {X V : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]
    (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (u : V) (hu : i u = 1)
    (L : ℕ → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n v, ‖L n v‖ ≤ M * ‖v‖)
    (hpos : ∀ v, (∀ x, 0 ≤ i v x) → ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ L n v) :
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ v, Tendsto (fun n ↦ L (σ n) v) atTop (𝓝 (∫ x, i v x ∂μ))) ∧
      Tendsto (fun n ↦ L (σ n) u) atTop (𝓝 (μ.real univ)) := by
  obtain ⟨σ, Λ, hσ, hlim, _⟩ := exists_linearMap_subseq_tendsto L hM hbound
  have hΛ (v : V) (hv : ∀ x, 0 ≤ i v x) : 0 ≤ Λ v := by
    by_contra! hneg
    have hε : 0 < -Λ v / 2 := by linarith only [hneg]
    have hle := ge_of_tendsto (hlim v) (hσ.tendsto_atTop.eventually (hpos v hv _ hε))
    linarith only [hneg, hle]
  obtain ⟨μ, hfin, hreg, hrep, hmass⟩ :=
    exists_measure_of_positive_linearMap i.toLinearMap hi u hu Λ hΛ
  exact ⟨σ, μ, hσ, hfin, hreg, fun v ↦ hrep v ▸ hlim v, hmass ▸ hlim u⟩

end NLW
