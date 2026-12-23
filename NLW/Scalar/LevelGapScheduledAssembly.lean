module

public import NLW.Scalar.LevelGapFastScheduled
public import NLW.Scalar.LevelGapPhysicalAssembly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scheduled level-gap commutator estimate from the annular squares

Section 9.2 (scalar level gap), assembly of the weighted gap estimate ((9.20) in Lemma 9.4, and its
use in step 2 of the proof of Proposition 9.1).

The endpoint `exists_forward_blowup_of_periodic_graph_base_punctured` assumes,
for the actual proper-kernel cutoffs `Q i`, the squared Fourier mass of the
weighted neighbouring commutator
`e^{-F_j} (ϑ_{j-1} [P, Q_{j-1}] w - ϑ_j [P, Q_j] w)` on the source tail is paid
by `∫_{N ≥ max j 1} GapCost (N - 1) H^{1/4} (X² + Y²)`.

This module proves that reduction from

* the integrated annular squares of the two neighbouring levels, in exactly the
  form produced by `fastScheduledSignedAnnularConclusion` (the five error rows
  with zero principal coefficient), with weight `F_j` and tail `max j 1`;
* a slice-wise domination of the weighted commutator by those two annular squares plus a stage
  constant times the source density. It takes the place of the comparison with the commutator at the
  end of the proof of Lemma 9.4 (there with `[D², Q_i] = 2 [D, Q_i] D + [D, [D, Q_i]]` and (9.16)).
  It is a hypothesis of the theorems here.

The cost `GapCost` is an explicit formula in the stage budget and the level
constants only, so it does not depend on the schedule `A`, the widths, the
test or the level `j`. `lpNorm_sq_scheduled_gap_commutator_le_of_rows`
specializes this to the actual annular squares `‖c_i(z_i)‖²` and the five
actual error rows. Caveat on the order of constants: the existing row cost
theorems choose their budgets after the schedule `A`, the widths and `hs`,
whereas the endpoint fixes `GapCost` before them, so the budget `D` here must
be supplied uniformly in the schedule.

The pointwise slice hypothesis `hslice` is stronger than what the paper proves. The final theorem
does not use it: its proof uses the integrated estimates of `LevelGapIntegratedCommutator`. The
statements here are conditional and do not prove the endpoint estimate.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)

/-- The two neighbouring level constants are paid by twice the prefix sum
at the active stage `n ≥ max j 1`. -/
theorem neighbor_level_constants_le_prefix {κ : ℕ → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {j n : ℕ} (hn : max j 1 ≤ n) :
    (if j = 0 then 0 else κ (j - 1)) + κ j ≤
      2 * ∑ l ∈ Finset.range (n - 1 + 2), κ l := by
  have hjn : j ≤ n := le_of_max_le_left hn
  have hs0 : 0 ≤ ∑ l ∈ Finset.range (n - 1 + 2), κ l := Finset.sum_nonneg fun l _ ↦ hκ l
  have hj : κ j ≤ ∑ l ∈ Finset.range (n - 1 + 2), κ l :=
    Finset.single_le_sum (fun l _ ↦ hκ l) (Finset.mem_range.mpr (by omega))
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceIte]
    simp only [hj0] at hj
    linarith
  · simp only [hj0, ↓reduceIte]
    have hj' : κ (j - 1) ≤ ∑ l ∈ Finset.range (n - 1 + 2), κ l :=
      Finset.single_le_sum (fun l _ ↦ hκ l) (Finset.mem_range.mpr (by omega))
    linarith

/-- Section 9.2 (scalar level gap), Lemma 9.4 summed over the two neighbours. The squared Fourier
mass of the actual weighted neighbouring commutator on the source tail is bounded by the endpoint
integral with the explicit cost `GapCost n = 2 (∑_{l < n + 2} κ l) Bud n + κ' n`.

Hypotheses beyond elementary data:
* `hann`: integrated annular squares `sq i F_j` of the levels `j - 1` and `j`
  on the tail `max j 1 ≤ N`, bounded by the stage budget `Bud (N - 1)` times the
  source density (the output of `fastScheduledSignedAnnularConclusion`);
* `hslice`: slice-wise domination of the weighted commutator by these annular squares with level
  constants `κ` and a stage constant `κ'`. In the proof of the paper the commutator expansion takes
  this place; here it is a hypothesis. -/
theorem lpNorm_sq_scheduled_gap_commutator_le_of_annular
    {r R c δ a₀ h Cw b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ)
    (sq : ℕ → (ℝ → ℝ) → ℝ → ℝ) (Bud κ κ' : ℕ → ℝ)
    (hBud : ∀ n, 0 ≤ Bud n) (hκ : ∀ i, 0 ≤ κ i) (hκ' : ∀ n, 0 ≤ κ' n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let Popp := physicalLevelOperator B g V b
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (Popp (Q i w) z - Q i (Popp w) z)
    let G := (if j = 0 then 0 else gap (j - 1)) - gap j
    let Fj := smoothLevel (100 * δ) (δ / 32) A t j
    let f := physicalLevelWeightedTest Fj G
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    let S := {a | max j 1 ≤ N a}
    let μ := (volume : Measure ℝ).restrict (Ioi a₀)
    let GapCost := fun n : ℕ ↦ 2 * (∑ l ∈ Finset.range (n + 2), κ l) * Bud n + κ' n
    (∀ i, (i + 1 = j ∨ i = j) → Integrable (sq i Fj) (μ.restrict S) ∧
      (∫ a in S, sq i Fj a ∂μ) ≤ ∫ a in S, Bud (N a - 1) * density a ∂μ) →
    (∀ a ∈ S, a₀ < a → lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ^ 2 ≤
      ((if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) + κ j * sq j Fj a) +
        κ' (N a - 1) * density a) →
    (∀ n, 0 ≤ GapCost n) ∧
    lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a₀) ^ 2 ≤
      ∫ a in S, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ := by
  intro H N kernels Popp Q gap G Fj f q Wplus Wminus X Y density S μ GapCost hann hslice
  have hGap0 (n : ℕ) : 0 ≤ GapCost n := by
    have h1 : 0 ≤ ∑ l ∈ Finset.range (n + 2), κ l := Finset.sum_nonneg fun l _ ↦ hκ l
    have h2 := hBud n
    have h3 := hκ' n
    simp only [GapCost]
    positivity
  refine ⟨hGap0, ?_⟩
  obtain ⟨hdi, heq⟩ := physical_level_gap_neighbor_fourier_sq_eq_active_tail (b := b) (t := t)
    hr hh hg hc hell hK hwid hB hV hs hmono hA w j
  refine (le_of_eq heq).trans ?_
  have hSm : MeasurableSet S :=
    show MeasurableSet (N ⁻¹' Ici (max j 1)) from (measurable_level_gap_count hs) measurableSet_Ici
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hρ0 (a : ℝ) : 0 ≤ density a :=
    mul_nonneg (Real.rpow_nonneg (hHp a).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hρ (E : ℕ → ℝ) : Integrable (fun a ↦ E (N a) * density a) (μ.restrict S) := by
    have hi := integrable_scheduled_gap_source_density (K := K) (γ := 100 * δ) (C := Cw)
      (b := b) hs ht (fun i ↦ (hA i).le) hh hh₁ hδ ha₀ hB hg hV w kernels E
    exact (Integrable.restrict hi).congr (.of_forall fun a ↦ mul_assoc _ _ _)
  have hGi : Integrable (fun a ↦ GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2))
      (μ.restrict S) := by
    have hi := integrable_scheduled_gap_source_density (K := K) (γ := 100 * δ) (C := Cw)
      (b := b) hs ht (fun i ↦ (hA i).le) hh hh₁ hδ ha₀ hB hg hV w kernels
      (fun n ↦ GapCost (n - 1))
    exact Integrable.restrict hi
  have hBρ := hρ (fun n ↦ Bud (n - 1))
  have hκρ := hρ (fun n ↦ κ' (n - 1))
  let I := ∫ a in S, Bud (N a - 1) * density a ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun a ↦ mul_nonneg (hBud _) (hρ0 a)
  have hfirst : Integrable (fun a ↦ if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a)
        (μ.restrict S) ∧
      (∫ a in S, (if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) ∂μ) ≤
        (if j = 0 then 0 else κ (j - 1)) * I := by
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, integral_zero, zero_mul, le_refl, and_true]
      exact integrable_zero _ _ _
    · have hp := hann (j - 1) (Or.inl (by omega))
      simp only [hj, ↓reduceIte, integral_const_mul]
      exact ⟨hp.1.const_mul _, mul_le_mul_of_nonneg_left hp.2 (hκ _)⟩
  have hsec := hann j (Or.inr rfl)
  have hsecI : Integrable (fun a ↦ κ j * sq j Fj a) (μ.restrict S) := hsec.1.const_mul _
  let c₀ := (if j = 0 then 0 else κ (j - 1)) + κ j
  have hfs : Integrable (fun a ↦ (if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) +
      κ j * sq j Fj a) (μ.restrict S) := hfirst.1.add hsecI
  have hU : Integrable (fun a ↦ ((if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) +
      κ j * sq j Fj a) + κ' (N a - 1) * density a) (μ.restrict S) :=
    hfs.add hκρ
  have hmem : ∀ᵐ a ∂(μ.restrict S), a ∈ S ∧ a ∈ Ioi a₀ := by
    filter_upwards [ae_restrict_mem hSm,
      ae_restrict_of_ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)]
      with a h1 h2
    exact ⟨h1, h2⟩
  calc
    _ ≤ ∫ a in S, ((if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) +
        κ j * sq j Fj a) + κ' (N a - 1) * density a ∂μ := by
      refine integral_mono_ae hdi hU ?_
      filter_upwards [hmem] with a ha
      exact hslice a ha.1 ha.2
    _ = (∫ a in S, (if j = 0 then 0 else κ (j - 1) * sq (j - 1) Fj a) ∂μ) +
        κ j * (∫ a in S, sq j Fj a ∂μ) + ∫ a in S, κ' (N a - 1) * density a ∂μ := by
      rw [integral_add hfs hκρ, integral_add hfirst.1 hsecI,
        integral_const_mul]
    _ ≤ (if j = 0 then 0 else κ (j - 1)) * I + κ j * I +
        ∫ a in S, κ' (N a - 1) * density a ∂μ :=
      add_le_add (add_le_add hfirst.2 (mul_le_mul_of_nonneg_left hsec.2 (hκ j))) le_rfl
    _ = ∫ a in S, c₀ * (Bud (N a - 1) * density a) + κ' (N a - 1) * density a ∂μ := by
      rw [integral_add (hBρ.const_mul _) hκρ, integral_const_mul]
      simp only [c₀, I]
      ring
    _ ≤ _ := by
      refine integral_mono_ae ((hBρ.const_mul _).add hκρ) hGi ?_
      filter_upwards [hmem] with a ha
      have hc : c₀ ≤ 2 * ∑ l ∈ Finset.range (N a - 1 + 2), κ l :=
        neighbor_level_constants_le_prefix hκ ha.1
      have hle := mul_le_mul_of_nonneg_right hc (mul_nonneg (hBud (N a - 1)) (hρ0 a))
      have heq' : GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
          (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) =
          (2 * ∑ l ∈ Finset.range (N a - 1 + 2), κ l) * (Bud (N a - 1) * density a) +
            κ' (N a - 1) * density a := by
        simp only [GapCost, density]
        ring
      rw [heq']
      linarith

/-- Proof of Lemma 9.4 (scalar level gap), assembly for the actual rows. For every level `i` let the
annular data `zR i, …, sR i` satisfy the signed scheduled conclusion
`fastScheduledSignedAnnularConclusion` (supplied for the actual compact-test rows by
`integral_compact_test_physical_gap_principal_rows_estimate`) and let the five actual error rows
obey the zero-principal-coefficient costs `hcost` (the forms of the row theorems in
`LevelGapHillErrorBounds`, `LevelGapTransportErrorBounds` and `LevelGapSourceErrorBounds`). If the
weighted commutator slice is dominated by the two neighbouring annular squares `‖Op(χ) Z‖²`
(`hslice`; compare the last step of the proof of Lemma 9.4), the endpoint's scheduled squared
commutator estimate holds with `GapCost n = 2 (∑_{l < n + 2} κ l) (levelGapSignedStageBudget D n) +
κ' n`. -/
theorem lpNorm_sq_scheduled_gap_commutator_le_of_rows
    {r R c δ a₀ h Cw b : ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ)
    (zR AzR AstarQzR BzR BQzR uzR : ℕ → ℝ → GapL²) (pR : ℕ → Fin 4 → ℝ → GapL²)
    (qR qsR cR sR : ℕ → ℝ → GapL² →L[ℝ] GapL²)
    (D : Fin 5 → ℕ → ℕ → ℝ) (hD : ∀ k i n, 0 ≤ D k i n) (κ κ' : ℕ → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hκ' : ∀ n, 0 ≤ κ' n) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let Popp := physicalLevelOperator B g V b
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (Popp (Q i w) z - Q i (Popp w) z)
    let G := (if j = 0 then 0 else gap (j - 1)) - gap j
    let Fj := smoothLevel (100 * δ) (δ / 32) A t j
    let f := physicalLevelWeightedTest Fj G
    let q := physicalLevelTestPairs H A kernels w
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
    let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2)
    let S := {a | max j 1 ≤ N a}
    let μ := (volume : Measure ℝ).restrict (Ioi a₀)
    let sqA := fun (i : ℕ) (a : ℝ) ↦ levelRamp (A i) (Real.sqrt (A i)) a ^ 2 *
      Real.exp (-Fj a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖cR i a (zR i a)‖ ^ 2
    let GapCost := fun n : ℕ ↦
      2 * (∑ l ∈ Finset.range (n + 2), κ l) * levelGapSignedStageBudget D n + κ' n
    (∀ i, fastScheduledSignedAnnularConclusion hs t K h δ (100 * δ) a₀ Cw b B g V w
      (zR i) (AzR i) (AstarQzR i) (BzR i) (BQzR i) (uzR i) (pR i) (qR i) (qsR i) (cR i) (sR i)
      kernels i D) →
    (∀ i, ∀ a > a₀, i < N a → ∀ k,
      let rr := levelRamp (A i) (Real.sqrt (A i))
      let F := smoothLevel (100 * δ) (δ / 32) A t i
      let W := rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)
      let W' := (2 * rr a * deriv rr a - rr a ^ 2 * (2 * deriv F a + δ / 2)) *
        (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ))
      let z := zR i a
      |(![
        W * (H a)⁻¹ * (inner ℝ z (AstarQzR i a - pR i 0 a) +
          inner ℝ z (qR i a (AzR i a) - pR i 1 a) -
          inner ℝ z ((cR i a).adjoint (cR i a z) - pR i 2 a) -
          inner ℝ z ((sR i a).adjoint (sR i a z) - pR i 3 a)),
        W * inner ℝ z (BQzR i a - qR i a (BzR i a)),
        W * inner ℝ z (qsR i a z),
        W * (inner ℝ (uzR i a) (qR i a z) + inner ℝ z (qR i a (uzR i a))),
        W' * inner ℝ z (qR i a z)] : Fin 5 → ℝ) k| ≤ D k i (N a) * density a) →
    (∀ a ∈ S, a₀ < a → lpNorm (fun x : Space ↦ (f (a, x) : ℂ)) 2 volume ^ 2 ≤
      ((if j = 0 then 0 else κ (j - 1) * sqA (j - 1) a) + κ j * sqA j a) +
        κ' (N a - 1) * density a) →
    (∀ n, 0 ≤ GapCost n) ∧
    lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a₀) ^ 2 ≤
      ∫ a in S, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ := by
  intro H N kernels Popp Q gap G Fj f q Wplus Wminus X Y density S μ sqA GapCost
    hconc hcost hslice
  have hBud (n : ℕ) : 0 ≤ levelGapSignedStageBudget D n :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hD k l _
  have hann (i : ℕ) (hi : i + 1 = j ∨ i = j) :
      Integrable (fun a ↦ levelRamp (A i) (Real.sqrt (A i)) a ^ 2 *
        Real.exp (-Fj a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖cR i a (zR i a)‖ ^ 2)
        (μ.restrict S) ∧
      (∫ a in S, levelRamp (A i) (Real.sqrt (A i)) a ^ 2 *
        Real.exp (-Fj a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖cR i a (zR i a)‖ ^ 2 ∂μ) ≤
        ∫ a in S, levelGapSignedStageBudget D (N a - 1) * density a ∂μ := by
    have hi' := hconc i
    unfold fastScheduledSignedAnnularConclusion at hi'
    have hrow := hi' (hcost i)
    rcases hi with hi | hi
    · exact hrow j (Or.inr hi.symm) Fj (Or.inr (Set.mem_singleton_iff.mpr
        (show smoothLevel (100 * δ) (δ / 32) A t j =
          smoothLevel (100 * δ) (δ / 32) A t (i + 1) by rw [hi])))
    · exact hrow j (Or.inl hi.symm) Fj (Or.inl
        (show smoothLevel (100 * δ) (δ / 32) A t j =
          smoothLevel (100 * δ) (δ / 32) A t i by rw [hi]))
  exact lpNorm_sq_scheduled_gap_commutator_le_of_annular (b := b) (Cw := Cw)
    hr hh hh₁ hδ ha₀ hg hc hell hK hwid hB hV hs hmono hA ht w j
    (fun i J a ↦ levelRamp (A i) (Real.sqrt (A i)) a ^ 2 *
      Real.exp (-J a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ * ‖cR i a (zR i a)‖ ^ 2)
    (levelGapSignedStageBudget D) κ κ' hBud hκ hκ' hann hslice

end NLW
