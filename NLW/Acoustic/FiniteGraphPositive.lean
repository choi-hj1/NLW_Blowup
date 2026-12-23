module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the transformed finite graph matrix

The finite system of Section 6.2 is used in two normalizations, `transition` with the evolution
parameter `s / ε²` and `outgoing` with the evolution parameter `s`. They give the same transport
contribution to the leading diagonal. The rescaling amplifies the finite-power error most strongly
in the time-time entry. An entrywise bound controls the quadratic form by Young's inequality on the
four coordinates.
-/

public section

open scoped BigOperators

namespace NLW

/-- The transition graph uses the scaled evolution parameter, and the outgoing
graph uses the original evolution parameter. -/
inductive FiniteGraphNormalization
  | transition
  | outgoing

/-- The coefficient in the differentiated potential identity in each normalization. -/
@[expose] noncomputable def FiniteGraphNormalization.b
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => d / 2
  | .outgoing => d / (2 * ε)

/-- The multiplier of the missing derivative in the new velocity variable. -/
@[expose] noncomputable def FiniteGraphNormalization.eta
    (mode : FiniteGraphNormalization) (ε : ℝ) : ℝ :=
  match mode with
  | .transition => ε ^ 5
  | .outgoing => ε ^ 4

/-- The transport correction has the same prefactor in both normalizations. -/
theorem FiniteGraphNormalization.eta_div_b (mode : FiniteGraphNormalization)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    mode.eta ε / mode.b ε d = 2 * ε ^ 5 / d := by
  cases mode <;> simp only [FiniteGraphNormalization.eta, FiniteGraphNormalization.b] <;>
    field_simp [hε.ne', hd.ne']

/-- The spatial block of the leading graph matrix is the identity. -/
@[expose] def finiteGraphSpatialIdentity (i j : Fin 4) : ℝ :=
  if i = j ∧ i ≠ 0 then 1 else 0

/-- The limiting transformed matrix has diagonal entries (2,1,1,1). -/
@[expose] def finiteGraphLeadingMatrix (i j : Fin 4) : ℝ :=
  if i = j then (if i = 0 then 2 else 1) else 0

/-- Entries of the leading graph transport, with the values of (X_i B)
indexed by the three spatial directions. -/
@[expose] noncomputable def finiteGraphTransport (ε d : ℝ) (XB : Fin 3 → ℝ) :
    Fin 4 → ℝ :=
  Fin.cases (d / ε) (fun i => -(d * XB i) / (2 * ε ^ 2))

/-- The time covector in the finite graph frame. -/
@[expose] def finiteGraphTimeCovector (i : Fin 4) : ℝ :=
  Fin.cases 1 (fun _ => 0) i

/-- Diagonal entries of the inverse rescaling in the graph frame. -/
@[expose] noncomputable def finiteGraphJinv (ε : ℝ) (i : Fin 4) : ℝ :=
  Fin.cases (ε ^ 2)⁻¹ (fun _ => 1) i

/-- The principal matrix after the change of velocity and diagonal rescaling. -/
@[expose] noncomputable def finiteGraphTransformedMatrix
    (mode : FiniteGraphNormalization) (ε d A : ℝ)
    (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  finiteGraphJinv ε i *
    (M i j + mode.eta ε / mode.b ε d *
      (T i * finiteGraphTimeCovector j + finiteGraphTimeCovector i * T j) / 2 -
      A * mode.eta ε ^ 2 * finiteGraphTimeCovector i * finiteGraphTimeCovector j) *
    finiteGraphJinv ε j

/-- The pure time entry has leading value two, with explicit velocity and
finite-power corrections. -/
theorem finite_graph_transformed_zero_zero
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (A : ℝ) (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) :
    finiteGraphTransformedMatrix mode ε d A T M 0 0 =
      2 - A * (mode.eta ε ^ 2 / ε ^ 4) + M 0 0 / ε ^ 4 +
        (2 * ε / d) * (T 0 - d / ε) := by
  simp only [finiteGraphTransformedMatrix, mode.eta_div_b hε hd,
    finiteGraphJinv, finiteGraphTimeCovector, Fin.cases_zero]
  field_simp [hε.ne', hd.ne']
  ring

/-- Both orders of each mixed entry have the same graph and transport
corrections. The original matrix entries are kept in their respective orders. -/
theorem finite_graph_transformed_mixed
    (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (A : ℝ) (XB : Fin 3 → ℝ) (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (i : Fin 3) :
    finiteGraphTransformedMatrix mode ε d A T M 0 i.succ =
        M 0 i.succ / ε ^ 2 - ε * XB i / 2 +
          (ε ^ 3 / d) * (T i.succ - finiteGraphTransport ε d XB i.succ) ∧
    finiteGraphTransformedMatrix mode ε d A T M i.succ 0 =
        M i.succ 0 / ε ^ 2 - ε * XB i / 2 +
          (ε ^ 3 / d) * (T i.succ - finiteGraphTransport ε d XB i.succ) := by
  constructor <;>
    simp only [finiteGraphTransformedMatrix, mode.eta_div_b hε hd, finiteGraphTransport,
      finiteGraphJinv, finiteGraphTimeCovector, Fin.cases_zero, Fin.cases_succ] <;>
    field_simp [hε.ne', hd.ne'] <;> ring

/-- The transformation preserves every spatial entry. -/
theorem finite_graph_transformed_spatial
    (mode : FiniteGraphNormalization) (ε d A : ℝ)
    (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (i j : Fin 3) :
    finiteGraphTransformedMatrix mode ε d A T M i.succ j.succ = M i.succ j.succ := by
  simp only [finiteGraphTransformedMatrix, finiteGraphJinv, finiteGraphTimeCovector,
    Fin.cases_succ, mul_zero, zero_mul, add_zero, zero_div, sub_zero, one_mul, mul_one]

/-- Symmetry of the original principal matrix is preserved by the transformation. -/
theorem finite_graph_transformed_swap
    (mode : FiniteGraphNormalization) (ε d A : ℝ)
    (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (hM : ∀ i j, M i j = M j i) (i j : Fin 4) :
    finiteGraphTransformedMatrix mode ε d A T M i j =
      finiteGraphTransformedMatrix mode ε d A T M j i := by
  simp only [finiteGraphTransformedMatrix]
  rw [hM i j]
  ring

/-- Quantitative entrywise error relative to the leading diagonal. Here δ can
be any common absolute error budget for the transport and the original
principal matrix, including a bound of order `α ε⁻ᶜ`. Only the lower bound on
the graph speed enters the estimate. -/
theorem abs_finite_graph_transformed_sub_le
    (mode : FiniteGraphNormalization) {ε d d₀ A C_A C_B δ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d)
    (hA : |A| ≤ C_A)
    (XB : Fin 3 → ℝ) (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i, |XB i| ≤ C_B * ε ^ 2)
    (hT : ∀ i, |T i - finiteGraphTransport ε d XB i| ≤ δ)
    (hM : ∀ i j, |M i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (i j : Fin 4) :
    |finiteGraphTransformedMatrix mode ε d A T M i j - finiteGraphLeadingMatrix i j| ≤
      δ / ε ^ 4 + 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 := by
  have hdpos := hd₀.trans_le hd
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hT 0)
  have hCA : 0 ≤ C_A := (abs_nonneg _).trans hA
  have hCB : 0 ≤ C_B := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hB 0)) (pow_pos hε 2)
  have hpow (n : ℕ) : ε ^ n ≤ 1 := pow_le_one₀ hε.le hε₁
  have hε42 : ε ^ 4 ≤ ε ^ 2 := by
    calc
      ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ ε ^ 2 := mul_le_of_le_one_right (by positivity) (hpow 2)
  have hscaled (x : ℝ) (hx : |x| ≤ δ) :
      |x / ε ^ 2| ≤ δ / ε ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos hε 2)]
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans
      (div_le_div_of_nonneg_left hδ (pow_pos hε 4) hε42)
  have htime : mode.eta ε ^ 2 / ε ^ 4 ≤ ε ^ 4 := by
    cases mode <;> simp only [FiniteGraphNormalization.eta] <;>
      apply (div_le_iff₀ (pow_pos hε 4)).2
    · calc
        (ε ^ 5) ^ 2 = (ε ^ 4 * ε ^ 4) * ε ^ 2 := by ring
        _ ≤ ε ^ 4 * ε ^ 4 := mul_le_of_le_one_right (by positivity) (hpow 2)
    · ring_nf
      exact le_rfl
  have htimeNonneg : 0 ≤ mode.eta ε ^ 2 / ε ^ 4 := by positivity
  have hAT : |A * (mode.eta ε ^ 2 / ε ^ 4)| ≤ C_A * ε ^ 4 := by
    rw [abs_mul, abs_of_nonneg htimeNonneg]
    exact mul_le_mul hA htime htimeNonneg hCA
  have htransport (x c : ℝ) (hc : 0 ≤ c) (hc₂ : c ≤ 2) (hx : |x| ≤ δ) :
      |(c / d) * x| ≤ 2 * δ / d₀ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hc hdpos.le)]
    calc
      c / d * |x| = (c * |x|) / d := by ring
      _ ≤ (2 * δ) / d := div_le_div_of_nonneg_right
        (mul_le_mul hc₂ hx (abs_nonneg _) (by norm_num)) hdpos.le
      _ ≤ (2 * δ) / d₀ := div_le_div_of_nonneg_left (by positivity) hd₀ hd
  have hgraph (k : Fin 3) : |ε * XB k / 2| ≤ C_B * ε ^ 3 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      ε * |XB k| / 2 ≤ ε * (C_B * ε ^ 2) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB k) (by positivity))
          (by norm_num)
      _ = C_B * ε ^ 3 / 2 := by ring
  have habs (a b c : ℝ) : |a - b + c| ≤ |a| + |b| + |c| := by
    have hsub : |a - b| ≤ |a| + |b| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b
    exact (abs_add_le (a - b) c).trans (add_le_add hsub le_rfl)
  have hmix (x : ℝ) (k : Fin 3) (hx : |x| ≤ δ) :
      |x / ε ^ 2 - ε * XB k / 2 +
        (ε ^ 3 / d) * (T k.succ - finiteGraphTransport ε d XB k.succ)| ≤
      δ / ε ^ 4 + 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 := by
    have ht := htransport _ (ε ^ 3) (by positivity) ((hpow 3).trans (by norm_num)) (hT k.succ)
    exact (habs _ _ _).trans <| by
      linarith only [hscaled x hx, hgraph k, ht, show 0 ≤ C_A * ε ^ 4 by positivity]
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [finite_graph_transformed_zero_zero mode hε hdpos]
      simp only [finiteGraphLeadingMatrix, ite_true]
      rw [show 2 - A * (mode.eta ε ^ 2 / ε ^ 4) + M 0 0 / ε ^ 4 +
          (2 * ε / d) * (T 0 - d / ε) - 2 =
          M 0 0 / ε ^ 4 - A * (mode.eta ε ^ 2 / ε ^ 4) +
            (2 * ε / d) * (T 0 - d / ε) by ring]
      have hm : |M 0 0 / ε ^ 4| ≤ δ / ε ^ 4 := by
        rw [abs_div, abs_of_pos (pow_pos hε 4)]
        exact div_le_div_of_nonneg_right
          (by simpa [finiteGraphSpatialIdentity] using hM 0 0) (by positivity)
      have ht := htransport (T 0 - d / ε) (2 * ε) (by positivity)
        (by linarith only [hε₁]) (by simpa [finiteGraphTransport] using hT 0)
      exact (habs _ _ _).trans <| by
        linarith only [hm, hAT, ht, show 0 ≤ C_B * ε ^ 3 / 2 by positivity]
    · rw [(finite_graph_transformed_mixed mode hε hdpos A XB T M k).1]
      simpa [finiteGraphLeadingMatrix, Ne.symm (Fin.succ_ne_zero k)] using
        hmix (M 0 k.succ) k
          (by simpa [finiteGraphSpatialIdentity, Ne.symm (Fin.succ_ne_zero k)] using hM 0 k.succ)
  · refine Fin.cases ?_ (fun l => ?_) j
    · rw [(finite_graph_transformed_mixed mode hε hdpos A XB T M k).2]
      simpa [finiteGraphLeadingMatrix, Fin.succ_ne_zero] using
        hmix (M k.succ 0) k (by simpa [finiteGraphSpatialIdentity, Fin.succ_ne_zero] using hM k.succ 0)
    · rw [finite_graph_transformed_spatial]
      have hm : |M k.succ l.succ - finiteGraphLeadingMatrix k.succ l.succ| ≤ δ := by
        simpa [finiteGraphLeadingMatrix, finiteGraphSpatialIdentity, Fin.succ_ne_zero] using
          hM k.succ l.succ
      have hδscaled : δ ≤ δ / ε ^ 4 := by
        simpa only [div_one] using div_le_div_of_nonneg_left hδ (pow_pos hε 4) (hpow 4)
      exact hm.trans <| hδscaled.trans <| by
        have : 0 ≤ 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 := by positivity
        linarith only [this]

/-- An entrywise error `ρ` costs at most `4 * ρ` in the lower bound of the
quadratic form, by Young's inequality summed over ordered pairs. -/
theorem finite_graph_quadratic_lower_of_entrywise
    {N : Fin 4 → Fin 4 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hN : ∀ i j, |N i j - finiteGraphLeadingMatrix i j| ≤ ρ) (q : Fin 4 → ℝ) :
    (1 - 4 * ρ) * (∑ i, q i ^ 2) + q 0 ^ 2 ≤
      ∑ i, ∑ j, q i * N i j * q j := by
  have hterm (i j : Fin 4) :
      -(ρ * ((q i ^ 2 + q j ^ 2) / 2)) ≤
        q i * (N i j - finiteGraphLeadingMatrix i j) * q j := by
    have hy : |q i| * |q j| ≤ (q i ^ 2 + q j ^ 2) / 2 := by
      have h := two_mul_le_add_sq |q i| |q j|
      rw [sq_abs, sq_abs] at h
      linarith only [h]
    have hprod : |q i * (N i j - finiteGraphLeadingMatrix i j) * q j| ≤
        ρ * ((q i ^ 2 + q j ^ 2) / 2) := by
      rw [abs_mul, abs_mul]
      calc
        |q i| * |N i j - finiteGraphLeadingMatrix i j| * |q j| =
            |N i j - finiteGraphLeadingMatrix i j| * (|q i| * |q j|) := by ring
        _ ≤ ρ * ((q i ^ 2 + q j ^ 2) / 2) :=
          mul_le_mul (hN i j) hy (by positivity) hρ
    exact (neg_le_neg hprod).trans (neg_abs_le _)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hterm i j))
  have hcost :
      (∑ i : Fin 4, ∑ j : Fin 4, -(ρ * ((q i ^ 2 + q j ^ 2) / 2))) =
        -(4 * ρ * (∑ i, q i ^ 2)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  have hdiag (i : Fin 4) :
      (∑ j, q i * finiteGraphLeadingMatrix i j * q j) =
        (if i = 0 then 2 else 1) * q i ^ 2 := by
    simp only [finiteGraphLeadingMatrix, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]
    split <;> ac_rfl
  have hleading :
      (∑ i, ∑ j, q i * finiteGraphLeadingMatrix i j * q j) =
        (∑ i, q i ^ 2) + q 0 ^ 2 := by
    simp_rw [hdiag]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i : Fin 4 => q i ^ 2)]
    simp only [ite_true, Fin.succ_ne_zero, ite_false, one_mul]
    ring
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hs
  rw [hcost, hleading] at hs
  linarith only [hs]

/-- In either actual normalization the transformed graph matrix controls half
the sum of squares whenever the explicit coefficient error budget is at most
one eighth. -/
theorem finite_graph_transformed_quadratic_lower
    (mode : FiniteGraphNormalization) {ε d d₀ A C_A C_B δ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hA : |A| ≤ C_A)
    (XB : Fin 3 → ℝ) (T : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i, |XB i| ≤ C_B * ε ^ 2)
    (hT : ∀ i, |T i - finiteGraphTransport ε d XB i| ≤ δ)
    (hM : ∀ i j, |M i j - finiteGraphSpatialIdentity i j| ≤ δ)
    (hsmall : δ / ε ^ 4 + 2 * δ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8)
    (q : Fin 4 → ℝ) :
    (1 / 2) * (∑ i, q i ^ 2) + q 0 ^ 2 ≤
      ∑ i, ∑ j, q i * finiteGraphTransformedMatrix mode ε d A T M i j * q j := by
  have h := finite_graph_quadratic_lower_of_entrywise (ρ := 1 / 8) (by norm_num)
    (fun i j =>
      (abs_finite_graph_transformed_sub_le mode hε hε₁ hd₀ hd hA XB T M hB hT hM i j).trans
        hsmall) q
  norm_num at h ⊢
  linarith only [h]

end NLW
