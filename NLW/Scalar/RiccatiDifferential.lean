module

public import NLW.Scalar.RiccatiProductBounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import NLW.Scalar.RiccatiBilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Direct bounds for the Riccati projector differential

The numerator and denominator contributions each contain one factor of the
Riccati residual. Their logarithmic derivatives therefore preserve its decay.
-/

public section

open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The direct formula for the real differential of the Riccati projector at
the graph coordinate `z`, in the direction `r`. -/
@[expose] noncomputable def riccatiDifferential (z r : ℂ) : Mat :=
  let h := 1 - ‖z‖ ^ 2
  h⁻¹ • !![0, -conj r; -r, r * conj z + z * conj r] +
    ((2 * (conj z * r).re) / h ^ 2) • !![1, -conj z; -z, z * conj z]

private theorem gap_lower_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (3 / 4 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ 1 / 2 + ‖z‖ by positivity)]

/-- The entrywise supremum norm of the direct differential is bounded by
`(28 / 9) * ‖r‖` on the closed half-disc. -/
theorem norm_riccatiDifferential_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (r : ℂ) :
    ‖riccatiDifferential z r‖ ≤ (28 / 9 : ℝ) * ‖r‖ := by
  let h : ℝ := 1 - ‖z‖ ^ 2
  let A : Mat := !![0, -conj r; -r, r * conj z + z * conj r]
  let P : Mat := !![1, -conj z; -z, z * conj z]
  have hh : 3 / 4 ≤ h := gap_lower_bound hz
  have hp : 0 < h := by linarith only [hh]
  have hi : h⁻¹ ≤ (4 / 3 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [hh]
  have hz1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hm : ‖r‖ * ‖z‖ ≤ ‖r‖ * (1 / 2) :=
    mul_le_mul_of_nonneg_left hz (norm_nonneg r)
  have hA : ‖A‖ ≤ ‖r‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg r)).2
    intro i j
    fin_cases i <;> fin_cases j
    · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg r)
    · change ‖-conj r‖ ≤ ‖r‖
      rw [norm_neg, Complex.norm_conj]
    · change ‖-r‖ ≤ ‖r‖
      rw [norm_neg]
    · change ‖r * conj z + z * conj r‖ ≤ ‖r‖
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_comm ‖z‖ ‖r‖]
      linarith only [hm]
  have hP : ‖P‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).2
    intro i j
    fin_cases i <;> fin_cases j
    · exact (norm_one (α := ℂ)).le
    · change ‖-conj z‖ ≤ 1
      rwa [norm_neg, Complex.norm_conj]
    · change ‖-z‖ ≤ 1
      rwa [norm_neg]
    · change ‖z * conj z‖ ≤ 1
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul hz1 hz1 (norm_nonneg z) zero_le_one).trans_eq (one_mul 1)
  have hnum : ‖(2 * (conj z * r).re : ℝ)‖ ≤ ‖r‖ := by
    rw [norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num, Real.norm_eq_abs]
    have hre := Complex.abs_re_le_norm (conj z * r)
    rw [norm_mul, Complex.norm_conj, mul_comm ‖z‖ ‖r‖] at hre
    linarith only [hm, hre]
  have hi2 : ‖(h ^ 2)⁻¹‖ ≤ (16 / 9 : ℝ) := by
    rw [← inv_pow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi 2).trans_eq (by norm_num)
  change ‖h⁻¹ • A + ((2 * (conj z * r).re) / h ^ 2) • P‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have hfirst : ‖h⁻¹ • A‖ ≤ (4 / 3 : ℝ) * ‖r‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_le_mul hi hA (norm_nonneg _) (by norm_num)
  have hsecond : ‖((2 * (conj z * r).re) / h ^ 2) • P‖ ≤ (16 / 9 : ℝ) * ‖r‖ := by
    rw [norm_smul, div_eq_mul_inv, norm_mul]
    calc
      _ ≤ (‖r‖ * (16 / 9 : ℝ)) * 1 :=
        mul_le_mul (mul_le_mul hnum hi2 (norm_nonneg _) (norm_nonneg _))
          hP (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, mul_comm]
  linarith only [hfirst, hsecond]

section

open ContinuousLinearMap Filter

variable {Θ E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set ℝ} {w v : ℝ → ℝ}

/-- Internal bookkeeping for closure of uniform weighted logarithmic derivative bounds. -/
private structure LogJetBound (s : Set ℝ) (w : ℝ → ℝ) (f : Θ → ℝ → E) : Prop where
  smooth : ∀ θ, ContDiffOn ℝ ∞ (f θ) s
  bound : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ q, q ∈ s →
    ‖iteratedLogDeriv n (f θ) q‖ ≤ C * w q

namespace LogJetBound

private theorem linear (L : E →L[ℝ] F) (hs : IsOpen s)
    {f : Θ → ℝ → E} (hf : LogJetBound s w f) :
    LogJetBound s w (fun θ q => L (f θ q)) := by
  refine ⟨fun θ => (hf.smooth θ).continuousLinearMap_comp L, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.bound n
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun θ q hq => ?_⟩
  change ‖iteratedLogDeriv n (L ∘ f θ) q‖ ≤ _
  rw [iteratedLogDeriv_clm_comp L hs (hf.smooth θ) n hq, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb θ q hq) (norm_nonneg _))

private theorem bilinear (B : E →L[ℝ] F →L[ℝ] G) (hs : IsOpen s)
    {f : Θ → ℝ → E} {g : Θ → ℝ → F}
    (hf : LogJetBound s w f) (hg : LogJetBound s v g) :
    LogJetBound s (fun q => w q * v q) (fun θ q => B (f θ q) (g θ q)) := by
  refine ⟨fun θ => ((hf.smooth θ).continuousLinearMap_comp B).clm_apply (hg.smooth θ), ?_⟩
  choose C hC hbC using hf.bound
  choose D hD hbD using hg.bound
  intro n
  refine ⟨‖B‖ * ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ) * C p.1 * D p.2,
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (hD _)), ?_⟩
  intro θ q hq
  exact norm_iteratedLogDeriv_bilinear_apply_le B hs (hf.smooth θ) (hg.smooth θ)
    (fun j => hbC j θ q hq) (fun j => hbD j θ q hq) n hq

private theorem add (hs : IsOpen s) {f g : Θ → ℝ → E}
    (hf : LogJetBound s w f) (hg : LogJetBound s w g) :
    LogJetBound s w (fun θ q => f θ q + g θ q) := by
  refine ⟨fun θ => (hf.smooth θ).add (hg.smooth θ), fun n => ?_⟩
  have hadd (θ : Θ) (q : ℝ) (hq : q ∈ s) :
      iteratedLogDeriv n (fun t => f θ t + g θ t) q =
        iteratedLogDeriv n (f θ) q + iteratedLogDeriv n (g θ) q := by
    induction n generalizing q with
    | zero => simp only [iteratedLogDeriv_zero]
    | succ n ih =>
      have hnear : ∀ᶠ t in 𝓝 q, t ∈ s := hs.mem_nhds hq
      have hEq : iteratedLogDeriv n (fun t => f θ t + g θ t) =ᶠ[𝓝 q]
          fun t => iteratedLogDeriv n (f θ) t + iteratedLogDeriv n (g θ) t :=
        hnear.mono fun _ ht => ih _ ht
      have hd {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) :
          DifferentiableAt ℝ (iteratedLogDeriv n u) q :=
        ((contDiffOn_iteratedLogDeriv hs hu n q hq).contDiffAt
          (hs.mem_nhds hq)).differentiableAt (by simp)
      have hsum := (hd (hf.smooth θ)).hasDerivAt.fun_add (hd (hg.smooth θ)).hasDerivAt
      rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, iteratedLogDeriv_succ,
        (hsum.congr_of_eventuallyEq hEq).deriv, smul_add]
  obtain ⟨C, hC, hbC⟩ := hf.bound n
  obtain ⟨D, hD, hbD⟩ := hg.bound n
  refine ⟨C + D, add_nonneg hC hD, fun θ q hq => ?_⟩
  rw [hadd θ q hq, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hbC θ q hq) (hbD θ q hq))

private theorem const_succ (c : E) (m : ℕ) :
    iteratedLogDeriv (m + 1) (fun _ : ℝ => c) = 0 := by
  induction m with
  | zero => funext t; simp [iteratedLogDeriv_succ, iteratedLogDeriv_zero, deriv_const]
  | succ m ih => funext t; simp [iteratedLogDeriv_succ (n := m + 1), ih]

private theorem const (c : E) : LogJetBound s (fun _ => 1) (fun (_ : Θ) _ => c) := by
  refine ⟨fun _ => contDiffOn_const, fun n => ⟨‖c‖, norm_nonneg _, ?_⟩⟩
  intro _ q _
  cases n with
  | zero => simp only [iteratedLogDeriv_zero, mul_one, le_refl]
  | succ n => rw [const_succ c n, Pi.zero_apply, norm_zero, mul_one]; exact norm_nonneg _

private theorem zero : LogJetBound s w (fun (_ : Θ) _ => (0 : E)) := by
  refine ⟨fun _ => contDiffOn_const, fun n => ⟨0, le_rfl, fun _ q _ => ?_⟩⟩
  cases n with
  | zero => simp only [iteratedLogDeriv_zero, norm_zero, zero_mul, le_refl]
  | succ n => rw [const_succ (0 : E) n, Pi.zero_apply, norm_zero, zero_mul]

private theorem matrix (hs : IsOpen s) (hw : ∀ q ∈ s, 0 ≤ w q)
    {f : Θ → ℝ → Mat}
    (hf : ∀ i j, LogJetBound s w (fun θ q => f θ q i j)) :
    LogJetBound s w f := by
  have hsm (θ : Θ) : ContDiffOn ℝ ∞ (f θ) s :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (hf i j).smooth θ
  refine ⟨hsm, fun n => ?_⟩
  choose C hC hb using fun (i j : Fin 2) => (hf i j).bound n
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun θ q hq => ?_⟩
  apply (Matrix.norm_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hC i j) (hw q hq))).2
  intro i j
  let L : Mat →L[ℝ] ℂ := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).comp
    (ContinuousLinearMap.proj i : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))
  have he := iteratedLogDeriv_clm_comp L hs (hsm θ) n hq
  change iteratedLogDeriv n (fun t => f θ t i j) q = iteratedLogDeriv n (f θ) q i j at he
  rw [← he]
  exact (hb i j θ q hq).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hC i j)
        (Finset.mem_univ i))) (hw q hq))

end LogJetBound
end

/-- The direct differential preserves any nonnegative residual weight under
all logarithmic derivatives, uniformly in the angle index. -/
theorem exists_norm_iteratedLogDeriv_riccatiDifferential_le
    {Θ : Type*} {s : Set ℝ} (hs : IsOpen s) {z r : Θ → ℝ → ℂ}
    {w : ℝ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (hz : ∀ θ, ContDiffOn ℝ ∞ (z θ) s) (hr : ∀ θ, ContDiffOn ℝ ∞ (r θ) s)
    (hsmall : ∀ θ k, k ∈ s → ‖z θ k‖ ≤ 1 / 2)
    (hzB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (z θ) k‖ ≤ C)
    (haB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - ‖z θ q‖ ^ 2)⁻¹) k‖ ≤ C)
    (hrB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (r θ) k‖ ≤ C * w k)
    (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => riccatiDifferential (z θ q) (r θ q)) k‖ ≤ C * w k := by
  let a : Θ → ℝ → ℝ := fun θ q => (1 - ‖z θ q‖ ^ 2)⁻¹
  have ha (θ : Θ) : ContDiffOn ℝ ∞ (a θ) s := by
    have hn : ContDiffOn ℝ ∞ (fun q => Complex.normSq (z θ q)) s := by
      simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply] using
        (((hz θ).continuousLinearMap_comp Complex.reCLM).mul
          ((hz θ).continuousLinearMap_comp Complex.reCLM)).add
        (((hz θ).continuousLinearMap_comp Complex.imCLM).mul
          ((hz θ).continuousLinearMap_comp Complex.imCLM))
    simp only [a, ← Complex.normSq_eq_norm_sq]
    exact (contDiffOn_const.sub hn).inv fun k hk =>
      ne_of_gt ((by norm_num : (0 : ℝ) < 3 / 4).trans_le
        (by rw [Complex.normSq_eq_norm_sq]; exact gap_lower_bound (hsmall θ k hk)))
  have Z : LogJetBound s (fun _ => 1) z := ⟨hz, by simpa only [mul_one] using hzB⟩
  have A : LogJetBound s (fun _ => 1) a := ⟨ha, by simpa only [mul_one, a] using haB⟩
  have R : LogJetBound s w r := ⟨hr, hrB⟩
  have Zc : LogJetBound s (fun _ => 1) (fun θ q => conj (z θ q)) := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
      Z.linear Complex.conjCLE.toContinuousLinearMap hs
  have Rc : LogJetBound s w (fun θ q => conj (r θ q)) := by
    simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
      R.linear Complex.conjCLE.toContinuousLinearMap hs
  have hzr : LogJetBound s w (fun θ q => conj (z θ q) * r θ q) := by
    simpa only [one_mul, ContinuousLinearMap.mul_apply'] using Zc.bilinear (ContinuousLinearMap.mul ℝ ℂ) hs R
  have hP : LogJetBound s (fun _ => 1)
      (fun θ q => !![1, -conj (z θ q); -z θ q, z θ q * conj (z θ q)] : Θ → ℝ → Mat) := by
    apply LogJetBound.matrix hs (fun _ _ => zero_le_one)
    intro i j
    fin_cases i <;> fin_cases j
    · exact LogJetBound.const 1
    · exact Zc.linear (-ContinuousLinearMap.id ℝ ℂ) hs
    · exact Z.linear (-ContinuousLinearMap.id ℝ ℂ) hs
    · change LogJetBound s (fun _ => 1) (fun θ q => z θ q * conj (z θ q))
      simpa only [one_mul, ContinuousLinearMap.mul_apply'] using
        Z.bilinear (ContinuousLinearMap.mul ℝ ℂ) hs Zc
  have hN : LogJetBound s w
      (fun θ q => !![0, -conj (r θ q); -r θ q,
        r θ q * conj (z θ q) + z θ q * conj (r θ q)] : Θ → ℝ → Mat) := by
    apply LogJetBound.matrix hs hw
    intro i j
    fin_cases i <;> fin_cases j
    · exact LogJetBound.zero
    · exact Rc.linear (-ContinuousLinearMap.id ℝ ℂ) hs
    · exact R.linear (-ContinuousLinearMap.id ℝ ℂ) hs
    · have hleft : LogJetBound s w (fun θ q => r θ q * conj (z θ q)) := by
        simpa only [mul_one, ContinuousLinearMap.mul_apply'] using R.bilinear (ContinuousLinearMap.mul ℝ ℂ) hs Zc
      have hright : LogJetBound s w (fun θ q => z θ q * conj (r θ q)) := by
        simpa only [one_mul, ContinuousLinearMap.mul_apply'] using Z.bilinear (ContinuousLinearMap.mul ℝ ℂ) hs Rc
      exact hleft.add hs hright
  have hA2 : LogJetBound s (fun _ => 1) (fun θ q => (a θ q) ^ 2) := by
    simpa only [one_mul, ContinuousLinearMap.mul_apply', pow_two] using
      A.bilinear (ContinuousLinearMap.mul ℝ ℝ) hs A
  have hnum : LogJetBound s w (fun θ q => 2 * (conj (z θ q) * r θ q).re) :=
    hzr.linear ((2 : ℝ) • Complex.reCLM) hs
  have hcoef : LogJetBound s w (fun θ q => (2 * (conj (z θ q) * r θ q).re) * (a θ q) ^ 2) := by
    simpa only [mul_one, ContinuousLinearMap.mul_apply'] using
      hnum.bilinear (ContinuousLinearMap.mul ℝ ℝ) hs hA2
  have ht₁ : LogJetBound s w (fun θ q => a θ q •
      !![0, -conj (r θ q); -r θ q, r θ q * conj (z θ q) + z θ q * conj (r θ q)] : Θ → ℝ → Mat) := by
    simpa only [one_mul, ContinuousLinearMap.lsmul_apply] using
      A.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hs hN
  have ht₂ : LogJetBound s w (fun θ q => ((2 * (conj (z θ q) * r θ q).re) * (a θ q) ^ 2) •
      !![1, -conj (z θ q); -z θ q, z θ q * conj (z θ q)] : Θ → ℝ → Mat) := by
    simpa only [mul_one, ContinuousLinearMap.lsmul_apply] using
      hcoef.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hs hP
  simpa only [riccatiDifferential, div_eq_mul_inv, inv_pow, a] using (ht₁.add hs ht₂).bound n

/-- Exponentially small residuals yield exponentially small logarithmic
derivatives of the differential, at the same rate and uniformly in angle. -/
theorem exists_norm_iteratedLogDeriv_riccatiDifferential_le_exp
    {Θ : Type*} {s : Set ℝ} (hs : IsOpen s) {z r : Θ → ℝ → ℂ} {c : ℝ}
    (hz : ∀ θ, ContDiffOn ℝ ∞ (z θ) s) (hr : ∀ θ, ContDiffOn ℝ ∞ (r θ) s)
    (hsmall : ∀ θ k, k ∈ s → ‖z θ k‖ ≤ 1 / 2)
    (hzB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (z θ) k‖ ≤ C)
    (haB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => (1 - ‖z θ q‖ ^ 2)⁻¹) k‖ ≤ C)
    (hrB : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (r θ) k‖ ≤ C * Real.exp (-c * k))
    (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ θ k, k ∈ s →
      ‖iteratedLogDeriv n (fun q => riccatiDifferential (z θ q) (r θ q)) k‖ ≤
        C * Real.exp (-c * k) :=
  exists_norm_iteratedLogDeriv_riccatiDifferential_le hs
    (fun k _ => (Real.exp_pos (-c * k)).le) hz hr hsmall hzB haB hrB n

end NLW
