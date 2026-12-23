module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Choose.Basic

import NLW.Oscillator.LinearComparison
import NLW.Oscillator.LinearEvolution
import NLW.Oscillator.LinearParameter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Parameter jets of affine linear evolution

Each successive parameter derivative is an affine evolution with the original operator,
zero initial data, and the lower-order terms of the Leibniz rule as forcing.
-/

public section

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuousOn_linearJet_time_slice {F : Type*} [TopologicalSpace F]
    {f : ℝ → ℝ → F} {s T : Set ℝ} {u : ℝ} (hu : u ∈ s)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (s ×ˢ T)) :
    ContinuousOn (f u) T :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hu, ht⟩)

private theorem linearJet_integral_norm_le {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {a b M : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hM : ∀ t ∈ Icc a b, ‖f t‖ ≤ M) :
    (∫ t in a..b, ‖f t‖) ≤ (b - a) * M := by
  calc
    (∫ t in a..b, ‖f t‖) ≤ ∫ _ in a..b, M :=
      intervalIntegral.integral_mono_on hab (hf.norm.intervalIntegrable_of_Icc hab)
        intervalIntegrable_const hM
    _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- Continuous dependence on the parameter, jointly with time up to both endpoints,
for affine linear equations with jointly continuous coefficients and fixed initial data. -/
theorem continuousOn_prod_of_hasDerivAt_affine_ode [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b)
    {L : ℝ → ℝ → E →L[ℝ] E} {g Y : ℝ → ℝ → E} {x₀ : E}
    (hL : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hY₀ : ∀ u ∈ Icc c d, Y u a = x₀)
    (hY' : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b, HasDerivAt (Y u) (L u t (Y u t) + g u t) t) :
    ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc c d ×ˢ Icc a b) := by
  have hcompact : IsCompact (Icc c d ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn hL
  rintro ⟨u₀, t₀⟩ ⟨hu₀, ht₀⟩
  have hL₀ := continuousOn_linearJet_time_slice hu₀ hL
  have hg₀ := continuousOn_linearJet_time_slice hu₀ hg
  let A := (‖Y u₀ a‖ + ∫ s in a..b, ‖g u₀ s‖) * Real.exp (∫ s in a..b, ‖L u₀ s‖)
  have hA : 0 ≤ A := mul_nonneg
    (add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg_of_forall hab (fun s => norm_nonneg (g u₀ s))))
    (Real.exp_pos _).le
  let C := (A * (b - a) + (b - a)) * Real.exp ((b - a) * K)
  have hC : 0 ≤ C := mul_nonneg
    (add_nonneg (mul_nonneg hA (sub_nonneg.mpr hab)) (sub_nonneg.mpr hab))
    (Real.exp_pos _).le
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let η := (ε / 2) / (C + 1)
  have hC' : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hη : 0 < η := div_pos (half_pos hε) hC'
  obtain ⟨δL, hδL, hLc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hL) η hη
  obtain ⟨δg, hδg, hgc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hg) η hη
  obtain ⟨δt, hδt, hYc⟩ := Metric.continuousWithinAt_iff.mp (hY u₀ hu₀ t₀ ht₀)
    (ε / 2) (half_pos hε)
  refine ⟨min δL (min δg δt), lt_min hδL (lt_min hδg hδt), ?_⟩
  rintro ⟨u, t⟩ ⟨hu, ht⟩ hdist
  have huDist : dist u u₀ ≤ dist (u, t) (u₀, t₀) := le_max_left _ _
  have htDist : dist t t₀ ≤ dist (u, t) (u₀, t₀) := le_max_right _ _
  have hLu := continuousOn_linearJet_time_slice hu hL
  have hgu := continuousOn_linearJet_time_slice hu hg
  have hLuDist : dist u u₀ < δL := huDist.trans_lt (hdist.trans_le (min_le_left _ _))
  have hguDist : dist u u₀ < δg := huDist.trans_lt
    (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hLdiff := linearJet_integral_norm_le hab (f := fun s => L u s - L u₀ s) (hLu.sub hL₀)
    (M := η) (fun s hs => by
      simpa only [dist_eq_norm] using (hLc (u, s) ⟨hu, hs⟩ (u₀, s) ⟨hu₀, hs⟩
        (by rw [dist_prod_same_right]; exact hLuDist)).le)
  have hgdiff := linearJet_integral_norm_le hab (f := fun s => g u s - g u₀ s) (hgu.sub hg₀)
    (M := η) (fun s hs => by
      simpa only [dist_eq_norm] using (hgc (u, s) ⟨hu, hs⟩ (u₀, s) ⟨hu₀, hs⟩
        (by rw [dist_prod_same_right]; exact hguDist)).le)
  have hLbound := linearJet_integral_norm_le hab hLu (fun s hs => hK (u, s) ⟨hu, hs⟩)
  have hcomparison := norm_sub_le_mul_exp_integral_of_hasDerivAt_linear_inhomogeneous
    (hY u hu) (hY u₀ hu₀) hLu hL₀ hgu hg₀ (hY' u hu) (hY' u₀ hu₀) t ht
  rw [hY₀ u hu, hY₀ u₀ hu₀, sub_self, norm_zero, zero_add] at hcomparison
  have hsmall : dist (Y u t) (Y u₀ t) < ε / 2 := by
    rw [dist_eq_norm]
    calc
      _ ≤ (A * (∫ s in a..b, ‖L u s - L u₀ s‖) +
          (∫ s in a..b, ‖g u s - g u₀ s‖)) * Real.exp (∫ s in a..b, ‖L u s‖) :=
        by simpa only [A, hY₀ u₀ hu₀] using hcomparison
      _ ≤ (A * ((b - a) * η) + (b - a) * η) * Real.exp ((b - a) * K) :=
        mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hLdiff hA) hgdiff)
          (Real.exp_le_exp.mpr hLbound) (Real.exp_pos _).le
          (add_nonneg (mul_nonneg hA (mul_nonneg (sub_nonneg.mpr hab) hη.le))
            (mul_nonneg (sub_nonneg.mpr hab) hη.le))
      _ = η * C := by dsimp only [C]; ring
      _ < ε / 2 := by
        calc
          η * C < η * (C + 1) :=
            mul_lt_mul_of_pos_left (lt_add_of_pos_right C zero_lt_one) hη
          _ = ε / 2 := div_mul_cancel₀ _ hC'.ne'
  exact (dist_triangle (Y u t) (Y u₀ t) (Y u₀ t₀)).trans_lt <| calc
    _ < ε / 2 + ε / 2 := add_lt_add hsmall (hYc ht
      (htDist.trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
    _ = ε := add_halves ε

/-- Jointly continuous coefficients on a parameter-time rectangle give a jointly
continuous family of affine evolutions with fixed initial data. Each trajectory can be
chosen to have its ordinary time derivative at both time endpoints. -/
theorem exists_continuousOn_prod_hasDerivAt_affine_ode [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b)
    {L : ℝ → ℝ → E →L[ℝ] E} {g : ℝ → ℝ → E}
    (hL : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc c d ×ˢ Icc a b))
    (x₀ : E) :
    ∃ Y : ℝ → ℝ → E,
      ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) (Icc c d ×ˢ Icc a b) ∧
      (∀ u ∈ Icc c d, Y u a = x₀) ∧
      (∀ u ∈ Icc c d, ∀ t ∈ Icc a b, HasDerivAt (Y u) (L u t (Y u t) + g u t) t) := by
  classical
  have hex (u : ℝ) (hu : u ∈ Icc c d) :=
    exists_hasDerivAt_affine_ode_on_Icc (continuousOn_linearJet_time_slice hu hL)
      (continuousOn_linearJet_time_slice hu hg) ⟨le_rfl, hab⟩ x₀
  let Y (u : ℝ) : ℝ → E := if hu : u ∈ Icc c d then (hex u hu).choose else 0
  have hspec (u : ℝ) (hu : u ∈ Icc c d) : Y u a = x₀ ∧ ∀ t ∈ Icc a b,
      HasDerivAt (Y u) (L u t (Y u t) + g u t) t := by
    simpa only [Y, dite_eq_left hu] using (hex u hu).choose_spec
  refine ⟨Y, ?_, fun u hu => (hspec u hu).1, fun u hu => (hspec u hu).2⟩
  exact continuousOn_prod_of_hasDerivAt_affine_ode hab hL hg
    (fun u hu => HasDerivAt.continuousOn (hspec u hu).2)
    (fun u hu => (hspec u hu).1)
    (fun u hu t ht => (hspec u hu).2 t (Ioo_subset_Icc_self ht))

/-- The forcing of the order-`k` jet. The leading term `L 0 · (J k ·)` is
kept in the homogeneous part of the ODE. -/
@[expose] def linearJetForcing (L : ℕ → ℝ → ℝ → E →L[ℝ] E) (g J : ℕ → ℝ → ℝ → E)
    (k : ℕ) (u t : ℝ) : E :=
  (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • L (i + 1) u t (J (k - (i + 1)) u t))
    + g k u t

/-- Recombining the leading operator and the jet forcing gives the full binomial
sum for the derivative of the operator applied to the solution. -/
theorem add_linearJetForcing_eq_sum (L : ℕ → ℝ → ℝ → E →L[ℝ] E)
    (g J : ℕ → ℝ → ℝ → E) (k : ℕ) (u t : ℝ) :
    L 0 u t (J k u t) + linearJetForcing L g J k u t =
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) • L i u t (J (k - i) u t)) + g k u t := by
  rw [Finset.sum_range_succ']
  simp only [linearJetForcing, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero]
  abel

private theorem continuousOn_linearJetForcing
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g J : ℕ → ℝ → ℝ → E} {k : ℕ} {S : Set (ℝ × ℝ)}
    (hL : ∀ i ≤ k, ContinuousOn (fun p : ℝ × ℝ => L i p.1 p.2) S)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g k p.1 p.2) S)
    (hJ : ∀ i < k, ContinuousOn (fun p : ℝ × ℝ => J i p.1 p.2) S) :
    ContinuousOn (fun p : ℝ × ℝ => linearJetForcing L g J k p.1 p.2) S := by
  unfold linearJetForcing
  apply ContinuousOn.add _ hg
  apply continuousOn_finsetSum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact ((hL (i + 1) (by omega)).clm_apply (hJ (k - (i + 1)) (by omega))).const_smul _

private theorem linearJetForcing_congr
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g J J' : ℕ → ℝ → ℝ → E} {k : ℕ}
    (h : ∀ i < k, J i = J' i) (u t : ℝ) :
    linearJetForcing L g J k u t = linearJetForcing L g J' k u t := by
  unfold linearJetForcing
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h _ (by omega)]

private theorem sum_linearJet_pascal (X : ℕ → E) (k : ℕ) :
    X 0 + (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • X (i + 1)) +
      (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) • X i) =
    ∑ i ∈ Finset.range (k + 1), ((k + 1).choose (i + 1) : ℝ) • X i := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ
      (f := fun i => ((k + 1).choose (i + 1) : ℝ) • X (i + 1))]
    rw [Finset.sum_range_succ'
      (f := fun i => ((k + 1).choose (i + 1) : ℝ) • X i)]
    rw [Finset.sum_range_succ'
      (f := fun i => ((k + 2).choose (i + 1) : ℝ) • X i)]
    rw [Finset.sum_range_succ
      (f := fun i => ((k + 2).choose (i + 1 + 1) : ℝ) • X (i + 1))]
    simp only [Nat.choose_self, Nat.zero_add, Nat.choose_one_right, Nat.cast_one, one_smul]
    have hsum :
        (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1) : ℝ) • X (i + 1)) +
          (∑ i ∈ Finset.range k, ((k + 1).choose (i + 1 + 1) : ℝ) • X (i + 1)) =
        ∑ i ∈ Finset.range k, ((k + 2).choose (i + 1 + 1) : ℝ) • X (i + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.choose_succ_succ' (k + 1) (i + 1), Nat.cast_add, add_smul]
    have hscalar : ((k + 2 : ℕ) : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [← hsum, hscalar, add_smul, one_smul]
    abel

private theorem hasDerivAt_linearJetForcing
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g J : ℕ → ℝ → ℝ → E} {k : ℕ} {u t : ℝ}
    (hL : ∀ i ≤ k, HasDerivAt (fun v => L i v t) (L (i + 1) u t) u)
    (hg : HasDerivAt (fun v => g k v t) (g (k + 1) u t) u)
    (hJ : ∀ i < k, HasDerivAt (fun v => J i v t) (J (i + 1) u t) u) :
    HasDerivAt (fun v => linearJetForcing L g J k v t)
      (linearJetForcing L g J (k + 1) u t - L 1 u t (J k u t)) u := by
  let X (i : ℕ) := L (i + 1) u t (J (k - i) u t)
  have hsum := HasDerivAt.fun_sum (u := Finset.range k) (fun i hi => by
    have hi' := Finset.mem_range.mp hi
    have heq : k - (i + 1) + 1 = k - i := by omega
    simpa only [X, heq] using
      (((hL (i + 1) (by omega)).clm_apply (hJ (k - (i + 1)) (by omega))).const_smul
        (k.choose (i + 1) : ℝ)))
  apply (hsum.add hg).congr_deriv
  simp only [linearJetForcing, smul_add, Finset.sum_add_distrib]
  have hp := sum_linearJet_pascal X k
  simp only [X, Nat.sub_zero] at hp
  have heq : (∑ i ∈ Finset.range (k + 1),
      ((k + 1).choose (i + 1) : ℝ) • L (i + 1) u t (J ((k + 1) - (i + 1)) u t)) =
      ∑ i ∈ Finset.range (k + 1),
        ((k + 1).choose (i + 1) : ℝ) • L (i + 1) u t (J (k - i) u t) := by
    simp only [Nat.add_sub_add_right]
  rw [heq, ← hp]
  abel

/-- Continuous extension of a derivative to a closed interval gives the derivative
within that interval at both endpoints. -/
theorem hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt_Ioo
    {a b : ℝ} {f f' : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
  intro x hx
  rcases lt_or_eq_of_le (hx.1.trans hx.2) with hab | rfl
  · have hclosure := closure_Ioo hab.ne
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hclosure]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
      (convex_Ioo a b) isOpen_Ioo
    · rw [hclosure]
      exact fun y hy => (hf y hy).mono Ioo_subset_Icc_self
    · have hlim := ((hf' x hx).mono Ioo_subset_Icc_self)
      have hcomp := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous
        |>.continuousAt (x := f' x) |>.tendsto.comp hlim
      apply hcomp.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioo a b) (a := x)] with y hy
      exact (h y hy).hasFDerivAt.fderiv.symm
  · rw [Icc_self, mem_singleton_iff] at hx
    subst x
    rw [Icc_self, hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.singleton

/-- The parameter jets through any finite order for fixed initial data. The supplied
coefficient jets are jointly continuous on the closed rectangle and are successive
parameter derivatives on its parameter interior. The solution jets are jointly continuous
on the closed rectangle, satisfy the binomial affine ODE there with time derivatives
within the time interval, and are successive parameter derivatives within the parameter
interval. All positive-order jets have zero initial data. -/
theorem exists_linearParameterJet [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b) (n : ℕ)
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g : ℕ → ℝ → ℝ → E} {Y : ℝ → ℝ → E} {x₀ : E}
    (hL : ∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => L k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => g k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ k < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => L k v t) (L (k + 1) u t) u)
    (hg' : ∀ k < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => g k v t) (g (k + 1) u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hY₀ : ∀ u ∈ Icc c d, Y u a = x₀)
    (hY' : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b,
      HasDerivAt (Y u) (L 0 u t (Y u t) + g 0 u t) t) :
    ∃ J : ℕ → ℝ → ℝ → E, J 0 = Y ∧
      (∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => J k p.1 p.2) (Icc c d ×ˢ Icc a b)) ∧
      (∀ k ≤ n, ∀ u ∈ Icc c d, J k u a = if k = 0 then x₀ else 0) ∧
      (∀ k ≤ n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
        HasDerivWithinAt (J k u) (L 0 u t (J k u t) + linearJetForcing L g J k u t)
          (Icc a b) t) ∧
      (∀ k < n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun v => J k v t) (J (k + 1) u t) (Icc c d) u) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => Y, rfl, ?_, ?_, ?_, fun k hk => (Nat.not_lt_zero k hk).elim⟩
    · intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact continuousOn_prod_of_hasDerivAt_affine_ode hab
        (hL 0 le_rfl) (hg 0 le_rfl) hY hY₀ hY'
    · intro k hk u hu
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simpa only [ite_true] using hY₀ u hu
    · intro k hk u hu
      obtain rfl := Nat.eq_zero_of_le_zero hk
      simp only [linearJetForcing, Finset.range_zero, Finset.sum_empty, zero_add]
      exact hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt_Ioo (hY u hu)
        (((continuousOn_linearJet_time_slice hu (hL 0 le_rfl)).clm_apply (hY u hu)).add
          (continuousOn_linearJet_time_slice hu (hg 0 le_rfl))) (hY' u hu)
  | succ n ih =>
    obtain ⟨J, hJ₀, hJc, hJinit, hJtime, hJparam⟩ := ih
      (fun k hk => hL k (by omega)) (fun k hk => hg k (by omega))
      (fun k hk => hL' k (by omega)) (fun k hk => hg' k (by omega))
    have hKc := hL 0 (Nat.zero_le _)
    have hFc (k : ℕ) (hk : k ≤ n + 1) :
        ContinuousOn (fun p : ℝ × ℝ => linearJetForcing L g J k p.1 p.2)
          (Icc c d ×ˢ Icc a b) :=
      continuousOn_linearJetForcing (fun i hi => hL i (hi.trans hk)) (hg k hk)
        (fun i hi => hJc i (by omega))
    have hFc' (u : ℝ) (hu : u ∈ Ioo c d) (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt (fun v => linearJetForcing L g J n v t)
          (linearJetForcing L g J (n + 1) u t - L 1 u t (J n u t)) u :=
      hasDerivAt_linearJetForcing (fun i hi => hL' i (by omega) u hu t ht)
        (hg' n (Nat.lt_succ_self n) u hu t ht)
        (fun i hi => (hJparam i hi u (Ioo_subset_Icc_self hu) t ht).hasDerivAt
          (Icc_mem_nhds hu.1 hu.2))
    obtain ⟨Z, hZjoint, hZinit, hZtime⟩ :=
      exists_continuousOn_prod_hasDerivAt_affine_ode hab hKc (hFc (n + 1) le_rfl) 0
    have hJnext (u : ℝ) (hu : u ∈ Ioo c d) (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt (fun v => J n v t) (Z u t) u := by
      have huc := Ioo_subset_Icc_self hu
      refine (tendstoUniformlyOn_slope_and_hasDerivAt_of_linear hab hu hKc (hFc n (by omega))
        (hL 1 (by omega))
        ((hFc (n + 1) le_rfl).sub ((hL 1 (by omega)).clm_apply (hJc n le_rfl)))
        (hL' 0 (by omega)) hFc'
        (fun v hv => continuousOn_linearJet_time_slice hv (hJc n le_rfl))
        (hJinit n le_rfl)
        (fun v hv s hs => (hJtime n le_rfl v hv s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2))
        (continuousOn_linearJet_time_slice huc hZjoint) (hZinit u huc) ?_).2 t ht
      intro s hs
      simpa only [add_sub_cancel] using hZtime u huc s (Ioo_subset_Icc_self hs)
    let Jnew (k : ℕ) := if k = n + 1 then Z else J k
    have hOld (k : ℕ) (hk : k ≤ n) : Jnew k = J k := ite_eq_right (by omega)
    have hNew : Jnew (n + 1) = Z := ite_eq_left rfl
    have hForce (k : ℕ) (hk : k ≤ n + 1) (u t : ℝ) :
        linearJetForcing L g Jnew k u t = linearJetForcing L g J k u t :=
      linearJetForcing_congr (fun i hi => hOld i (by omega)) u t
    have hJoint (k : ℕ) (hk : k ≤ n + 1) :
        ContinuousOn (fun p : ℝ × ℝ => Jnew k p.1 p.2) (Icc c d ×ˢ Icc a b) := by
      rcases lt_or_eq_of_le hk with hlt | rfl
      · rw [hOld k (by omega)]
        exact hJc k (by omega)
      · simpa only [hNew] using hZjoint
    refine ⟨Jnew, (hOld 0 (Nat.zero_le n)).trans hJ₀, hJoint, ?_, ?_, ?_⟩
    · intro k hk u hu
      rcases lt_or_eq_of_le hk with hlt | rfl
      · rw [hOld k (by omega)]
        exact hJinit k (by omega) u hu
      · simpa only [hNew, Nat.succ_ne_zero, ite_false] using hZinit u hu
    · intro k hk u hu t ht
      rw [hForce k hk u t]
      rcases lt_or_eq_of_le hk with hlt | rfl
      · rw [hOld k (by omega)]
        exact hJtime k (by omega) u hu t ht
      · rw [hNew]
        exact (hZtime u hu t ht).hasDerivWithinAt
    · intro k hk u hu t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · rw [hOld k hlt.le, hOld (k + 1) (by omega)]
        exact hJparam k hlt u hu t ht
      · subst k
        rw [hOld n le_rfl, hNew]
        apply hasDerivWithinAt_Icc_of_continuousOn_of_hasDerivAt_Ioo
          ((hJc n le_rfl).comp (continuousOn_id.prodMk continuousOn_const)
            (fun _ hv => ⟨hv, ht⟩))
          (hZjoint.comp (continuousOn_id.prodMk continuousOn_const)
            (fun _ hv => ⟨hv, ht⟩))
          (fun v hv => hJnext v hv t ht) u hu

/-- A sequence of successive derivatives within a set agrees there with the
canonical iterated derivatives of its order-zero member. -/
theorem eqOn_iteratedDerivWithin_of_hasDerivWithinAt_seq
    {J : ℕ → ℝ → E} {s : Set ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s)
    (hJ : ∀ k < n, ∀ u ∈ s, HasDerivWithinAt (J k) (J (k + 1) u) s u) :
    ∀ k ≤ n, EqOn (iteratedDerivWithin k (J 0) s) (J k) s := by
  intro k
  induction k with
  | zero =>
    rw [iteratedDerivWithin_zero]
    exact fun _ _ _ => rfl
  | succ k ih =>
    intro hk u hu
    rw [iteratedDerivWithin_succ, derivWithin_congr (ih (by omega)) (ih (by omega) hu)]
    exact (hJ k (by omega) u hu).derivWithin (hs u hu)

/-- A jointly continuous solution jet on a nondegenerate parameter interval gives
pointwise finite differentiability in the parameter up to both endpoints. -/
theorem contDiffOn_of_linearParameterJet
    {a b c d : ℝ} (hcd : c < d) {n : ℕ} {J : ℕ → ℝ → ℝ → E}
    (hc : ∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => J k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hJ : ∀ k < n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun v => J k v t) (J (k + 1) u t) (Icc c d) u) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ n (fun u => J 0 u t) (Icc c d) := by
  intro t ht
  have hs := uniqueDiffOn_Icc hcd
  have heq := eqOn_iteratedDerivWithin_of_hasDerivWithinAt_seq hs (J := fun k u => J k u t)
    (fun k hk u hu => hJ k hk u hu t ht)
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · exact ((hc k hk).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hu => ⟨hu, ht⟩)).congr (heq k hk)
  · have hd : DifferentiableOn ℝ (fun u => J k u t) (Icc c d) :=
      fun u hu => (hJ k hk u hu t ht).differentiableWithinAt
    exact hd.congr (heq k hk.le)

/-- The canonical parameter derivatives solve the binomial forced ODE on the
closed time interval. They are jointly continuous on the closed rectangle and
the solution is `C^n` in the parameter at every time in the interval. -/
theorem iteratedDerivWithin_affine_ode [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d) (n : ℕ)
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g : ℕ → ℝ → ℝ → E} {Y : ℝ → ℝ → E} {x₀ : E}
    (hL : ∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => L k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => g k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ k < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => L k v t) (L (k + 1) u t) u)
    (hg' : ∀ k < n, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => g k v t) (g (k + 1) u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hY₀ : ∀ u ∈ Icc c d, Y u a = x₀)
    (hY' : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b,
      HasDerivAt (Y u) (L 0 u t (Y u t) + g 0 u t) t) :
    let J (k : ℕ) (u t : ℝ) := iteratedDerivWithin k (fun v => Y v t) (Icc c d) u
    (∀ t ∈ Icc a b, ContDiffOn ℝ n (fun u => Y u t) (Icc c d)) ∧
    (∀ k ≤ n, ContinuousOn (fun p : ℝ × ℝ => J k p.1 p.2) (Icc c d ×ˢ Icc a b)) ∧
    (∀ k ≤ n, ∀ u ∈ Icc c d, J k u a = if k = 0 then x₀ else 0) ∧
    (∀ k ≤ n, ∀ u ∈ Icc c d, ∀ t ∈ Icc a b,
      HasDerivWithinAt (J k u) (L 0 u t (J k u t) + linearJetForcing L g J k u t)
        (Icc a b) t) := by
  dsimp only
  obtain ⟨J, h₀, hc, hinit, htime, hparam⟩ :=
    exists_linearParameterJet hab n hL hg hL' hg' hY hY₀ hY'
  have heq (k : ℕ) (hk : k ≤ n) (u : ℝ) (hu : u ∈ Icc c d) (t : ℝ) (ht : t ∈ Icc a b) :
      iteratedDerivWithin k (fun v => Y v t) (Icc c d) u = J k u t := by
    rw [← h₀]
    exact eqOn_iteratedDerivWithin_of_hasDerivWithinAt_seq (uniqueDiffOn_Icc hcd)
      (J := fun i v => J i v t) (fun i hi v hv => hparam i hi v hv t ht) k hk hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [h₀] using contDiffOn_of_linearParameterJet hcd hc hparam
  · intro k hk
    exact (hc k hk).congr (fun p hp => heq k hk p.1 hp.1 p.2 hp.2)
  · intro k hk u hu
    rw [heq k hk u hu a ⟨le_rfl, hab⟩]
    exact hinit k hk u hu
  · intro k hk u hu t ht
    apply ((htime k hk u hu t ht).congr_of_mem (fun s hs => heq k hk u hu s hs) ht).congr_deriv
    rw [heq k hk u hu t ht]
    unfold linearJetForcing
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [heq (k - (i + 1)) ((Nat.sub_le k (i + 1)).trans hk) u hu t ht]

/-- With jointly continuous coefficient jets of all orders, the solution is smooth
in the parameter on the closed parameter interval at every time. -/
theorem contDiffOn_infty_of_hasDerivAt_affine_ode [CompleteSpace E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    {L : ℕ → ℝ → ℝ → E →L[ℝ] E} {g : ℕ → ℝ → ℝ → E} {Y : ℝ → ℝ → E} {x₀ : E}
    (hL : ∀ k, ContinuousOn (fun p : ℝ × ℝ => L k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hg : ∀ k, ContinuousOn (fun p : ℝ × ℝ => g k p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hL' : ∀ k, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => L k v t) (L (k + 1) u t) u)
    (hg' : ∀ k, ∀ u ∈ Ioo c d, ∀ t ∈ Icc a b,
      HasDerivAt (fun v => g k v t) (g (k + 1) u t) u)
    (hY : ∀ u ∈ Icc c d, ContinuousOn (Y u) (Icc a b))
    (hY₀ : ∀ u ∈ Icc c d, Y u a = x₀)
    (hY' : ∀ u ∈ Icc c d, ∀ t ∈ Ioo a b,
      HasDerivAt (Y u) (L 0 u t (Y u t) + g 0 u t) t) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun u => Y u t) (Icc c d) := by
  intro t ht
  apply contDiffOn_infty.mpr
  intro n
  exact (iteratedDerivWithin_affine_ode hab hcd n (fun k _ => hL k) (fun k _ => hg k)
    (fun k _ => hL' k) (fun k _ => hg' k) hY hY₀ hY').1 t ht

end NLW
