module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Finite reflection across a time endpoint

Lagrange evaluation at one on the negative integer nodes supplies the coefficients.
The reflected derivatives join the original derivatives at the endpoint.
-/

public section

noncomputable section

open Set Finset
open scoped BigOperators ContDiff

namespace NLW

/-- The negative integer nodes used for reflection of order `n`. -/
@[expose] def trialReflectionNode {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  -((i.val : ℝ) + 1)

private theorem trialReflectionNode_neg {n : ℕ} (i : Fin (n + 1)) :
    trialReflectionNode i < 0 :=
  neg_neg_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

private theorem trialReflectionNode_injective (n : ℕ) :
    Function.Injective (@trialReflectionNode n) := by
  intro i j h
  apply Fin.ext
  exact_mod_cast add_right_cancel (neg_injective h : (i.val : ℝ) + 1 = (j.val : ℝ) + 1)

/-- The Lagrange weight of node `i`, evaluated at one. -/
@[expose] def trialReflectionWeight {n : ℕ} (i : Fin (n + 1)) : ℝ :=
  ∏ l ∈ univ.erase i,
    (trialReflectionNode i - trialReflectionNode l)⁻¹ * (1 - trialReflectionNode l)

/-- The reflection weights reproduce evaluation at one on monomials through order `n`. -/
theorem sum_trialReflectionWeight_mul_pow {n j : ℕ} (hj : j ≤ n) :
    (∑ i : Fin (n + 1), trialReflectionWeight i * trialReflectionNode i ^ j) = 1 := by
  classical
  let s := @trialReflectionNode n
  have hs := trialReflectionNode_injective n
  let basis (i : Fin (n + 1)) : Polynomial ℝ :=
    ∏ k ∈ univ.erase i, Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))
  have hself (i : Fin (n + 1)) : (basis i).eval (s i) = 1 := by
    simp only [basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    apply Finset.prod_eq_one
    intro k hk
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun he ↦ (mem_erase.mp hk).1 (hs he.symm)))
  have hother {i k : Fin (n + 1)} (hki : k ≠ i) : (basis i).eval (s k) = 0 := by
    simp only [basis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨hki, mem_univ k⟩) (by rw [sub_self, mul_zero])
  have hdegree (i : Fin (n + 1)) : (basis i).natDegree ≤ n := by
    dsimp only [basis]
    calc
      _ ≤ ∑ k ∈ univ.erase i,
          (Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ ∈ univ.erase i, (1 : ℕ) :=
        Finset.sum_le_sum
          (f := fun k ↦
            (Polynomial.C (s i - s k)⁻¹ * (Polynomial.X - Polynomial.C (s k))).natDegree)
          (fun k _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _))
      _ = n := by simp [card_erase_of_mem]
  let p : Polynomial ℝ := Polynomial.X ^ j - ∑ i, Polynomial.C (s i ^ j) * basis i
  have heval (k : Fin (n + 1)) : p.eval (s k) = 0 := by
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single k]
    · rw [hself, mul_one, sub_self]
    · intro i _ hik
      rw [hother hik.symm, mul_zero]
    · simp
  have hpdegree : p.natDegree ≤ n := by
    have hsum : (∑ i, Polynomial.C (s i ^ j) * basis i).natDegree ≤ n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hdegree i)
    simpa only [p, max_self] using
      Polynomial.natDegree_sub_le_of_le ((Polynomial.natDegree_X_pow_le j).trans hj) hsum
  have hp : p = 0 := by
    by_contra hp
    have hc : (Finset.univ.image s).card ≤ p.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      change x ∈ Finset.univ.image s at hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Polynomial.mem_roots hp).mpr (heval k)
    rw [Finset.card_image_of_injective _ hs, card_univ, Fintype.card_fin] at hc
    exact (Nat.not_succ_le_self n) (hc.trans hpdegree)
  have hzero := congrArg (Polynomial.eval 1) hp
  simp only [p, basis, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
    Polynomial.eval_prod, one_pow] at hzero
  simpa only [trialReflectionWeight, s, mul_comm] using (sub_eq_zero.mp hzero).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine reflected time at node `i`, based at the endpoint `a`. -/
@[expose] def trialReflectionTime {k : ℕ} (a : ℝ) (i : Fin (k + 1)) (t : ℝ) : ℝ :=
  a + trialReflectionNode i * (t - a)

/-- Each reflected time on the left halfline lies in the original right halfline. -/
theorem trialReflectionTime_mem_Ici {k : ℕ} (i : Fin (k + 1)) {a t : ℝ}
    (ht : t ≤ a) : trialReflectionTime a i t ∈ Ici a := by
  exact le_add_of_nonneg_right
    (mul_nonneg_of_nonpos_of_nonpos (trialReflectionNode_neg i).le (sub_nonpos.mpr ht))

private def trialReflectionJet (k j : ℕ) (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  if a ≤ t then iteratedDerivWithin j f (Ici a) t
  else ∑ i : Fin (k + 1), (trialReflectionWeight i * trialReflectionNode i ^ j) •
    iteratedDerivWithin j f (Ici a) (trialReflectionTime a i t)

/-- Extend the values on the closed right halfline by a finite sum of reflections on the left. -/
def trialReflection (k : ℕ) (a : ℝ) (f : ℝ → E) : ℝ → E :=
  trialReflectionJet k 0 a f

private theorem trialReflectionJet_right {k j : ℕ} {a t : ℝ} {f : ℝ → E} (ht : a ≤ t) :
    trialReflectionJet k j a f t = iteratedDerivWithin j f (Ici a) t := ite_eq_left ht

private theorem trialReflectionJet_left {k j : ℕ} (hj : j ≤ k) {a t : ℝ} {f : ℝ → E}
    (ht : t ≤ a) : trialReflectionJet k j a f t =
      ∑ i : Fin (k + 1), (trialReflectionWeight i * trialReflectionNode i ^ j) •
        iteratedDerivWithin j f (Ici a) (trialReflectionTime a i t) := by
  rcases ht.lt_or_eq with h | rfl
  · exact ite_eq_right h.not_ge
  · rw [trialReflectionJet_right le_rfl]
    simp only [trialReflectionTime, sub_self, mul_zero, add_zero]
    rw [← Finset.sum_smul, sum_trialReflectionWeight_mul_pow hj, one_smul]

private theorem continuous_trialReflectionJet {k j : ℕ} (hj : j ≤ k) {a : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Ici a)) : Continuous (trialReflectionJet k j a f) := by
  have h := hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj) (uniqueDiffOn_Ici a)
  rw [← continuousOn_univ, ← Iic_union_Ici (a := a),
    continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
  refine ⟨?_, h.congr fun t ht ↦ trialReflectionJet_right ht⟩
  refine (continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.const_smul
    (h.comp (by unfold trialReflectionTime; fun_prop) (fun t ht ↦ trialReflectionTime_mem_Ici i ht))
    (trialReflectionWeight i * trialReflectionNode i ^ j)).congr
    (fun t ht ↦ trialReflectionJet_left hj ht)

private theorem hasDerivAt_trialReflectionJet {k j : ℕ} (hj : j < k) {a : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Ici a)) (t : ℝ) :
    HasDerivAt (trialReflectionJet k j a f) (trialReflectionJet k (j + 1) a f t) t := by
  have hdata (x : ℝ) (hx : x ∈ Ici a) :
      HasDerivWithinAt (iteratedDerivWithin j f (Ici a))
        (iteratedDerivWithin (j + 1) f (Ici a) x) (Ici a) x := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
      (uniqueDiffOn_Ici a) x hx).hasDerivWithinAt
  have hright (ht : a ≤ t) :
      HasDerivWithinAt (trialReflectionJet k j a f) (trialReflectionJet k (j + 1) a f t)
        (Ici a) t := by
    rw [trialReflectionJet_right ht]
    exact (hdata t ht).congr_of_mem (fun x hx ↦ trialReflectionJet_right hx) ht
  have hleft (ht : t ≤ a) :
      HasDerivWithinAt (trialReflectionJet k j a f) (trialReflectionJet k (j + 1) a f t)
        (Iic a) t := by
    rw [trialReflectionJet_left hj ht]
    apply HasDerivWithinAt.congr_of_mem _ (fun x hx ↦ trialReflectionJet_left hj.le hx) ht
    apply HasDerivWithinAt.fun_sum
    intro i _
    have htime : HasDerivWithinAt (trialReflectionTime a i) (trialReflectionNode i) (Iic a) t := by
      unfold trialReflectionTime
      simpa only [mul_one, id_eq] using
        (((hasDerivWithinAt_id t (Iic a)).sub_const a).const_mul (trialReflectionNode i)).const_add a
    have hcomp := (hdata _ (trialReflectionTime_mem_Ici i ht)).scomp t htime
      (fun x hx ↦ trialReflectionTime_mem_Ici i hx)
    simpa only [Pi.smul_def, Function.comp_def, smul_smul, mul_assoc, pow_succ] using
      hcomp.const_smul (trialReflectionWeight i * trialReflectionNode i ^ j)
  rcases lt_trichotomy t a with h | rfl | h
  · exact (hleft h.le).hasDerivAt (Iic_mem_nhds h)
  · have h := (hleft le_rfl).union (hright le_rfl)
    rw [Iic_union_Ici] at h
    exact hasDerivWithinAt_univ.mp h
  · exact (hright h.le).hasDerivAt (Ici_mem_nhds h)

private theorem iteratedDeriv_trialReflection_eq_jet {k j : ℕ} (hj : j ≤ k) {a : ℝ}
    {f : ℝ → E} (hf : ContDiffOn ℝ k f (Ici a)) :
    iteratedDeriv j (trialReflection k a f) = trialReflectionJet k j a f := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
    funext t
    exact (hasDerivAt_trialReflectionJet hj hf t).deriv

/-- The extension agrees with the input at and to the right of the endpoint. -/
theorem trialReflection_eq_of_le {k : ℕ} {a t : ℝ} {f : ℝ → E} (ht : a ≤ t) :
    trialReflection k a f t = f t := by
  unfold trialReflection
  rw [trialReflectionJet_right ht, iteratedDerivWithin_zero]

/-- The reflected values on the left are a finite sum of values on the original halfline. -/
theorem trialReflection_eq_sum_of_le {k : ℕ} {a t : ℝ} {f : ℝ → E} (ht : t ≤ a) :
    trialReflection k a f t =
      ∑ i : Fin (k + 1), trialReflectionWeight i • f (trialReflectionTime a i t) := by
  unfold trialReflection
  simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using
    (trialReflectionJet_left (f := f) (Nat.zero_le k) ht)

/-- All derivatives through order `k` agree on the original closed halfline. -/
theorem iteratedDeriv_trialReflection_right {k j : ℕ} (hj : j ≤ k) {a t : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Ici a)) (ht : a ≤ t) :
    iteratedDeriv j (trialReflection k a f) t = iteratedDerivWithin j f (Ici a) t := by
  rw [iteratedDeriv_trialReflection_eq_jet hj hf, trialReflectionJet_right ht]

/-- The reflected extension is globally `C^k`. -/
theorem contDiff_trialReflection {k : ℕ} {a : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Ici a)) : ContDiff ℝ k (trialReflection k a f) := by
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [iteratedDeriv_trialReflection_eq_jet hj hf]
    exact continuous_trialReflectionJet hj hf
  · rw [iteratedDeriv_trialReflection_eq_jet hj.le hf]
    exact fun t ↦ (hasDerivAt_trialReflectionJet hj hf t).differentiableAt

/-- On the reflected side, the derivative is the sum of the reflected data derivatives
weighted by the corresponding powers of the slopes. The formula also holds at the endpoint. -/
theorem iteratedDeriv_trialReflection_left {k j : ℕ} (hj : j ≤ k) {a t : ℝ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Ici a)) (ht : t ≤ a) :
    iteratedDeriv j (trialReflection k a f) t =
      ∑ i : Fin (k + 1), (trialReflectionWeight i * trialReflectionNode i ^ j) •
        iteratedDerivWithin j f (Ici a) (trialReflectionTime a i t) := by
  rw [iteratedDeriv_trialReflection_eq_jet hj hf, trialReflectionJet_left hj ht]

/-- The norm on the reflected side is bounded by the weighted sum of the norms at
the sampled times. -/
theorem norm_iteratedDeriv_trialReflection_left_le_sum {k j : ℕ} (hj : j ≤ k)
    {a t : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ k f (Ici a)) (ht : t ≤ a) :
    ‖iteratedDeriv j (trialReflection k a f) t‖ ≤
      ∑ i : Fin (k + 1), |trialReflectionWeight i * trialReflectionNode i ^ j| *
        ‖iteratedDerivWithin j f (Ici a) (trialReflectionTime a i t)‖ := by
  rw [iteratedDeriv_trialReflection_left hj hf ht]
  simpa only [norm_smul, Real.norm_eq_abs] using
    (norm_sum_le Finset.univ fun i : Fin (k + 1) ↦
      (trialReflectionWeight i * trialReflectionNode i ^ j) •
        iteratedDerivWithin j f (Ici a) (trialReflectionTime a i t))

/-- An order-`j` bound on the original halfline gives a reflected bound with the explicit
sum of the absolute values of the order-`j` coefficients. -/
theorem norm_iteratedDeriv_trialReflection_left_le {k j : ℕ} (hj : j ≤ k)
    {a t M : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ k f (Ici a)) (ht : t ≤ a)
    (hM : ∀ x ∈ Ici a, ‖iteratedDerivWithin j f (Ici a) x‖ ≤ M) :
    ‖iteratedDeriv j (trialReflection k a f) t‖ ≤
      (∑ i : Fin (k + 1), |trialReflectionWeight i * trialReflectionNode i ^ j|) * M := by
  rw [Finset.sum_mul]
  refine (norm_iteratedDeriv_trialReflection_left_le_sum hj hf ht).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hM _ (trialReflectionTime_mem_Ici i ht)) (abs_nonneg _)

/-- A reflected time within distance `r` of the endpoint samples the original
halfline within distance `(k + 1) * r`. -/
theorem trialReflectionTime_mem_Icc {k : ℕ} (i : Fin (k + 1)) {a t r : ℝ}
    (ht : t ∈ Icc (a - r) a) :
    trialReflectionTime a i t ∈ Icc a (a + ((k : ℝ) + 1) * r) := by
  refine ⟨trialReflectionTime_mem_Ici i ht.2, ?_⟩
  have hi : (i.val : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have hd : a - t ≤ r := sub_le_comm.mp ht.1
  change trialReflectionTime a i t ≤ a + ((k : ℝ) + 1) * r
  calc
    trialReflectionTime a i t = a + ((i.val : ℝ) + 1) * (a - t) := by
      unfold trialReflectionTime trialReflectionNode
      ring
    _ ≤ a + ((k : ℝ) + 1) * r := by
      exact add_le_add (le_refl a)
        (mul_le_mul (add_le_add hi (le_refl (1 : ℝ))) hd (sub_nonneg.mpr ht.2)
          (add_nonneg (Nat.cast_nonneg _) zero_le_one))

/-- A derivative bound on the original strip of width `(k + 1) * r` controls
the same derivative on the reflected strip of width `r`. -/
theorem norm_iteratedDeriv_trialReflection_strip_le {k j : ℕ} (hj : j ≤ k)
    {a t r M : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ k f (Ici a))
    (ht : t ∈ Icc (a - r) a)
    (hM : ∀ x ∈ Icc a (a + ((k : ℝ) + 1) * r), ‖iteratedDerivWithin j f (Ici a) x‖ ≤ M) :
    ‖iteratedDeriv j (trialReflection k a f) t‖ ≤
      (∑ i : Fin (k + 1), |trialReflectionWeight i * trialReflectionNode i ^ j|) * M := by
  rw [Finset.sum_mul]
  refine (norm_iteratedDeriv_trialReflection_left_le_sum hj hf ht.2).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hM _ (trialReflectionTime_mem_Icc i ht)) (abs_nonneg _)

end NLW
