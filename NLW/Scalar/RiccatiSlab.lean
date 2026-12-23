module

public import NLW.Scalar.SmoothFixed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth fixed points on a parameter slab

Contraction gives continuity, then the smooth implicit-function argument
and the linearized equation give smoothness and derivative estimates.
-/

public section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set ℝ} {F : ℝ × E → E} {g : ℝ → E}

omit [NormedSpace ℝ E] in
/-- Comparing two fixed-point equations bounds the change in the branch by the
change of the parameter slice at one of the fixed points. -/
theorem dist_fixed_point_le_of_lipschitzOnWith_half {p q : ℝ}
    (hp : g p = F (p, g p)) (hq : g q = F (q, g q))
    (hgp : g p ∈ closedBall (0 : E) 1) (hgq : g q ∈ closedBall (0 : E) 1)
    (hLip : LipschitzOnWith (1 / 2 : ℝ≥0) (fun v ↦ F (p, v))
      (closedBall (0 : E) 1)) :
    dist (g p) (g q) ≤ 2 * dist (F (p, g q)) (F (q, g q)) := by
  have hstep := lipschitzOnWith_iff_dist_le_mul.mp hLip (g p) hgp (g q) hgq
  push_cast at hstep
  have htri := dist_triangle (F (p, g p)) (F (p, g q)) (F (q, g q))
  rw [← hp] at htri
  rw [← hq] at htri ⊢
  rw [← hp] at hstep
  linarith only [htri, hstep]

omit [NormedSpace ℝ E] in
private theorem unit_closedBall_mem_nhds {v : E} (hv : ‖v‖ < 1) :
    closedBall (0 : E) 1 ∈ 𝓝 v :=
  mem_of_superset (isOpen_ball.mem_nhds (by
    rw [mem_ball, dist_zero_right]
    exact hv)) ball_subset_closedBall

/-- A branch of interior fixed points of half-contractions on the closed unit
ball is smooth on an open parameter set if the family is smooth at the graph. -/
theorem contDiffOn_fixed_point_of_lipschitzOnWith_half [CompleteSpace E]
    (hs : IsOpen s)
    (hF : ∀ p ∈ s, ContDiffAt ℝ ∞ F (p, g p))
    (hfix : ∀ p ∈ s, g p = F (p, g p))
    (hg : ∀ p ∈ s, ‖g p‖ < 1)
    (hLip : ∀ p ∈ s, LipschitzOnWith (1 / 2 : ℝ≥0) (fun v ↦ F (p, v))
      (closedBall (0 : E) 1)) :
    ContDiffOn ℝ ∞ g s := by
  intro q hq
  have hnear : ∀ᶠ p in 𝓝 q, p ∈ s := hs.mem_nhds hq
  have hmem (p : ℝ) (hp : p ∈ s) : g p ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact (hg p hp).le
  have hpair : ContinuousAt (fun p : ℝ ↦ (p, g q)) q :=
    continuousAt_id.prodMk continuousAt_const
  have hslice : ContinuousAt (fun p ↦ F (p, g q)) q :=
    (hF q hq).continuousAt.tendsto.comp hpair.tendsto
  have hcont : ContinuousAt g q := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hnear, Metric.tendsto_nhds.1 hslice (ε / 2) (half_pos hε)] with p hp herr
    have hdist := dist_fixed_point_le_of_lipschitzOnWith_half
      (hfix p hp) (hfix q hq) (hmem p hp) (hmem q hq) (hLip p hp)
    linarith only [hdist, herr]
  exact (contDiffAt_fixed_point_of_lipschitzOnWith (hF q hq) hcont
    (hnear.mono fun p hp ↦ hfix p hp) (unit_closedBall_mem_nhds (hg q hq)) (hLip q hq)
    (by norm_num)).contDiffWithinAt

/-- The branch derivative solves the linearized fixed-point equation with
inhomogeneous term obtained by differentiating only the parameter. -/
theorem deriv_fixed_point_eq {p : ℝ} (hF : DifferentiableAt ℝ F (p, g p))
    (hg : DifferentiableAt ℝ g p) (hfix : ∀ᶠ q in 𝓝 p, g q = F (q, g q)) :
    deriv g p =
      deriv (fun q ↦ F (q, g p)) p +
        fderiv ℝ (fun v ↦ F (p, v)) (g p) (deriv g p) := by
  let D := fderiv ℝ F (p, g p)
  have hgraph : HasDerivAt (fun q ↦ (q, g q)) (1, deriv g p) p :=
    (hasDerivAt_id p).prodMk hg.hasDerivAt
  have hparam : HasDerivAt (fun q ↦ (q, g p)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p (g p))
  have hD : HasFDerivAt F D (p, g p) := hF.hasFDerivAt
  have htotal := ((hD.comp_hasDerivAt p hgraph).congr_of_eventuallyEq hfix).deriv
  have hpartial : deriv (fun q ↦ F (q, g p)) p = D (1, 0) :=
    (hD.comp_hasDerivAt p hparam).deriv
  have hslice : fderiv ℝ (fun v ↦ F (p, v)) (g p) =
      D.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hD.comp (g p) (hasFDerivAt_prodMk_right p (g p))).fderiv
  calc
    deriv g p = D (1, deriv g p) := htotal
    _ = _ := by
      rw [hpartial, hslice]
      exact (D.comp_inl_add_comp_inr (1, deriv g p)).symm

/-- The derivative is the inverse of identity minus the state derivative
applied to the partial parameter derivative. -/
theorem deriv_fixed_point_eq_inverse {p : ℝ} [CompleteSpace E]
    (hF : DifferentiableAt ℝ F (p, g p)) (hg : DifferentiableAt ℝ g p)
    (hfix : ∀ᶠ q in 𝓝 p, g q = F (q, g q))
    (hsmall : ‖fderiv ℝ (fun v ↦ F (p, v)) (g p)‖ < 1) :
    deriv g p = (ContinuousLinearEquiv.ofUnit (Units.oneSub _ hsmall)).symm
      (deriv (fun q ↦ F (q, g p)) p) := by
  apply (ContinuousLinearEquiv.ofUnit (Units.oneSub _ hsmall)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change deriv g p - fderiv ℝ (fun v ↦ F (p, v)) (g p) (deriv g p) =
    deriv (fun q ↦ F (q, g p)) p
  exact sub_eq_of_eq_add (deriv_fixed_point_eq hF hg hfix)

/-- A solution of the linearized equation for a half-contraction is
bounded by twice the norm of its inhomogeneous term. -/
theorem norm_le_two_mul_of_eq_add_apply {B : E →L[ℝ] E} {u a : E}
    (hB : ‖B‖ ≤ 1 / 2) (hu : u = a + B u) : ‖u‖ ≤ 2 * ‖a‖ := by
  have hBu := B.le_opNorm u
  have hsum := norm_add_le a (B u)
  rw [← hu] at hsum
  have h := mul_le_mul_of_nonneg_right hB (norm_nonneg u)
  linarith only [hBu, hsum, h]

/-- A bound for the partial parameter derivative gives twice that bound for
the derivative of the branch on the open slab. -/
theorem norm_deriv_fixed_point_le_of_lipschitzOnWith_half [CompleteSpace E]
    (hs : IsOpen s)
    (hF : ∀ p ∈ s, ContDiffAt ℝ ∞ F (p, g p))
    (hfix : ∀ p ∈ s, g p = F (p, g p))
    (hg : ∀ p ∈ s, ‖g p‖ < 1)
    (hLip : ∀ p ∈ s, LipschitzOnWith (1 / 2 : ℝ≥0) (fun v ↦ F (p, v))
      (closedBall (0 : E) 1))
    {p C : ℝ} (hp : p ∈ s) (hC : ‖deriv (fun q ↦ F (q, g p)) p‖ ≤ C) :
    ‖deriv g p‖ ≤ 2 * C := by
  have hB := norm_fderiv_slice_le_of_lipschitzOnWith (F := F) (p := p)
    (unit_closedBall_mem_nhds (hg p hp)) (hLip p hp)
  push_cast at hB
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ s := hs.mem_nhds hp
  have hdiff := (contDiffOn_fixed_point_of_lipschitzOnWith_half hs hF hfix hg hLip p hp).contDiffAt hnear
  have heq := deriv_fixed_point_eq ((hF p hp).differentiableAt (by simp))
    (hdiff.differentiableAt (by simp)) (hnear.mono fun q hq ↦ hfix q hq)
  exact (norm_le_two_mul_of_eq_add_apply hB heq).trans (mul_le_mul_of_nonneg_left hC (by norm_num))


/-- The order-n derivative for the real vector field k ∂ₖ. -/
@[expose] noncomputable def iteratedLogDeriv (n : ℕ) (f : ℝ → E) : ℝ → E :=
  match n with
  | 0 => f
  | m + 1 => fun k ↦ k • deriv (iteratedLogDeriv m f) k

/-- The logarithmic derivative of order zero is the original function. -/
@[simp] theorem iteratedLogDeriv_zero (f : ℝ → E) : iteratedLogDeriv 0 f = f := rfl

/-- The next logarithmic derivative applies k ∂ₖ to the current derivative. -/
theorem iteratedLogDeriv_succ (n : ℕ) (f : ℝ → E) (k : ℝ) :
    iteratedLogDeriv (n + 1) f k = k • deriv (iteratedLogDeriv n f) k := rfl

/-- Every logarithmic derivative of a smooth function is smooth on the open set. -/
theorem contDiffOn_iteratedLogDeriv (hs : IsOpen s) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) : ContDiffOn ℝ ∞ (iteratedLogDeriv n f) s := by
  induction n with
  | zero => simpa only [iteratedLogDeriv_zero] using hf
  | succ n ih =>
    exact contDiff_id.contDiffOn.smul ((contDiffOn_infty_iff_deriv_of_isOpen hs).mp ih).2

private theorem differentiableAt_iteratedLogDeriv (hs : IsOpen s) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    DifferentiableAt ℝ (iteratedLogDeriv n f) k := by
  have h := (contDiffOn_iteratedLogDeriv hs hf n k hk).contDiffAt (hs.mem_nhds hk)
  exact h.differentiableAt (by simp)

variable {B : ℝ → E →L[ℝ] E →L[ℝ] E} {c : E}

private noncomputable def riccatiTerm (B : ℝ → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ → E) (i : ℕ × ℕ × ℕ) (k : ℝ) : E :=
  iteratedLogDeriv i.1 B k (iteratedLogDeriv i.2.1 u k) (iteratedLogDeriv i.2.2 u k)

private def riccatiTermSucc (i : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  [(i.1 + 1, i.2.1, i.2.2), (i.1, i.2.1 + 1, i.2.2), (i.1, i.2.1, i.2.2 + 1)]

private noncomputable def riccatiSum (B : ℝ → E →L[ℝ] E →L[ℝ] E)
    (u : ℝ → E) (L : List (ℕ × ℕ × ℕ)) (k : ℝ) : E :=
  (L.map (fun i ↦ riccatiTerm B u i k)).sum

private theorem hasDerivAt_riccatiTerm (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) {k : ℝ} (hk : k ∈ s) (i : ℕ × ℕ × ℕ) :
    HasDerivAt (riccatiTerm B u i) (deriv (riccatiTerm B u i) k) k :=
  (((differentiableAt_iteratedLogDeriv hs hB i.1 hk).clm_apply
    (differentiableAt_iteratedLogDeriv hs hu i.2.1 hk)).clm_apply
    (differentiableAt_iteratedLogDeriv hs hu i.2.2 hk)).hasDerivAt

private theorem smul_deriv_riccatiTerm (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) {k : ℝ} (hk : k ∈ s) (i : ℕ × ℕ × ℕ) :
    k • deriv (riccatiTerm B u i) k = riccatiSum B u (riccatiTermSucc i) k := by
  have hb := (differentiableAt_iteratedLogDeriv hs hB i.1 hk).hasDerivAt
  have hx := (differentiableAt_iteratedLogDeriv hs hu i.2.1 hk).hasDerivAt
  have hy := (differentiableAt_iteratedLogDeriv hs hu i.2.2 hk).hasDerivAt
  conv_lhs => unfold riccatiTerm
  rw [((hb.clm_apply hx).clm_apply hy).deriv]
  simp only [riccatiSum, riccatiTermSucc, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, riccatiTerm, iteratedLogDeriv_succ, smul_add,
    add_apply, smul_apply, map_smul]
  abel

private theorem hasDerivAt_riccatiSum (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) {k : ℝ} (hk : k ∈ s)
    (L : List (ℕ × ℕ × ℕ)) :
    HasDerivAt (riccatiSum B u L) (deriv (riccatiSum B u L) k) k := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ ↦ (0 : E)) (deriv (fun _ ↦ (0 : E)) k) k
    exact (hasDerivAt_const k (0 : E)).differentiableAt.hasDerivAt
  | cons i L ih =>
    have h := (hasDerivAt_riccatiTerm hs hB hu hk i).add ih
    have heq : riccatiSum B u (i :: L) = riccatiTerm B u i + riccatiSum B u L :=
      rfl
    rw [heq, h.deriv]
    exact h

private theorem smul_deriv_riccatiSum (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u s) {k : ℝ} (hk : k ∈ s)
    (L : List (ℕ × ℕ × ℕ)) :
    k • deriv (riccatiSum B u L) k = riccatiSum B u (L.flatMap riccatiTermSucc) k := by
  induction L with
  | nil =>
    change k • deriv (fun _ ↦ (0 : E)) k = 0
    rw [deriv_const, smul_zero]
  | cons i L ih =>
    have h := (hasDerivAt_riccatiTerm hs hB hu hk i).add
      (hasDerivAt_riccatiSum hs hB hu hk L)
    have heq : riccatiSum B u (i :: L) = riccatiTerm B u i + riccatiSum B u L :=
      rfl
    rw [heq, h.deriv, smul_add, smul_deriv_riccatiTerm hs hB hu hk, ih]
    simp only [riccatiSum, List.flatMap_cons, List.map_append, List.sum_append]

/- Each triple records the derivative orders on the coefficient and its two arguments.
The list retains multiplicity and excludes the two top-order state terms. -/
private def riccatiLowerTerms : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 0, 0)]
  | n + 1 =>
    [(1, n + 1, 0), (0, n + 1, 1), (1, 0, n + 1), (0, 1, n + 1)] ++
      (riccatiLowerTerms n).flatMap riccatiTermSucc

private theorem riccatiLowerTerms_lt {n : ℕ} {i : ℕ × ℕ × ℕ}
    (hi : i ∈ riccatiLowerTerms n) : i.2.1 < n + 1 ∧ i.2.2 < n + 1 := by
  induction n generalizing i with
  | zero =>
    simp only [riccatiLowerTerms, List.mem_singleton] at hi
    subst i
    decide
  | succ n ih =>
    simp only [riccatiLowerTerms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hi
    rcases hi with hi | ⟨j, hj, hij⟩
    · rcases hi with rfl | rfl | rfl | rfl <;> constructor <;> dsimp <;> omega
    · obtain ⟨h₁, h₂⟩ := ih hj
      simp only [riccatiTermSucc, List.mem_cons, List.not_mem_nil, or_false] at hij
      rcases hij with rfl | rfl | rfl <;> constructor <;> dsimp <;> omega

private theorem iteratedLogDeriv_add_const (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s)
    (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv (n + 1) (fun q ↦ c + g q) k = iteratedLogDeriv (n + 1) g k := by
  induction n generalizing k with
  | zero =>
    simp only [iteratedLogDeriv_succ, iteratedLogDeriv_zero]
    have hd : HasDerivAt (fun q ↦ c + g q) (0 + deriv g k) k :=
      (hasDerivAt_const k c).add (differentiableAt_iteratedLogDeriv hs hg 0 hk).hasDerivAt
    rw [hd.deriv, zero_add]
  | succ n ih =>
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ]
    congr 1
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have heq : iteratedLogDeriv (n + 1) (fun q ↦ c + g q) =ᶠ[𝓝 k]
        iteratedLogDeriv (n + 1) g := hnear.mono fun _ hq ↦ ih hq
    have hd := (differentiableAt_iteratedLogDeriv hs hg (n + 1) hk).hasDerivAt
    exact (hd.congr_of_eventuallyEq heq).deriv

private theorem iteratedLogDeriv_quadratic_eq (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    (hg : ContDiffOn ℝ ∞ g s)
    (hfix : ∀ k ∈ s, g k = B k (c + g k) (c + g k)) (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    let u := fun q ↦ c + g q
    iteratedLogDeriv (n + 1) g k =
      riccatiTerm B u (0, n + 1, 0) k + riccatiTerm B u (0, 0, n + 1) k +
        riccatiSum B u (riccatiLowerTerms n) k := by
  let u := fun q ↦ c + g q
  have hu : ContDiffOn ℝ ∞ u s := contDiff_const.contDiffOn.add hg
  change iteratedLogDeriv (n + 1) g k =
    riccatiTerm B u (0, n + 1, 0) k + riccatiTerm B u (0, 0, n + 1) k +
      riccatiSum B u (riccatiLowerTerms n) k
  induction n generalizing k with
  | zero =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have heq : g =ᶠ[𝓝 k] riccatiTerm B u (0, 0, 0) := hnear.mono hfix
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_zero,
      ((hasDerivAt_riccatiTerm hs hB hu hk (0, 0, 0)).congr_of_eventuallyEq heq).deriv,
      smul_deriv_riccatiTerm hs hB hu hk]
    simp only [riccatiTermSucc, riccatiLowerTerms, riccatiSum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
    abel
  | succ n ih =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have heq : iteratedLogDeriv (n + 1) g =ᶠ[𝓝 k] fun q ↦
        riccatiTerm B u (0, n + 1, 0) q + riccatiTerm B u (0, 0, n + 1) q +
          riccatiSum B u (riccatiLowerTerms n) q :=
      hnear.mono fun _ hq ↦ ih hq
    have h := ((hasDerivAt_riccatiTerm hs hB hu hk (0, n + 1, 0)).add
      (hasDerivAt_riccatiTerm hs hB hu hk (0, 0, n + 1))).add
      (hasDerivAt_riccatiSum hs hB hu hk (riccatiLowerTerms n))
    rw [iteratedLogDeriv_succ, (h.congr_of_eventuallyEq heq).deriv, smul_add, smul_add,
      smul_deriv_riccatiTerm hs hB hu hk, smul_deriv_riccatiTerm hs hB hu hk,
      smul_deriv_riccatiSum hs hB hu hk]
    simp only [riccatiTermSucc, riccatiLowerTerms, riccatiSum, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, Nat.zero_add]
    abel


private theorem hasFDerivAt_quadratic_slice (A : E →L[ℝ] E →L[ℝ] E) (v : E) :
    HasFDerivAt (fun x ↦ A (c + x) (c + x))
      (A.flip (c + v) + A (c + v)) v := by
  have hshift : HasFDerivAt (fun x ↦ c + x) (ContinuousLinearMap.id ℝ E) v := by
    change HasFDerivAt ((fun _ ↦ c) + id) (ContinuousLinearMap.id ℝ E) v
    simpa only [zero_add] using (hasFDerivAt_const c v).add (hasFDerivAt_id v)
  have hlin : HasFDerivAt (fun x ↦ A (c + x)) A v := by
    change HasFDerivAt (A ∘ fun x ↦ c + x) A v
    simpa only [ContinuousLinearMap.comp_id] using A.hasFDerivAt.comp v hshift
  simpa only [ContinuousLinearMap.comp_id, add_comm] using hlin.clm_apply hshift

private theorem riccatiSum_norm_le (L : List (ℕ × ℕ × ℕ)) {u : ℝ → E} {w : ℝ → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k)
    (hB : ∀ n, ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv n B k‖ ≤ C * w k)
    (hu₁ : ∀ i ∈ L, ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv i.2.1 u k‖ ≤ C)
    (hu₂ : ∀ i ∈ L, ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv i.2.2 u k‖ ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖riccatiSum B u L k‖ ≤ C * w k := by
  induction L with
  | nil =>
    exact ⟨0, le_rfl, fun k _ ↦ by simp only [riccatiSum, List.map_nil, List.sum_nil,
      norm_zero, zero_mul, le_refl]⟩
  | cons i L ih =>
    obtain ⟨C, hC, hsum⟩ := ih
      (fun j hj ↦ hu₁ j (List.mem_cons_of_mem _ hj))
      (fun j hj ↦ hu₂ j (List.mem_cons_of_mem _ hj))
    obtain ⟨M, hM, hcoeff⟩ := hB i.1
    obtain ⟨X, hX, hx⟩ := hu₁ i List.mem_cons_self
    obtain ⟨Y, hY, hy⟩ := hu₂ i List.mem_cons_self
    refine ⟨M * X * Y + C, add_nonneg (mul_nonneg (mul_nonneg hM hX) hY) hC, ?_⟩
    intro k hk
    have hterm : ‖riccatiTerm B u i k‖ ≤ M * X * Y * w k := by
      calc
        _ ≤ ‖iteratedLogDeriv i.1 B k‖ * ‖iteratedLogDeriv i.2.1 u k‖ *
            ‖iteratedLogDeriv i.2.2 u k‖ := (iteratedLogDeriv i.1 B k).le_opNorm₂ _ _
        _ ≤ (M * w k) * X * Y :=
          mul_le_mul (mul_le_mul (hcoeff k hk) (hx k hk) (norm_nonneg _)
            (mul_nonneg hM (hw k hk))) (hy k hk) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM (hw k hk)) hX)
        _ = _ := by ring
    calc
      _ ≤ ‖riccatiTerm B u i k‖ + ‖riccatiSum B u L k‖ := norm_add_le _ _
      _ ≤ M * X * Y * w k + C * w k := add_le_add hterm (hsum k hk)
      _ = _ := (add_mul _ _ _).symm

/-- All logarithmic derivatives of a quadratic fixed-point branch inherit a
bounded nonnegative decay scale from the derivatives of its bilinear coefficient.
The branch starts only as a function taking interior fixed-point values. -/
theorem contDiffOn_and_iteratedLogDeriv_bound_of_quadratic_fixed_point [CompleteSpace E]
    (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    (hfix : ∀ k ∈ s, g k = B k (c + g k) (c + g k))
    (hg : ∀ k ∈ s, ‖g k‖ < 1)
    (hLip : ∀ k ∈ s, LipschitzOnWith (1 / 2 : ℝ≥0) (fun v ↦ B k (c + v) (c + v))
      (closedBall (0 : E) 1))
    {w : ℝ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k ∧ w k ≤ 1)
    (hBw : ∀ n, ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv n B k‖ ≤ C * w k) :
    ContDiffOn ℝ ∞ g s ∧
      ∀ n, ∃ C ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv n g k‖ ≤ C * w k := by
  let F : ℝ × E → E := fun z ↦ B z.1 (c + z.2) (c + z.2)
  have hF (k : ℝ) (hk : k ∈ s) : ContDiffAt ℝ ∞ F (k, g k) := by
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × E ↦ B z.1) (k, g k) :=
      ((hB k hk).contDiffAt (hs.mem_nhds hk)).comp (k, g k) contDiff_fst.contDiffAt
    have hv : ContDiffAt ℝ ∞ (fun z : ℝ × E ↦ c + z.2) (k, g k) :=
      contDiff_const.contDiffAt.add contDiff_snd.contDiffAt
    exact (hb.clm_apply hv).clm_apply hv
  have hgs := contDiffOn_fixed_point_of_lipschitzOnWith_half (F := F) hs hF hfix hg hLip
  refine ⟨hgs, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨M, hM, hMbound⟩ := hBw 0
      refine ⟨M * (‖c‖ + 1) * (‖c‖ + 1), by positivity, ?_⟩
      intro k hk
      have hu : ‖c + g k‖ ≤ ‖c‖ + 1 :=
        (norm_add_le _ _).trans (add_le_add le_rfl (hg k hk).le)
      rw [iteratedLogDeriv_zero, hfix k hk]
      calc
        _ ≤ ‖B k‖ * ‖c + g k‖ * ‖c + g k‖ := (B k).le_opNorm₂ _ _
        _ ≤ (M * w k) * (‖c‖ + 1) * (‖c‖ + 1) :=
          mul_le_mul (mul_le_mul (hMbound k hk) hu (norm_nonneg _)
            (mul_nonneg hM (hw k hk).1)) hu (norm_nonneg _)
            (mul_nonneg (mul_nonneg hM (hw k hk).1) (by positivity))
        _ = _ := by ring
    | succ n =>
      let u := fun q ↦ c + g q
      have hlower (j : ℕ) (hj : j < n + 1) :
          ∃ X ≥ (0 : ℝ), ∀ k ∈ s, ‖iteratedLogDeriv j u k‖ ≤ X := by
        cases j with
        | zero =>
          exact ⟨‖c‖ + 1, by positivity, fun k hk ↦
            (norm_add_le _ _).trans (add_le_add le_rfl (hg k hk).le)⟩
        | succ j =>
          obtain ⟨X, hX, hXbound⟩ := ih (j + 1) hj
          refine ⟨X, hX, fun k hk ↦ ?_⟩
          rw [show iteratedLogDeriv (j + 1) u k = iteratedLogDeriv (j + 1) g k from
            iteratedLogDeriv_add_const hs hgs j hk]
          exact (hXbound k hk).trans (mul_le_of_le_one_right hX (hw k hk).2)
      obtain ⟨M, hM, hMbound⟩ := riccatiSum_norm_le (riccatiLowerTerms n)
        (fun k hk ↦ (hw k hk).1) hBw
        (fun _ hi ↦ hlower _ (riccatiLowerTerms_lt hi).1)
        (fun _ hi ↦ hlower _ (riccatiLowerTerms_lt hi).2)
      refine ⟨2 * M, mul_nonneg (by norm_num) hM, fun k hk ↦ ?_⟩
      have hstate := hasFDerivAt_quadratic_slice (c := c) (B k) (g k)
      have hsmall := norm_fderiv_slice_le_of_lipschitzOnWith (F := F) (p := k)
        (unit_closedBall_mem_nhds (hg k hk)) (hLip k hk)
      change ‖fderiv ℝ (fun x ↦ B k (c + x) (c + x)) (g k)‖ ≤ _ at hsmall
      rw [hstate.fderiv] at hsmall
      push_cast at hsmall
      have heq := iteratedLogDeriv_quadratic_eq hs hB hgs hfix n hk
      change iteratedLogDeriv (n + 1) g k =
        riccatiTerm B u (0, n + 1, 0) k + riccatiTerm B u (0, 0, n + 1) k +
          riccatiSum B u (riccatiLowerTerms n) k at heq
      have htop : iteratedLogDeriv (n + 1) u k = iteratedLogDeriv (n + 1) g k :=
        iteratedLogDeriv_add_const hs hgs n hk
      simp only [riccatiTerm, iteratedLogDeriv_zero, htop] at heq
      have hlinear : iteratedLogDeriv (n + 1) g k =
          riccatiSum B u (riccatiLowerTerms n) k +
            ((B k).flip (c + g k) + B k (c + g k)) (iteratedLogDeriv (n + 1) g k) := by
        rw [add_apply, ContinuousLinearMap.flip_apply]
        exact heq.trans (add_comm _ _)
      calc
        _ ≤ 2 * ‖riccatiSum B u (riccatiLowerTerms n) k‖ :=
          norm_le_two_mul_of_eq_add_apply hsmall hlinear
        _ ≤ 2 * (M * w k) := mul_le_mul_of_nonneg_left (hMbound k hk) (by norm_num)
        _ = _ := (mul_assoc _ _ _).symm

end NLW
