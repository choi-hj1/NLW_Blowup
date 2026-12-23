module

public import NLW.Acoustic.OuterChartDataFamily

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow corrections of the flat operator on pair profiles

Section 4.3, the proof of Lemma 4.5: the slow derivatives and the radial derivative of the roots act
on wave profiles with bounded coefficients. For `N ≥ 2457600` and `Λ ≥ 4`, the corrections of a pair
profile with bounded derivatives have bounded derivatives, uniformly over the family, with the loss
of two orders.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ}

/-- A family on the pair domain with uniformly bounded derivatives. -/
abbrev OuterChartPairBounded (n : ℕ) (g : P → OutgoingPairPoint → ℝ) : Prop :=
  OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) g

namespace OuterChartPairBounded

variable {f g : P → OutgoingPairPoint → ℝ}

theorem add' (hf : OuterChartPairBounded n f) (hg : OuterChartPairBounded n g) : OuterChartPairBounded n fun i p ↦ f i p + g i p :=
  hf.add hg (fun _ ↦ isOpen_outerChartPairDomain) fun _ ↦ subset_rfl

theorem mul' (hf : OuterChartPairBounded n f) (hg : OuterChartPairBounded n g) : OuterChartPairBounded n fun i p ↦ f i p * g i p :=
  hf.mul hg (fun _ ↦ isOpen_outerChartPairDomain) fun _ ↦ subset_rfl

theorem const' (c : ℝ) : OuterChartPairBounded n fun (_ : P) (_ : OutgoingPairPoint) ↦ c :=
  OuterChartJetBounded.const (c := fun _ ↦ c) fun _ ↦ le_rfl

theorem congr' (hg : OuterChartPairBounded n g) (h : ∀ i, EqOn (f i) (g i) outerChartPairDomain) :
    OuterChartPairBounded n f :=
  hg.congr (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl) h

theorem sum' {κ : Type*} (s : Finset κ) {F : κ → P → OutgoingPairPoint → ℝ}
    (hF : ∀ k ∈ s, OuterChartPairBounded n (F k)) : OuterChartPairBounded n fun i p ↦ ∑ k ∈ s, F k i p :=
  OuterChartJetBounded.sum s hF (fun _ ↦ isOpen_outerChartPairDomain) fun _ ↦ subset_rfl

/-- A derivative in a fixed direction. -/
theorem dir (hg : OuterChartPairBounded (n + 1) g) (b : OutgoingPairPoint) :
    OuterChartPairBounded n fun i p ↦ fderiv ℝ (g i) p b :=
  hg.slope.directional (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl) (fun _ ↦ b)
    fun _ ↦ le_rfl

theorem contDiffAt (hg : OuterChartPairBounded n g) (i : P) {p : OutgoingPairPoint}
    (hp : p ∈ outerChartPairDomain) : ContDiffAt ℝ ∞ (g i) p :=
  (hg.1 i).contDiffAt (isOpen_outerChartPairDomain.mem_nhds hp)

theorem hessian_eq {F : OutgoingPairPoint → ℝ} {p : OutgoingPairPoint} (hF : ContDiffAt ℝ ∞ F p)
    (b c : OutgoingPairPoint) :
    outgoingPairHessian F p b c = fderiv ℝ (fun q ↦ fderiv ℝ F q c) p b := by
  have hd := (hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const c), (hasFDerivAt_const (𝕜 := ℝ) c p).fderiv]
  simp [outgoingPairHessian, ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply]

/-- Two derivatives in fixed directions. -/
theorem hessian (hg : OuterChartPairBounded (n + 2) g) (b c : OutgoingPairPoint) :
    OuterChartPairBounded n fun i p ↦ outgoingPairHessian (g i) p b c :=
  ((hg.dir (n := n + 1) c).dir b).congr' fun i _ hp ↦ hessian_eq (hg.contDiffAt i hp) b c

/-- A bounded function of the radius near the closed interval. -/
theorem root (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (a : AngularIndex N) :
    OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ outgoingAngularRoot N Λ a p.1 := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  exact jetBounded_outerChartRadial (isOpen_outerChartBranch _ _) (fun _ ht ↦ mem_outerChartBranch hk.le ht.2)
    (contDiffOn_outerChartRoot hn)

/-- The radial derivative of a root. -/
theorem root_deriv (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (a : AngularIndex N) :
    OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ deriv (outgoingAngularRoot N Λ a) p.1 := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  exact jetBounded_outerChartRadial (isOpen_outerChartBranch _ _) (fun _ ht ↦ mem_outerChartBranch hk.le ht.2)
    ((contDiffOn_outerChartRoot hn).deriv_of_isOpen (isOpen_outerChartBranch _ _) (by simp))

theorem radius : OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ p.1 :=
  jetBounded_outerChartRadial isOpen_univ (subset_univ _) contDiffOn_id

/-- The phase rates of the two waves in a fixed direction. -/
theorem phaseRate (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (a : AngularIndex N) (v : OutgoingJetPoint) :
    OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ outgoingPairPhaseRate N Λ a p.1 v :=
  ((const' (outgoingPairAngleRate N a v)).add' ((root hN hΛ a).mul' (const' (-v.1)))).congr'
    fun _ p _ ↦ by
      change _ - _ * _ = _ + _ * -_
      ring

private theorem fast_eq (a b : AngularIndex N) (r : ℝ) (v : OutgoingJetPoint) :
    outgoingPairFast N Λ a b r v = outgoingPairPhaseRate N Λ a r v • (0, 0, 1, 0) +
      outgoingPairPhaseRate N Λ b r v • (0, 0, 0, 1) := by
  simp [outgoingPairFast, Prod.smul_mk]

private theorem bend_eq (a b : AngularIndex N) (r : ℝ) (v w : OutgoingJetPoint) :
    outgoingPairBend N Λ a b r v w =
      (deriv (outgoingAngularRoot N Λ a) r * (-(v.1 * w.1))) • (0, 0, 1, 0) +
        (deriv (outgoingAngularRoot N Λ b) r * (-(v.1 * w.1))) • (0, 0, 0, 1) := by
  simp only [outgoingPairBend, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, add_zero,
    zero_add, mul_one, mul_zero]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> dsimp only <;> ring

/-- The first correction for one pair of flat directions. -/
theorem first (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hg : OuterChartPairBounded (n + 2) g) (a b : AngularIndex N)
    (v v' w w' : OutgoingJetPoint) :
    OuterChartPairBounded n fun i p ↦ outgoingPairFirst N Λ a b (g i) p v v' w w' := by
  set s := outgoingPairSlow w w'
  set s' := outgoingPairSlow v v'
  have h₁ := ((phaseRate (P := P) (n := n) hN hΛ a v).mul' (hg.hessian (0, 0, 1, 0) s)).add'
    ((phaseRate hN hΛ b v).mul' (hg.hessian (0, 0, 0, 1) s))
  have h₂ := ((phaseRate (P := P) (n := n) hN hΛ a w).mul' (hg.hessian s' (0, 0, 1, 0))).add'
    ((phaseRate hN hΛ b w).mul' (hg.hessian s' (0, 0, 0, 1)))
  have hd (c : OutgoingPairPoint) : OuterChartPairBounded n fun i p ↦ fderiv ℝ (g i) p c :=
    (hg.dir (n := n + 1) c).mono (by omega)
  have h₃ := (((root_deriv (P := P) (n := n) hN hΛ a).mul' (const' (-(v.1 * w.1)))).mul'
    (hd (0, 0, 1, 0))).add' (((root_deriv hN hΛ b).mul' (const' (-(v.1 * w.1)))).mul'
      (hd (0, 0, 0, 1)))
  refine ((h₁.add' h₂).add' h₃).congr' fun i p _ ↦ ?_
  have e₁ (x y : ℝ) (c : OutgoingPairPoint) : outgoingPairHessian (g i) p
      (x • (0, 0, 1, 0) + y • (0, 0, 0, 1)) c =
      x * outgoingPairHessian (g i) p (0, 0, 1, 0) c +
        y * outgoingPairHessian (g i) p (0, 0, 0, 1) c := by
    unfold outgoingPairHessian
    rw [map_add, map_smul, map_smul]
    rfl
  have e₂ (x y : ℝ) (c : OutgoingPairPoint) : outgoingPairHessian (g i) p c
      (x • (0, 0, 1, 0) + y • (0, 0, 0, 1)) =
      x * outgoingPairHessian (g i) p c (0, 0, 1, 0) +
        y * outgoingPairHessian (g i) p c (0, 0, 0, 1) := by
    unfold outgoingPairHessian
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold outgoingPairFirst
  rw [fast_eq, fast_eq, bend_eq, e₁, e₂, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The first slow correction of the flat operator on a bounded pair profile. -/
theorem linearCorrection (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hg : OuterChartPairBounded (n + 2) g)
    (a b : AngularIndex N) :
    OuterChartPairBounded n fun i ↦ outgoingPairLinearCorrection N Λ a b (g i) := by
  have hr : OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ 2 * (p.1 - 1) :=
    ((const' 2).mul' (radius.add' (const' (-1)))).congr' fun _ p _ ↦ by ring
  have hs := sum' (Finset.univ : Finset (Fin 2)) fun k _ ↦ first hN hΛ hg a b
    (outgoingFlatAngular (10 * N) Λ k) (outgoingFlatSlow k) (outgoingFlatAngular (10 * N) Λ k)
      (outgoingFlatSlow k)
  refine (((hr.mul' (first hN hΛ hg a b outgoingFlatRadial 0 outgoingFlatRadial 0)).add'
    ((const' 2).mul' (first hN hΛ hg a b (outgoingFlatTime (10 * N)) 0 outgoingFlatRadial 0))).add'
      (hs.mul' (const' (1 / 2)))).congr' fun i p _ ↦ ?_
  unfold outgoingPairLinearCorrection
  ring

/-- The second slow correction of the flat operator on a bounded pair profile. -/
theorem quadraticCorrection (hg : OuterChartPairBounded (n + 2) g) :
    OuterChartPairBounded n fun i ↦ outgoingPairQuadraticCorrection (g i) := by
  have hr : OuterChartPairBounded n fun (_ : P) (p : OutgoingPairPoint) ↦ 2 * (p.1 - 1) :=
    ((const' 2).mul' (radius.add' (const' (-1)))).congr' fun _ p _ ↦ by ring
  have hs := sum' (Finset.univ : Finset (Fin 2)) fun k _ ↦
    hg.hessian (0, (outgoingFlatSlow k).2.1, 0, 0) (0, (outgoingFlatSlow k).2.1, 0, 0)
  refine ((hr.mul' (hg.hessian (1, 0, 0, 0) (1, 0, 0, 0))).add' (hs.mul' (const' (1 / 2)))).congr'
    fun i p _ ↦ ?_
  unfold outgoingPairQuadraticCorrection
  ring

end OuterChartPairBounded

end NLW
