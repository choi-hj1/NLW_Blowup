module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Weighted derivatives along a smooth vector field -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State-space expressions for the weighted ordinary derivatives of an observable
along a curve solving `τ • Y' = F ∘ Y` with `τ' = -2 * τ`. -/
@[expose] noncomputable def weightedODEJet (F : E → E) (g : E → ℝ) :
    ℕ → ℝ × E → ℝ
  | 0 => fun q => g q.2
  | n + 1 => fun q =>
      fderiv ℝ (weightedODEJet F g n) q (-2 * q.1 ^ 2, F q.2) +
        2 * (n : ℝ) * q.1 * weightedODEJet F g n q

/-- The state-space expressions for the weighted derivatives are smooth on the
common open smoothness domain of the vector field and the observable. -/
theorem contDiffOn_weightedODEJet {U : Set E} {F : E → E} {g : E → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ContDiffOn ℝ ∞ (weightedODEJet F g n) (univ ×ˢ U) := by
  have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × E => F q.2) (univ ×ˢ U) :=
    hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
  have hfst : ContDiff ℝ ∞ (fun q : ℝ × E => -2 * q.1 ^ 2) :=
    contDiff_const.mul (contDiff_fst.pow 2)
  have hfield :
      ContDiffOn ℝ ∞ (fun q : ℝ × E => (-2 * q.1 ^ 2, F q.2)) (univ ×ˢ U) :=
    hfst.contDiffOn.prodMk hsnd
  induction n with
  | zero => exact hg.comp contDiff_snd.contDiffOn fun _ hq => hq.2
  | succ n ih =>
    have hD := ih.fderiv_of_isOpen (isOpen_univ.prod hU) (m := ∞) (by simp)
    exact (hD.clm_apply hfield).add ((contDiffOn_const.mul contDiff_fst.contDiffOn).mul ih)

private theorem hasDerivAt_weight_pow {τ : ℝ → ℝ} {x : ℝ}
    (hτ : HasDerivAt τ (-2 * τ x) x) (n : ℕ) :
    HasDerivAt (fun s ↦ τ s ^ n) (-(2 * (n : ℝ)) * τ x ^ n) x := by
  have h := hτ.fun_pow n
  convert h using 1
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ, pow_succ (τ x)]
    simp only [Nat.add_sub_cancel]
    ring

/-- The weighted ordinary derivatives agree locally with the state-space expressions
along any differentiable curve satisfying the weighted ODE near the base point. -/
theorem eventually_weighted_iteratedDeriv_eq {U : Set E} {F : E → E} {g : E → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hg : ContDiffOn ℝ ∞ g U)
    {Y : ℝ → E} {τ : ℝ → ℝ} {x : ℝ} (hY : Y x ∈ U) (hτ : 0 < τ x)
    (hODE : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ Y s ∧ HasDerivAt τ (-2 * τ s) s ∧
      τ s • deriv Y s = F (Y s)) (n : ℕ) :
    (fun s ↦ τ s ^ n * iteratedDeriv n (fun r ↦ g (Y r)) s) =ᶠ[𝓝 x]
      fun s ↦ weightedODEJet F g n (τ s, Y s) := by
  obtain ⟨hYx, hτx, _⟩ := mem_of_mem_nhds hODE
  have hYmem : ∀ᶠ s in 𝓝 x, Y s ∈ U :=
    hYx.continuousAt.eventually_mem (hU.mem_nhds hY)
  have hτpos : ∀ᶠ s in 𝓝 x, 0 < τ s :=
    continuousAt_const.eventually_lt hτx.continuousAt hτ
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun s ↦ by simp [weightedODEJet])
  | succ n ih =>
    let H := weightedODEJet F g n
    let G := iteratedDeriv n (fun r ↦ g (Y r))
    have hH := contDiffOn_weightedODEJet hU hF hg n
    filter_upwards [eventually_eventually_nhds.mpr ih, hYmem, hτpos, hODE]
      with s hs hsU hspos hsODE
    obtain ⟨hYs, hτs, hFs⟩ := hsODE
    have heq : (fun r ↦ τ r ^ n * G r) =ᶠ[𝓝 s] fun r ↦ H (τ r, Y r) := hs
    have hp := hasDerivAt_weight_pow hτs n
    have hqU : (τ s, Y s) ∈ univ ×ˢ U := ⟨mem_univ _, hsU⟩
    have hD := ((hH.contDiffAt ((isOpen_univ.prod hU).mem_nhds hqU)).differentiableAt
      (by simp)).hasFDerivAt
    have hc := hD.comp_hasDerivAt s (hτs.prodMk hYs.hasDerivAt)
    have hq : G =ᶠ[𝓝 s] (fun r ↦ H (τ r, Y r) / τ r ^ n) := by
      filter_upwards [heq, continuousAt_const.eventually_lt hτs.continuousAt hspos]
        with r hr hrpos
      exact (eq_div_iff (pow_ne_zero n hrpos.ne')).mpr ((mul_comm _ _).trans hr)
    have hG : DifferentiableAt ℝ G s :=
      (hc.differentiableAt.div hp.differentiableAt
        (pow_ne_zero n hspos.ne')).congr_of_eventuallyEq hq
    have hprod := (hp.fun_mul hG.hasDerivAt).deriv.symm.trans (heq.deriv_eq.trans hc.deriv)
    have hvec : (-2 * τ s ^ 2, F (Y s)) = τ s • (-2 * τ s, deriv Y s) := by
      rw [← hFs]
      congr 1
      change -2 * τ s ^ 2 = τ s * (-2 * τ s)
      ring
    have hval : τ s ^ n * G s = H (τ s, Y s) := heq.eq_of_nhds
    change τ s ^ (n + 1) * iteratedDeriv (n + 1) (fun r ↦ g (Y r)) s =
      fderiv ℝ H (τ s, Y s) (-2 * τ s ^ 2, F (Y s)) +
        2 * (n : ℝ) * τ s * H (τ s, Y s)
    rw [iteratedDeriv_succ, hvec, map_smul, ← hval, pow_succ]
    change τ s ^ n * τ s * deriv G s =
      τ s * fderiv ℝ H (τ s, Y s) (-2 * τ s, deriv Y s) +
        2 * (n : ℝ) * τ s * (τ s ^ n * G s)
    linear_combination τ s * hprod

/-- On a compact subset of the smoothness domain and for bounded weights, each
weighted derivative has a bound uniform over all local solutions of the weighted ODE. -/
theorem exists_bound_weighted_iteratedDeriv {U K : Set E} {F : E → E} {g : E → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U)
    (hg : ContDiffOn ℝ ∞ g U) (M : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ → E) (τ : ℝ → ℝ) (x : ℝ), Y x ∈ K → 0 < τ x →
      τ x ≤ M →
      (∀ᶠ s in 𝓝 x, DifferentiableAt ℝ Y s ∧ HasDerivAt τ (-2 * τ s) s ∧
        τ s • deriv Y s = F (Y s)) →
      |τ x ^ n * iteratedDeriv n (fun s ↦ g (Y s)) x| ≤ C := by
  have hc := contDiffOn_weightedODEJet hU hF hg n
  have hsub : Icc (0 : ℝ) M ×ˢ K ⊆ univ ×ˢ U := fun _ hq => ⟨mem_univ _, hKU hq.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hc.continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun Y τ x hx hτ hτM hODE ↦ ?_⟩
  rw [(eventually_weighted_iteratedDeriv_eq hU hF hg (hKU hx) hτ hODE n).eq_of_nhds]
  exact (by simpa only [Real.norm_eq_abs] using hC (τ x, Y x) ⟨⟨hτ.le, hτM⟩, hx⟩ :
    |weightedODEJet F g n (τ x, Y x)| ≤ C).trans (le_max_left _ _)

end NLW
