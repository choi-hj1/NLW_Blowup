module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Constant-weight derivatives for a multiplicative observable -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factors multiplying the observable in its successive weighted derivatives. -/
@[expose] noncomputable def multiplicativeODEJet (F : E → E) (G : E → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun y =>
      G y * multiplicativeODEJet F G n y + fderiv ℝ (multiplicativeODEJet F G n) y (F y)

/-- The factors in the multiplicative derivative formula are smooth wherever
the vector field and the scalar rate are smooth. -/
theorem contDiffOn_multiplicativeODEJet {U : Set E} {F : E → E} {G : E → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) (n : ℕ) :
    ContDiffOn ℝ ∞ (multiplicativeODEJet F G n) U := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    exact (hG.mul ih).add ((ih.fderiv_of_isOpen hU (by simp)).clm_apply hF)

/-- A multiplicative observable and its weighted derivatives differ by smooth
factors along a local solution of the two constant-weight equations. -/
theorem eventually_weighted_iteratedDeriv_eq_mul_jet {U : Set E} {F : E → E} {G : E → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {Y : ℝ → E} {d : ℝ → ℝ} {r x : ℝ} (hY : Y x ∈ U)
    (hODE : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ Y s ∧ r • deriv Y s = F (Y s) ∧
      DifferentiableAt ℝ d s ∧ r * deriv d s = d s * G (Y s)) (n : ℕ) :
    (fun s => r ^ n * iteratedDeriv n d s) =ᶠ[𝓝 x]
      fun s => d s * multiplicativeODEJet F G n (Y s) := by
  have hYx : DifferentiableAt ℝ Y x := (mem_of_mem_nhds hODE).1
  have hYmem : ∀ᶠ s in 𝓝 x, Y s ∈ U :=
    hYx.continuousAt.eventually_mem (hU.mem_nhds hY)
  induction n with
  | zero => exact Eventually.of_forall (fun s => by simp [multiplicativeODEJet])
  | succ n ih =>
    let H := multiplicativeODEJet F G n
    have hH := contDiffOn_multiplicativeODEJet hU hF hG n
    filter_upwards [eventually_eventually_nhds.mpr ih, hYmem, hODE] with s hs hsU hsys
    obtain ⟨hYs, hFs, hds, hdsODE⟩ := hsys
    have heq : (fun u => r ^ n * iteratedDeriv n d u) =ᶠ[𝓝 s] fun u => d u * H (Y u) := hs
    have hD := ((hH.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasFDerivAt
    have hprod : deriv (fun u => d u * H (Y u)) s =
        deriv d s * H (Y s) + d s * fderiv ℝ H (Y s) (deriv Y s) :=
      (hds.hasDerivAt.fun_mul (hD.comp_hasDerivAt s hYs.hasDerivAt)).deriv
    have hmap : fderiv ℝ H (Y s) (F (Y s)) = r * fderiv ℝ H (Y s) (deriv Y s) := by
      rw [← hFs, map_smul]
      rfl
    change r ^ (n + 1) * iteratedDeriv (n + 1) d s =
      d s * (G (Y s) * H (Y s) + fderiv ℝ H (Y s) (F (Y s)))
    calc
      _ = r * deriv (fun u => r ^ n * iteratedDeriv n d u) s := by
        rw [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, mul_assoc]
      _ = r * (deriv d s * H (Y s) + d s * fderiv ℝ H (Y s) (deriv Y s)) := by
        rw [heq.deriv_eq, hprod]
      _ = (r * deriv d s) * H (Y s) + d s * (r * fderiv ℝ H (Y s) (deriv Y s)) := by ring
      _ = _ := by rw [hdsODE, ← hmap, mul_add, mul_assoc]

/-- On a compact subset of the smoothness domain, each weighted derivative
is bounded by a constant times the absolute value of the observable. The
constant is uniform in the weight and the local solution. -/
theorem exists_bound_weighted_iteratedDeriv_mul {U K : Set E} {F : E → E} {G : E → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U)
    (hG : ContDiffOn ℝ ∞ G U) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r x : ℝ) (Y : ℝ → E) (d : ℝ → ℝ), Y x ∈ K →
      (∀ᶠ s in 𝓝 x, DifferentiableAt ℝ Y s ∧ r • deriv Y s = F (Y s) ∧
        DifferentiableAt ℝ d s ∧ r * deriv d s = d s * G (Y s)) →
      |r ^ n * iteratedDeriv n d x| ≤ C * |d x| := by
  have hH := contDiffOn_multiplicativeODEJet hU hF hG n
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun r x Y d hx hODE => ?_⟩
  rw [(eventually_weighted_iteratedDeriv_eq_mul_jet hU hF hG (hKU hx) hODE n).eq_of_nhds,
    abs_mul, mul_comm |d x|]
  have hbound : |multiplicativeODEJet F G n (Y x)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (Y x) hx
  exact mul_le_mul_of_nonneg_right (hbound.trans (le_max_left _ _)) (abs_nonneg _)

end NLW
