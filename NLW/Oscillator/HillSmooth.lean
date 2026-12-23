module

public import NLW.Oscillator.GapBasis
public import NLW.Oscillator.HillFundamental
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import NLW.Oscillator.HillParameter
import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-! # Spectral smoothness of the Hill transfer

For a continuous potential, the linear parameter-jet theorem gives smooth
dependence of the Hill evolution on frequency. An affine time change treats
either order of the two endpoints. Position and velocity divided by frequency
then give the smooth normalized transfer on the nonzero frequency line.
-/

public section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

private noncomputable def hillGeneratorJet (W : ℝ → ℝ) :
    ℕ → ℝ → ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)
  | 0, k, t => hillGenerator k (W t)
  | 1, k, _ => hillGeneratorParamDeriv k
  | 2, _, _ => hillGeneratorParamDerivTwo
  | _ + 3, _, _ => 0

private theorem continuous_hillGeneratorJet {W : ℝ → ℝ} (hW : Continuous W) (j : ℕ) :
    Continuous (fun q : ℝ × ℝ => hillGeneratorJet W j q.1 q.2) := by
  rcases j with _ | _ | _ | j
  · unfold hillGeneratorJet hillGenerator
    exact continuous_const.add
      (((continuous_fst.pow 2).add (hW.comp continuous_snd)).neg.smul continuous_const)
  · exact (continuous_iff_continuousAt.mpr
      fun k => (hasDerivAt_hillGeneratorParamDeriv k).continuousAt).comp continuous_fst
  · exact continuous_const
  · exact continuous_const

private theorem hasDerivAt_hillGeneratorJet (W : ℝ → ℝ) (j : ℕ) (k t : ℝ) :
    HasDerivAt (fun u => hillGeneratorJet W j u t) (hillGeneratorJet W (j + 1) k t) k := by
  rcases j with _ | _ | _ | j
  · exact hasDerivAt_hillGenerator_param k (W t)
  · exact hasDerivAt_hillGeneratorParamDeriv k
  · exact hasDerivAt_const k hillGeneratorParamDerivTwo
  · exact hasDerivAt_const k 0

variable {W : ℝ → ℝ} {a b k : ℝ}

/-- At any fixed final time, the phase trajectory with fixed initial state is
smooth to all orders on the entire real frequency line. -/
theorem contDiff_hillSolution_param (hW : Continuous W) (a b : ℝ) (z : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun u => hillSolution u hW a z b) := by
  let τ (s : ℝ) := a + (b - a) * s
  let L (j : ℕ) (u s : ℝ) := (b - a) • hillGeneratorJet W j u (τ s)
  let Y (u s : ℝ) := hillSolution u hW a z (τ s)
  have hτ (s : ℝ) : HasDerivAt τ (b - a) s := by
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (b - a)).const_add a)
  have hY (u s : ℝ) : HasDerivAt (Y u) (L 0 u s (Y u s)) s := by
    simpa only [Y, L, hillGeneratorJet, smul_apply, Function.comp_def] using
      (hasDerivAt_hillSolution (u := u) (a := a) hW z (τ s)).scomp s (hτ s)
  apply contDiff_iff_contDiffAt.mpr
  intro u
  have hl : u - 1 < u := sub_lt_self u zero_lt_one
  have hr : u < u + 1 := lt_add_of_pos_right u zero_lt_one
  have hbox := contDiffOn_infty_of_hasDerivAt_affine_ode
    (show (0 : ℝ) ≤ 1 from zero_le_one) (hl.trans hr)
    (L := L) (g := fun _ _ _ => 0) (Y := Y) (x₀ := z)
    (fun j => (((continuous_hillGeneratorJet hW j).comp
      (continuous_fst.prodMk ((continuous_iff_continuousAt.mpr
        fun s => (hτ s).continuousAt).comp continuous_snd))).const_smul (b - a)).continuousOn)
    (fun _ => continuousOn_const)
    (fun j v _ s _ => (hasDerivAt_hillGeneratorJet W j v (τ s)).const_smul (b - a))
    (fun _ v _ _ _ => hasDerivAt_const v 0)
    (fun v _ s _ => (hY v s).continuousAt.continuousWithinAt)
    (fun v _ => by simpa only [Y, τ, mul_zero, add_zero] using
      hill_solution_initial (u := v) (a := a) hW z)
    (fun v _ s _ => by simpa only [add_zero] using hY v s)
    1 ⟨zero_le_one, le_rfl⟩
  simpa only [Y, τ, mul_one, add_sub_cancel] using hbox.contDiffAt (Icc_mem_nhds hl hr)

/-- The fundamental matrix in position and velocity is globally smooth in frequency. -/
theorem contDiff_hillFundamentalMatrix (hW : Continuous W) (a b : ℝ) :
    ContDiff ℝ ∞ (fun u => hillFundamentalMatrix u hW a b) := by
  have h₀ := contDiff_hillSolution_param hW a b (1, 0)
  have h₁ := contDiff_hillSolution_param hW a b (0, 1)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact contDiff_fst.comp h₀
  · exact contDiff_fst.comp h₁
  · exact contDiff_snd.comp h₀
  · exact contDiff_snd.comp h₁

private theorem contDiffAt_matrix_mul {F G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hF : ContDiffAt ℝ ∞ F k) (hG : ContDiffAt ℝ ∞ G k) :
    ContDiffAt ℝ ∞ (fun u => F u * G u) k := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => ((contDiffAt_pi.mp (contDiffAt_pi.mp hF i) l).mul
    (contDiffAt_pi.mp (contDiffAt_pi.mp hG l) j))

private theorem contDiffAt_phaseScale {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f k) :
    ContDiffAt ℝ ∞ (fun u => (!![1, 0; 0, f u] : Matrix (Fin 2) (Fin 2) ℝ)) k := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact hf

/-- The frequency-normalized transfer is smooth at each nonzero frequency,
for arbitrary finite initial and final times. -/
theorem contDiffAt_normalizedHillTransfer (hW : Continuous W) (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun u => normalizedHillTransfer u hW a b) k := by
  have hid : ContDiffAt ℝ ∞ (fun u : ℝ => u) k := contDiffAt_id
  unfold normalizedHillTransfer
  exact contDiffAt_matrix_mul
    (contDiffAt_matrix_mul (contDiffAt_phaseScale (hid.inv hk))
      (contDiff_hillFundamentalMatrix hW a b).contDiffAt)
    (contDiffAt_phaseScale hid)

/-- For any fixed pair of finite endpoints, the normalized transfer is smooth
on the positive frequency axis. -/
theorem contDiffOn_normalizedHillTransfer (hW : Continuous W) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun u => normalizedHillTransfer u hW a b) (Ioi 0) :=
  fun _ hk => (contDiffAt_normalizedHillTransfer hW (mem_Ioi.mp hk).ne').contDiffWithinAt

end NLW
