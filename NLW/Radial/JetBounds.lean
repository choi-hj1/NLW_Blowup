module

public import NLW.Radial.JetCurve
public import NLW.Radial.WeightedJet
import Mathlib.Tactic.NormNum

/-! # Uniform higher derivative bounds in the radial jet box -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- Each weighted radius derivative of `κ * R` is bounded uniformly wherever
the admissible radial curve lies in the jet box. -/
theorem exists_bound_radial_weighted_iteratedDeriv (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {α L ξ : ℝ} {v : ℝ → ℝ}, 0 < α → 0 < L → 0 < ξ →
        (∀ s : ℝ, 0 < s →
          DifferentiableAt ℝ v s ∧ 0 < v s ∧ v s < 1 - α ∧ 0 < deriv v s ∧
            ((1 - (1 + 2 * α) * (v s) ^ 2) / (1 - (v s) ^ 2)) * deriv v s =
              2 * (1 - α) - 2 * v s * (Real.cosh s / Real.sinh s)) →
        radialJetCurve α L v ξ ∈ radialJetBox →
        |(L * radialKappa α L ξ) ^ n *
          iteratedDeriv n (fun s => radialKappa α L s * radialRatio α L v s) ξ| ≤ C := by
  let g := fun q : ℝ × ℝ × ℝ => 1 + q.1 * q.2.2
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.add (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))
  obtain ⟨C, hC, hbound⟩ := exists_bound_weighted_iteratedDeriv isOpen_radialJetDomain
    isCompact_radialJetBox radialJetBox_subset_domain contDiffOn_radialJetField hg.contDiffOn 1 n
  refine ⟨C, hC, fun {α L ξ v} hα hL hξ hv hbox => ?_⟩
  let Y := radialJetCurve α L v
  let τ := fun s => L * radialKappa α L s
  have hτ : 0 < τ ξ := mul_pos hL (radial_kappa_pos hα hL)
  have hτbox : τ ξ ≤ 1 / 16 := hbox.2.1
  have hτupper : τ ξ ≤ 1 := hτbox.trans (by norm_num)
  have hODE : ∀ᶠ s in 𝓝 ξ, DifferentiableAt ℝ Y s ∧ HasDerivAt τ (-2 * τ s) s ∧
      τ s • deriv Y s = radialJetField (Y s) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    obtain ⟨hvs, hvpos, hvupper, _, heq⟩ := hv s hs
    exact radial_jet_curve_equation hα hL hs hvs hvpos hvupper heq
  have hobs : (fun s => radialKappa α L s * radialRatio α L v s) =
      fun s => g (Y s) := funext (radial_kappa_mul_ratio_eq_one_add_jet hα hL v)
  rw [hobs]
  exact hbound Y τ ξ hbox hτ hτupper hODE

end NLW
