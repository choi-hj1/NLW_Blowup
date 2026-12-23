module

public import NLW.Acoustic.JetParameter
public import NLW.Acoustic.SmallParameter

/-! # Uniform small-parameter bounds for the acoustic jet formulas

On compact sets of jets and normalized parameters with nonzero radial entry,
the scaled-minus-model residual is linear in the size of the scaling parameter
in every fixed derivative order.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW.AcousticJetParameters

/-- The jet and the three parameters held in the domain of the residual when the
scaling parameter is fixed, in the order jet, `L`, `κ`, `δ`. -/
abbrev Base := (Fin 14 → ℝ) × ℝ × ℝ × ℝ

/-- Append the scaling parameter to the jet and the other parameters. -/
@[expose] def withAlpha (α : ℝ) (x : Base) : AcousticJetParameters :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2, α)

/-- Scaled-minus-model acoustic residual at a fixed scaling parameter. -/
@[expose] noncomputable def rhsDifference (α : ℝ) (x : Base) : ℝ :=
  scaledRhs (withAlpha α x) - modelRhs (withAlpha α x)

private theorem contDiff_withAlpha :
    ContDiff ℝ ∞ (fun z : ℝ × Base => withAlpha z.1 z.2) := by
  unfold withAlpha
  fun_prop

/-- A common interval of scaling parameters keeps the entire compact set in the
open domain of both acoustic formulas. -/
theorem exists_nondegenerateDomain_withAlpha {K : Set Base} (hK : IsCompact K)
    (hR : ∀ x ∈ K, x.1 0 ≠ 0) :
    ∃ ρ > 0, ∀ α : ℝ, |α| ≤ ρ → ∀ x ∈ K, withAlpha α x ∈ nondegenerateDomain := by
  have hU := isOpen_nondegenerateDomain.preimage contDiff_withAlpha.continuous
  have hnear : ∀ᶠ α in 𝓝 (0 : ℝ), ∀ x ∈ K, withAlpha α x ∈ nondegenerateDomain :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      hU.mem_nhds (mem_nondegenerateDomain_zero (hR x hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r / 2, half_pos hr, fun α hα => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  exact hα.trans_lt (half_lt_self hr)

/-- All four denominator magnitudes have a common positive lower bound on a
single closed interval of scaling parameters over the compact set. -/
theorem exists_uniform_denominator_lower_bound {K : Set Base} (hK : IsCompact K)
    (hR : ∀ x ∈ K, x.1 0 ≠ 0) :
    ∃ ρ > 0, ∃ m > 0, ∀ α : ℝ, |α| ≤ ρ → ∀ x ∈ K,
      m ≤ |x.1 0| ∧
      m ≤ |ScaledAcousticJet.chartDenom α x.2.1 x.2.2.1| ∧
      m ≤ |(ScaledAcousticJet.ofTuple x.1).slope α| ∧
      m ≤ |(ScaledAcousticJet.ofTuple x.1).numerator α x.2.1 x.2.2.1| := by
  obtain ⟨ρ, hρ, hdomain⟩ := exists_nondegenerateDomain_withAlpha hK hR
  let T : Set (ℝ × Base) := Icc (-ρ) ρ ×ˢ K
  let g := fun z : ℝ × Base =>
    min |z.2.1 0| (min |ScaledAcousticJet.chartDenom z.1 z.2.2.1 z.2.2.2.1|
      (min |(ScaledAcousticJet.ofTuple z.2.1).slope z.1|
        |(ScaledAcousticJet.ofTuple z.2.1).numerator z.1 z.2.2.1 z.2.2.2.1|))
  have hnondeg (z : ℝ × Base) (hz : z ∈ T) : withAlpha z.1 z.2 ∈ nondegenerateDomain :=
    hdomain z.1 (abs_le.mpr hz.1) z.2 hz.2
  have hg : ContinuousOn g T := by
    intro z hz
    have hd : ScaledAcousticJet.chartDenom z.1 z.2.2.1 z.2.2.2.1 ≠ 0 :=
      (hnondeg z hz).2.1
    apply ContinuousAt.continuousWithinAt
    unfold g ScaledAcousticJet.numerator ScaledAcousticJet.gradSq ScaledAcousticJet.slope
      ScaledAcousticJet.angularCoeff ScaledAcousticJet.chartDenom
    dsimp only [ScaledAcousticJet.ofTuple]
    unfold ScaledAcousticJet.chartDenom at hd
    fun_prop (disch := assumption)
  have hpos (z : ℝ × Base) (hz : z ∈ T) : 0 < g z := by
    obtain ⟨hRz, hd, hw, hH⟩ := hnondeg z hz
    exact lt_min (abs_pos.mpr hRz)
      (lt_min (abs_pos.mpr hd) (lt_min (abs_pos.mpr hw) (abs_pos.mpr hH)))
  obtain ⟨m, hm, hbound⟩ := (isCompact_Icc.prod hK).exists_forall_le' hg hpos
  refine ⟨ρ, hρ, m, hm, fun α hα x hx => ?_⟩
  have h := hbound (α, x) ⟨abs_le.mp hα, hx⟩
  simpa only [g, le_min_iff] using h

/-- At every fixed derivative order the scaled-minus-model residual is
uniformly bounded by a constant times `|α|` on any compact set with nonzero
radial entry. The derivatives are joint in the jet, `L`, `κ`, and `δ`, with
`α` held fixed. Order zero gives the bound on the residual itself. -/
theorem exists_norm_iteratedFDeriv_rhsDifference_le_mul_abs {K : Set Base} (hK : IsCompact K)
    (hR : ∀ x ∈ K, x.1 0 ≠ 0) (n : ℕ) :
    ∃ C > 0, ∃ ρ > 0, ∀ α : ℝ, |α| ≤ ρ → ∀ x ∈ K,
      withAlpha α x ∈ nondegenerateDomain ∧
      ‖iteratedFDeriv ℝ n (rhsDifference α) x‖ ≤ C * |α| := by
  let U : Set (ℝ × Base) := (fun z => withAlpha z.1 z.2) ⁻¹' nondegenerateDomain
  have hU : IsOpen U := isOpen_nondegenerateDomain.preimage contDiff_withAlpha.continuous
  have hKU (x : Base) (hx : x ∈ K) : (0, x) ∈ U :=
    mem_nondegenerateDomain_zero (hR x hx)
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × Base => rhsDifference z.1 z.2) U :=
    (contDiffOn_scaledRhs.sub contDiffOn_modelRhs).comp contDiff_withAlpha.contDiffOn
      (fun _ hz => hz)
  have hz (x : Base) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, rhsDifference 0 y = 0 := by
    have hcont : Continuous (fun y : Base => y.1 0) :=
      (continuous_apply 0).comp continuous_fst
    filter_upwards [hcont.continuousAt.eventually_ne (hR x hx)] with y hy
    exact sub_eq_zero.mpr (scaledRhs_zero y.1 y.2.1 y.2.2.1 y.2.2.2 hy)
  obtain ⟨C, hC, r, hr, hbound⟩ :=
    exists_norm_iteratedFDeriv_slice_le_mul_abs hK hU hKU n
      (hf.of_le (by simp)) hz
  obtain ⟨s, hs, hdomain⟩ := exists_nondegenerateDomain_withAlpha hK hR
  refine ⟨C, hC, min r s, lt_min hr hs, fun α hα x hx => ⟨?_, ?_⟩⟩
  · exact hdomain α (hα.trans (min_le_right r s)) x hx
  · exact hbound α (hα.trans (min_le_left r s)) x hx

end NLW.AcousticJetParameters
