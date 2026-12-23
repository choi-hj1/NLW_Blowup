module

public import NLW.Acoustic.OuterExactSlab
public import NLW.Acoustic.OuterDampingLift
import NLW.Acoustic.OuterDampingState
import all NLW.Acoustic.OuterDampingState
import all NLW.Acoustic.FiniteFlowCharts

/-! # Joint regularity of the solution on the whole sphere

Section 6.3, the regularity in all variables. The solution on the whole sphere, which has the words
of a cap evolution near every point, is a function of the evolution parameter, the angles and the
direction with as many joint derivatives as it has words.

The results summarized here hold under the hypotheses of `outerExactRegular_of_patches`.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The lift of a path of sections to the evolution parameter, the real angles and the
directions, homogeneous of degree zero in the direction, has `k` joint derivatives over
the open interval. -/
@[expose] def OuterExactRegular (a b : ℝ) (k : ℕ) (G : List Letter → ℝ → C(X, Vec)) : Prop :=
  ContDiffOn ℝ k (dampingLift (G [])) (Ioo a b ×ˢ {e : Angles × Space | e.2 ≠ 0})

theorem isOpen_outerExactRegular (a b : ℝ) :
    IsOpen (Ioo a b ×ˢ {e : Angles × Space | e.2 ≠ 0} : Set Phys) :=
  isOpen_Ioo.prod isOpen_ambientDomain

/-- A section which has the words of cap evolutions near every point has their joint
derivatives. The equation supplies the derivatives in the evolution parameter. -/
theorem outerExactRegular_of_patches {ι : Type*} {mode : FiniteGraphNormalization} {ε : ℝ}
    {hε : ε ≠ 0} {α L δ J a b : ℝ} {Ω : Angles} {k : ℕ} (hJ : J ≠ 0)
    (A : ι → FiniteAcousticPatchEvolution mode hε α L δ 0 J Ω a k) (hstop : ∀ i, b ≤ (A i).stop)
    {pole : ι → UnitSphere} (hnet : ∀ y : UnitSphere, ∃ i, y ∈ ball (pole i) (1 / 16))
    {G : List Letter → ℝ → C(X, Vec)}
    (hG : ∀ i, ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ ball (pole i) (1 / 16) →
      G [] t x = (A i).words [] t x) : OuterExactRegular a b k G := by
  intro q hq
  obtain ⟨ht, hq₂⟩ := hq
  obtain ⟨i, hi⟩ := hnet (finiteAcousticDirection q.2.2)
  have hS : DampingSections J a (A i).stop k (dampingMixedSection (A i).words) :=
    (A i).equation.dampingSections (A i).margin_pos (A i).ambient (A i).ambient_smooth
      (A i).background_eq
  have h₀ := hS.contDiffOn_lift hJ k [] (by simp)
  rw [dampingMixedSection_nil] at h₀
  have h₁ : ContDiffAt ℝ k (dampingLift ((A i).words [])) q :=
    h₀.contDiffAt ((isOpen_Ioo.prod isOpen_ambientDomain).mem_nhds
      ⟨⟨ht.1, ht.2.trans_le (hstop i)⟩, hq₂⟩)
  refine (h₁.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hc : ContinuousAt (fun z : Phys ↦ (ambientProjection z.2).2) q :=
    continuous_snd.continuousAt.comp ((continuousAt_ambientProjection hq₂).comp continuousAt_snd)
  filter_upwards [hc.eventually (isOpen_ball.mem_nhds hi),
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)] with z hz hzt
  exact hG i z.1 (Ioo_subset_Icc_self hzt) _ hz

end NLW
