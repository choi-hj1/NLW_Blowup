module

public import NLW.Acoustic.BaseFamilySeedCoreRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The residual slots from the blending of the two prescriptions

Section 6.1. The operator of a trial field is given by the outer prescription for `κ ≤ 1.1 K`, by
the physical one for `κ ≥ 1.3 K`, and by a combination of the two in between. The residual is
recorded in one component of the low source space, as a function on the angles and the hyperboloid.
The partition is a smooth function of the null height. The outer prescription may carry any positive
normalization, for instance the factor `d_b ε` of Section 6.1. All geometric fields of
`SeedCoreResidualSlots` follow. The formulas of the operator on smooth fields and of the source
remain.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

/-- The weight of the physical prescription: zero for `κ ≤ 1.1 K` and one for `κ ≥ 1.3 K`. -/
@[expose] def seedCoreBlend (α L K : ℝ) (z : Slow) : ℝ :=
  acousticRamp (11 / 10 * K) (13 / 10 * K) (seedInputsHeight α L z.2)

theorem seedCoreBlend_nonneg (α L K : ℝ) (z : Slow) : 0 ≤ seedCoreBlend α L K z :=
  Real.smoothTransition.nonneg _

theorem seedCoreBlend_le_one (α L K : ℝ) (z : Slow) : seedCoreBlend α L K z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem le_height_of_seedCoreBlend_ne_zero {α L K : ℝ} (hK : 0 < K) {z : Slow}
    (h : seedCoreBlend α L K z ≠ 0) : K ≤ seedInputsHeight α L z.2 := by
  by_contra hn
  exact h (acousticRamp_eq_zero (by linarith only [hK]) (by linarith only [hK, not_le.mp hn]))

theorem height_lt_of_seedCoreBlend_ne_one {α L K : ℝ} (hK : 0 < K) {z : Slow}
    (h : seedCoreBlend α L K z ≠ 1) : seedInputsHeight α L z.2 < 3 / 2 * K := by
  by_contra hn
  exact h (acousticRamp_eq_one (by linarith only [hK]) (by linarith only [hK, not_lt.mp hn]))

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1: the residual slots of the solver from the two blended formulas on the angles and
the hyperboloid. The measure `m` is any measure on this space which is positive on open sets, for
example a finite one equivalent to the volume. The factor `scale` is the normalization of the outer
prescription, and `frame` is any choice of orthonormal frames with first vector in the radial
direction. -/
@[expose] def seedCoreResidualSlots_of_blend {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) {L₁ L₂ : ℝ}
    (jet : V →ₗ[ℝ] SeedJoinedSlots E μ) (rd : M →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    {α L K ε low : ℝ} (hK : 0 < K) (Ω : Angles) (g : ℝ → ℝ) (P : Cover → ℝ)
    (m : Measure Slow) (b : OrthonormalBasis (Fin 3) ℝ Space) (proj : Q →L[ℝ] Lp ℝ 2 m)
    (scale : Slow → ℝ) (hscale : ∀ z, 0 < scale z)
    (frame : Slow → OrthonormalBasis (Fin 3) ℝ Space)
    (hframe : ∀ z, frame z 0 = (sphereNormalize z.2 : Space))
    (hoperator : ∀ (δ : ℝ), ∀ v ∈ f.ball, ∀ w : V, ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj (f.operator δ v (jet w)) z =
        seedCoreBlend α L K z * seedInputsBallTrial α ε δ Ω g b
            (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z +
          (1 - seedCoreBlend α L K z) * scale z *
            seedInputsOuterTrial α L K ε δ Ω (seedRadialPotential α L g) P (frame z)
              (graphTrialSeedLift (rd (f.mid v))) (graphTrialSeedLift (rd (f.mid (jet w)))) z)
    (hsource : ∀ (δ : ℝ), ∀ᵐ z ∂m, z ∈ seedInputsRegion α L low →
      proj (f.inject (f.source + δ • f.chirp)) z =
        seedCoreBlend α L K z * seedInputsBallSource α ε δ g b z +
          (1 - seedCoreBlend α L K z) * scale z *
            seedInputsOuterSource α L K ε δ Ω (seedRadialPotential α L g) P (frame z) z) :
    SeedCoreResidualSlots f jet rd α L K ε low Ω g P (fun _ : Unit ↦ Slow) (fun _ ↦ m) where
  basis := b
  point _ z := z
  point_continuous _ := continuous_id
  cover z _ := ⟨(), z, rfl⟩
  proj _ := proj
  ball _ := seedCoreBlend α L K
  outer _ z := (1 - seedCoreBlend α L K z) * scale z
  ball_nonneg _ := seedCoreBlend_nonneg α L K
  outer_nonneg _ z := mul_nonneg (sub_nonneg.mpr (seedCoreBlend_le_one α L K z)) (hscale z).le
  weight_pos _ z _ := by
    rcases (seedCoreBlend_nonneg α L K z).eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_add]
      exact hscale z
    · exact add_pos_of_pos_of_nonneg h
        (mul_nonneg (sub_nonneg.mpr (seedCoreBlend_le_one α L K z)) (hscale z).le)
  ball_support _ _ _ h := (half_lt_self hK).trans_le (le_height_of_seedCoreBlend_ne_zero hK h)
  outer_support _ _ _ h := height_lt_of_seedCoreBlend_ne_one hK fun h1 ↦
    h (by rw [h1, sub_self, zero_mul])
  frame _ := frame
  frame_radial _ z _ := hframe z
  operator_core δ v hv w _ := hoperator δ v hv w
  source_core δ _ := hsource δ

/-- Orthonormal frames with first vector in the radial direction exist at all
points. -/
theorem exists_seedCore_radial_frame :
    ∃ frame : Slow → OrthonormalBasis (Fin 3) ℝ Space,
      ∀ z, frame z 0 = (sphereNormalize z.2 : Space) :=
  ⟨fun z ↦ (exists_acoustic_orthonormalBasis_radial (sphereNormalize z.2)).choose,
    fun z ↦ (exists_acoustic_orthonormalBasis_radial (sphereNormalize z.2)).choose_spec⟩

end NLW
