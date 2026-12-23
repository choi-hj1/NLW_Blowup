module

public import NLW.Acoustic.OuterChartRefPrincipal
import all NLW.Acoustic.BaseFamilyOuterGraphPointwise
import all NLW.Acoustic.OuterSlowFlat
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # All matrices of the outgoing system over a general graph

Section 6.3, (6.9), on the angular charts. At `α = 0`, without damping and shift and at zero
difference, the time matrix, the fluxes, the reaction and the forcing of the finite outgoing system
are explicit functions of the graph, of the velocity and of its radial derivative. The connection
enters only through one trace in the evolution column; the traces in the tangential columns are
assumed to vanish here (`OuterChartRefGeometry`). For the graphs this is
`outerChartRef_trace_connection` in `OuterChartRefTraces`.
-/

public section

open Matrix
open scoped BigOperators

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

/-- The trace of the connection with the coefficients of the leading equation. -/
@[expose] noncomputable def outerChartRefTrace (κ R : ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (a : Fin 5) : ℝ :=
  2 * (κ - 1 / R) * Γ 0 0 a + (Γ 0 1 a + Γ 1 0 a) + (Γ 2 2 a + Γ 3 3 a) / 2

/-- The reaction coefficient over a general graph; `tr` is the trace of the connection. -/
@[expose] noncomputable def outerChartRefReaction (ε d A bt c tr : ℝ) (g : Fin 3 → ℝ) (Yb : Fin 4 → ℝ) : ℝ :=
  2 * ε / d * (A * bt) + 2 * ε / d * ∑ i, outerChartRefTransport ε d g i * Yb i + d * c -
    d ^ 2 / 2 * tr

/-- The conditions on the geometric part of a background for the explicit formulas. -/
structure OuterChartRefGeometry (b : FiniteAcousticBackground) : Prop where
  speed : b.1.1.1.1 ≠ 0
  velocity : b.2.1.1.1 ≠ 0
  frame : (Matrix.of b.1.1.2.2)ᵀ * Matrix.of b.1.1.2.2 +
    Matrix.vecMulVec (shiftedRotationKernel b.1.2.2.2) (shiftedRotationKernel b.1.2.2.2) = 1
  trace : ∀ i : Fin 4, outerChartRefTrace b.1.1.1.2 b.2.1.1.1 b.1.2.2.1 i.succ = 0

/-- The first order coefficients over a general graph. -/
theorem outerChartRef_first {ε d : ℝ} (L κ : ℝ) {p : AcousticOuterFirstJet}
    (hR : p.1 ≠ 0) (H : AcousticOuterSecondJet) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) :
    let D := acousticOuterSignedSecantFirst .outgoing ε d 0 L κ 0 p p H YB (ε⁻¹ • X) Γ
    D 0 = -(d * ε) * (2 * (H 0 / p.1 ^ 2) * -(1 / d) + outerChartRefTrace κ p.1 Γ 0) ∧
      ∀ i : Fin 4, D i.succ = -(d * ε) * outerChartRefTrace κ p.1 Γ i.succ := by
  intro D
  have hD (a : Fin 5) : D a = -(d * ε) * (2 * (H 0 / p.1 ^ 2) *
      acousticOuterSignedFrame .outgoing ε d YB (ε⁻¹ • X) 0 a + outerChartRefTrace κ p.1 Γ a) := by
    change -(d * ε) * (∑ i, _ * _ + ∑ i, ∑ j, _ * Γ i j a) = _
    simp only [outerSlow_firstSecant_zero L κ hR, outerSlow_physicalTensor_zero L κ hR]
    simp [Fin.sum_univ_four, outerChartRefTrace]
    left
    ring
  constructor
  · rw [hD, acousticOuterSignedFrame_outgoing_eq]
    simp
  · intro i
    rw [hD, acousticOuterSignedFrame_outgoing_eq]
    fin_cases i <;> simp

/-- The lower order coefficients over a general graph. -/
theorem outerChartRef_lower {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) (L κ : ℝ) {p : AcousticOuterFirstJet}
    (hR : p.1 ≠ 0) (H : AcousticOuterSecondJet) (YB Yb : Fin 4 → ℝ) (bt : ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ)
    (hΓ : ∀ i : Fin 4, outerChartRefTrace κ p.1 Γ i.succ = 0) :
    acousticOuterSignedSecantLower .outgoing ε d 0 L κ 0 0 p p H YB Yb bt (ε⁻¹ • X) Γ =
      (outerChartRefReaction ε d (outerChartRefTime ε κ p.1 X YB) bt (H 0 / p.1 ^ 2)
        (outerChartRefTrace κ p.1 Γ 0) (outerChartRefSlope X YB) Yb, 0, 0) := by
  obtain ⟨h₀₀, h₀₁, h₁₀, -, hj, -⟩ := outerChartRef_tensor hε hd L κ hR YB X
  obtain ⟨hD₀, hD⟩ := outerChartRef_first (ε := ε) (d := d) L κ hR H YB X Γ
  have hb : FiniteGraphNormalization.outgoing.b ε d = d / (2 * ε) := rfl
  set C := acousticOuterSignedTensor .outgoing ε d 0 L κ p YB (ε⁻¹ • X)
  set D := acousticOuterSignedSecantFirst .outgoing ε d 0 L κ 0 p p H YB (ε⁻¹ • X) Γ
  have hT (i : Fin 4) : C 0 i.succ + C i.succ 0 =
      2 * ε / d * outerChartRefTransport ε d (outerChartRefSlope X YB) i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change C 0 1 + C 1 0 = 2 * ε / d * (d * ε⁻¹)
      rw [h₀₁, h₁₀]
      field_simp
      norm_num
    · change _ = 2 * ε / d * (-(d * outerChartRefSlope X YB j) / (2 * ε ^ 2))
      rw [(hj j).1, (hj j).2.1]
      field_simp
      ring
  rw [acousticOuterSignedSecantLower, acousticOuterGraphLower]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change C 0 0 * bt + (∑ i : Fin 4, (C 0 i.succ + C i.succ 0) * Yb i) +
      FiniteGraphNormalization.outgoing.b ε d * (D 0 - ε * 0 * _) = _
    simp only [hT]
    rw [h₀₀, hD₀, hb, outerChartRefReaction]
    have h₁ : ∑ i, 2 * ε / d * outerChartRefTransport ε d (outerChartRefSlope X YB) i * Yb i =
        2 * ε / d * ∑ i, outerChartRefTransport ε d (outerChartRefSlope X YB) i * Yb i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [h₁]
    field_simp
    ring
  · funext i
    change D i.succ - ε * 0 * _ = 0
    rw [hD, hΓ, mul_zero, mul_zero, zero_mul, sub_zero]
  · change (0 : ℝ) - ε * 0 * _ + (ε * 0) ^ 2 * _ = 0
    ring

/-- Section 6.3, (6.9), exact form over a general graph at `α = 0`: all matrices of the finite
outgoing system at zero difference. The forcing is minus the speed times the residual of the model
equation, in the equation of the velocity. -/
theorem outerChartRef_coefficients {ε : ℝ} (hε : ε ≠ 0) (L : ℝ) (Ω : ℝ × ℝ)
    {b : FiniteAcousticBackground} (hb : OuterChartRefGeometry b) :
    let d := b.1.1.1.1
    let κ := b.1.1.1.2
    let R := b.2.1.1.1
    let X := Matrix.of b.1.1.2.2
    let g := outerChartRefSlope X b.1.1.2.1
    let A := outerChartRefTime ε κ R X b.1.1.2.1
    let N := outerChartRefModified ε A g
    let c := outerChartRefReaction ε d A b.1.2.1.2 (b.2.1.2 0 / R ^ 2)
      (outerChartRefTrace κ R b.1.2.2.1 0) g b.1.2.1.1
    let C := outgoingGeneratorCoefficients ε 0 L 0 0 Ω (b, 0)
    C.1 = finiteGraphPotentialMass A N ∧
      C.2.1 = finiteAcousticGeneratorFlux Ω (fun k ↦ finiteGraphPotentialPrincipal ε (ε ^ 4) A
        (d / (2 * ε)) (outerChartRefTransport ε d g) N k) ∧
      C.2.2.1 = finiteGraphLowerMatrix ε (ε ^ 4) A (d / (2 * ε)) c 0 0 b.1.2.1.1 N ∧
      C.2.2.2 = Pi.single 1 (-d * (b.2.1.2 1 + (κ - 1 / R) * b.2.1.2 0 +
        (b.2.1.2 7 + b.2.1.2 9) / 2 + 2 * L)) := by
  intro d κ R X g A N c C
  obtain ⟨⟨⟨⟨d', κ'⟩, ⟨YB, X'⟩⟩, ⟨⟨Yb, bt⟩, ⟨Γ, y⟩⟩⟩, ⟨⟨p, H⟩, u⟩⟩ := b
  obtain ⟨hd, hR, hX, hΓ⟩ := hb
  let z : FiniteAcousticPoint := ((((((d', κ'), (YB, X')), ((Yb, bt), (Γ, y))), ((p, H), u))), 0)
  have hj : finiteAcousticPointJet .outgoing ε 0 z = p := pointJet_zero ε z
  let P := acousticOuterPhysicalSignedPrincipal .outgoing ε d' 0 L κ'
    (finiteAcousticPointJet .outgoing ε 0 z) YB (Matrix.of X')
  let M := finiteGraphComplete (shiftedRotationKernel y) P.2.2
  have hP : P.1 = A ∧ P.2.1 = outerChartRefTransport ε d' g ∧ M = Matrix.diagonal ![0, 1, 1, 1] := by
    simp only [M, P, hj]
    exact outerChartRef_principal hε hd L κ' hR YB hX
  obtain ⟨h₁, h₂, h₃⟩ := hP
  have hQ := outerChartRef_lower hε hd L κ' hR H YB Yb bt (Matrix.of X') Γ hΓ
  have hN := outerChartRef_modified hε hd A g
  refine ⟨?_, ?_, ?_, ?_⟩
  · change finiteGraphOverlapMass .outgoing ε d' P.1 P.2.1 M = _
    rw [h₁, h₂, h₃, finiteGraphOverlapMass, hN]
  · change finiteAcousticGeneratorFlux Ω
      (fun k => finiteGraphOverlapFlux .outgoing ε d' P.1 P.2.1 M k) = _
    rw [h₁, h₂, h₃]
    refine congrArg _ (funext fun k ↦ ?_)
    rw [finiteGraphOverlapFlux, hN]
    rfl
  · let Q := acousticOuterSignedSecantLower .outgoing ε d' 0 L κ' 0 0
      (finiteAcousticPointJet .outgoing ε 0 z) p H YB Yb bt (ε⁻¹ • Matrix.of X') Γ
    have hQ' : Q = (c, 0, 0) := by
      simp only [Q, hj]
      exact hQ
    change finiteGraphLowerMatrix ε (FiniteGraphNormalization.outgoing.eta ε) P.1
      (FiniteGraphNormalization.outgoing.b ε d') Q.1 Q.2.2 Q.2.1 Yb (finiteGraphModifiedMatrix ε
        (FiniteGraphNormalization.outgoing.eta ε) P.1 (FiniteGraphNormalization.outgoing.b ε d')
          P.2.1 M) = _
    rw [h₁, h₂, h₃, hN, hQ']
    rfl
  · have hr := outerSlow_residual_zero L κ' hR H
    have hf : C.2.2.2 1 = -d' * acousticOuterResidual 0 L κ' 0 p H := rfl
    funext i
    by_cases hi : i = 1
    · subst hi
      rw [hf, hr, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi]
      fin_cases i
      · rfl
      · exact absurd rfl hi
      all_goals rfl

end NLW
