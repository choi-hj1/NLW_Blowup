module

public import NLW.Radial.JoinedLinearBasicExtra
public import NLW.Radial.PrincipalSmallExpCommute

import all NLW.Radial.JoinedLinearBasicExtra
import all NLW.Radial.JoinedLinearBasicTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged additional test as a test operator

Lemma 5.5 and the additional test (5.41). The average `Π_τ` on `L²` commutes with the flows of `∂ₓ`,
`∂_Ω`, the torus and of all rotations. Hence the averaged test `S_τ = Π_τ S₀ Π_τ` has the same
bounds of the commutators with these flows as `S₀`. For a coefficient `e` with bounded derivatives
the operator `[S_τ, e] ∂ₓ` is bounded by the size of `S₀` times the bound of `e`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

section Average

variable (k : AcousticAverageProfile) {S τ : ℝ} {ν : Measure SmallVector} [IsProbabilityMeasure ν]

private theorem average_flow_comm (T : AcousticTranslationFlow (Lp ℝ 2 (smallLineMeasure S)))
    {B : Lp ℝ 2 (smallLineMeasure S) →ₗᵢ[ℝ] Lp ℝ 2 (smallLineMeasure S)}
    (hB : ∀ s u, T.act s (B u) = B (T.act s u)) (u : Lp ℝ 2 (smallLineMeasure S)) :
    B (T.average k τ u) = T.average k τ (B u) := by
  have h := norm_average_comm_le (k := k) (B := B.toContinuousLinearMap)
    (smallLip_zero_of_comm hB) le_rfl τ u
  rw [zero_mul, zero_mul] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

/-- A flow which commutes with the averaging flows and with the average over the rotations commutes
with the average of the joined operator. -/
private theorem unitAverage_flow {φ : SmallPointFlow SmallLine (smallLineMeasure S)} {t : ℝ}
    (h₀ : ∀ s u, (smallOuterFlow S 0 none).lpFlow.act s (φ.lpFlow.act t u) =
      φ.lpFlow.act t ((smallOuterFlow S 0 none).lpFlow.act s u))
    (h₁ : ∀ (l : Fin 2) (s u), (smallUnitFlow S (Sum.inl l)).lpFlow.act s (φ.lpFlow.act t u) =
      φ.lpFlow.act t ((smallUnitFlow S (Sum.inl l)).lpFlow.act s u))
    (hR : ∀ u, φ.lpFlow.act t (smallRotationMean S 0 τ ν u) =
      smallRotationMean S 0 τ ν (φ.lpFlow.act t u)) (u : Lp ℝ 2 (smallLineMeasure S)) :
    φ.lpFlow.act t (smallUnitAverage k S τ ν u) = smallUnitAverage k S τ ν (φ.lpFlow.act t u) := by
  refine (average_flow_comm k _ h₀ _).trans (congrArg _ ?_)
  refine (average_flow_comm k _ (h₁ 0) _).trans (congrArg _ ?_)
  exact (average_flow_comm k _ (h₁ 1) _).trans (congrArg _ (hR u))

/-- The average of the joined operator commutes with the flows of `∂ₓ`, `∂_Ω` and the scaled
rotations. -/
theorem smallUnitAverage_outerFlow (hν : SmallRotationLaw ν) (Ω : ℝ × ℝ) (l : SmallDirection)
    (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallOuterFlow S Ω l).lpFlow.act t (smallUnitAverage k S τ ν u) =
      smallUnitAverage k S τ ν ((smallOuterFlow S Ω l).lpFlow.act t u) := by
  refine unitAverage_flow k (fun s u => ?_) (fun j s u => ?_)
    (fun u => smallRotationMean_flow hν Ω l t u) u
  · rcases l with _ | _ | l
    · exact SmallPointFlow.lpFlow_comm _ _ (fun s t z =>
        Prod.ext (add_right_comm _ _ _) rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  · rcases l with _ | _ | l
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun s t z =>
        Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u

/-- The average of the joined operator commutes with the flows of the torus and of all rotation
vectors. -/
theorem smallUnitAverage_unitFlow (hν : SmallRotationLaw ν) (j : Fin 2 ⊕ SmallVector)
    (t : ℝ) (u : Lp ℝ 2 (smallLineMeasure S)) :
    (smallUnitFlow S j).lpFlow.act t (smallUnitAverage k S τ ν u) =
      smallUnitAverage k S τ ν ((smallUnitFlow S j).lpFlow.act t u) := by
  refine unitAverage_flow k (fun s u => ?_) (fun i s u => ?_) (fun u => ?_) u
  · rcases j with j | v
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  · rcases j with j | v
    · exact SmallPointFlow.lpFlow_comm _ _ (fun s t z =>
        Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)) s t u
    · exact SmallPointFlow.lpFlow_comm _ _ (fun _ _ _ => rfl) s t u
  · rcases j with j | v
    · exact smallRotationMean_aux (Ω' := smallTorusVelocity j) t u
    · exact smallRotationMean_vector (Ω := 0) hν v t u

end Average

namespace JoinedParams

variable {q : JoinedParams} {s b τ : ℝ}
  {S₀ : Lp ℝ 2 (smallLineMeasure q.S) →L[ℝ] Lp ℝ 2 (smallLineMeasure q.S)}

private theorem lip_averagedTest {T : AcousticTranslationFlow (Lp ℝ 2 (smallLineMeasure q.S))} (hS : SmallLip T S₀ s)
    (hs : 0 ≤ s) (hT : haveI := (smallRotationLaw_cayley q.S_pos τ).mass
      ∀ t u, T.act t (smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) u) =
        smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ) (T.act t u)) :
    SmallLip T (q.averagedTest τ S₀) s := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  intro t u
  let Q := smallUnitAverage smallShellProfile q.S τ (smallCayleyLaw q.S_pos τ)
  have hQ (v) : ‖Q v‖ ≤ ‖v‖ := norm_smallUnitAverage_apply_le smallShellProfile v
  change ‖T.act t (Q (S₀ (Q u))) - Q (S₀ (Q (T.act t u)))‖ ≤ _
  rw [hT, ← hT t u, ← map_sub]
  exact (hQ _).trans ((hS t (Q u)).trans (mul_le_mul_of_nonneg_left (hQ u) (by positivity)))

variable {ρ : Space → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y) {Λ : ℝ}
  (hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient q.S ρ y‖ ≤ Λ)

/-- Lemma 5.5 and (5.41): the averaged test `Π_τ S₀ Π_τ` is symmetric of size `s`, and its
commutators with the flows of the derivatives and of the averages are at most `s |t|`. The flows do
not depend on the weight `ρ` of the representation. -/
theorem BasicWaveOperator.averaged_smallTestOperator (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤ 1) :
    SmallTestOperator (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame
      (fun j => (smallUnitFlow q.S j).lpFlow) (q.averagedTest τ S₀) s where
  norm_le := (h.averagedTest hτ).norm_le
  symm := (h.averagedTest hτ).symm
  lip l := by
    have := (smallRotationLaw_cayley q.S_pos τ).mass
    exact lip_averagedTest (h.test.lip l) h.nonneg fun t u =>
      smallUnitAverage_outerFlow _ (smallRotationLaw_cayley q.S_pos τ) q.Ω l t u
  lip_aux j := by
    have := (smallRotationLaw_cayley q.S_pos τ).mass
    exact lip_averagedTest (h.test.lip_aux j) h.nonneg fun t u =>
      smallUnitAverage_unitFlow _ (smallRotationLaw_cayley q.S_pos τ) j t u

/-- Lemma 5.5 and (5.41): for a coefficient `e` with derivatives of order at most `20` bounded by
`b` the operator `[Π_τ S₀ Π_τ, e] ∂ₓ` is bounded, uniformly in the width of the average. -/
theorem BasicWaveOperator.averaged_smallGain (h : q.BasicWaveOperator s S₀) (hτ : |τ| ≤ 1)
    {e : Smooth} (he : q.BasicTame e b) {C : ℝ} (hc : SmallBounded (smallLineFun e) C) :
    SmallGain ((smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.deriv none) (q.averagedTest τ S₀)
      (smallMul (smallLineMeasure q.S) hc)
        ((2 * q.averageConstant + 3) * (s * (q.basicFlowSize * b))) := by
  have := (smallRotationLaw_cayley q.S_pos τ).mass
  let p := q.basicFlowSize * b
  have hb := he.nonneg
  have hbp : b ≤ p := le_mul_of_one_le_left hb one_le_basicFlowSize
  have hp : 0 ≤ p := hb.trans hbp
  have hs := h.nonneg
  have hM : 1 ≤ q.averageConstant := one_le_smallUnitConstant _ _
  have hc' : SmallBounded (smallLineFun e) p := ⟨hc.1, fun z =>
    (he.value (z := (z.1, joinedLinearTorusRep z.2.1, (z.2.2 : Space)))
      (mem_sphere_zero_iff_norm.1 z.2.2.2)).trans hbp⟩
  have hmul : smallMul (smallLineMeasure q.S) hc = smallMul (smallLineMeasure q.S) hc' := by
    ext1 u
    apply Lp.ext
    filter_upwards [smallMul_ae hc u, smallMul_ae hc' u] with z h₁ h₂
    rw [h₁, h₂]
  have hz : (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.weight none = 0 :=
    smallOuterGeometry_central_radial.frame.weight_eq_zero
  have hX : (smallOuterGeometry q.S q.Ω hρ hpos hΛ).frame.deriv none =
      flowDeriv (smallOuterFlow q.S q.Ω none).lpFlow 0 := by
    unfold SmallFrame.deriv
    rw [hz]
    rfl
  rw [hX, hmul]
  refine (gain_test_coefficient (joinedBasicAverage_unit _ q.Ω (smallRotationLaw_cayley q.S_pos τ)
    hτ none) (norm_smallMul_le hc' hp) h.test.norm_le (h.smallTest.comm none) (h.gain hc' he)
      (mul_nonneg hs hb) (gain_average_coefficient he hc' hτ) (by positivity)).mono ?_
  have h₁ := mul_le_mul_of_nonneg_left hbp hs
  change 2 * (q.averageConstant * p * s) + s * b + 2 * (p * s) ≤
    (2 * q.averageConstant + 3) * (s * p)
  linarith

end JoinedParams

end NLW
