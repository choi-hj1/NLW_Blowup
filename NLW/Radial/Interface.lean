module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Boundary cancellation at the radial interface

Section 5.2, step 5 of the proof of Proposition 5.4: the boundary densities are compared on the
common angular and torus transversal. The gradient arguments are the lengths in the unit-sphere
metric and in the metric of radius `Rstar`, respectively.
-/

public section

namespace NLW

open MeasureTheory

/-- The first bracket in the outer endpoint formula. -/
@[expose] noncomputable def outerInterfacePrincipal
    (ρ P bJ q U gradStar F : ℝ) : ℝ :=
  ρ * (P / 2 * U ^ 2 - bJ / 8 * gradStar ^ 2 - q / 2 * F ^ 2)

/-- The second and third brackets in the outer endpoint formula. -/
@[expose] noncomputable def outerInterfaceMultiplier
    (ρ ε lam η s P B U D₀ F : ℝ) : ℝ :=
  ρ * η * (s / 2 * D₀ ^ 2 + P * U * D₀) +
    ρ * ε * lam * (P * U * F - ε * B / 2 * F ^ 2)

/-- The endpoint density of the ball multiplier `a₁ Fᵣ`. -/
@[expose] noncomputable def ballInterfacePrincipal
    (a₁ C Q Fᵣ grad₀ F : ℝ) : ℝ :=
  a₁ / 2 * (Fᵣ ^ 2 - C * grad₀ ^ 2 - Q * F ^ 2)

/-- The endpoint density of the ball multiplier `t (Dₐ F - F)`,
where `s = √k` and `γ = tᵣ / t`. -/
@[expose] noncomputable def ballInterfaceMultiplier
    (t γ s B Fᵣ Dₐ F : ℝ) : ℝ :=
  t * (Fᵣ * Dₐ - s * Dₐ ^ 2 - Fᵣ * F + (γ / 2 - B) * F ^ 2)

/-- The rescaled angular coefficient is `bJ`. Here `S = sinh ξ`,
`C = A / S²`, `P = κ A`, and `Rstar = J / ε`. -/
theorem radial_interface_angular_scale {A S J κ ε bJ : ℝ}
    (hA : A ≠ 0) (hκ : κ ≠ 0) (hε : ε ≠ 0)
    (hJ : J ^ 2 / S ^ 2 = κ * bJ) :
    (A / S ^ 2) * (J / ε) ^ 2 * ε ^ 2 / (κ * A) = bJ := by
  calc
    _ = (J ^ 2 / S ^ 2) / κ := by
      rw [div_pow]
      field_simp [hA, hκ, hε]
    _ = bJ := by rw [hJ, mul_div_cancel_left₀ _ hκ]

/-- At the matched interface the first outer bracket equals the ball
`a₁ Fᵣ` bracket, including the angular and potential terms. -/
theorem outer_interface_principal_eq_ball
    {ε P C Q Rstar bJ q ρ a₁ U Fᵣ gradStar grad₀ F : ℝ}
    (hε : ε ≠ 0) (hP : P ≠ 0)
    (hbJ : C * Rstar ^ 2 * ε ^ 2 / P = bJ)
    (hq : q = ε ^ 2 * Q / (4 * P))
    (ha₁ : a₁ = ε ^ 2 / (4 * P) * ρ)
    (hFᵣ : Fᵣ = -(2 * P / ε) * U)
    (hgrad : grad₀ = Rstar * gradStar) :
    outerInterfacePrincipal ρ P bJ q U gradStar F =
      ballInterfacePrincipal a₁ C Q Fᵣ grad₀ F := by
  rw [outerInterfacePrincipal, ballInterfacePrincipal, ← hbJ, hq, ha₁, hFᵣ, hgrad]
  field_simp [hε, hP]
  ring

/-- At the matched interface the temporal ball bracket equals the last two
outer brackets plus the derivative-of-weight term. -/
theorem ball_interface_multiplier_eq_outer_add
    {ε P B s ρ lam η t γ tᵣ U Fᵣ D₀ Dₐ F : ℝ}
    (hε : ε ≠ 0) (hη : η = -lam) (ht : t = lam * ε ^ 2 / 2 * ρ)
    (htᵣ : tᵣ = t * γ) (hFᵣ : Fᵣ = -(2 * P / ε) * U)
    (hDₐ : Dₐ = D₀ / ε) :
    ballInterfaceMultiplier t γ s B Fᵣ Dₐ F =
      outerInterfaceMultiplier ρ ε lam η s P B U D₀ F + tᵣ / 2 * F ^ 2 := by
  rw [outerInterfaceMultiplier, ballInterfaceMultiplier, hη, htᵣ, ht, hFᵣ, hDₐ]
  field_simp [hε]
  ring

/-- Subtracting the ball brackets from the outer brackets at the matched
right endpoint leaves exactly `-tᵣ / 2 * F²`. -/
theorem radial_interface_boundary_cancel
    {ε P C Q Rstar bJ q B s ρ lam η a₁ t γ tᵣ U Fᵣ gradStar grad₀ D₀ Dₐ F : ℝ}
    (hε : ε ≠ 0) (hP : P ≠ 0)
    (hbJ : C * Rstar ^ 2 * ε ^ 2 / P = bJ) (hq : q = ε ^ 2 * Q / (4 * P))
    (ha₁ : a₁ = ε ^ 2 / (4 * P) * ρ) (hη : η = -lam)
    (ht : t = lam * ε ^ 2 / 2 * ρ) (htᵣ : tᵣ = t * γ)
    (hFᵣ : Fᵣ = -(2 * P / ε) * U) (hDₐ : Dₐ = D₀ / ε)
    (hgrad : grad₀ = Rstar * gradStar) :
    outerInterfacePrincipal ρ P bJ q U gradStar F +
        outerInterfaceMultiplier ρ ε lam η s P B U D₀ F -
        (ballInterfacePrincipal a₁ C Q Fᵣ grad₀ F +
          ballInterfaceMultiplier t γ s B Fᵣ Dₐ F) =
      -tᵣ / 2 * F ^ 2 := by
  rw [outer_interface_principal_eq_ball hε hP hbJ hq ha₁ hFᵣ hgrad,
    ball_interface_multiplier_eq_outer_add hε hη ht htᵣ hFᵣ hDₐ]
  ring

/-- The homogeneous left trace has zero value, temporal derivative, and
angular gradient. Its signed contribution is just the negative radial term. -/
theorem outer_interface_left_eq {ρ ε lam η s P B bJ q U D₀ gradStar F : ℝ}
    (hF : F = 0) (hD₀ : D₀ = 0) (hgrad : gradStar = 0) :
    -(outerInterfacePrincipal ρ P bJ q U gradStar F +
        outerInterfaceMultiplier ρ ε lam η s P B U D₀ F) = -(ρ * (P / 2 * U ^ 2)) := by
  simp only [outerInterfacePrincipal, outerInterfaceMultiplier, hF, hD₀, hgrad,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero]

/-- The signed outer left bracket is nonpositive for a nonnegative weight and
radial coefficient. -/
theorem outer_interface_left_nonpos {ρ ε lam η s P B bJ q U D₀ gradStar F : ℝ}
    (hρ : 0 ≤ ρ) (hP : 0 ≤ P)
    (hF : F = 0) (hD₀ : D₀ = 0) (hgrad : gradStar = 0) :
    -(outerInterfacePrincipal ρ P bJ q U gradStar F +
        outerInterfaceMultiplier ρ ε lam η s P B U D₀ F) ≤ 0 := by
  rw [outer_interface_left_eq hF hD₀ hgrad]
  exact neg_nonpos.mpr (mul_nonneg hρ (mul_nonneg (div_nonneg hP zero_le_two) (sq_nonneg U)))

/-- At the regular center the cutoff is zero and the value and temporal
derivative vanish, so both ball brackets vanish. -/
theorem ball_interface_center_eq_zero {a₁ C Q Fᵣ grad₀ t γ s B Dₐ F : ℝ}
    (ha₁ : a₁ = 0) (hF : F = 0) (hDₐ : Dₐ = 0) :
    ballInterfacePrincipal a₁ C Q Fᵣ grad₀ F +
        ballInterfaceMultiplier t γ s B Fᵣ Dₐ F = 0 := by
  simp only [ballInterfacePrincipal, ballInterfaceMultiplier, ha₁, hF, hDₐ,
    zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
    sub_zero, add_zero]

/-- The signed right residual is nonpositive when the ball weight and its
logarithmic radial derivative are nonnegative. -/
theorem radial_interface_residual_nonpos {t γ tᵣ F : ℝ}
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (htᵣ : tᵣ = t * γ) :
    -tᵣ / 2 * F ^ 2 ≤ 0 := by
  rw [htᵣ]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg ht hγ)) zero_le_two)
    (sq_nonneg F)

/-- On a common transversal, the integrated outer brackets minus the ball
brackets equal the sum of the two nonpositive residual integrals. The
integrability of the original densities suffices for any common measure,
in particular the finite measure on the torus and the sphere. -/
theorem integral_radial_interface_boundary_cancel
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε P C Q Rstar bJ q B s lam η Pleft Bleft bJleft qleft ηleft : ℝ}
    {ρ a₁ t γ tᵣ U Fᵣ gradStar grad₀ D₀ Dₐ F Uleft D₀left gradLeft Fleft : Ω → ℝ}
    (hε : ε ≠ 0) (hP : P ≠ 0) (hbJ : C * Rstar ^ 2 * ε ^ 2 / P = bJ)
    (hq : q = ε ^ 2 * Q / (4 * P)) (hη : η = -lam)
    (ha₁ : ∀ z, a₁ z = ε ^ 2 / (4 * P) * ρ z)
    (ht : ∀ z, t z = lam * ε ^ 2 / 2 * ρ z)
    (htᵣ : ∀ z, tᵣ z = t z * γ z)
    (hFᵣ : ∀ z, Fᵣ z = -(2 * P / ε) * U z) (hDₐ : ∀ z, Dₐ z = D₀ z / ε)
    (hgrad : ∀ z, grad₀ z = Rstar * gradStar z)
    (hFleft : ∀ z, Fleft z = 0) (hD₀left : ∀ z, D₀left z = 0)
    (hgradLeft : ∀ z, gradLeft z = 0)
    (hρ : ∀ z, 0 ≤ ρ z) (hlam : 0 ≤ lam) (hγ : ∀ z, 0 ≤ γ z) (hPleft : 0 ≤ Pleft)
    (hOuterRight : Integrable (fun z =>
      outerInterfacePrincipal (ρ z) P bJ q (U z) (gradStar z) (F z) +
        outerInterfaceMultiplier (ρ z) ε lam η s P B (U z) (D₀ z) (F z)) μ)
    (hOuterLeft : Integrable (fun z =>
      outerInterfacePrincipal (ρ z) Pleft bJleft qleft (Uleft z) (gradLeft z) (Fleft z) +
        outerInterfaceMultiplier (ρ z) ε lam ηleft s Pleft Bleft
          (Uleft z) (D₀left z) (Fleft z)) μ)
    (hBallRight : Integrable (fun z =>
      ballInterfacePrincipal (a₁ z) C Q (Fᵣ z) (grad₀ z) (F z) +
        ballInterfaceMultiplier (t z) (γ z) s B (Fᵣ z) (Dₐ z) (F z)) μ) :
    (let outerRight := ∫ z,
        outerInterfacePrincipal (ρ z) P bJ q (U z) (gradStar z) (F z) +
          outerInterfaceMultiplier (ρ z) ε lam η s P B (U z) (D₀ z) (F z) ∂μ
     let outerLeft := ∫ z,
        outerInterfacePrincipal (ρ z) Pleft bJleft qleft (Uleft z) (gradLeft z) (Fleft z) +
          outerInterfaceMultiplier (ρ z) ε lam ηleft s Pleft Bleft
            (Uleft z) (D₀left z) (Fleft z) ∂μ
     let ballRight := ∫ z,
        ballInterfacePrincipal (a₁ z) C Q (Fᵣ z) (grad₀ z) (F z) +
          ballInterfaceMultiplier (t z) (γ z) s B (Fᵣ z) (Dₐ z) (F z) ∂μ
     outerRight - outerLeft - ballRight =
       (∫ z, -tᵣ z / 2 * F z ^ 2 ∂μ) + (∫ z, -(ρ z * (Pleft / 2 * Uleft z ^ 2)) ∂μ) ∧
     outerRight - outerLeft - ballRight ≤ 0) := by
  intro outerRight outerLeft ballRight
  have hRight (z : Ω) :=
    radial_interface_boundary_cancel (B := B) (s := s) (F := F z)
      hε hP hbJ hq (ha₁ z) hη (ht z) (htᵣ z) (hFᵣ z) (hDₐ z) (hgrad z)
  have hLeft (z : Ω) := outer_interface_left_eq (ρ := ρ z) (ε := ε) (lam := lam)
    (η := ηleft) (s := s) (P := Pleft) (B := Bleft) (bJ := bJleft) (q := qleft)
    (U := Uleft z) (hFleft z) (hD₀left z) (hgradLeft z)
  have hRightIntegrable : Integrable (fun z => -tᵣ z / 2 * F z ^ 2) μ :=
    (hOuterRight.sub hBallRight).congr (ae_of_all μ hRight)
  have hLeftIntegrable : Integrable (fun z => -(ρ z * (Pleft / 2 * Uleft z ^ 2))) μ :=
    hOuterLeft.neg.congr (ae_of_all μ hLeft)
  have hBalance : outerRight - outerLeft - ballRight =
      (∫ z, -tᵣ z / 2 * F z ^ 2 ∂μ) + (∫ z, -(ρ z * (Pleft / 2 * Uleft z ^ 2)) ∂μ) := by
    dsimp only [outerRight, outerLeft, ballRight]
    rw [← integral_sub' hOuterRight hOuterLeft,
      ← integral_sub' (hOuterRight.sub hOuterLeft) hBallRight,
      ← integral_add hRightIntegrable hLeftIntegrable]
    apply integral_congr_ae
    exact ae_of_all μ fun z => by
      simp only [Pi.sub_apply]
      rw [← hRight z, ← hLeft z]
      ring
  refine ⟨hBalance, ?_⟩
  rw [hBalance]
  apply add_nonpos
  · apply integral_nonpos
    intro z
    have htNonneg : 0 ≤ t z := by
      rw [ht z]
      exact mul_nonneg (div_nonneg (mul_nonneg hlam (sq_nonneg ε)) zero_le_two) (hρ z)
    exact radial_interface_residual_nonpos htNonneg (hγ z) (htᵣ z)
  · apply integral_nonpos
    intro z
    change -(ρ z * (Pleft / 2 * Uleft z ^ 2)) ≤ 0
    rw [← hLeft z]
    exact outer_interface_left_nonpos (hρ z) hPleft (hFleft z) (hD₀left z) (hgradLeft z)

end NLW
