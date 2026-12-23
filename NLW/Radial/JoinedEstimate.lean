module

public import Mathlib.Analysis.Real.Sqrt
public import NLW.Radial.Interface

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joined radial energy estimate

The endpoint cancellation fixes the sign of the difference of the two
multiplier pairings. The scalar norm estimate converts this coercive bound
to source control with explicit constants.
-/

public section

namespace NLW

open MeasureTheory

/-- Combining the ball and outer bulk bounds with the signed endpoint bound. -/
theorem radial_joined_pairing_le {pairBall pairOuter bulkBall bulkOuter endBall endOuter
    c Iball Iouter : ℝ}
    (hBall : pairBall = bulkBall + endBall) (hOuter : pairOuter = bulkOuter + endOuter)
    (hEnd : endOuter - endBall ≤ 0)
    (hBulkBall : c * Iball ≤ bulkBall) (hBulkOuter : bulkOuter ≤ -c * Iouter) :
    pairOuter - pairBall ≤ -c * (Iball + Iouter) := by
  rw [hBall, hOuter, mul_add]
  linarith only [hEnd, hBulkBall, hBulkOuter]

/-- The integrated multiplier identities give a nonpositive signed endpoint
difference, expressed as two residual integrals, and the joined pairing
bound. At the center the cutoff, field, and
temporal derivative vanish. At the outer left endpoint the field and both
tangential traces vanish. The integrands at the right use the common trace. -/
theorem integral_radial_joined_pairing_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε P C Q Rstar bJ q B s lam η Pleft Bleft bJleft qleft ηleft Czero Qzero Bzero : ℝ}
    {ρ a₁ t γ tᵣ U Fᵣ gradStar grad₀ D₀ Dₐ F Uleft D₀left gradLeft Fleft
      a₁zero tzero γzero Fᵣzero gradZero Dₐzero Fzero : Ω → ℝ}
    {pairBall pairOuter bulkBall bulkOuter c Iball Iouter : ℝ}
    (hε : ε ≠ 0) (hP : P ≠ 0) (hbJ : C * Rstar ^ 2 * ε ^ 2 / P = bJ)
    (hq : q = ε ^ 2 * Q / (4 * P)) (hη : η = -lam)
    (ha₁ : ∀ z, a₁ z = ε ^ 2 / (4 * P) * ρ z)
    (ht : ∀ z, t z = lam * ε ^ 2 / 2 * ρ z)
    (htᵣ : ∀ z, tᵣ z = t z * γ z)
    (hFᵣ : ∀ z, Fᵣ z = -(2 * P / ε) * U z) (hDₐ : ∀ z, Dₐ z = D₀ z / ε)
    (hgrad : ∀ z, grad₀ z = Rstar * gradStar z)
    (hFleft : ∀ z, Fleft z = 0) (hD₀left : ∀ z, D₀left z = 0)
    (hgradLeft : ∀ z, gradLeft z = 0)
    (ha₁zero : ∀ z, a₁zero z = 0) (hFzero : ∀ z, Fzero z = 0)
    (hDₐzero : ∀ z, Dₐzero z = 0)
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
    let endOuter :=
      (∫ z, outerInterfacePrincipal (ρ z) P bJ q (U z) (gradStar z) (F z) +
        outerInterfaceMultiplier (ρ z) ε lam η s P B (U z) (D₀ z) (F z) ∂μ) -
      (∫ z, outerInterfacePrincipal (ρ z) Pleft bJleft qleft (Uleft z) (gradLeft z) (Fleft z) +
        outerInterfaceMultiplier (ρ z) ε lam ηleft s Pleft Bleft
          (Uleft z) (D₀left z) (Fleft z) ∂μ)
    let endBall :=
      (∫ z, ballInterfacePrincipal (a₁ z) C Q (Fᵣ z) (grad₀ z) (F z) +
        ballInterfaceMultiplier (t z) (γ z) s B (Fᵣ z) (Dₐ z) (F z) ∂μ) -
      (∫ z, ballInterfacePrincipal (a₁zero z) Czero Qzero (Fᵣzero z) (gradZero z) (Fzero z) +
        ballInterfaceMultiplier (tzero z) (γzero z) s Bzero (Fᵣzero z) (Dₐzero z) (Fzero z) ∂μ)
    pairBall = bulkBall + endBall → pairOuter = bulkOuter + endOuter →
      c * Iball ≤ bulkBall → bulkOuter ≤ -c * Iouter →
      (endOuter - endBall =
        (∫ z, -tᵣ z / 2 * F z ^ 2 ∂μ) + (∫ z, -(ρ z * (Pleft / 2 * Uleft z ^ 2)) ∂μ) ∧
        endOuter - endBall ≤ 0) ∧ pairOuter - pairBall ≤ -c * (Iball + Iouter) := by
  intro endOuter endBall hBall hOuter hBulkBall hBulkOuter
  have hCenter :
      (∫ z, ballInterfacePrincipal (a₁zero z) Czero Qzero (Fᵣzero z) (gradZero z) (Fzero z) +
        ballInterfaceMultiplier (tzero z) (γzero z) s Bzero (Fᵣzero z) (Dₐzero z) (Fzero z) ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (ae_of_all μ fun z =>
        ball_interface_center_eq_zero (ha₁zero z) (hFzero z) (hDₐzero z))
      _ = 0 := integral_zero Ω ℝ
  have hCancel := integral_radial_interface_boundary_cancel hε hP hbJ hq hη ha₁ ht htᵣ
    hFᵣ hDₐ hgrad hFleft hD₀left hgradLeft hρ hlam hγ hPleft hOuterRight hOuterLeft hBallRight
  have hEnd : (endOuter - endBall =
        (∫ z, -tᵣ z / 2 * F z ^ 2 ∂μ) + (∫ z, -(ρ z * (Pleft / 2 * Uleft z ^ 2)) ∂μ)) ∧
      endOuter - endBall ≤ 0 := by
    dsimp only [endOuter, endBall]
    rw [hCenter, sub_zero]
    exact hCancel
  exact ⟨hEnd, radial_joined_pairing_le hBall hOuter hEnd.2 hBulkBall hBulkOuter⟩

private theorem sqrt_energy_le_of_mul_bound {E c S : ℝ}
    (hE : 0 ≤ E) (hc : 0 < c) (hS : 0 ≤ S) (h : c * E ≤ S * √E) :
    √E ≤ S / c := by
  rw [le_div_iff₀ hc]
  by_cases hzero : E = 0
  · simpa only [hzero, Real.sqrt_zero, zero_mul] using hS
  · have hsqrt : 0 < √E := Real.sqrt_pos.2 (lt_of_le_of_ne hE (Ne.symm hzero))
    apply le_of_mul_le_mul_right _ hsqrt
    calc
      (√E * c) * √E = c * E := by rw [mul_comm (√E) c, mul_assoc, ← pow_two, Real.sq_sqrt hE]
      _ ≤ S * √E := h

private theorem two_term_cauchy_schwarz {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + b * y ≤ √(a ^ 2 + b ^ 2) * √(x ^ 2 + y ^ 2) := by
  have hs : (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith only [sq_nonneg (a * y - b * x)]
  have hsqrt := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)),
    Real.sqrt_mul (add_nonneg (sq_nonneg a) (sq_nonneg b))] at hsqrt
  exact hsqrt

/-- Scalar norm inference for the joined estimate. The physical ball energy is
bounded by `A² * Iball`. The three outer weights multiply the squared norms
of `U`, `D₀F`, and the angular gradient. The Poincaré comparison is
`nF ≤ L * nU`. The constants `Mb` and `Mx` are the multiplier norm
comparison constants in the source pairing bounds. The two conclusions give
respectively a Euclidean combination and a sum of the source norms. -/
theorem radial_joined_norm_le
    {pairBall pairOuter c Iball A physSq aU aD aG L nF nU nD nG Mb Mx Sb Sx : ℝ}
    (hc : 0 < c) (hIball : 0 ≤ Iball) (hA : 0 ≤ A)
    (haU : 0 < aU) (haD : 0 < aD) (haG : 0 < aG) (hL : 0 ≤ L)
    (hnU : 0 ≤ nU) (hnD : 0 ≤ nD) (hnG : 0 ≤ nG)
    (hMb : 0 ≤ Mb) (hMx : 0 ≤ Mx) (hSb : 0 ≤ Sb) (hSx : 0 ≤ Sx)
    (hPhys : physSq ≤ A ^ 2 * Iball) (hF : nF ≤ L * nU) :
    let Iouter := aU * nU ^ 2 + aD * nD ^ 2 + aG * nG ^ 2
    let X := (L + 1) / √aU + 1 / √aD + 1 / √aG
    pairOuter - pairBall ≤ -c * (Iball + Iouter) →
    |pairBall| ≤ Mb * Sb * √Iball → |pairOuter| ≤ Mx * Sx * √Iouter →
    (√physSq + nF + nU + nD + nG ≤
      √(A ^ 2 + X ^ 2) / c * √((Mb * Sb) ^ 2 + (Mx * Sx) ^ 2)) ∧
    (√physSq + nF + nU + nD + nG ≤
      (√(A ^ 2 + X ^ 2) / c * max Mb Mx) * (Sb + Sx)) := by
  intro Iouter X hJoined hPairBall hPairOuter
  have hu : 0 ≤ aU * nU ^ 2 := mul_nonneg haU.le (sq_nonneg nU)
  have hd : 0 ≤ aD * nD ^ 2 := mul_nonneg haD.le (sq_nonneg nD)
  have hg : 0 ≤ aG * nG ^ 2 := mul_nonneg haG.le (sq_nonneg nG)
  have hIouter : 0 ≤ Iouter := add_nonneg (add_nonneg hu hd) hg
  have hTotal : 0 ≤ Iball + Iouter := add_nonneg hIball hIouter
  have hbs : 0 ≤ Mb * Sb := mul_nonneg hMb hSb
  have hxs : 0 ≤ Mx * Sx := mul_nonneg hMx hSx
  have hEnergy : c * (Iball + Iouter) ≤ √((Mb * Sb) ^ 2 + (Mx * Sx) ^ 2) * √(Iball + Iouter) := by
    calc
      c * (Iball + Iouter) ≤ pairBall - pairOuter := by linarith only [hJoined]
      _ ≤ |pairBall| + |pairOuter| := by
        linarith only [le_abs_self pairBall, neg_le_abs pairOuter]
      _ ≤ Mb * Sb * √Iball + Mx * Sx * √Iouter := add_le_add hPairBall hPairOuter
      _ ≤ _ := by
        simpa only [Real.sq_sqrt hIball, Real.sq_sqrt hIouter] using
          two_term_cauchy_schwarz hbs hxs (Real.sqrt_nonneg Iball) (Real.sqrt_nonneg Iouter)
  have hComponent {a n : ℝ} (ha : 0 < a) (hn : 0 ≤ n) (h : a * n ^ 2 ≤ Iouter) :
      n ≤ √Iouter / √a := by
    have hroot := Real.sqrt_le_sqrt h
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq hn, mul_comm] at hroot
    exact (le_div_iff₀ (Real.sqrt_pos.2 ha)).2 hroot
  have hU := hComponent haU hnU (show aU * nU ^ 2 ≤ Iouter by
    dsimp only [Iouter]
    linarith only [hd, hg])
  have hD := hComponent haD hnD (show aD * nD ^ 2 ≤ Iouter by
    dsimp only [Iouter]
    linarith only [hu, hg])
  have hG := hComponent haG hnG (show aG * nG ^ 2 ≤ Iouter by
    dsimp only [Iouter]
    linarith only [hu, hd])
  have hX : 0 ≤ X := add_nonneg
    (add_nonneg (div_nonneg (add_nonneg hL zero_le_one) (Real.sqrt_nonneg aU))
      (div_nonneg zero_le_one (Real.sqrt_nonneg aD)))
    (div_nonneg zero_le_one (Real.sqrt_nonneg aG))
  have hOuterNorm : nF + nU + nD + nG ≤ X * √Iouter := by
    have hFU : nF + nU ≤ (L + 1) * (√Iouter / √aU) := by
      rw [add_mul, one_mul]
      exact add_le_add (hF.trans (mul_le_mul_of_nonneg_left hU hL)) hU
    calc
      _ ≤ (L + 1) * (√Iouter / √aU) + √Iouter / √aD + √Iouter / √aG :=
        add_le_add (add_le_add hFU hD) hG
      _ = _ := by
        dsimp only [X]
        ring
  have hBallNorm := Real.sqrt_le_sqrt hPhys
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA] at hBallNorm
  have hNorm : √physSq + nF + nU + nD + nG ≤
      √(A ^ 2 + X ^ 2) / c * √((Mb * Sb) ^ 2 + (Mx * Sx) ^ 2) := by
    calc
      √physSq + nF + nU + nD + nG ≤ A * √Iball + X * √Iouter := by
        linarith only [hBallNorm, hOuterNorm]
      _ ≤ √(A ^ 2 + X ^ 2) * √(Iball + Iouter) := by
        simpa only [Real.sq_sqrt hIball, Real.sq_sqrt hIouter] using
          two_term_cauchy_schwarz hA hX (Real.sqrt_nonneg Iball) (Real.sqrt_nonneg Iouter)
      _ ≤ √(A ^ 2 + X ^ 2) * (√((Mb * Sb) ^ 2 + (Mx * Sx) ^ 2) / c) :=
        mul_le_mul_of_nonneg_left (sqrt_energy_le_of_mul_bound hTotal hc
          (Real.sqrt_nonneg _) hEnergy) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hSourceSum : √((Mb * Sb) ^ 2 + (Mx * Sx) ^ 2) ≤ max Mb Mx * (Sb + Sx) := by
    calc
      _ ≤ Mb * Sb + Mx * Sx := by
        rw [← Real.sqrt_sq (add_nonneg hbs hxs)]
        apply Real.sqrt_le_sqrt
        nlinarith only [mul_nonneg hbs hxs]
      _ ≤ max Mb Mx * Sb + max Mb Mx * Sx :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hSb)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hSx)
      _ = _ := (mul_add _ _ _).symm
  refine ⟨hNorm, hNorm.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hSourceSum (div_nonneg (Real.sqrt_nonneg _) hc.le)

end NLW
