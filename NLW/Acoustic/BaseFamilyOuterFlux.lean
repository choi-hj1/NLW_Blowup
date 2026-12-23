module

public import NLW.Acoustic.FinitePhysicalFluxBound
import all NLW.Acoustic.FiniteNonlinearGalerkin

/-! # Outgoing principal bounds in slow units

Section 6.2, the flux in Step 4 of the proof of Proposition 6.3, and Section 4.4, (4.22). In the
outgoing normalization the clock coefficient is `b₁ = d_B / (2 ε)`. The slow sphere distance has
rotation derivatives with squared sum `ε²` when the rotations are divided by the radius `J / ε` of
the paper. The factor `ε` in the normal components cancels the factor `1 / ε` in `b₁`.

In the Lean cap evolution, `J` denotes the generator radius, which is `J / ε` in the notation of the
paper. The flux estimate below uses `ε |b₁| ≤ 2` and bounded angular transport. For fixed `C ≥ 0`
and `K₀ ≥ max 16 (3 C)`, taking `K = K₀ / ε` gives the required speed for every `ε > 0`.

For a cap of initial generator width `ρ`, the chord radius is
`(ρ - outgoingReach K ε Rstart t) / J`. Its displacement in slow units is
`ε * outgoingReach K ε Rstart t = outgoingReach K₀ ε Rstart t`.
For `Rstart ≥ 1` and `ε² Rstart ≤ t ≤ 3/2`, this is at most `4 K₀`
by `outgoingReach_le_four_mul`.
-/

public section

namespace NLW

open scoped BigOperators Matrix

/-- The principal bounds of Section 6.2, (6.9) and the flux bound in Step 4 of the proof of
Proposition 6.3: `A' ≥ t / 3`, the rescaled clock bound `ε |b₁| ≤ 2`, a symmetric nonnegative
modified matrix with spatial block bounded above by `4 I`, and angular transport bounded by `C`. -/
@[expose] def FiniteAcousticOutgoingSlowPrincipalBounds (mode : FiniteGraphNormalization)
    (ε α ℓ γ C t : ℝ) (p : FiniteAcousticPoint) : Prop :=
  let P := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height
    (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame)
  let M := finiteGraphComplete (shiftedRotationKernel p.sphere) P.2.2
  let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε p.speed) P.2.1 M
  t / 3 ≤ P.1 ∧ ε * |mode.b ε p.speed| ≤ 2 ∧ N.IsSymm ∧
    (∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y)) ∧
    (∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2) ∧
    (∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * P.2.1 i.succ| ≤ C * Real.sqrt (∑ i : Fin 3, u i ^ 2))

/-- The outgoing clock coefficient `b₁ = d / (2 ε)` satisfies the slow bound
`ε |b₁| ≤ 2` for `|d| ≤ 4`, including `d_B ∈ [1/2, 2]`. -/
theorem outgoing_eps_mul_abs_b_le {ε d : ℝ} (hε : 0 < ε) (hd : |d| ≤ 4) :
    ε * |FiniteGraphNormalization.outgoing.b ε d| ≤ 2 := by
  simp only [FiniteGraphNormalization.b, abs_div, abs_mul, abs_two, abs_of_pos hε]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith only [hd, hε]

/-- The outgoing speed is linear in its constant. -/
theorem outgoingReachSpeed_mul_left (c K ε s : ℝ) :
    outgoingReachSpeed (c * K) ε s = c * outgoingReachSpeed K ε s := by
  simp only [outgoingReachSpeed]
  ring

/-- The outgoing reach is linear in its constant. -/
theorem outgoingReach_mul_left (c K ε R₀ s : ℝ) :
    outgoingReach (c * K) ε R₀ s = c * outgoingReach K ε R₀ s := by
  simp only [outgoingReach]
  ring

/-- Section 6.2, the flux bound in Step 4 of the proof of Proposition 6.3. With `ε |b| ≤ 2` and
angular transport bounded by `C`, the moving chord-cap boundary term has favorable sign when `16 ≤ ε
K` and `3 C ≤ ε K`. -/
theorem finite_graph_potential_mass_add_generator_flux_nonneg_slow
    (s ε η A b r C K : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ)
    (hN : N.IsSymm)
    (hNonneg : ∀ y : Fin 4 → ℝ, 0 ≤ y ⬝ᵥ (N *ᵥ y))
    (hAngular : ∀ u : Fin 3 → ℝ,
      (Fin.cases 0 u) ⬝ᵥ (N *ᵥ Fin.cases 0 u) ≤ 4 * ∑ i : Fin 3, u i ^ 2)
    (hTransport : ∀ u : Fin 3 → ℝ,
      |∑ i : Fin 3, u i * T i.succ| ≤ C * Real.sqrt (∑ i : Fin 3, u i ^ 2))
    (hs : 0 < s) (hA : s / 3 ≤ A) (hε : 0 < ε) (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hb : ε * |b| ≤ 2) (hK : 16 ≤ ε * K) (hKC : 3 * C ≤ ε * K)
    (z : Fin 6 → ℝ) (Ω : ℝ × ℝ) (ξ : Sum (Fin 2) (Fin 3) → ℝ)
    (hphase : ∀ i : Fin 2, ξ (.inl i) = 0)
    (hξ : (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ r ^ 2) :
    0 ≤ z ⬝ᵥ (((r * outgoingReachSpeed K ε s) • finiteGraphPotentialMass A N +
      ∑ j, ξ j • finiteAcousticGeneratorFlux Ω
        (finiteGraphPotentialPrincipal ε η A b T N) j) *ᵥ z) := by
  let x : Fin 4 → ℝ := Fin.cases 0 (fun i => ξ (.inr i))
  let q : Fin 4 → ℝ := fun i => z i.succ.succ
  let Q : ℝ := q ⬝ᵥ (N *ᵥ q)
  let p : ℝ := ∑ i : Fin 3, ξ (.inr i) * T i.succ
  let L : ℝ := ∑ i : Fin 3, ξ (.inr i) * (N *ᵥ q) i.succ
  let m : ℝ := r * outgoingReachSpeed K ε s * (z 0 ^ 2 + A * z 1 ^ 2 + Q)
  have hSymm : ∀ i j, N i j = N j i := by
    intro i j
    exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B j i)
      (show N.transpose = N from hN)
  have hx : x ⬝ᵥ (N *ᵥ x) ≤ 4 * r ^ 2 :=
    le_trans (hAngular (fun i => ξ (.inr i)))
      (mul_le_mul_of_nonneg_left hξ (by norm_num))
  have hPair : x ⬝ᵥ (N *ᵥ q) = L := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [x, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, L]
  have hL : L ^ 2 ≤ 4 * r ^ 2 * Q := by
    rw [← hPair]
    exact matrixMixedTermSqLe N x q r hSymm hNonneg hx
  have hRoot : Real.sqrt (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ r := by
    calc
      Real.sqrt (∑ i : Fin 3, ξ (.inr i) ^ 2) ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt hξ
      _ = r := Real.sqrt_sq hr
  have hp : |p| ≤ C * r :=
    le_trans (hTransport (fun i => ξ (.inr i))) (mul_le_mul_of_nonneg_left hRoot hC)
  have hp' : |p| ≤ C * ε * (r / ε) := by
    rw [mul_assoc, mul_div_cancel₀ _ hε.ne']
    exact hp
  have hb' : |ε * b| ≤ 2 := by
    rw [abs_mul, abs_of_pos hε]
    exact hb
  have hL' : (L / ε) ^ 2 ≤ 4 * (r / ε) ^ 2 * Q := by
    have he : 4 * (r / ε) ^ 2 * Q = (4 * r ^ 2 * Q) / ε ^ 2 := by field_simp
    rw [he, div_pow]
    exact div_le_div_of_nonneg_right hL (by positivity)
  have hBound := finitePhysicalFluxSpeed s ε A Q C p (r / ε) (ε * b) (L / ε) (ε * K) (z 1) (z 0)
    hs hε.le hA (hNonneg q) hC hp' (div_nonneg hr hε.le) hb' hL' hK hKC
  have he1 : p * z 1 ^ 2 - 2 * (ε * b) * z 1 * (L / ε) = p * z 1 ^ 2 - 2 * b * z 1 * L := by
    field_simp
  have he2 : r / ε * outgoingReachSpeed (ε * K) ε s * (z 0 ^ 2 + A * z 1 ^ 2 + Q) = m := by
    rw [outgoingReachSpeed_mul_left]
    simp only [m]
    field_simp
  rw [he1, he2] at hBound
  rw [finite_graph_potential_mass_add_generator_flux_quadratic
    ε η A b (r * outgoingReachSpeed K ε s) T N hN z Ω ξ hphase]
  change 0 ≤ m + (p * z 1 ^ 2 - 2 * b * z 1 * L)
  linarith only [(abs_le.mp hBound).1]

end NLW
