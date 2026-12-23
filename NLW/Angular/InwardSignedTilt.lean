module

public import NLW.Angular.InwardSignMean
public import NLW.Angular.InwardTiltFourier

import NLW.Angular.WithinIntegration
import NLW.Angular.LatticeCharacter
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Mean of the initial cubic-corrected inward tilt -/

public section

open scoped ContDiff Interval

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

/-- The cubic height obtained from the actual quadratic graph, in phase-first
coordinates. The temporal denominator is the one in `angularTime N`. -/
@[expose] noncomputable def inwardInitialCorrector (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (z : Phase) : ℝ :=
  inwardQuadraticTiltCorrector ε c (10 * N) Λ
    (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1)) z.2 z.1

/-- The initial height with its actual cubic correction. -/
@[expose] noncomputable def inwardInitialHeight (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (z : Phase) : ℝ :=
  1 + ε ^ 2 * (Q z + c) + ε ^ 3 * inwardInitialCorrector ε c N Λ R Q z

/-- The exact round tilt at the initial graph in projection coordinates. -/
@[expose] noncomputable def inwardInitialRoundTilt (J ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (z : Phase) : ℝ :=
  let B := inwardInitialHeight ε c N Λ R Q
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  inwardRoundTilt J ε (R (B z, z)) B z (angularTime N, 0)
    (v₁, ε • (1, 0)) (v₂, ε • (0, 1))
    (z.2.1 • v₁ + z.2.2 • v₂, ε • z.2)

/-- The signed angular mean of the actual tilt at the initial graph. -/
@[expose] noncomputable def inwardInitialGamma (J ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (y : Plane) : ℝ :=
  -(angularMean (fun θ => inwardInitialRoundTilt J ε c N Λ R Q (θ, y)) / ε ^ 2)

/-- The actual correction has mean zero and differentiates to the centered
normalized quadratic tilt, at the temporal frequency of the incident data. -/
theorem inwardInitialCorrector_spec (ε c : ℝ) {N : ℕ} (hN : 0 < N) (Λ : ℕ)
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hU : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0) (y : Plane) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0 ∧
      ∀ θ, HasDerivAt (fun t : ℝ => inwardInitialCorrector ε c N Λ R Q
        (θ + t • angularTime N, y))
        (T (y, θ) - angularMean (fun α => T (y, α))) 0 := by
  intro T hp₁ hp₂
  have h := inwardQuadraticTiltCorrector_spec ε c (Nat.mul_pos (by decide : 0 < (10 : ℕ)) hN) Λ
    (hR.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × Phase => (p.1, (p.2.2, p.2.1)))))
    (hQ.comp (by fun_prop : ContDiff ℝ ∞ (fun p : Phase => (p.2, p.1))))
    (fun p => hU (p.2, p.1)) y hp₁ hp₂
  simpa only [inwardInitialCorrector, angularTime, Nat.cast_mul, Nat.cast_ofNat, Function.comp_def, T] using h

/-- The slow divergence of the leading incident flux in the projection chart. -/
@[expose] noncomputable def inwardLeadingFluxDiv (N : ℕ) (Λ : ℝ) (Q : Phase → ℝ)
    (y : Plane) : ℝ :=
  let V (v : Plane) (x : Plane) := angularMean (fun θ =>
    fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0))
  fderiv ℝ (V (angularX N Λ)) y (1, 0) + fderiv ℝ (V (angularY N Λ)) y (0, 1)

/-- The errors in the graph identity before replacing the slow Laplacian
of the displaced potential by its heat trace. -/
@[expose] noncomputable def inwardInitialGraphMeanError (J ε c ℓ : ℝ) (N Λ : ℕ)
    (G R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (y : Plane) : ℝ :=
  let H := inwardInitialCorrector ε c N Λ R Q
  let B := inwardInitialHeight ε c N Λ R Q
  let U := fun z => R (B z, z)
  let U₁ := fun z => fderiv ℝ R (B z, z) (1, 0)
  let E := inwardInitialRoundTilt J ε c N Λ R Q
  let Γ := inwardInitialGamma J ε c N Λ R Q y
  let d := angularTime N
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  let vᵣ := y.1 • v₁ + y.2 • v₂
  let Y₁ : Phase := (v₁, ε • (1, 0))
  let Y₂ : Phase := (v₂, ε • (0, 1))
  let Yᵣ : Phase := (vᵣ, ε • y)
  let V (Y : Phase) (x : Plane) := angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) Y)
  let Qy := fun θ => Q (θ, y)
  let Hy := fun θ => H (θ, y)
  let q := fun θ => fderiv ℝ Qy θ d
  let K₂ (f : Plane → ℝ) θ := graphSecond f θ v₁ + graphSecond f θ v₂
  let W := fun θ => q θ ^ 2 - Qy θ + fderiv ℝ Hy θ d -
    planarNormSq (fderiv ℝ Qy θ v₁, fderiv ℝ Qy θ v₂) / 4 - (c + Γ)
  let mixed (v w : Plane) := angularMean (fun θ => fderiv ℝ Q (θ, y) (d, 0) *
    fderiv ℝ (fun z => fderiv ℝ Q z (0, w)) (θ, y) (v, 0))
  let res := angularMean (fun θ =>
    let z := (θ, y)
    flatGraphResidual ε (B z) (U z) (U₁ z) (ε ^ 2 * ℓ) (fderiv ℝ R (B z, z) (0, (d, 0)))
      (inwardRoundLaplacian J ε G (B z, z) (0, Y₁) (0, Y₂) (0, Yᵣ)))
  let normal := angularMean (fun θ => E (θ, y) * U₁ (θ, y)) / ε ^ 2 - Γ
  let hess := angularMean (fun θ =>
    U (θ, y) * inwardRoundLaplacian J ε B (θ, y) Y₁ Y₂ Yᵣ) / (4 * ε ^ 4) -
      ((1 / 4) * angularMean (fun θ => W θ * K₂ Qy θ + q θ * K₂ Hy θ) +
        (mixed v₁ (1, 0) + mixed v₂ (0, 1)) / 2)
  let flux := (fderiv ℝ (V Y₁) y (1, 0) + fderiv ℝ (V Y₂) y (0, 1) -
      (J ^ 2)⁻¹ * (fderiv ℝ (V Yᵣ) y y + 2 * V Yᵣ y)) / (2 * ε ^ 3) -
      inwardLeadingFluxDiv N Λ Q y / 2
  normal + hess - flux - res / ε ^ 2

/-- The exact initial mean identity with the true graph velocity and
potential. The frozen cubic coefficient and the mixed flux combine
before any estimate or heat-trace replacement. -/
theorem inward_initial_round_mean_eq
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {J ε c ℓ : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (y : Plane) (hU : ∀ θ,
      R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) ≠ 0) :
    -inwardInitialGamma J ε c N Λ R Q y =
      2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, y)) +
      inwardRoundLaplacian J 1 (fun x => angularMean (fun θ =>
        G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x)))) y (1, 0) (0, 1) y /
          (2 * ε ^ 2) -
      inwardLeadingFluxDiv N Λ Q y / 4 +
      inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y := by
  let H := inwardInitialCorrector ε c N Λ R Q
  let B := inwardInitialHeight ε c N Λ R Q
  have hB : ContDiff ℝ 2 B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hBp : InwardPhasePeriodic B := by
    constructor <;> intro z <;> unfold B inwardInitialHeight
    · rw [hQp.1 z, hHp.1 z]
    · rw [hQp.2 z, hHp.2 z]
  have hgraph := angularMean_inward_round_graph_identity hG hR hB hGR hBp hRp hGp
    J ε (ε ^ 2 * ℓ) hε y (angularTime N) (angularX N Λ) (angularY N Λ)
    (y.1 • angularX N Λ + y.2 • angularY N Λ) (1, 0) (0, 1) y hU
  have hcubic := inward_cubic_coefficient_sub_flux N (Λ : ℝ)
    (-(c + inwardInitialGamma J ε c N Λ R Q y)) hQ hH hQp hHp y
  dsimp only at hgraph hcubic
  unfold inwardInitialGraphMeanError
  dsimp only
  simp only [B, inwardInitialRoundTilt, inwardLeadingFluxDiv, ← sub_eq_add_neg] at *
  have hnormalized := congrArg (fun t : ℝ => t / ε ^ 2) hgraph
  simp only [Function.comp_apply, div_eq_mul_inv] at hnormalized hcubic ⊢
  linear_combination (norm := (field_simp [hε]; ring)) hnormalized + hcubic

/-- At any fixed slow derivative order the mean potential on the actual
initial graph differs from the radius-one heat profile by the displaced
potential remainder. -/
theorem norm_iteratedFDeriv_inward_initial_potential_mean_le
    {G R : ℝ × Phase → ℝ} {Q F₀ T : Phase → ℝ} {H₀ : Plane → ℝ}
    {ε D₁ c Gb M K C : ℝ} {N Λ : ℕ}
    (hε : 0 < ε) (hD : 1 ≤ D₁) (hM₀ : 0 ≤ M) (hK₀ : 0 ≤ K)
    (hG : ContDiff ℝ ∞ G) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q)) (hT : ContDiff ℝ ∞ T)
    (hmeanQ : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hmeanF₀ : ∀ y, angularMean (fun θ => F₀ (θ, y)) = 0) (hF₀ : Continuous F₀)
    (htrace : ∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z)
    (n : ℕ) (x : Plane) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    (∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
        (deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2)) x‖ ≤
        M * ε) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => H (θ, y)) x‖ ≤ K) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => T (θ, y)) x‖ ≤ C * (ε ^ 3 * D₁ ^ 10)) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c / 2))) x‖ ≤ (M + K / 2 + C) * (ε ^ 3 * D₁ ^ 10) :=
  norm_iteratedFDeriv_inward_displaced_potential_mean_le hε hD hM₀ hK₀ hG hQ hH hT
    hmeanQ hmeanF₀ hF₀ htrace n x

private theorem fderiv_phase_slice {f : Phase → ℝ} (hf : Differentiable ℝ f)
    (θ y v : Plane) :
    fderiv ℝ (fun α => f (α, y)) θ v = fderiv ℝ f (θ, y) (v, 0) := by
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v)
    ((hf (θ, y)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_left θ y)).fderiv

/-- For the prescribed envelope potential the actual leading graph flux
is the one estimated by the heat-trace sign lemma. -/
theorem inwardLeadingFluxDiv_eq_angularFlux {N : ℕ} {Λ : ℝ}
    {Q : Phase → ℝ} {lam : Plane → ℝ} (hQ : Differentiable ℝ Q)
    (hQform : ∀ y, (fun θ => Q (θ, y)) =
      angularPotential N (245760 * lam y / (Λ ^ 2 * (N : ℝ)))) (y : Plane) :
    inwardLeadingFluxDiv N Λ Q y =
      fderiv ℝ (angularFluxX N Λ lam) y (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) y (0, 1) := by
  unfold inwardLeadingFluxDiv angularFluxX angularFluxY
  dsimp only
  simp_rw [← hQform, fderiv_phase_slice hQ]

private theorem fderiv_add_mul_const_term {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {p : E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a b : ℝ) (v : E) :
    fderiv ℝ (fun y => f y + a * g y + b) p v =
      fderiv ℝ f p v + a * fderiv ℝ g p v := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul a)).add_const b).fderiv

private theorem inwardRoundLaplacian_add_mul_const_term {f g : Plane → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (J a b : ℝ) (p v₁ v₂ vᵣ : Plane) :
    inwardRoundLaplacian J 1 (fun y => f y + a * g y + b) p v₁ v₂ vᵣ =
      inwardRoundLaplacian J 1 f p v₁ v₂ vᵣ +
        a * inwardRoundLaplacian J 1 g p v₁ v₂ vᵣ := by
  have hd (x : Plane) (v : Plane) :=
    fderiv_add_mul_const_term (hf.differentiable (by decide) x)
      (hg.differentiable (by decide) x) a b v
  have hd₂ (v : Plane) :
      graphSecond (fun y => f y + a * g y + b) p v =
        graphSecond f p v + a * graphSecond g p v := by
    unfold graphSecond
    rw [show (fun y => fderiv ℝ (fun z => f z + a * g z + b) y v) =
      (fun y => fderiv ℝ f y v + a * fderiv ℝ g y v + 0) from
      funext fun y => (hd y v).trans (add_zero _).symm]
    exact fderiv_add_mul_const_term
      (((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable
        one_ne_zero p)
      (((hg.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).differentiable
        one_ne_zero p) a 0 v
  unfold inwardRoundLaplacian
  rw [hd₂ v₁, hd₂ v₂, hd₂ vᵣ, hd p vᵣ]
  ring

/-- The exact mean after isolating the time-one heat profile. The potential
remainder enters with a slow round Laplacian and the factor `1/(2 * ε^2)`. -/
theorem inward_initial_round_mean_eq_heat_profile
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ : Plane → ℝ}
    {J ε c ℓ Gb : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (y : Plane) (hU : ∀ θ,
      R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) ≠ 0)
    (hH₀ : ContDiff ℝ 2 H₀)
    (hP : ContDiff ℝ 2 (fun x => angularMean (fun θ =>
      G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))))) :
    let P := fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2));
    -inwardInitialGamma J ε c N Λ R Q y =
      2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, y)) +
      inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y / 2 -
      inwardLeadingFluxDiv N Λ Q y / 4 +
      (inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y +
        inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) := by
  intro P
  have hP' : ContDiff ℝ 2 P := hP.sub
    (contDiff_const.add (contDiff_const.mul (hH₀.add contDiff_const)))
  have hmean := inward_initial_round_mean_eq (J := J) (ℓ := ℓ) hε hG hR hQ hH hGR hQp hHp hRp hGp y hU
  have hsplit :
      (fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x)))) =
        fun x => P x + ε ^ 2 * H₀ x + (Gb + ε ^ 2 * (c / 2)) := by
    funext x
    dsimp only [P]
    ring
  rw [hmean, hsplit, inwardRoundLaplacian_add_mul_const_term hP' hH₀]
  field_simp [hε]
  ring

private theorem fderiv_swap_phase {f : Phase → ℝ} (hf : Differentiable ℝ f) (p v : Phase) :
    fderiv ℝ (fun x : Phase => f (x.2, x.1)) p v = fderiv ℝ f (p.2, p.1) (v.2, v.1) := by
  exact congrArg (fun L : Phase →L[ℝ] ℝ => L v)
    ((hf (p.2, p.1)).hasFDerivAt.comp p
      ((hasFDerivAt_snd (p := p)).prodMk (hasFDerivAt_fst (p := p)))).fderiv

private theorem inward_initial_quadratic_tilt_eq
    (ε c : ℝ) (N Λ : ℕ) (R : ℝ × Phase → ℝ)
    {Q : Phase → ℝ} (hQ : Differentiable ℝ Q) (z : Phase) :
    let B := fun x => 1 + ε ^ 2 * (Q x + c)
    inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1)) (z.2, z.1) =
    inwardRoundTilt 0 ε (R (B z, z)) B z (angularTime N, 0)
      (angularX N Λ, ε • (1, 0)) (angularY N Λ, ε • (0, 1)) 0 / ε ^ 2 := by
  intro B
  have hd : Differentiable ℝ B :=
    (differentiable_const (1 : ℝ)).add
      ((differentiable_const (ε ^ 2)).mul (hQ.add (differentiable_const c)))
  unfold inwardQuadraticNormalizedTilt inwardTiltOnGraph inwardTiltAngular
    graphTilt inwardRoundTilt inwardTraceDirectional planarNormSq
  simp only [show (fun p : Phase => 1 + ε ^ 2 * (Q (p.2, p.1) + c)) =
      (fun p : Phase => B (p.2, p.1)) from rfl,
    fderiv_swap_phase hd, B, angularTime, angularX, angularY, Nat.cast_mul, Nat.cast_ofNat,
    zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero, Prod.smul_mk,
    smul_eq_mul, mul_one, mul_zero]

/-- The corrected round tilt differs from the mean of the uncorrected flat
tilt by an explicit cubic shift term and the round cometric term. Both
velocity factors are evaluated on their own graphs. -/
theorem inward_initial_round_tilt_div_sq_eq
    {ε c J : ℝ} {N Λ : ℕ} (hε : ε ≠ 0) (hN : 0 < N)
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : Differentiable ℝ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (z : Phase) (hU : R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ t, Function.Periodic (fun s => T (z.2, s, t)) (2 * Real.pi)) →
    (∀ s, Function.Periodic (fun t => T (z.2, s, t)) (2 * Real.pi)) →
    let H := inwardInitialCorrector ε c N Λ R Q
    let b := 1 + ε ^ 2 * (Q z + c)
    let r (a : ℝ) := R (a, z)
    let v₁ : Phase := (angularX N Λ, ε • (1, 0))
    let v₂ : Phase := (angularY N Λ, ε • (0, 1))
    let vᵣ : Phase := (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)
    let g := (fderiv ℝ Q z v₁, fderiv ℝ Q z v₂)
    let k := (fderiv ℝ H z v₁, fderiv ℝ H z v₂)
    inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2 =
      angularMean (fun θ => T (z.2, θ)) +
      ε * (H z + planarDot g k / 2 + ε * planarNormSq k / 4 +
        (∫ t in (0 : ℝ)..1, H z * deriv r (b + t * (ε ^ 3 * H z))) /
          (r b * r (b + ε ^ 3 * H z))) -
      (J ^ 2)⁻¹ * (fderiv ℝ Q z vᵣ + ε * fderiv ℝ H z vᵣ) ^ 2 / 4 := by
  intro T hp₁ hp₂ H b r v₁ v₂ vᵣ g k
  let d : Phase := (angularTime N, 0)
  let B₀ := fun x => 1 + ε ^ 2 * (Q x + c)
  let B := inwardInitialHeight ε c N Λ R Q
  have hQd := hQ.differentiable (by simp)
  have hB₀ (v : Phase) : fderiv ℝ B₀ z v = ε ^ 2 * fderiv ℝ Q z v := by
    rw [((((hQd z).hasFDerivAt.add_const c).const_mul (ε ^ 2)).const_add 1).fderiv]
    rfl
  have hB (v : Phase) : fderiv ℝ B z v = ε ^ 2 * fderiv ℝ Q z v + ε ^ 3 * fderiv ℝ H z v := by
    have h := ((((hQd z).hasFDerivAt.add_const c).const_mul (ε ^ 2)).const_add 1).add
      ((hH z).hasFDerivAt.const_mul (ε ^ 3))
    change HasFDerivAt B _ z at h
    rw [h.fderiv]
    rfl
  have hpath : HasDerivAt (fun t : ℝ => (z.1 + t • angularTime N, z.2)) d 0 := by
    simpa only [one_smul, id_eq, d] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (angularTime N)).const_add z.1).prodMk
        (hasDerivAt_const (0 : ℝ) z.2)
  have htime : fderiv ℝ H z d = T (z.2, z.1) - angularMean (fun θ => T (z.2, θ)) := by
    have h := (inwardInitialCorrector_spec ε c hN Λ hR hQ hU₀ z.2 hp₁ hp₂).2 z.1
    have hval : (z.1 + (0 : ℝ) • angularTime N, z.2) = z := by simp
    exact ((hH z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hval.symm).unique h
  have hflat := inward_initial_quadratic_tilt_eq ε c N Λ R hQd z
  change T (z.2, z.1) =
    inwardRoundTilt 0 ε (r b) B₀ z d v₁ v₂ 0 / ε ^ 2 at hflat
  have hr : ContDiff ℝ ∞ r := hR.comp (contDiff_id.prodMk contDiff_const)
  have hint := inward_trace_sub_div_eq_integral (b := b) (A := H z)
    (pow_ne_zero 3 hε) hr
  change inwardRoundTilt J ε (r (b + ε ^ 3 * H z)) B z d v₁ v₂ vᵣ / ε ^ 2 = _
  rw [← hint]
  unfold inwardRoundTilt at hflat ⊢
  rw [hB d, hB v₁, hB v₂, hB vᵣ]
  rw [hB₀ d, hB₀ v₁, hB₀ v₂] at hflat
  rw [htime, hflat]
  simp only [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero] at *
  dsimp only [B, inwardInitialHeight, planarDot, planarNormSq, g, k]
  have hr₀ : r b ≠ 0 := hU₀ z
  have hr₁ : r (b + ε ^ 3 * H z) ≠ 0 := hU
  field_simp [hε, hr₀, hr₁]
  ring

/-- The heat-trace estimate places the initial signed mean plus its explicit
pre-trace error in the two-sided envelope interval. -/
theorem inward_initial_gamma_add_error_bounds_of_heat_trace
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ lam : Plane → ℝ}
    {J ε c ℓ Gb M cmin cmax E : ℝ} {N Λ : ℕ} {y : Plane}
    (hN : 1 ≤ N) (hΛ : (4 : ℝ) ≤ Λ) (hcmin : 0 < cmin)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * M / cmin ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hval : |lam y| ≤ 1)
    (hx : |fderiv ℝ lam y (1, 0)| ≤ M) (hy : |fderiv ℝ lam y (0, 1)| ≤ M)
    (hε : ε ≠ 0)
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ θ, R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) ≠ 0)
    (hH₀ : ContDiff ℝ 2 H₀)
    (hP : ContDiff ℝ 2 (fun x => angularMean (fun θ =>
      G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x)))))
    (hQform : ∀ x, (fun θ => Q (θ, x)) =
      angularPotential N (245760 * lam x / ((Λ : ℝ) ^ 2 * (N : ℝ))))
    {H : ℝ → UnitSphere → ℝ} {F : Space → ℝ} {z : UnitSphere}
    (hchart : inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y =
      (J ^ 2)⁻¹ * sphereLaplacian (H 1) z)
    (hbase : -(cmax / ((Λ : ℝ) ^ 2 * (N : ℝ))) ≤
      2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2)
    (hsign : 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2 ≤
      -(cmin / ((Λ : ℝ) ^ 2 * (N : ℝ))))
    (htrace : |F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H 1) z| ≤ E)
    (hsmall : E / 2 ≤ cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ))) :
    let P := fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2))
    let δ := inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y +
      inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)
    cmin / (2 * (Λ : ℝ) ^ 2 * (N : ℝ)) ≤ inwardInitialGamma J ε c N Λ R Q y + δ ∧
      inwardInitialGamma J ε c N Λ R Q y + δ ≤
        (cmax + cmin / 2) / ((Λ : ℝ) ^ 2 * (N : ℝ)) := by
  intro P δ
  have hmean := inward_initial_round_mean_eq_heat_profile (J := J) (ℓ := ℓ) (Gb := Gb)
    hε hG hR hQ hH hGR hQp hHp hRp hGp y hU hH₀ hP
  dsimp only at hmean
  rw [hchart, hQform y, ← angularEnvelopeFunctional,
    inwardLeadingFluxDiv_eq_angularFlux (hQ.differentiable (by decide)) hQform y] at hmean
  change -inwardInitialGamma J ε c N Λ R Q y = _ + δ at hmean
  apply angular_gamma_bounds_of_heat_trace hN hΛ hcmin hlarge hlam hval hx hy
    hbase hsign (R := 0) ?_ htrace
  · simpa only [abs_zero, zero_add] using hsmall
  · rw [neg_add, hmean]
    ring

/-- The reciprocal expansion on the initial graph retains the true round
angular slope and the true corrected tilt in its quadratic coefficient. -/
theorem inward_initial_velocity_eq
    {J ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (z : Phase) (hU : R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let U := R (inwardInitialHeight ε c N Λ R Q z, z)
    let q := fderiv ℝ Q z (angularTime N, 0)
    let S (v : Phase) := fderiv ℝ Q z v + ε * fderiv ℝ H z v
    let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
    let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
    let Yᵣ : Phase := (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)
    let a := Q z + c + ε * H z - fderiv ℝ H z (angularTime N, 0) +
      (S Y₁ ^ 2 + S Y₂ ^ 2 - (J ^ 2)⁻¹ * S Yᵣ ^ 2) / 4 -
      inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2
    U = 1 + ε * q + ε ^ 2 * (q ^ 2 - a) +
      ε ^ 3 * U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a) :=
  inward_corrected_graph_velocity hQ hH hε hU z (angularTime N, 0)
    (angularX N Λ, ε • (1, 0)) (angularY N Λ, ε • (0, 1))
    (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)

private theorem trace_quadratic_coefficient_eq {ε : ℝ} (hε : ε ≠ 0) (U q : ℝ) :
    U = 1 + ε * q + ε ^ 2 * ((U - 1 - ε * q) / ε ^ 2) := by
  field_simp [hε]
  ring

/-- The initial velocity times the graph slope has the predicted leading
mean flux. The order-four integrand retains the exact quadratic
coefficient of the displaced velocity. -/
theorem angularMean_inward_initial_flux_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ} (hR : Continuous R)
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let H := inwardInitialCorrector ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let K := fun z => fderiv ℝ Q z (v, 0)
    let S := fun z => fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
    angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) (v, ε • w)) =
      ε ^ 3 * angularMean (fun θ => q (θ, y) * K (θ, y)) +
      ε ^ 4 * angularMean (fun θ => q (θ, y) * S (θ, y) +
        W (θ, y) * (K (θ, y) + ε * S (θ, y))) := by
  intro B U H q W K S
  have hB : Continuous B :=
    (continuous_const.add (continuous_const.mul (hQ.continuous.add continuous_const))).add
      (continuous_const.mul hH.continuous)
  have hU : Continuous U := hR.comp (hB.prodMk continuous_id)
  have hq : Continuous q := (hQ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hW : Continuous W :=
    ((hU.sub continuous_const).sub (continuous_const.mul hq)).div_const _
  have hflux := angularMean_inward_corrected_flux hQ hH hW hQp hHp hQm hHm
    ε c y (angularTime N) v w
  dsimp only at hflux
  have hactual (z : Phase) : 1 + ε * q z + ε ^ 2 * W z = U z :=
    (trace_quadratic_coefficient_eq hε (U z) (q z)).symm
  calc
    _ = angularMean (fun θ => (1 + ε * q (θ, y) + ε ^ 2 * W (θ, y)) *
        fderiv ℝ B (θ, y) (v, ε • w)) := by simp only [hactual]
    _ = _ := hflux

private theorem graphSecond_eq_fderiv_fderiv {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (y v : Plane) :
    graphSecond f y v = fderiv ℝ (fderiv ℝ f) y v v := by
  unfold graphSecond
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) y) (differentiableAt_const v), fderiv_const_apply]
  change fderiv ℝ f y 0 + fderiv ℝ (fderiv ℝ f) y v v = _
  rw [map_zero, zero_add]

private theorem norm_iteratedFDeriv_apply_id_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Plane → Plane →L[ℝ] F} (hu : ContDiff ℝ ∞ u)
    (x : Plane) (k : ℕ) {M : ℝ} (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i u x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun y => u y y) x‖ ≤
      (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) (id : Plane → Plane) x‖) * M := by
  refine (norm_iteratedFDeriv_clm_apply (g := id) (n := k) hu contDiff_id x (by simp)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    _ ≤ (k.choose i : ℝ) * M * ‖iteratedFDeriv ℝ (k - i) (id : Plane → Plane) x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i hi') (Nat.cast_nonneg _))
        (norm_nonneg _)
    _ = _ := by ac_rfl

private theorem norm_iteratedFDeriv_real_const_mul {f : Plane → ℝ} {n : ℕ} {x : Plane}
    (hf : ContDiff ℝ n f) {a : ℝ} (ha : 0 ≤ a) :
    ‖iteratedFDeriv ℝ n (fun y => a * f y) x‖ = a * ‖iteratedFDeriv ℝ n f x‖ := by
  change ‖iteratedFDeriv ℝ n (fun y => a • f y) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' hf.contDiffAt, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

/-- The slow round Laplacian is bounded at each fixed derivative order by
the input jets through two further orders. The constant is independent of
the input function and of its jet bound. -/
theorem exists_norm_iteratedFDeriv_inwardRoundLaplacian_le (n : ℕ) (x : Plane) :
    ∃ C ≥ 0, ∀ {J : ℝ}, 1 ≤ J → ∀ {f : Plane → ℝ}, ContDiff ℝ ∞ f → ∀ {M : ℝ}, 0 ≤ M →
      (∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k f x‖ ≤ M) →
      ‖iteratedFDeriv ℝ n (fun y => inwardRoundLaplacian J 1 f y (1, 0) (0, 1) y) x‖ ≤ C * M := by
  let A (k : ℕ) := ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * ‖iteratedFDeriv ℝ (k - i) (id : Plane → Plane) x‖
  let B := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * A i * ‖iteratedFDeriv ℝ (n - i) (id : Plane → Plane) x‖
  have hA (k) : 0 ≤ A k := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (norm_nonneg _)
  refine ⟨‖((1, 0) : Plane)‖ ^ 2 + ‖((0, 1) : Plane)‖ ^ 2 +
    (B + 2 * A n), by positivity, ?_⟩
  intro J hJ f hf M hM hjets
  let D := fderiv ℝ f
  let D₂ := fderiv ℝ D
  have hd : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  have hd₂ : ContDiff ℝ ∞ D₂ := hd.fderiv_right (by simp)
  have hD (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k D x‖ ≤ M := by
    rw [show D = fderiv ℝ f from rfl, norm_iteratedFDeriv_fderiv]
    exact hjets _ (by omega)
  have hD₂ (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k D₂ x‖ ≤ M := by
    rw [show D₂ = fderiv ℝ (fderiv ℝ f) from rfl,
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hjets _ (by omega)
  have happly (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (fun y => D₂ y y) x‖ ≤ A k * M :=
    norm_iteratedFDeriv_apply_id_le hd₂ x k (fun i hi => hD₂ i (hi.trans hk))
  have hr₁ : ‖iteratedFDeriv ℝ n (fun y => D y y) x‖ ≤ A n * M :=
    norm_iteratedFDeriv_apply_id_le hd x n hD
  have hr₂ : ‖iteratedFDeriv ℝ n (fun y => D₂ y y y) x‖ ≤ B * M := by
    have hd₂id : ContDiff ℝ ∞ (fun y => D₂ y y) := hd₂.clm_apply contDiff_id
    refine (norm_iteratedFDeriv_clm_apply (g := id) (n := n) hd₂id
      contDiff_id x (by simp)).trans ?_
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ ≤ (n.choose i : ℝ) * (A i * M) * ‖iteratedFDeriv ℝ (n - i) (id : Plane → Plane) x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (happly i hi') (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = _ := by ac_rfl
  have hf₂ (v : Plane) :
      ‖iteratedFDeriv ℝ n (fun y => D₂ y v v) x‖ ≤ ‖v‖ ^ 2 * M := by
    calc
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ n (fun y => D₂ y v) x‖ :=
        norm_iteratedFDeriv_clm_apply_const (hd₂.clm_apply contDiff_const).contDiffAt (by simp)
      _ ≤ ‖v‖ * (‖v‖ * ‖iteratedFDeriv ℝ n D₂ x‖) :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_clm_apply_const hd₂.contDiffAt (by simp)) (norm_nonneg _)
      _ ≤ ‖v‖ ^ 2 * M := by
        rw [← mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_left (hD₂ n le_rfl) (sq_nonneg _)
  let f₁ := fun y => D₂ y (1, 0) (1, 0)
  let f₂ := fun y => D₂ y (0, 1) (0, 1)
  let r₁ := fun y => D y y
  let r₂ := fun y => D₂ y y y
  have hs₁ : ContDiff ℝ n f₁ := ((hd₂.clm_apply contDiff_const).clm_apply contDiff_const).of_le
    (by simp)
  have hs₂ : ContDiff ℝ n f₂ := ((hd₂.clm_apply contDiff_const).clm_apply contDiff_const).of_le
    (by simp)
  have hrs₁ : ContDiff ℝ n r₁ := (hd.clm_apply contDiff_id).of_le (by simp)
  have hrs₂ : ContDiff ℝ n r₂ := ((hd₂.clm_apply contDiff_id).clm_apply contDiff_id).of_le (by simp)
  have hs :
      (fun y => inwardRoundLaplacian J 1 f y (1, 0) (0, 1) y) =
        fun y => (f₁ y + f₂ y) - (J ^ 2)⁻¹ * (r₂ y + 2 * r₁ y) := by
    simp only [inwardRoundLaplacian, graphSecond_eq_fderiv_fderiv hf, D, D₂,
      f₁, f₂, r₁, r₂, mul_one]
  have hr₁s : ContDiff ℝ n (fun y => 2 * r₁ y) := contDiff_const.mul hrs₁
  have hrSum : ContDiff ℝ n (fun y => r₂ y + 2 * r₁ y) := hrs₂.add hr₁s
  have hJ₀ : 0 ≤ (J ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg J)
  have hrSumNorm : ‖iteratedFDeriv ℝ n (fun y => r₂ y + 2 * r₁ y) x‖ ≤
      B * M + 2 * (A n * M) := by
    rw [fun_iteratedFDeriv_add hrs₂ hr₁s]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n r₂ x‖ + ‖iteratedFDeriv ℝ n (fun y => 2 * r₁ y) x‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        rw [norm_iteratedFDeriv_real_const_mul hrs₁ (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add hr₂ (mul_le_mul_of_nonneg_left hr₁ (by norm_num))
  rw [hs, fun_iteratedFDeriv_sub (hs₁.add hs₂) (contDiff_const.mul hrSum),
    fun_iteratedFDeriv_add hs₁ hs₂]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f₁ x + iteratedFDeriv ℝ n f₂ x‖ +
        ‖iteratedFDeriv ℝ n (fun y => (J ^ 2)⁻¹ * (r₂ y + 2 * r₁ y)) x‖ := norm_sub_le _ _
    _ ≤ (‖((1, 0) : Plane)‖ ^ 2 * M + ‖((0, 1) : Plane)‖ ^ 2 * M) +
        (B * M + 2 * (A n * M)) := by
      rw [norm_iteratedFDeriv_real_const_mul hrSum hJ₀]
      exact add_le_add ((norm_add_le _ _).trans (add_le_add (hf₂ (1, 0)) (hf₂ (0, 1))))
        ((mul_le_mul_of_nonneg_left hrSumNorm hJ₀).trans
          (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hJ))))
    _ = _ := by simp only [add_mul, mul_assoc]

/-- The pre-trace Laplacian term costs at most the heat-trace scale at any
fixed slow order when applied to the displaced potential remainder. -/
theorem exists_norm_iteratedFDeriv_inward_potential_laplacian_le (n : ℕ) (x : Plane) :
    ∃ C ≥ 0, ∀ {J ε M : ℝ}, 1 ≤ J → 0 < ε → ε ≤ 1 → 0 ≤ M →
      ∀ {P : Plane → ℝ}, ContDiff ℝ ∞ P →
        (∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k P x‖ ≤ M * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) →
        ‖iteratedFDeriv ℝ n (fun y =>
          inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) x‖ ≤
          C * M * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_inwardRoundLaplacian_le n x
  refine ⟨C / 2, by positivity, ?_⟩
  intro J ε M hJ hε hε₁ hM P hP hjets
  have hL : ContDiff ℝ ∞ (fun y => inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y) := by
    simp only [inwardRoundLaplacian, graphSecond_eq_fderiv_fderiv hP]
    have hd : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
    have hd₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ P)) := hd.fderiv_right (by simp)
    exact (((hd₂.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((hd₂.clm_apply contDiff_const).clm_apply contDiff_const)).sub
      (contDiff_const.mul (((hd₂.clm_apply contDiff_id).clm_apply contDiff_id).add
        (contDiff_const.mul (hd.clm_apply contDiff_id))))
  rw [show (fun y => inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) =
      (fun y => (2 * ε ^ 2)⁻¹ * inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y) from
      funext fun _ => div_eq_inv_mul _ _]
  have hL' : ContDiff ℝ n (fun y => inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y) :=
    hL.of_le (by simp)
  rw [norm_iteratedFDeriv_real_const_mul hL' (by positivity : 0 ≤ (2 * ε ^ 2)⁻¹)]
  calc
    _ ≤ (2 * ε ^ 2)⁻¹ * (C * (M * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10))) :=
      mul_le_mul_of_nonneg_left (h hJ hP (by positivity) hjets) (by positivity)
    _ = (C / 2 * M) * (ε * (ε ^ (-1 / 128 : ℝ)) ^ 10) := by
      field_simp [hε.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (inward_pretrace_scale_le hε hε₁) (by positivity)

/-- The normalized Hessian contribution for each lifted chart direction.
The order-three pairing has canceled, and the order-five tail uses the
actual velocity coefficient on the cubic graph. -/
theorem angularMean_inward_initial_graphSecond_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ} (hR : Continuous R)
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let H := inwardInitialCorrector ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let Y : Phase := (v, ε • w)
    let D := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0) +
      ε * graphSecond Q z (0, w) + graphSecond H z Y
    angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) / ε ^ 4 =
      angularMean (fun θ => W (θ, y) * graphSecond Q (θ, y) (v, 0) + q (θ, y) * D (θ, y)) +
        ε * angularMean (fun θ => W (θ, y) * D (θ, y)) := by
  intro B U H q W Y D
  have hB : Continuous B :=
    (continuous_const.add (continuous_const.mul (hQ.continuous.add continuous_const))).add
      (continuous_const.mul hH.continuous)
  have hU : Continuous U := hR.comp (hB.prodMk continuous_id)
  have hq : Continuous q := (hQ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hW : Continuous W :=
    ((hU.sub continuous_const).sub (continuous_const.mul hq)).div_const _
  have hs := angularMean_inward_corrected_graphSecond hQ hH hW hQp hHp hQm hHm
    ε c y (angularTime N) v w
  dsimp only at hs
  have heq :
      (fun θ => U (θ, y) * graphSecond B (θ, y) Y) =
        fun θ => (1 + ε * q (θ, y) + ε ^ 2 * W (θ, y)) * graphSecond B (θ, y) Y :=
    funext fun θ => congrArg (fun u => u * graphSecond B (θ, y) Y)
      (trace_quadratic_coefficient_eq hε (U (θ, y)) (q (θ, y)))
  rw [heq]
  have hs' : angularMean (fun θ => (1 + ε * q (θ, y) + ε ^ 2 * W (θ, y)) *
      graphSecond B (θ, y) Y) = _ := hs
  rw [hs']
  field_simp [hε]
  ring

/-- On the initial graph, the displaced-potential estimates for radial
segments and the radius-one tail control the normalized slow round
Laplacian at every fixed order. -/
theorem exists_norm_iteratedFDeriv_inward_initial_displaced_laplacian_le (n : ℕ) (x : Plane) :
    ∃ C ≥ 0, ∀ {G R : ℝ × Phase → ℝ} {Q F₀ T : Phase → ℝ} {H₀ : Plane → ℝ}
      {J ε c Gb M K L : ℝ} {N Λ : ℕ},
      1 ≤ J → 0 < ε → ε ≤ 1 → 0 ≤ M → 0 ≤ K → 0 ≤ L →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) → ContDiff ℝ ∞ T →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      (∀ y, angularMean (fun θ => F₀ (θ, y)) = 0) → Continuous F₀ →
      (∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z) →
      let H := inwardInitialCorrector ε c N Λ R Q
      let A := fun z => Q z + c + ε * H z
      let P := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c / 2))
      ContDiff ℝ ∞ P →
      (∀ k ≤ n + 2, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun y => A (θ, y) *
          (deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2)) x‖ ≤
          M * ε) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => H (θ, y)) x‖ ≤ K) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (θ, y)) x‖ ≤
        L * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) x‖ ≤
        C * (M + K / 2 + L) * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_inward_potential_laplacian_le n x
  refine ⟨C, hC, ?_⟩
  intro G R Q F₀ T H₀ J ε c Gb M K L N Λ hJ hε hε₁ hM hK hL hG hQ hH hT
    hQm hF₀m hF₀ htrace H A P hP hseg hHbound htail
  have hD : 1 ≤ ε ^ (-1 / 128 : ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (z := (-1 / 128 : ℝ)) hε hε₁ (by norm_num)
  refine h hJ hε hε₁ (by positivity) hP fun k hk => ?_
  exact norm_iteratedFDeriv_inward_initial_potential_mean_le hε hD hM hK hG hQ hH hT
    hQm hF₀m hF₀ htrace k x (hseg k hk) (hHbound k hk) (htail k hk)

private theorem contDiff_inward_interval_average {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..b, f (x, t)) := by
  by_cases hb : b = 0
  · subst b
    simp only [intervalIntegral.integral_same]
    exact contDiff_const
  have hs : ContDiff ℝ ∞ (fun p : X × ℝ => f (p.1, b * p.2)) :=
    hf.comp (by fun_prop)
  have hi : ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (x, b * t)) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun x t => f (x, b * t))
      convex_univ uniqueDiffOn_univ hs.contDiffOn
  have hscale (x : X) :
      (∫ t in (0 : ℝ)..b, f (x, t)) = b * ∫ t in (0 : ℝ)..1, f (x, b * t) := by
    have h := intervalIntegral.integral_comp_mul_right (fun t => f (x, t))
      (a := (0 : ℝ)) (b := 1) hb
    simp only [mul_zero, mul_one, mul_comm _ b] at h
    rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  rw [funext hscale]
  exact contDiff_const.mul hi

/-- Integrating over the two fixed angular periods preserves smoothness
in the slow variables. -/
theorem contDiff_inward_angularMean {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => angularMean (fun θ => f (θ, y))) := by
  have hi : ContDiff ℝ ∞ (fun p : Plane × ℝ =>
      ∫ t in (0 : ℝ)..(2 * Real.pi), f ((p.2, t), p.1)) :=
    contDiff_inward_interval_average (hf.comp
      (by fun_prop : ContDiff ℝ ∞ (fun p : (Plane × ℝ) × ℝ => ((p.1.2, p.2), p.1.1)))) _
  exact (contDiff_inward_interval_average hi _).div_const _

/-- Exact slow function whose jets are the error of the mean in the proof of Lemma 3.10. Replacing
the heat profile by its target adds half their slow Laplacian discrepancy. -/
theorem inward_initial_mean_sub_heat_target_eq
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ F : Plane → ℝ}
    {J ε c ℓ Gb : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hHp : InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q))
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (hH₀ : ContDiff ℝ 2 H₀) :
    let P := fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2))
    (fun y => -inwardInitialGamma J ε c N Λ R Q y -
      (2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, y)) + F y / 2 -
        inwardLeadingFluxDiv N Λ Q y / 4)) =
    fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y +
      inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2) +
      (inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y - F y) / 2 := by
  intro P
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hP := (contDiff_inward_angularMean (hG.comp (hB.prodMk contDiff_id))).of_le
    (show (2 : ℕ∞ω) ≤ ∞ by simp)
  funext y
  have hm := inward_initial_round_mean_eq_heat_profile (J := J) (ℓ := ℓ) (Gb := Gb)
    hε (hG.of_le (by simp)) hR (hQ.of_le (by simp)) (hH.of_le (by simp))
    hGR hQp hHp hRp hGp y (fun θ => hU (θ, y)) hH₀ hP
  dsimp only at hm ⊢
  rw [hm]
  ring

/-- The actual initial correction is periodic in both angles because
each lattice character is periodic in those angles. -/
theorem inwardInitialCorrector_periodic (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) :
    InwardPhasePeriodic (inwardInitialCorrector ε c N Λ R Q) := by
  constructor
  · rintro ⟨⟨s, t⟩, y⟩
    simp only [Prod.mk_add_mk, add_zero]
    simp only [inwardInitialCorrector, inwardQuadraticTiltCorrector,
      inwardTemporalCorrector, layerFastInverse, latticeReconstruct, latticeSeries]
    simp_rw [fun q => lattice_char_periodic_fst 1 t 0 q s]
  · rintro ⟨⟨s, t⟩, y⟩
    simp only [Prod.mk_add_mk, add_zero]
    simp only [inwardInitialCorrector, inwardQuadraticTiltCorrector,
      inwardTemporalCorrector, layerFastInverse, latticeReconstruct, latticeSeries]
    simp_rw [fun q => lattice_char_periodic_snd 1 s 0 q t]

end NLW
