module

public import NLW.Acoustic.JoinedPairedCoercivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The smoothed divergence operator of the joined paired energy argument

Section 5.4. The large perturbation of the joined collar problem is replaced by the averaged
operator of (5.37) and (5.39)

  `A_τ U = ∂ₓ Π_τ P₁ Π_τ U + j₀ Π_τ (∂ₓ P₁) Π_τ U`,  `U = F_x`,

and the paired argument uses the additional multiplier `S_τ = Π_τ S₀ Π_τ` of (5.41). Here these
operators are written as compositions of the primitive operators: the average `Π_τ`, the
differentiated average `Dτ = ∂ₓ Π_τ` (bounded for `τ > 0`), multiplication by `P₁` and by `∂ₓ P₁`,
and `S₀`. The field slot `U` is the concrete radial-derivative slot of the project's physical joined
energy space.

* `joinedSmoothedDivergence_skew`: "adding the adjoint". From Leibniz' rule
  `∂ₓ Π (P₁ Π U) = Π (∂ₓP₁) Π U + Π P₁ ∂ₓ Π U` and skewness of `∂ₓ Π_τ`, the
  operator `A_τ` is skew up to the bounded defect `(1 + 2 j₀) Π_τ (∂ₓP₁) Π_τ`.
* `norm_joinedSmoothedDefect_le`: the defect costs only `‖∂ₓ P₁‖`, never `1/τ`.
* The main theorem ASSUMES (not proves): the unperturbed inverse/coercivity data
  (`hclass`, `huniq`, `hK`, `h₀`), the commutator bound `hcomm`, Leibniz' rule `hleib`, and
  the representation of the pairing up to a small remainder (`hpair`, `hB`, `hrest`:
  `pair (B i u) u = κ ⟪A_τ F_x, S₀ F_x⟫ + rest`, `|rest| ≤ δ₀ ‖u‖²`); `hrep` is
  obtained from these by rewriting inside the proof.
* `exists_joinedPerturbedSolution_of_smoothedDivergence`: the input of
  `exists_joinedPerturbedSolution_of_commutatorBounds` with `hJ`, `hS`, `hA`,
  `hN`, `hrep` discharged for these operators.
-/

public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace NLW

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Section 5.4, (5.41): the smoothed pairing multiplier `S_τ = Π_τ S₀ Π_τ`.
-/
@[expose] noncomputable def joinedPairingMultiplier (Pi S₀ : H →L[ℝ] H) : H →L[ℝ] H :=
  Pi.comp (S₀.comp Pi)

/-- Section 5.4: the defect `Π_τ (∂ₓ P₁) Π_τ`, where `P'` is multiplication by `∂ₓ P₁`.
-/
@[expose] noncomputable def joinedSmoothedDefect (Pi P' : H →L[ℝ] H) : H →L[ℝ] H :=
  Pi.comp (P'.comp Pi)

/-- Section 5.4, (5.37) and (5.39): `∂ₓ Π_τ P₁ Π_τ U + j₀ Π_τ (∂ₓ P₁) Π_τ U`, with `Dτ = ∂ₓ Π_τ`,
`P` multiplication by `P₁` and `P'` by `∂ₓ P₁`. -/
@[expose] noncomputable def joinedSmoothedDivergence (j₀ : ℝ) (Pi Dτ P P' : H →L[ℝ] H) :
    H →L[ℝ] H :=
  Dτ.comp (P.comp Pi) + j₀ • joinedSmoothedDefect Pi P'

/-- Without smoothing the multiplier is `S₀`. -/
theorem joinedPairingMultiplier_id (S₀ : H →L[ℝ] H) :
    joinedPairingMultiplier (ContinuousLinearMap.id ℝ H) S₀ = S₀ := by
  ext x
  rfl

/-- The smoothed multiplier is symmetric. -/
theorem joinedPairingMultiplier_symm {Pi S₀ : H →L[ℝ] H}
    (hPi : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ) (hS₀ : ∀ x y, ⟪S₀ x, y⟫_ℝ = ⟪x, S₀ y⟫_ℝ)
    (x y : H) :
    ⟪joinedPairingMultiplier Pi S₀ x, y⟫_ℝ = ⟪x, joinedPairingMultiplier Pi S₀ y⟫_ℝ := by
  change ⟪Pi (S₀ (Pi x)), y⟫_ℝ = ⟪x, Pi (S₀ (Pi y))⟫_ℝ
  rw [hPi, hS₀, hPi]

/-- The defect is symmetric. -/
theorem joinedSmoothedDefect_symm {Pi P' : H →L[ℝ] H}
    (hPi : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ) (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (x y : H) :
    ⟪joinedSmoothedDefect Pi P' x, y⟫_ℝ = ⟪x, joinedSmoothedDefect Pi P' y⟫_ℝ :=
  joinedPairingMultiplier_symm hPi hP' x y

/-- Section 5.4: `A_τ` is skew up to `(1 + 2 j₀) Π_τ (∂ₓ P₁) Π_τ`. -/
theorem joinedSmoothedDivergence_skew {j₀ : ℝ} {Pi Dτ P P' : H →L[ℝ] H}
    (hPi : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ) (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ) (hD : ∀ x y, ⟪Dτ x, y⟫_ℝ = -⟪x, Dτ y⟫_ℝ)
    (hleib : Dτ.comp (P.comp Pi) = Pi.comp (P'.comp Pi) + Pi.comp (P.comp Dτ)) (x y : H) :
    ⟪joinedSmoothedDivergence j₀ Pi Dτ P P' x, y⟫_ℝ =
      -⟪x, joinedSmoothedDivergence j₀ Pi Dτ P P' y⟫_ℝ +
        ⟪((1 + 2 * j₀) • joinedSmoothedDefect Pi P') x, y⟫_ℝ := by
  have hA (z : H) : joinedSmoothedDivergence j₀ Pi Dτ P P' z =
      Dτ (P (Pi z)) + j₀ • Pi (P' (Pi z)) := rfl
  have hN : ((1 + 2 * j₀) • joinedSmoothedDefect Pi P') x = (1 + 2 * j₀) • Pi (P' (Pi x)) := rfl
  have hx : Dτ (P (Pi x)) = Pi (P' (Pi x)) + Pi (P (Dτ x)) := by
    have h := congrArg (fun T : H →L[ℝ] H => T x) hleib
    exact h
  have hs : ⟪Pi (P' (Pi x)), y⟫_ℝ = ⟪x, Pi (P' (Pi y))⟫_ℝ := by rw [hPi, hP', hPi]
  have h1 : ⟪Pi (P (Dτ x)), y⟫_ℝ = -⟪x, Dτ (P (Pi y))⟫_ℝ := by rw [hPi, hP, hD]
  rw [hA, hA, hN, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, hx, inner_add_left, h1, hs]
  ring

/-- If the averages are contractions, the defect costs only `‖∂ₓ P₁‖`. -/
theorem norm_joinedSmoothedDefect_le {Pi P' : H →L[ℝ] H} (hPi : ‖Pi‖ ≤ 1) :
    ‖joinedSmoothedDefect Pi P'‖ ≤ ‖P'‖ :=
  calc ‖Pi.comp (P'.comp Pi)‖ ≤ ‖Pi‖ * (‖P'‖ * ‖Pi‖) :=
        (Pi.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (P'.opNorm_comp_le Pi) (norm_nonneg _))
    _ ≤ 1 * (‖P'‖ * 1) := by gcongr
    _ = ‖P'‖ := by ring

end Operators

/-- The radial-derivative slot `U = F_x` of the physical joined energy space. -/
@[expose] noncomputable def joinedFluxSlot (R a b S : ℝ) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) (1 : Fin 3)).comp
    ((WithLp.fstL 2 ℝ (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S))
      (JoinedPhysicalShellGradientL2 a b S)).comp
      (WithLp.sndL 2 ℝ (JoinedPhysicalBallL2 R S)
        (WithLp 2 (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) ×
          JoinedPhysicalShellGradientL2 a b S))))

/-- Extracting the slot is a contraction. -/
theorem norm_joinedFluxSlot_le (R a b S : ℝ) : ‖joinedFluxSlot R a b S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  exact (PiLp.norm_apply_le (x := u.snd.fst) 1).trans
    ((WithLp.norm_fst_le (x := u.snd)).trans (WithLp.norm_snd_le (x := u)))

/-- An existentially given form (such as `lhs θ` or `rhs θ` of
`exists_joinedPhysicalSeparatedCoreWeakEquationInverse`) equals any concrete
continuous form with the same values on a family with dense span. -/
theorem joinedForm_eq_of_dense_span {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L₁ L₂ : E →L[ℝ] F) (v : ι → E)
    (hd : Dense (Submodule.span ℝ (Set.range v) : Set E)) (h : ∀ i, L₁ (v i) = L₂ (v i)) :
    L₁ = L₂ :=
  ContinuousLinearMap.ext_on hd (by rintro _ ⟨i, rfl⟩; exact h i)

section Joined

variable {R a b S ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Q" => JoinedCollarEquationTest ε Ω s t
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.37), (5.39) and Lemma 5.6: the perturbed joined collar problem with the averaged
divergence perturbation `A_τ = ∂ₓ Π_τ P₁ Π_τ + j₀ Π_τ (∂ₓ P₁) Π_τ` on the slot `U = F_x` has a weak
Dirichlet solution. The skew structure, the defect bound and `hrep` are proved here; the uniform
commutator bound `hcomm`, see (5.36), Leibniz' rule for the averages, the decomposition of the
pairing, and the tested convergence `hrepT`/`hconv` of the perturbations remain inputs. The limit
operator `P₀` is abstract: it is only the weak limit given by `hP₀`, `hrepT`, `hconv`; its
identification with the operator of the paper without averages is NOT proved here. The pairing uses
the unsmoothed `S₀ = joinedPairingMultiplier id S₀`, not the averaged `S_τ = Π_τ S₀ Π_τ` of (5.41).
-/
theorem exists_joinedPerturbedSolution_of_smoothedDivergence {ι W : Type*} {l : Filter ι}
    [l.NeBot] [AddCommGroup W] [Module ℝ W]
    (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (source : W →ₗ[ℝ] Src) (energy : W →ₗ[ℝ] Energy)
    (hGs : ∀ v, (G (source v) : Energy) = energy v) (hdense : DenseRange source) {c K : ℝ}
    (hclass : ∀ v, c * ‖energy v‖ ^ 2 ≤ pair (source v) (energy v))
    (huniq : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      (∀ q, lhs q u = 0) → u = 0)
    (hK : ‖pair‖ ≤ K)
    (Pi Dτ : ι → Hx →L[ℝ] Hx) (P P' S₀ : Hx →L[ℝ] Hx) (j₀ : ℝ)
    (hPi : ∀ i x y, ⟪Pi i x, y⟫_ℝ = ⟪x, Pi i y⟫_ℝ) (hPin : ∀ i, ‖Pi i‖ ≤ 1)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) (hP' : ∀ x y, ⟪P' x, y⟫_ℝ = ⟪x, P' y⟫_ℝ)
    (hS₀ : ∀ x y, ⟪S₀ x, y⟫_ℝ = ⟪x, S₀ y⟫_ℝ)
    (hD : ∀ i x y, ⟪Dτ i x, y⟫_ℝ = -⟪x, Dτ i y⟫_ℝ)
    (hleib : ∀ i, (Dτ i).comp (P.comp (Pi i)) =
      (Pi i).comp (P'.comp (Pi i)) + (Pi i).comp (P.comp (Dτ i)))
    (B : ι → Energy →L[ℝ] Src) (Tsrc : Src →L[ℝ] Hx) (rest : Src → Energy → ℝ)
    {κ d₁ δ₀ : ℝ}
    (hpair : ∀ f u, pair f u = κ * ⟪Tsrc f, S₀ (joinedFluxSlot R a b S u)⟫_ℝ + rest f u)
    (hB : ∀ i u, Tsrc (B i u) =
      joinedSmoothedDivergence j₀ (Pi i) (Dτ i) P P' (joinedFluxSlot R a b S u))
    (hrest : ∀ i, ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      |rest (B i u) u| ≤ δ₀ * ‖u‖ ^ 2)
    (hcomm : ∀ i, ‖(joinedSmoothedDivergence j₀ (Pi i) (Dτ i) P P').comp S₀ -
      S₀.comp (joinedSmoothedDivergence j₀ (Pi i) (Dτ i) P P')‖ ≤ d₁)
    (hδ₀ : 0 ≤ δ₀) (hsmall : |κ| * ((d₁ + |1 + 2 * j₀| * ‖P'‖ * ‖S₀‖) / 2) + δ₀ < c)
    (P₀ : Q → Energy →L[ℝ] ℝ) (T : ι → Energy →L[ℝ] Energy) (w : Q → Energy)
    (hrepT : ∀ i q, (rhs q).comp (B i) = innerSL ℝ (T i (w q)))
    (hP₀ : ∀ q, P₀ q = innerSL ℝ (w q)) {M : ℝ} (hT : ∀ i, ‖T i‖ ≤ M)
    {D : Set Energy} (hDd : Dense D) (hconv : ∀ y ∈ D, Tendsto (fun i ↦ T i y) l (𝓝 y))
    (f : Src) :
    ∃ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      ‖u‖ ≤ K / (c - (|κ| * ((d₁ + |1 + 2 * j₀| * ‖P'‖ * ‖S₀‖) / 2) + δ₀)) * ‖f‖ ∧
        ∀ q, lhs q u + P₀ q u = rhs q f := by
  have hN (i : ι) : ‖(1 + 2 * j₀) • joinedSmoothedDefect (Pi i) P'‖ * ‖S₀‖ ≤
      |1 + 2 * j₀| * ‖P'‖ * ‖S₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    exact norm_joinedSmoothedDefect_le (hPin i)
  exact exists_joinedPerturbedSolution_of_commutatorBounds hab test lhs rhs pair G h₀ source
    energy hGs hdense hclass huniq hK B (joinedFluxSlot R a b S)
    (fun i ↦ joinedSmoothedDivergence j₀ (Pi i) (Dτ i) P P')
    (fun i ↦ (1 + 2 * j₀) • joinedSmoothedDefect (Pi i) P') S₀
    (norm_joinedFluxSlot_le R a b S) hS₀
    (fun i ↦ joinedSmoothedDivergence_skew (hPi i) hP hP' (hD i) (hleib i)) hcomm hN
    (fun i u hu ↦ by
      rw [hpair, hB, add_sub_cancel_left]
      exact hrest i u hu)
    hδ₀ hsmall P₀ T w hrepT hP₀ hT hDd hconv f

end Joined

end NLW
