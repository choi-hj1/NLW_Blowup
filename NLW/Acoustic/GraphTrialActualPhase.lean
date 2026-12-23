module

public import NLW.Acoustic.GraphTrialCoefficientMatch

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Actual acoustic phase coefficients of the trial graph

The acoustic Taylor forms are taken at the ordered two-jet of the reference
graph. Each positive graph degree uses the clock shift on both derivative
slots of its own jet.
-/

public section

open Finset Filter
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "A" => ST → ℝ → ℝ
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "J" => ST → ℝ → Jet
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private def phaseDifferentiableAt (z : ST) : Submodule ℝ (ST → ℝ) where
  carrier := {u | DifferentiableAt ℝ u z}
  zero_mem' := differentiableAt_const _
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.const_smul c

private noncomputable def phaseFieldAt (i : Fin 4) (z : ST) :
    phaseDifferentiableAt z →ₗ[ℝ] ℝ where
  toFun u := acousticFieldDeriv (trialChartDirection i) u.val z
  map_add' u v := by
    change fderiv ℝ (u.val + v.val) z (trialChartDirection i z) = _
    rw [fderiv_add u.property v.property]
    rfl
  map_smul' c u := by
    change fderiv ℝ (c • u.val) z (trialChartDirection i z) = _
    rw [fderiv_const_smul u.property]
    rfl

/-- Coordinate differentiation on the formal coefficient space. The linear
extension at each point agrees with differentiation on differentiable slices. -/
noncomputable def graphTrialCoordinateDerivative (i : Fin 4) : A →ₗ[ℚ] A :=
  LinearMap.pi fun z ↦ LinearMap.pi fun θ ↦
    ((phaseFieldAt i z).exists_extend.choose.restrictScalars ℚ).comp
      (LinearMap.pi fun x ↦ (LinearMap.proj (φ := fun _ : ℝ ↦ ℝ) θ).comp
        (LinearMap.proj (φ := fun _ : ST ↦ ℝ → ℝ) x))

/-- The coordinate derivative agrees with the chart field on a differentiable
slice at fixed oscillator angle. -/
theorem graphTrialCoordinateDerivative_apply (i : Fin 4) {u : A} {z : ST} {θ : ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u x θ) z) :
    graphTrialCoordinateDerivative i u z θ =
      acousticFieldDeriv (trialChartDirection i) (fun x ↦ u x θ) z := by
  change (phaseFieldAt i z).exists_extend.choose (fun x ↦ u x θ) = _
  exact DFunLike.congr_fun (phaseFieldAt i z).exists_extend.choose_spec
    (⟨fun x ↦ u x θ, hu⟩ : phaseDifferentiableAt z)

/-- Apply the supplied time map to the time slot and retain the chart
derivatives in the spatial slots. -/
@[expose] noncomputable def graphTrialPhaseDirection (D : A →ₗ[ℚ] A) (i : Fin 4) :
    A →ₗ[ℚ] A :=
  Fin.cases D (fun j ↦ graphTrialCoordinateDerivative j.succ) i

/-- The graph-variation jet at fixed angle, with ordered second derivatives. -/
@[expose] noncomputable def graphTrialPhaseJet (D : A →ₗ[ℚ] A) : A →ₗ[ℚ] J :=
  LinearMap.pi fun z ↦ LinearMap.pi fun θ ↦
    let e : A →ₗ[ℚ] ℝ := (LinearMap.proj (φ := fun _ : ℝ ↦ ℝ) θ).comp
      (LinearMap.proj (φ := fun _ : ST ↦ ℝ → ℝ) z)
    let d := graphTrialPhaseDirection D
    e.prod ((LinearMap.pi fun i ↦ e.comp (d i)).prod
      (LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ e.comp ((d i).comp (d j))))

/-- Evaluation of a formal trial coefficient at a slow point and an angle. -/
@[expose] noncomputable def graphTrialPhaseEval (z : ST) (θ : ℝ) : A →ₐ[ℚ] ℝ :=
  (Pi.evalAlgHom ℚ (fun _ : ℝ ↦ ℝ) θ).comp (Pi.evalAlgHom ℚ (fun _ : ST ↦ ℝ → ℝ) z)

/-- Evaluation of the formal graph-variation jet. -/
@[expose] noncomputable def graphTrialPhaseJetEval (z : ST) (θ : ℝ) : J →ₗ[ℚ] Jet :=
  (LinearMap.proj (φ := fun _ : ℝ ↦ Jet) θ).comp
    (LinearMap.proj (φ := fun _ : ST ↦ ℝ → Jet) z)

/-- Trial data with the actual acoustic jet and normalized Taylor forms.
The angle, drift, and slow wave maps are supplied independently. -/
@[expose] noncomputable def graphTrialPhaseFormalData (α δ : ℝ) (ψ₀ : ST → ℝ)
    (angle : A →ₗ[ℚ] A)
    (drift slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A)) :
    TrialFormalData A J where
  angle := angle
  slowTime := graphTrialCoordinateDerivative 0
  decay := fun _ _ ↦ δ
  acousticJet := graphTrialPhaseJet
  acousticLinear := LinearMap.pi fun z ↦ LinearMap.pi fun θ ↦
    ((fderiv ℝ (graphTrialAcousticJetMap α δ z)
      (trialDegreeJet δ rate trialChartDirection 0 ψ₀ z)).toLinearMap.restrictScalars ℚ).comp
        (graphTrialPhaseJetEval z θ)
  acousticTaylor k := MultilinearMap.pi fun z ↦ MultilinearMap.pi fun θ ↦
    MultilinearMap.compLinearMap
      ((graphTrialAcousticTaylorSeries α δ ψ₀ z k).toMultilinearMap.restrictScalars ℚ)
      (fun _ ↦ graphTrialPhaseJetEval z θ)
  drift := drift
  slowWave := slowWave

variable {α δ : ℝ} {ψ₀ : ST → ℝ}
variable {angle : A →ₗ[ℚ] A}
variable {drift slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A)}

local notation "T" => (graphTrialPhaseFormalData α δ ψ₀ angle drift slowWave)

private theorem graphTrialPhaseDirection_shifted_apply (i : Fin 4) (m : ℕ)
    {u : A} {z : ST} {θ : ℝ} (hu : DifferentiableAt ℝ (fun x ↦ u x θ) z) :
    graphTrialPhaseDirection (trialShiftedTime (T).slowTime (T).decay m) i u z θ =
      trialDegreeField δ (rate i) (trialChartDirection i) m (fun x ↦ u x θ) z := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change graphTrialCoordinateDerivative 0 u z θ - (m : ℝ) * δ * u z θ = _
    simp only [graphTrialCoordinateDerivative_apply 0 hu, trialDegreeField,
      spacetimeBasisDirection_zero, mul_one]
  · change graphTrialCoordinateDerivative j.succ u z θ = _
    simp only [graphTrialCoordinateDerivative_apply j.succ hu, trialDegreeField,
      spacetimeBasisDirection_succ, mul_zero, zero_mul, sub_zero]

/-- The formal degree-shifted jet agrees with the actual lifted jet
coefficient. Both differentiation slots carry the same degree shift. -/
theorem graphTrialPhaseJet_shifted_apply (m : ℕ) {u : A} {z : ST} {θ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun x ↦ u x θ) z) :
    graphTrialPhaseJetEval z θ
      ((T).acousticJet (trialShiftedTime (T).slowTime (T).decay m) u) =
      trialDegreeJet δ rate trialChartDirection m (fun x ↦ u x θ) z := by
  let d := graphTrialPhaseDirection (trialShiftedTime (T).slowTime (T).decay m)
  let D := fun i ↦ trialDegreeField δ (rate i) (trialChartDirection i) m
  have he (i : Fin 4) : (fun x ↦ d i u x θ) =ᶠ[𝓝 z] D i (fun x ↦ u x θ) :=
    (hu.eventually (by simp)).mono fun _ hy ↦
      graphTrialPhaseDirection_shifted_apply i m (hy.differentiableAt (by simp))
  have hd (i : Fin 4) : DifferentiableAt ℝ (D i (fun x ↦ u x θ)) z :=
    ((hu.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply
      (differentiableAt_const _)).sub
      ((hu.differentiableAt (by simp)).const_mul ((m : ℝ) * δ * rate i))
  change (u z θ, (fun i ↦ d i u z θ), fun i j ↦ d i (d j u) z θ) =
    (u z θ, (fun i ↦ D i (fun x ↦ u x θ) z), fun i j ↦ D i (D j (fun x ↦ u x θ)) z)
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ (he i).eq_of_nhds) (funext fun i ↦ ?_))
  funext j
  change d i (d j u) z θ = D i (D j (fun x ↦ u x θ)) z
  dsimp only [d, D]
  rw [graphTrialPhaseDirection_shifted_apply (α := α) (ψ₀ := ψ₀) (angle := angle)
      (drift := drift) (slowWave := slowWave) i m ((hd j).congr_of_eventuallyEq (he j)),
    trialDegreeField, trialDegreeField, (he j).eq_of_nhds]
  rw [acousticFieldDeriv, acousticFieldDeriv, (he j).fderiv_eq (𝕜 := ℝ)]

/-- The first normalized Taylor form is the derivative of the acoustic jet map. -/
theorem graphTrialPhaseFormalData_linear_apply (v : J) (z : ST) (θ : ℝ) :
    graphTrialAcousticTaylorSeries α δ ψ₀ z 1 (fun _ ↦ graphTrialPhaseJetEval z θ v) =
      graphTrialPhaseEval z θ ((T).acousticLinear v) := by
  simp only [graphTrialAcousticTaylorSeries, trialNormalizedTaylorSeries, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, iteratedFDeriv_one_apply]
  rfl

/-- Higher normalized Taylor forms are evaluated pointwise on graph jets. -/
theorem graphTrialPhaseFormalData_taylor_apply (k : ℕ) (v : Fin k → J) (z : ST) (θ : ℝ) :
    graphTrialAcousticTaylorSeries α δ ψ₀ z k (fun i ↦ graphTrialPhaseJetEval z θ (v i)) =
      graphTrialPhaseEval z θ ((T).acousticTaylor k v) := rfl

/-- The slow graph coefficients, with the reference graph as the constant term. -/
@[expose] def graphTrialPhaseCoefficients (ψ₀ : ST → ℝ) (f : ℕ → A) (θ : ℝ) :
    ℕ → ST → ℝ
  | 0 => ψ₀
  | m + 1 => fun z ↦ f (m + 1) z θ

/-- The polynomial graph in the independent scale, at fixed oscillator angle. -/
@[expose] noncomputable def graphTrialPhasePolynomial (ψ₀ : ST → ℝ) (f : ℕ → A) (θ : ℝ) (N : ℕ) :
    Point → ℝ :=
  fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * graphTrialPhaseCoefficients ψ₀ f θ m w.1

private theorem trial_zero_scale_sum (N : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ range (N + 1), (0 : ℝ) ^ k * c k) = c 0 := by
  rw [sum_eq_single 0]
  · rw [pow_zero, one_mul]
  · intro k _ hk
    rw [zero_pow hk, zero_mul]
  · exact fun h ↦ (h (mem_range.mpr (Nat.succ_pos N))).elim

private theorem graphTrialPhasePolynomial_zero_jet
    (f : ℕ → A) (z : ST) (θ : ℝ) (N : ℕ)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ m) z) :
    (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = ψ₀ z ∧
      ∀ v : ST, fderiv ℝ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) (v, 0) =
        fderiv ℝ ψ₀ z v := by
  refine ⟨trial_zero_scale_sum _ _, fun v ↦ ?_⟩
  have h := acousticFieldDeriv_trialClockField_polynomial 0 0 (fun _ ↦ v)
    N (graphTrialPhaseCoefficients ψ₀ f θ) (z, 0)
    (fun m hm ↦ (hu m hm).differentiableAt (by simp))
  rw [trial_zero_scale_sum] at h
  unfold graphTrialPhasePolynomial
  simpa only [acousticFieldDeriv, trialClockField, graphTrialPhaseCoefficients, mul_zero,
    zero_mul, sub_zero] using h

/-- Two polynomial graphs with the same frozen graph share the zero-scale
acoustic value. Nondegeneracy there for one graph gives nondegeneracy
near zero for the other graph. -/
theorem graphTrialPhasePolynomial_branch_of_frozen {f g : ℕ → A}
    {z : ST} {θ : ℝ} {N M : ℕ}
    (hf : ∀ k ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ k) z)
    (hg : ∀ k ≤ M, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ g θ k) z)
    (ht : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) ≠ 0)
    (hM : graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) ≠ 0) :
    (∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ g θ M) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ g θ M) (z, H) ≠ 0) ∧
    graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) =
      graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ g θ M) (z, 0) := by
  let F := graphTrialPhasePolynomial ψ₀ f θ N
  let G := graphTrialPhasePolynomial ψ₀ g θ M
  let V := trialClockField δ 1 (fun _ : ST ↦ (1, 0))
  have hF : ContDiffAt ℝ 2 F (z, 0) := contDiffAt_trialPolynomial_finite N _ hf
  have hG : ContDiffAt ℝ 2 G (z, 0) := contDiffAt_trialPolynomial_finite M _ hg
  have hFj := graphTrialPhasePolynomial_zero_jet f z θ N hf
  have hGj := graphTrialPhasePolynomial_zero_jet g z θ M hg
  have hD (v : ST) : fderiv ℝ F (z, 0) (v, 0) = fderiv ℝ G (z, 0) (v, 0) :=
    (hFj.2 v).trans (hGj.2 v).symm
  have htEq : acousticFieldDeriv V F (z, 0) = acousticFieldDeriv V G (z, 0) := by
    simpa only [acousticFieldDeriv, V, trialClockField, mul_zero] using hD (1, 0)
  have htG : 1 + acousticFieldDeriv V G (z, 0) ≠ 0 := htEq ▸ ht
  have hvec (v : ST) : graphTrialVector δ F v (z, 0) = graphTrialVector δ G v (z, 0) := by
    unfold graphTrialVector
    dsimp only
    rw [show F (z, 0) = G (z, 0) from hFj.1.trans hGj.1.symm, hD, htEq]
  have hmass : graphTrialMassSq δ F (z, 0) = graphTrialMassSq δ G (z, 0) := by
    simp only [graphTrialMassSq, hvec]
  have hmassG : graphTrialMassSq δ G (z, 0) ≠ 0 := hmass ▸ hM
  have hv : Continuous V :=
    continuous_const.prodMk (continuous_const.mul continuous_snd)
  have hden : ContinuousAt (fun w ↦ 1 + acousticFieldDeriv V G w) (z, 0) :=
    continuousAt_const.add
      ((hG.fderiv_right_succ (n := 1)).continuousAt.clm_apply hv.continuousAt)
  have hcM : ContinuousAt (graphTrialMassSq δ G) (z, 0) :=
    (contDiffAt_graphTrialMassSq_finite (n := 1)
      (contDiffAt_graphTrialVector_finite hG htG)).continuousAt
  have hc : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  refine ⟨(hc.eventually (hden.eventually_ne htG)).and
    (hc.eventually (hcM.eventually_ne hmassG)), ?_⟩
  rw [graphTrialAcoustic_eq_jetMap α δ hF ht hM,
    graphTrialAcoustic_eq_jetMap α δ hG htG hmassG]
  change graphTrialAcousticJetMap α δ z (trialClockJet δ rate trialChartDirection F (z, 0)) =
    graphTrialAcousticJetMap α δ z (trialClockJet δ rate trialChartDirection G (z, 0))
  apply congrArg (graphTrialAcousticJetMap α δ z)
  exact (trialClockJet_polynomial_at_zero δ rate trialChartDirection N _ z hf
    (fun _ ↦ differentiableAt_const _)).trans
    (trialClockJet_polynomial_at_zero δ rate trialChartDirection M _ z hg
      (fun _ ↦ differentiableAt_const _)).symm

/-- The acoustic Taylor coefficients of the actual polynomial graph realize
the acoustic portion of the formal data. -/
theorem trialTaylorCoeff_graphTrialActualPhase (f : ℕ → A) (z : ST) (θ : ℝ)
    {n N : ℕ} (hn : n ≤ N)
    (hu : ∀ m ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ m) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = 0) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, H)) n =
      graphTrialPhaseEval z θ ((T).acousticCoeff f n) := by
  refine trialTaylorCoeff_graphTrialAcoustic_eq_acousticCoeff T (graphTrialPhaseEval z θ)
    (graphTrialPhaseJetEval z θ).toAddMonoidHom α δ f
    (graphTrialPhaseCoefficients ψ₀ f θ) z hn hu hNear hBase ?_ ?_ ?_
  · intro m hm hmn
    cases m with
    | zero => omega
    | succ m =>
      exact (graphTrialPhaseJet_shifted_apply (angle := angle) (drift := drift)
        (slowWave := slowWave) _ (hu _ (hmn.trans hn))).symm
  · exact fun v ↦ graphTrialPhaseFormalData_linear_apply v z θ
  · exact fun k _ _ v ↦ graphTrialPhaseFormalData_taylor_apply k v z θ

/-- The acoustic phase linearization at shift `γ`. The acoustic derivative is frozen at the
reference jet, and each time derivative on the variation uses `∂_τ - γ`. -/
@[expose] noncomputable def graphTrialShiftedPhaseLinearization (α δ γ : ℝ)
    (ψ₀ u : ST → ℝ) (z : ST) : ℝ :=
  fderiv ℝ (graphTrialAcousticJetMap α δ z)
    (trialDegreeJet δ rate trialChartDirection 0 ψ₀ z)
    (trialDegreeJet γ rate trialChartDirection 1 u z)

private theorem trialDegreeJet_degree_shift (m : ℕ) (δ : ℝ) (u : ST → ℝ) (z : ST) :
    trialDegreeJet δ rate trialChartDirection m u z =
      trialDegreeJet ((m : ℝ) * δ) rate trialChartDirection 1 u z := by
  unfold trialDegreeJet trialDegreeField
  simp only [Nat.cast_one, one_mul]

private theorem trialDegreeField_shifted_second (γ : ℝ) (i j : Fin 4)
    {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    trialDegreeField γ (rate i) (trialChartDirection i) 1
      (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z =
      acousticFieldDeriv (trialChartDirection i) (acousticFieldDeriv (trialChartDirection j) u) z -
        γ * ((rate j) * acousticFieldDeriv (trialChartDirection i) u z +
          (rate i) * acousticFieldDeriv (trialChartDirection j) u z) +
        γ ^ 2 * (rate i) * (rate j) * u z := by
  have hdu : DifferentiableAt ℝ (acousticFieldDeriv (trialChartDirection j) u) z :=
    (hu.fderiv_right_succ (n := 1)).differentiableAt_one.clm_apply (differentiableAt_const _)
  have hd := (hu.differentiableAt (by simp)).hasFDerivAt.const_mul (γ * rate j)
  have he :
      acousticFieldDeriv (trialChartDirection i)
        (fun y ↦ acousticFieldDeriv (trialChartDirection j) u y - γ * (rate j) * u y) z =
        acousticFieldDeriv (trialChartDirection i) (acousticFieldDeriv (trialChartDirection j) u) z -
          γ * (rate j) * acousticFieldDeriv (trialChartDirection i) u z := by
    change fderiv ℝ (acousticFieldDeriv (trialChartDirection j) u -
      (fun y ↦ γ * (rate j) * u y)) z (trialChartDirection i z) = _
    rw [(hdu.hasFDerivAt.sub hd).fderiv]
    rfl
  unfold trialDegreeField
  simp only [Nat.cast_one, one_mul]
  rw [he]
  ring

/-- On the time lift the shifted acoustic phase linearization is exponential
conjugation of the unshifted phase linearization. -/
theorem graphTrialShiftedPhaseLinearization_eq_conjugation (α δ γ : ℝ)
    (ψ₀ : ST → ℝ) {u : ST → ℝ} {z : ST} (hu : ContDiffAt ℝ 2 u z) :
    graphTrialShiftedPhaseLinearization α δ γ ψ₀ u z =
      Real.exp (γ * z.1) * graphTrialShiftedPhaseLinearization α δ 0 ψ₀
        (fun y ↦ Real.exp (-γ * y.1) * u y) z := by
  let a : ST →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Space
  let w : ST → ℝ := fun y ↦ Real.exp (-γ * a y) * u y
  have hr (i : Fin 4) (y : ST) : a (trialChartDirection i y) = rate i := rfl
  have hj : Real.exp (γ * a z) • trialDegreeJet 0 rate trialChartDirection 1 w z =
      trialDegreeJet γ rate trialChartDirection 1 u z := by
    simp only [trialDegreeJet]
    refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · change Real.exp (γ * a z) * (Real.exp (-γ * a z) * u z) = u z
      rw [← mul_assoc, ← Real.exp_add, show γ * a z + -γ * a z = 0 by ring,
        Real.exp_zero, one_mul]
    · change Real.exp (γ * a z) *
          trialDegreeField 0 (rate i) (trialChartDirection i) 1 w z = _
      simp only [trialDegreeField, Nat.cast_one, one_mul, zero_mul, sub_zero, w]
      rw [exp_mul_acousticFieldDeriv_exp_mul a γ _ (hu.differentiableAt (by simp)), hr]
    · funext j
      change Real.exp (γ * a z) *
          trialDegreeField 0 (rate i) (trialChartDirection i) 1
            (trialDegreeField 0 (rate j) (trialChartDirection j) 1 w) z =
          trialDegreeField γ (rate i) (trialChartDirection i) 1
            (trialDegreeField γ (rate j) (trialChartDirection j) 1 u) z
      rw [trialDegreeField_shifted_second γ i j hu]
      unfold trialDegreeField
      simp only [Nat.cast_one, one_mul, zero_mul, sub_zero, w]
      rw [exp_mul_acousticFieldDeriv₂_exp_mul a γ (trialChartDirection i)
        (trialChartDirection j) hu (differentiableAt_const _)
        (Eventually.of_forall (hr j)), hr]
  simp only [graphTrialShiftedPhaseLinearization]
  rw [← hj, map_smul]
  rfl

/-- The acoustic map in the recursion acts by the actual graph phase
linearization at shift `m * δ` on the degree-`m` coefficient. -/
theorem graphTrialPhaseFormalData_shiftedAcoustic_apply (m : ℕ)
    {u : A} {z : ST} {θ : ℝ} (hu : ContDiffAt ℝ 2 (fun x ↦ u x θ) z) :
    graphTrialPhaseEval z θ ((T).shiftedAcoustic m u) =
      graphTrialShiftedPhaseLinearization α δ ((m : ℝ) * δ) ψ₀ (fun x ↦ u x θ) z := by
  change fderiv ℝ (graphTrialAcousticJetMap α δ z)
    (trialDegreeJet δ rate trialChartDirection 0 ψ₀ z)
    (graphTrialPhaseJetEval z θ
      ((T).acousticJet (trialShiftedTime (T).slowTime (T).decay m) u)) = _
  rw [graphTrialPhaseJet_shifted_apply m hu, graphTrialShiftedPhaseLinearization,
    trialDegreeJet_degree_shift m δ (fun x ↦ u x θ) z]

/-- The degree-`m` acoustic coefficient splits into the shifted
linearization and the nonlinear Taylor slots. The latter use graph degrees
strictly below `m`. -/
theorem trialTaylorCoeff_graphTrialActualPhase_eq_linear_add_higher
    (f : ℕ → A) (z : ST) (θ : ℝ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hu : ∀ k ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ k) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = 0) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, H)) m =
      graphTrialShiftedPhaseLinearization α δ ((m : ℝ) * δ) ψ₀ (fun x ↦ f m x θ) z +
        graphTrialPhaseEval z θ ((T).acousticHigherCoeff f m) := by
  rw [trialTaylorCoeff_graphTrialActualPhase (angle := angle) (drift := drift)
    (slowWave := slowWave) f z θ hmN hu hNear hBase]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [TrialFormalData.acousticCoeff, map_add,
    graphTrialPhaseFormalData_shiftedAcoustic_apply _ (hu _ hmN)]

/-- Extract the lower-order acoustic term from the actual graph series by
zeroing its phase coefficients at and above the output degree. -/
theorem trialTaylorCoeff_graphTrialActualPhase_prefix
    (f : ℕ → A) (z : ST) (θ : ℝ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hu : ∀ k ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ k) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = 0) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
      (graphTrialPhasePolynomial ψ₀ (fun k ↦ if k < m then f k else 0) θ N) (z, H)) m =
      graphTrialPhaseEval z θ ((T).acousticHigherCoeff f m) := by
  let g : ℕ → A := fun k ↦ if k < m then f k else 0
  have hg : ∀ k ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ g θ k) z := by
    intro k hk
    cases k with
    | zero => exact hu 0 hk
    | succ k =>
      by_cases h : k + 1 < m
      · simpa only [graphTrialPhaseCoefficients, g, ite_eq_left h] using hu _ hk
      · simpa only [graphTrialPhaseCoefficients, g, ite_eq_right h, Pi.zero_apply] using
          (contDiffAt_const (c := (0 : ℝ)) :
            ContDiffAt ℝ 2 (fun _ : ST ↦ (0 : ℝ)) z)
  have hHigher : (T).acousticHigherCoeff g m = (T).acousticHigherCoeff f m :=
    (T).acousticHigherCoeff_congr (fun k _ hk ↦ ite_eq_left hk)
  have hgm : g m = 0 := ite_eq_right (lt_irrefl m)
  obtain ⟨ht, hM⟩ := mem_of_mem_nhds hNear
  obtain ⟨hgNear, hgBase⟩ := graphTrialPhasePolynomial_branch_of_frozen
    (α := α) (g := g) hu hg ht hM
  rw [trialTaylorCoeff_graphTrialActualPhase (angle := angle) (drift := drift)
    (slowWave := slowWave) g z θ hmN hg hgNear (hgBase.symm.trans hBase)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [TrialFormalData.acousticCoeff, hHigher, hgm, map_zero, zero_add]

/-- The actual acoustic Taylor coefficient changes by precisely the shifted
phase linearization when the degree-`m` phase coefficient is restored to
the lower graph prefix. -/
theorem trialTaylorCoeff_graphTrialActualPhase_eq_linear_add_prefix
    (f : ℕ → A) (z : ST) (θ : ℝ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hu : ∀ k ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients ψ₀ f θ k) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = 0) :
    trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, H)) m =
      graphTrialShiftedPhaseLinearization α δ ((m : ℝ) * δ) ψ₀ (fun x ↦ f m x θ) z +
        trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
          (graphTrialPhasePolynomial ψ₀ (fun k ↦ if k < m then f k else 0) θ N) (z, H)) m := by
  -- The equalities use only the acoustic fields of the formal data.
  let angle : A →ₗ[ℚ] A := 0
  let drift : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A) := fun _ _ _ ↦ 0
  rw [trialTaylorCoeff_graphTrialActualPhase_eq_linear_add_higher (angle := angle)
      (drift := drift) (slowWave := drift) f z θ hm hmN hu hNear hBase,
    trialTaylorCoeff_graphTrialActualPhase_prefix (angle := angle) (drift := drift)
      (slowWave := drift) f z θ hm hmN hu hNear hBase]

/-- In the scalar residual the leading oscillator derivative multiplies the
new phase variation, and the exterior factor of `H` raises its degree by one. -/
theorem trialTaylorCoeff_graphTrialActualPhase_leading_angle
    (f : ℕ → A) (P : ℝ → ℝ) (z : ST) (θ : ℝ) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hu : ∀ k ≤ N, ContDiffAt ℝ (m + 1 + 1 + 1 : ℕ∞ω)
      (graphTrialPhaseCoefficients ψ₀ f θ k) z)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0 ∧
      graphTrialMassSq δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H) ≠ 0)
    (hBase : graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) = 0) :
    trialTaylorCoeff (fun H ↦ H * (deriv P θ * graphTrialAcoustic α δ
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, H))) (m + 1) =
      deriv P θ *
        graphTrialShiftedPhaseLinearization α δ ((m : ℝ) * δ) ψ₀ (fun x ↦ f m x θ) z +
      deriv P θ * trialTaylorCoeff (fun H ↦ graphTrialAcoustic α δ
        (graphTrialPhasePolynomial ψ₀ (fun k ↦ if k < m then f k else 0) θ N) (z, H)) m := by
  let F : ℝ → ℝ := fun H ↦ graphTrialAcoustic α δ (graphTrialPhasePolynomial ψ₀ f θ N) (z, H)
  obtain ⟨ht, hM⟩ := mem_of_mem_nhds hNear
  have hFull : ContDiffAt ℝ (m + 1 + 1 + 1 : ℕ∞ω)
      (graphTrialPhasePolynomial ψ₀ f θ N) (z, 0) :=
    contDiffAt_trialPolynomial_finite N _ hu
  have hF : ContDiffAt ℝ (m + 1 : ℕ) F 0 :=
    (contDiffAt_graphTrialAcoustic_finite hFull ht hM).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : (2 : ℕ∞ω) ≤ (m + 1 + 1 + 1 : ℕ∞ω) := by
    exact_mod_cast (show 2 ≤ m + 1 + 1 + 1 by omega)
  change trialTaylorCoeff (fun H ↦ H * (deriv P θ * F H)) (m + 1) = _
  rw [trialTaylorCoeff_scale_of_contDiffAt (contDiffAt_const.mul hF), layerShift,
    trialTaylorCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]
  change deriv P θ * trialTaylorCoeff F m = _
  rw [show trialTaylorCoeff F m = _ from
    trialTaylorCoeff_graphTrialActualPhase_eq_linear_add_prefix f z θ hm hmN
      (fun k hk ↦ (hu k hk).of_le h₂) hNear hBase, mul_add]

end NLW
