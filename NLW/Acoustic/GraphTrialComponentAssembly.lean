module

public import NLW.Acoustic.GraphTrialDriftRealization
public import NLW.Acoustic.GraphTrialActualAngle
public import NLW.Acoustic.GraphTrialResidualDecay

/-! # Realization of the graph trial components

The acoustic, drift, and slow-wave slots act on the same spacetime-first
coefficient algebra. Their evaluations give the differential operators
for the finite polynomial residual at independent angle and scale.
-/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "A" => ST → ℝ → ℝ
local notation "J" => ST → ℝ → ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- Exchange the slow and fast evaluation arguments of a formal coefficient. -/
@[expose] def graphTrialProfileFlip : A ≃ₗ[ℚ] (ℝ → ST → ℝ) where
  toFun a θ z := a z θ
  invFun a z θ := a θ z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The concrete slow-wave prefix slot on spacetime-first coefficients. -/
@[expose] noncomputable def graphTrialPhaseSlowWavePrefixSlot
    (α δ : ℝ) (base : ST → ℝ) (k m : ℕ) (b : Fin k → A) : A →ₗ[ℚ] A :=
  graphTrialProfileFlip.symm.toLinearMap.comp
    ((graphTrialSlowWavePrefixSlot α δ base trialChartLinear k m
      (fun i ↦ graphTrialProfileFlip (b i))).comp graphTrialProfileFlip.toLinearMap)

/-- The formal graph trial maps built from the actual angle, acoustic,
drift, and slow-wave operators. -/
@[expose] noncomputable def graphTrialActualFormalData (p : ℕ) (δ : ℝ)
    (base : ST → ℝ) : TrialFormalData A J :=
  graphTrialPhaseFormalData (2 / ((p : ℝ) - 1)) δ base trialAngleDerivative
    (graphTrialDriftPrefixSlot δ base)
    (graphTrialPhaseSlowWavePrefixSlot (2 / ((p : ℝ) - 1)) δ base)

/-- At zero scale the polynomial graph has the acoustic value of the
frozen graph. -/
theorem graphTrialPhasePolynomial_acoustic_at_zero
    (α δ : ℝ) (base : ST → ℝ) (f : ℕ → A) (θ : ℝ) (z : ST) (N : ℕ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients base f θ j) z)
    (hs : graphTrialSlope δ (graphTrialPhasePolynomial base f θ N) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (graphTrialPhasePolynomial base f θ N) (z, 0) ≠ 0) :
    graphTrialAcoustic α δ (graphTrialPhasePolynomial base f θ N) (z, 0) =
      graphTrialAcoustic α δ (fun q : Point ↦ base q.1) (z, 0) := by
  have h₀ : ∀ j ≤ 0, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients base f θ j) z :=
    fun j hj ↦ hu j (hj.trans (Nat.zero_le N))
  have h := (graphTrialPhasePolynomial_branch_of_frozen (α := α) (δ := δ)
    (g := f) hu h₀ hs hm).2
  have hpoly : graphTrialPhasePolynomial base f θ 0 = fun q : Point ↦ base q.1 := by
    funext q
    simp [graphTrialPhasePolynomial, graphTrialPhaseCoefficients]
  exact h.trans (congrArg (fun g ↦ graphTrialAcoustic α δ g (z, 0)) hpoly)

/-- Evaluation of the transported slow-wave slot gives the ordered, degree-shifted
chart operator with Taylor coefficients of the full polynomial graph. -/
theorem graphTrialPhaseSlowWavePrefixSlot_apply
    (α δ : ℝ) (base : ST → ℝ) (f : ℕ → A) (a : A) (θ : ℝ) (z : ST)
    (m : ℕ) {k N : ℕ} (hk : k ≤ N)
    (hu : ∀ j ≤ N,
      ContDiffAt ℝ (k + 1 + 1 + 1 : ℕ∞ω) (graphTrialPhaseCoefficients base f θ j) z)
    (hs : graphTrialSlope δ (graphTrialPhasePolynomial base f θ N) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (graphTrialPhasePolynomial base f θ N) (z, 0) ≠ 0)
    (ha : ContDiffAt ℝ 2 (fun x ↦ a x θ) z) :
    let C := trialTaylorOperatorCoeff
      (graphTrialSlowWaveCoeffs α δ (graphTrialPhasePolynomial base f θ N)) k
    let D := fun i ↦ trialDegreeField δ (rate i) (trialChartDirection i) m
    let v := fun x ↦ a x θ
    graphTrialPhaseSlowWavePrefixSlot α δ base k m (fun i ↦ f (i.val + 1)) a z θ =
      (∑ i, ∑ j, C.principal z i j * D i (D j v) z) +
        (∑ i, C.first z i * D i v z) + C.zeroth z * v z := by
  exact graphTrialSlowWavePrefixSlot_apply α δ trialChartLinear
    (fun j ↦ graphTrialProfileFlip (f j)) base (graphTrialProfileFlip a) θ z m hk
    (graphTrialPhaseCoefficients base f θ) rfl
    (fun j hj _ ↦ by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rfl)
    hu hs hm ha
    (Eventually.of_forall fun x i v ↦ trialChartLinear_apply i v θ x)

/-- The finite graph and profile slices supply all six fields of the residual
component realization. The base equation is imposed only on the frozen graph. -/
theorem graphTrialActualFormalData_residualComponents
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f U : ℕ → A) (θ : ℝ) (z : ST)
    (hu : ∀ j ≤ 200, ContDiffAt ℝ 201 (graphTrialPhaseCoefficients base f θ j) z)
    (hs : graphTrialSlope δ (graphTrialPhasePolynomial base f θ 200) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (graphTrialPhasePolynomial base f θ 200) (z, 0) ≠ 0)
    (hbase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ base q.1) (z, 0) = 0)
    (hU : ∀ j ≤ 198, ContDiffAt ℝ 2 (fun x ↦ U j x θ) z)
    (hUθ : ∀ j < 200, DifferentiableAt ℝ (fun x ↦ trialAngleDerivative (U j) x θ) z) :
    TrialResidualComponents (graphTrialActualFormalData p δ base)
      (fun t x ↦ graphTrialPhaseEval x t) p δ f U (graphTrialPhasePolynomial base f θ 200)
      (graphTrialPhaseCoefficients base f θ) θ z (graphTrialPhaseJetEval z θ).toAddMonoidHom := by
  have hu₂ j hj : ContDiffAt ℝ 2 (graphTrialPhaseCoefficients base f θ j) z :=
    (hu j hj).of_le (by decide)
  refine ⟨(graphTrialPhasePolynomial_acoustic_at_zero _ _ _ _ _ _ _ hu₂ hs hm).trans hbase,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hj₂
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (graphTrialPhaseJet_shifted_apply (α := 2 / ((p : ℝ) - 1)) (δ := δ)
      (ψ₀ := base) (angle := trialAngleDerivative) (drift := graphTrialDriftPrefixSlot δ base)
      (slowWave := graphTrialPhaseSlowWavePrefixSlot _ δ base) (l + 1) (hu₂ _ hj₂)).symm
  · intro v
    exact graphTrialPhaseFormalData_linear_apply v z θ
  · intro k _ _ d
    exact graphTrialPhaseFormalData_taylor_apply k d z θ
  · intro k m hkm
    exact graphTrialPhaseFormalData_drift_apply _ δ base trialAngleDerivative
      (graphTrialPhaseSlowWavePrefixSlot _ δ base) f U _ z θ k m rfl
      (fun j hj _ ↦ by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        rfl)
      (hUθ m (by omega))
  · intro k m hkm
    have hk : (k + 1 + 1 + 1 : ℕ∞ω) ≤ 201 := by
      exact_mod_cast (show k + 1 + 1 + 1 ≤ 201 by omega)
    exact graphTrialPhaseSlowWavePrefixSlot_apply (2 / ((p : ℝ) - 1)) δ base f
      (U m) θ z m (k := k) (N := 200)
      (by omega) (fun j hj ↦ (hu j hj).of_le hk) hs hm (hU m (by omega))


/-- The degree-zero drift vanishes on the angle derivative of a profile
that depends only on the angle. -/
theorem graphTrialActualFormalData_drift_angle_const
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (k : ℕ) (b : Fin k → A)
    {P : ℝ → ℝ} (hP : Differentiable ℝ P) :
    let T := graphTrialActualFormalData p δ base
    T.drift k 0 b (T.angle (fun _ : ST ↦ P)) = 0 := by
  have hP' : trialAngleDerivative (fun _ : ST ↦ P) = fun _ : ST ↦ deriv P :=
    funext fun _ ↦ funext fun θ ↦ trialAngleDerivative_apply (hP θ)
  change graphTrialDriftPrefixSlot δ base k 0 b
    (trialAngleDerivative (fun _ : ST ↦ P)) = 0
  rw [hP']
  funext z θ
  rw [graphTrialDriftPrefixSlot_apply δ base b (differentiableAt_const _)]
  simp [trialDegreeField, acousticFieldDeriv, fderiv_const_apply]

/-- The concrete polynomial residual has the formal Taylor coefficients
through degree 200. Only the angle fibers of the finite profile and the two
spacetime slices at the evaluation angle enter the angle realization. -/
theorem trialTaylorCoeff_graphTrialActualResidual_eq_residualCoeff
    (p : ℕ) (δ : ℝ) (base : ST → ℝ) (f U : ℕ → A) (θ : ℝ) (z : ST)
    {n : ℕ} (hn : n ≤ 200)
    (hu : ∀ j ≤ 200, ContDiffAt ℝ 201 (graphTrialPhaseCoefficients base f θ j) z)
    (hbase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ base q.1) (z, 0) = 0)
    (hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) (graphTrialPhasePolynomial base f θ 200) (z, H) ∧
      graphTrialSlope δ (graphTrialPhasePolynomial base f θ 200) (z, H) ≠ 0 ∧
      0 < graphTrialMassSq δ (graphTrialPhasePolynomial base f θ 200) (z, H))
    (hAngle : ∀ j ≤ 200, ∀ x, ContDiff ℝ 2 (U j x))
    (hU : ∀ j ≤ 200, ContDiffAt ℝ 202 (fun x ↦ U j x θ) z)
    (hUθ : ∀ j ≤ 200, ContDiffAt ℝ 201 (fun x ↦ trialAngleDerivative (U j) x θ) z) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ
      (graphTrialPhasePolynomial base f θ 200)
      (trialProfilePolynomial 200 (fun m t x ↦ U m x t)) θ (z, H)) n =
      graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ base).residualCoeff p f U n) := by
  let T := graphTrialActualFormalData p δ base
  let ψ := graphTrialPhasePolynomial base f θ 200
  let u := graphTrialPhaseCoefficients base f θ
  have hz := mem_of_mem_nhds hNear
  have C := graphTrialActualFormalData_residualComponents p δ base f U θ z hu
    hz.2.1 hz.2.2.ne' hbase (fun j hj ↦ (hU j (hj.trans (by decide))).of_le (by decide))
    (fun j hj ↦ (hUθ j hj.le).differentiableAt (by decide))
  refine trialTaylorCoeff_graphTrialResidual_polynomial_eq_residualCoeff_of_profile_angles
    T (fun t x ↦ graphTrialPhaseEval x t) p δ f U ψ θ z hn hNear ?_ ?_ ?_ u rfl
    (fun j hj ↦ (hu j hj).of_le (by decide)) (graphTrialPhaseJetEval z θ).toAddMonoidHom
    C.hBase (fun j hj hjn ↦ C.hJet j hj (hjn.trans hn)) C.hLinear
    (fun k hk hkn d ↦ C.hTaylor k hk (hkn.trans hn) d)
    (fun k m hkm ↦ C.hDrift k m (hkm.trans_le hn))
    (fun k m hkm ↦ C.hWave k m (hkm.trans hn))
  · exact hasDerivAt_graphTrialPhaseEval_angle_of_contDiff
      (α := 2 / ((p : ℝ) - 1)) (δ := δ) (ψ₀ := base)
      (drift := graphTrialDriftPrefixSlot δ base)
      (slowWave := graphTrialPhaseSlowWavePrefixSlot _ δ base) hAngle
  · intro j hj
    exact (hU j hj).of_le (by exact_mod_cast (show n + 1 + 1 ≤ 202 by omega))
  · intro j hj
    exact (hUθ j hj).of_le (by exact_mod_cast (show n + 1 ≤ 201 by omega))

end NLW
