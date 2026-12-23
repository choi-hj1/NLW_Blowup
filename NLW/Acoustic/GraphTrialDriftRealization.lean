module

public import NLW.Acoustic.GraphTrialActualPhase
public import NLW.Acoustic.GraphTrialSlowPrefix

/-! # Normalized drift coefficients of the trial graph

At fixed oscillator angle the graph prefix determines each drift coefficient.
The drift differentiates the angle-differentiated profile with the clock
shift corresponding to the degree of that profile coefficient.
-/

public section

open Finset
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "A" => ST → ℝ → ℝ
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

/-- Degree `k` of the normalized physical drift on an input of degree `m`.
The coefficients are taken from the first graph jet of the degree-`k`
prefix at fixed angle. The chart derivative on the input includes the
`-mδ` clock correction in the time direction. -/
@[expose] noncomputable def graphTrialDriftPrefixSlot
    (δ : ℝ) (base : ST → ℝ) (k m : ℕ) (b : Fin k → A) : A →ₗ[ℚ] A :=
  ∑ i : Fin 4,
    (LinearMap.mulLeft ℚ (fun z θ ↦ trialTaylorCoeff (fun H ↦
      graphTrialLiftedDriftCoeff δ (trialGraphPrefix base (fun j x ↦ b j x θ)) i (z, H)) k)).comp
      (graphTrialCoordinateDerivative i -
        LinearMap.mulLeft ℚ (fun _ _ ↦ (m : ℝ) * δ * rate i))

/-- Evaluation of a drift slot uses only differentiability of the input
spacetime slice at the chosen angle and point. -/
theorem graphTrialDriftPrefixSlot_apply
    (δ : ℝ) (base : ST → ℝ) {k m : ℕ} (b : Fin k → A) {a : A} {z : ST} {θ : ℝ}
    (ha : DifferentiableAt ℝ (fun x ↦ a x θ) z) :
    graphTrialDriftPrefixSlot δ base k m b a z θ =
      ∑ i : Fin 4, trialTaylorCoeff (fun H ↦
        graphTrialLiftedDriftCoeff δ (trialGraphPrefix base (fun j x ↦ b j x θ)) i (z, H)) k *
          trialDegreeField δ (rate i) (trialChartDirection i) m (fun x ↦ a x θ) z := by
  simp only [graphTrialDriftPrefixSlot, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sub_apply, Pi.mul_apply,
    Pi.sub_apply, graphTrialCoordinateDerivative_apply _ ha, trialDegreeField]

/-- The drift field of the concrete trial data satisfies the drift identity
in `TrialResidualComponents` at every pair of degrees. The phase prefix
is read from the supplied spacetime slices at the evaluation angle. -/
theorem graphTrialPhaseFormalData_drift_apply
    (α δ : ℝ) (base : ST → ℝ) (angle : A →ₗ[ℚ] A)
    (slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A))
    (f U : ℕ → A) (u : ℕ → ST → ℝ) (z : ST) (θ : ℝ) (k m : ℕ)
    (hbase : u 0 = base) (hf : ∀ j, 0 < j → j ≤ k → u j = fun x ↦ f j x θ)
    (hU : DifferentiableAt ℝ (fun x ↦ angle (U m) x θ) z) :
    let T := graphTrialPhaseFormalData α δ base angle (graphTrialDriftPrefixSlot δ base) slowWave
    graphTrialPhaseEval z θ (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
      ∑ i : Fin 4, trialTaylorCoeff (fun H ↦
        graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ j ∈ range (k + 1), w.2 ^ j * u j w.1) i (z, H)) k *
          trialDegreeField δ (rate i) (trialChartDirection i) m
            (fun x ↦ graphTrialPhaseEval x θ (T.angle (U m))) z := by
  have hp : trialGraphPrefix base (fun i : Fin k ↦ fun x ↦ f (i.val + 1) x θ) =
      trialGraphPolynomial k u := by
    rw [← trialGraphPrefix_eq_polynomial u k, hbase]
    congr 1
    funext i
    exact (hf _ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)).symm
  change graphTrialDriftPrefixSlot δ base k m (fun i ↦ f (i.val + 1)) (angle (U m)) z θ =
    ∑ i : Fin 4, trialTaylorCoeff (fun H ↦
      graphTrialLiftedDriftCoeff δ (trialGraphPolynomial k u) i (z, H)) k *
        trialDegreeField δ (rate i) (trialChartDirection i) m (fun x ↦ angle (U m) x θ) z
  rw [graphTrialDriftPrefixSlot_apply δ base _ hU, hp]

private theorem contDiffAt_graphTrialDriftCoeff_polynomial
    {δ : ℝ} {u : ℕ → ST → ℝ} {z : ST} {N n : ℕ}
    (hu : ∀ j ≤ N, DifferentiableAt ℝ (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ n (fun H ↦ graphTrialLiftedDriftCoeff δ (trialGraphPolynomial N u) i (z, H)) 0 := by
  let ψ := trialGraphPolynomial N u
  have hpoly (c : ℕ → ℝ) :
      ContDiffAt ℝ n (fun H : ℝ ↦ ∑ j ∈ range (N + 1), H ^ j * c j) 0 :=
    ContDiffAt.sum fun j _ ↦ (contDiffAt_id.pow j).mul contDiffAt_const
  have hfield (r : ℝ) (v : ST) : ContDiffAt ℝ n
      (fun H ↦ acousticFieldDeriv (trialClockField δ r (fun _ ↦ v)) ψ (z, H)) 0 := by
    simp_rw [show ∀ H, acousticFieldDeriv (trialClockField δ r (fun _ ↦ v)) ψ (z, H) = _
      from fun H ↦ acousticFieldDeriv_trialClockField_polynomial δ r (fun _ ↦ v) N u (z, H) hu]
    exact hpoly _
  let T : ℝ → ℝ := fun H ↦ Real.exp (-(z.1 + ψ (z, H)))
  have hT : ContDiffAt ℝ n T 0 :=
    ((contDiffAt_const.add (hpoly (fun j ↦ u j z))).neg).exp
  have hS := contDiffAt_const (c := (1 : ℝ)) |>.add (hfield 1 (1, 0))
  have hV (v : ST) : ContDiffAt ℝ n (fun H ↦ (graphTrialVector δ ψ v (z, H)).1) 0 := by
    let w := v.2 + v.1 • z.2
    have hsp : ContDiffAt ℝ n (fun H ↦ fderiv ℝ ψ (z, H) ((0, w), 0)) 0 := by
      simpa only [acousticFieldDeriv, trialClockField, mul_zero, zero_mul] using hfield 0 (0, w)
    have hτ := (contDiffAt_const (c := v.1) |>.sub hsp).div (hT.mul hS)
      (mul_ne_zero (Real.exp_ne_zero _) hs)
    have hw : ContDiffAt ℝ n (fun _ : ℝ ↦ w) 0 := contDiffAt_const
    exact hτ.prodMk ((hT.inv (Real.exp_ne_zero _)).smul hw)
  have htrace {F : ST → ℝ → ℝ} (hF : ∀ v, ContDiffAt ℝ n (F v) 0) :
      ContDiffAt ℝ n (fun H ↦ graphWaveTrace (fun v ↦ F v H)) 0 :=
    (hF (1, 0)).sub (ContDiffAt.sum fun j _ ↦ hF (0, EuclideanSpace.basisFun (Fin 3) ℝ j))
  have hcoord (v : ST) :
      ContDiffAt ℝ n (fun H ↦ boxCoordinates (graphTrialVector δ ψ v (z, H)).1 i) 0 :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
      boxCoordinates.toContinuousLinearMap).contDiff.contDiffAt.comp 0 (hV v))
  exact (htrace fun v ↦ (hV v).fst.mul (hcoord v)).div
    (htrace fun v ↦ (hV v).fst.pow 2) hm

/-- The Taylor coefficient of the physical drift on the angle-differentiated
profile is the convolution of the concrete formal slots. Graph regularity
is needed only on the fixed-angle coefficient slices, and each differentiated
profile slice needs one spacetime derivative at the evaluation point. -/
theorem trialTaylorCoeff_graphTrialLiftedDrift_eq_formal
    (α δ : ℝ) (base : ST → ℝ) (angle : A →ₗ[ℚ] A)
    (slowWave : (k : ℕ) → ℕ → (Fin k → A) → (A →ₗ[ℚ] A))
    (f U : ℕ → A) (u : ℕ → ST → ℝ) (z : ST) (θ : ℝ) {n N : ℕ} (hn : n ≤ N)
    (hbase : u 0 = base) (hf : ∀ j, 0 < j → j ≤ n → u j = fun x ↦ f j x θ)
    (hu : ∀ j ≤ N, ContDiffAt ℝ 2 (u j) z)
    (hs : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (trialGraphPolynomial N u) (z, 0) ≠ 0)
    (hU : ∀ j ≤ N, DifferentiableAt ℝ (fun x ↦ angle (U j) x θ) z) :
    let T := graphTrialPhaseFormalData α δ base angle (graphTrialDriftPrefixSlot δ base) slowWave
    trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ (trialGraphPolynomial N u)
      (trialGraphPolynomial N (fun m x ↦ T.angle (U m) x θ)) (z, H)) n =
      graphTrialPhaseEval z θ (TrialFormalData.trialSlowCoeff T.drift f (fun m ↦ T.angle (U m)) n) := by
  change trialTaylorCoeff (fun H ↦ graphTrialLiftedDrift δ (trialGraphPolynomial N u)
    (fun w ↦ ∑ m ∈ range (N + 1), w.2 ^ m * angle (U m) w.1 θ) (z, H)) n =
    graphTrialPhaseEval z θ
      (TrialFormalData.trialSlowCoeff (graphTrialDriftPrefixSlot δ base) f (fun m ↦ angle (U m)) n)
  rw [trialTaylorCoeff_graphTrialLiftedDrift_polynomial δ (trialGraphPolynomial N u) _ z hn hU
    (contDiffAt_graphTrialDriftCoeff_polynomial
      (fun j hj ↦ (hu j hj).differentiableAt (by simp)) hs hm)]
  rw [TrialFormalData.trialSlowCoeff, map_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hslot := graphTrialPhaseFormalData_drift_apply α δ base angle slowWave f U u z θ k (n - k)
    hbase (fun j hj hjk ↦ hf j hj (hjk.trans hkn))
    (hU _ ((Nat.sub_le _ _).trans hn))
  change graphTrialPhaseEval z θ
    (graphTrialDriftPrefixSlot δ base k (n - k) (fun i ↦ f (i.val + 1)) (angle (U (n - k)))) = _
    at hslot
  rw [hslot]
  apply sum_congr rfl
  intro i _
  congr 1
  exact trialTaylorCoeff_graphTrialLiftedDriftCoeff_prefix δ u z i le_rfl (hkn.trans hn) hu hs hm

end NLW
