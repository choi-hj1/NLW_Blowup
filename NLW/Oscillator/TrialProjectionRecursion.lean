module

public import NLW.Oscillator.TrialProjectionJets
public import NLW.Scalar.TrialIteration

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Finite-regularity projection in the scalar trial recursion -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Slow periodic data with uniformly bounded derivatives through order `m`. -/
structure TrialSlowJets (periods : Set E) (m : ℕ) (b : E → ℝ) (B : ℝ) : Prop where
  contDiff : ContDiff ℝ m b
  periodic : ∀ a ∈ periods, Function.Periodic b a
  bound : ∀ x k, k ≤ m → ‖iteratedFDeriv ℝ k b x‖ ≤ B

/-- Jointly differentiable periodic data with mixed jet bounds. The additional
angle orders `gain` leave the slow derivative budget unchanged. -/
structure TrialMixedJets (periods : Set E) (T : ℝ) (m gain : ℕ)
    (S : E → ℝ → ℝ) (B : ℝ) : Prop where
  contDiff : ContDiff ℝ m (Function.uncurry S)
  anglePeriodic : ∀ x, Function.Periodic (S x) T
  slowPeriodic : ∀ a ∈ periods, Function.Periodic S a
  bound : ∀ x k, k ≤ m → ∀ j ≤ m - k + gain, ∀ t ∈ Icc 0 T,
    ‖iteratedDeriv j (fun u => iteratedFDeriv ℝ k (fun y => S y u) x) t‖ ≤ B

/-- The normalized profile correction has two additional angle derivatives
at every retained slow order and zero translation pairing in each fiber. -/
structure TrialCorrectorJets (periods : Set E) (T : ℝ) (v : ℝ → ℝ) (m : ℕ)
    (V : E → ℝ → ℝ) (B : ℝ) : Prop extends TrialMixedJets periods T m 2 V B where
  fiberContDiff : ∀ x, ContDiff ℝ 2 (V x)
  orthogonal : ∀ x, (∫ t in 0..T, V x t * v t) = 0
  jetContDiff : ∀ x k, k ≤ m → ContDiff ℝ (↑(m - k + 2) : ℕ∞)
    (fun t => iteratedFDeriv ℝ k (fun y => V y t) x)

/-- The angle period is inherited by each slow derivative tensor. -/
theorem TrialMixedJets.periodic_slowJet {periods : Set E} {T B : ℝ} {m gain : ℕ}
    {S : E → ℝ → ℝ} (hS : TrialMixedJets periods T m gain S B) (x : E) (k : ℕ) :
    Function.Periodic (fun t => iteratedFDeriv ℝ k (fun y => S y t) x) T := by
  intro t
  exact congrArg (fun g : E → ℝ => iteratedFDeriv ℝ k g x)
    (funext fun y => hS.anglePeriodic y t)

/-- The normalization also holds after taking slow derivatives. -/
theorem TrialCorrectorJets.integral_slowJet_eq_zero {periods : Set E} {T B : ℝ}
    {v : ℝ → ℝ} {m k : ℕ} {W : E → ℝ → ℝ}
    (hW : TrialCorrectorJets periods T v m W B) (hk : k ≤ m)
    (hv : ContDiff ℝ k v) (x : E) :
    (∫ t in 0..T, v t • iteratedFDeriv ℝ k (fun y => W y t) x) = 0 := by
  have hWk : ContDiff ℝ k (Function.uncurry W) := hW.contDiff.of_le (by exact_mod_cast hk)
  have hF : ContDiff ℝ k (Function.uncurry (fun y t => v t • W y t)) :=
    (hv.comp contDiff_snd).smul hWk
  have hzero : (fun y => ∫ t in 0..T, v t • W y t) = 0 := by
    funext y
    simpa only [smul_eq_mul, mul_comm (v _), Pi.zero_apply] using hW.orthogonal y
  calc
    _ = ∫ t in 0..T, iteratedFDeriv ℝ k (fun y => v t • W y t) x := by
      apply intervalIntegral.integral_congr
      intro t _
      have hw : ContDiff ℝ k (fun y => W y t) := hWk.comp (contDiff_id.prodMk contDiff_const)
      exact (iteratedFDeriv_const_smul_apply' hw.contDiffAt).symm
    _ = _ := by
      simp only [← iteratedFDeriv_neutral_intervalIntegral hF x T, hzero,
        iteratedFDeriv_zero, Pi.zero_apply]

/-- The canonical projection and profile solve the forced angle equation
with a single bound for the slow projection jets and the mixed profile jets. -/
theorem exists_oscillator_trial_correction_jets {periods : Set E}
    {p : ℕ} {P v : ℝ → ℝ} {T : ℝ} (m : ℕ)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T) :
    ∃ C ≥ (0 : ℝ), ∀ {S : E → ℝ → ℝ} {B : ℝ}, 0 ≤ B →
      TrialMixedJets periods T m 0 S B →
      let b := fun x => oscillatorTrialCoefficient v (S x) T
      let W := fun x => oscillatorTrialProfile p P v (S x) T
      TrialSlowJets periods m b (C * B) ∧ TrialCorrectorJets periods T v m W (C * B) ∧
        ∀ x t, deriv (deriv (W x)) t + (p : ℝ) * P t ^ (p - 1) * W x t +
          b x * v t + S x t = 0 := by
  obtain ⟨C, hC, hSolve⟩ := existsUnique_oscillator_trial_solution_family_jets
    (E := E) m hp hodd hP hv h₀ hPT hT
  refine ⟨C, hC, ?_⟩
  intro S B hB hS
  obtain ⟨z, ⟨hb, hW, hEq, hPer, hJets⟩, _⟩ :=
    hSolve S hS.contDiff hS.anglePeriodic B hB
      (fun x k j hkj => hS.bound x k (by omega) j (by omega))
  have hz (x : E) : z.1 x = oscillatorTrialCoefficient v (S x) T ∧
      z.2 x = oscillatorTrialProfile p P v (S x) T :=
    (oscillator_trial_solution_iff hp hodd hP hv h₀ hPT hT
      (hS.contDiff.continuous.comp (continuous_const.prodMk continuous_id))
      (hS.anglePeriodic x) _ _).mp (hEq x)
  change TrialSlowJets periods m (fun x => oscillatorTrialCoefficient v (S x) T) _ ∧
    TrialCorrectorJets periods T v m (fun x => oscillatorTrialProfile p P v (S x) T) _ ∧ _
  rw [← funext (fun x => (hz x).1), ← funext (fun x => (hz x).2)]
  exact ⟨⟨hb, fun a ha => (hPer a (hS.slowPeriodic a ha)).1,
      fun x k hk => (hJets x k hk).1⟩,
    ⟨⟨hW, fun x => (hEq x).2.1, fun a ha => (hPer a (hS.slowPeriodic a ha)).2,
        fun x k hk => (hJets x k hk).2.2⟩,
      fun x => (hEq x).1, fun x => (hEq x).2.2.1, fun x k hk => (hJets x k hk).2.1⟩,
    fun x => (hEq x).2.2.2⟩

namespace TrialFormalData

variable {J : Type*} [AddCommGroup J] [Module ℚ J]

/-- Regard a slow coefficient as a function constant in the oscillator angle. -/
abbrev liftSlow (b : E → ℝ) : E → ℝ → ℝ := fun x _ => b x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem angleLinearization_apply_of_contDiff
    (D : TrialFormalData (E → ℝ → ℝ) J) (p : ℕ) (P : ℝ → ℝ)
    (hAngle : ∀ U : E → ℝ → ℝ, ∀ x, Differentiable ℝ (U x) →
      D.angle U x = deriv (U x))
    {W : E → ℝ → ℝ} (hW : ∀ x, ContDiff ℝ 2 (W x)) (x : E) (t : ℝ) :
    D.angleLinearization p (fun _ => P) W x t =
      deriv (deriv (W x)) t + (p : ℝ) * P t ^ (p - 1) * W x t := by
  have hderiv (y : E) : D.angle W y = deriv (W y) :=
    hAngle W y ((hW y).differentiable (by decide))
  have hdiff : Differentiable ℝ (D.angle W x) := by
    rw [hderiv x]
    have hWx : ContDiff ℝ (1 + 1 : ℕ∞ω) (W x) := by
      rw [show (1 + 1 : ℕ∞ω) = 2 by decide]
      exact hW x
    exact hWx.deriv'.differentiable (by decide)
  change D.angle (D.angle W) x t + (p : ℝ) * P t ^ (p - 1) * W x t = _
  rw [hAngle (D.angle W) x hdiff, hderiv x]

/-- Finite-jet realization of the trial coefficient recursion. The source
estimate is applied to the lower residual of the previously constructed
coefficients. The shifted acoustic inverse is used at the regularity of the
scalar projection, and each Hill correction is the canonical normalized
periodic profile of that lower residual. -/
theorem exists_trial_coefficients_jets
    (D : TrialFormalData (E → ℝ → ℝ) J) (p N : ℕ) {P v : ℝ → ℝ} {T : ℝ}
    (periods : Set E) (sourceOrder phaseOrder : ℕ → ℕ)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Function.Periodic P T) (hT : 0 < T)
    (hAngle : ∀ U : E → ℝ → ℝ, ∀ x, Differentiable ℝ (U x) →
      D.angle U x = deriv (U x))
    (hDrift : ∀ k b, D.drift k 0 b (fun _ => v) = 0)
    (hSlowWave : ∀ b : Fin 0 → E → ℝ → ℝ,
      D.slowWave 0 0 b (fun _ => P) = (fun _ => P) * D.slowWave 0 0 b 1)
    (hSlowWaveOne : ∀ (b : Fin 0 → E → ℝ → ℝ) x t,
      D.slowWave 0 0 b 1 x t = D.slowWave 0 0 b 1 x 0)
    (hAcoustic : ∀ n, 2 ≤ n → n < N → ∀ (b : E → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets periods (sourceOrder (n + 1)) b B →
      ∃ (f : E → ℝ) (A : ℝ), 0 ≤ A ∧ TrialSlowJets periods (phaseOrder n) f A ∧
        D.shiftedAcoustic n (liftSlow f) = liftSlow b)
    (hSource : ∀ i, 2 ≤ i → i ≤ N → ∀ (f : ℕ → E → ℝ) (V : ℕ → E → ℝ → ℝ),
      f 1 = 0 → V 0 = (fun _ => P) → V 1 = 0 →
      (∀ n, 2 ≤ n → n < i - 1 → ∃ A ≥ 0, TrialSlowJets periods (phaseOrder n) (f n) A) →
      (∀ n, 2 ≤ n → n < i → ∃ A ≥ 0, TrialCorrectorJets periods T v (sourceOrder n) (V n) A) →
      ∃ B ≥ 0, TrialMixedJets periods T (sourceOrder i) 0
        (D.lowerResidualCoeff p (fun j => liftSlow (f j)) V i) B) :
    ∃ (f : ℕ → E → ℝ) (V : ℕ → E → ℝ → ℝ),
      f 0 = 0 ∧ f 1 = 0 ∧ V 0 = (fun _ => P) ∧ V 1 = 0 ∧
      (∀ i, N ≤ i → f i = 0) ∧ (∀ i, N < i → V i = 0) ∧
      (∀ i, 2 ≤ i → i < N → ∃ A ≥ 0, TrialSlowJets periods (phaseOrder i) (f i) A) ∧
      (∀ i, 2 ≤ i → i ≤ N → ∃ A ≥ 0, TrialCorrectorJets periods T v (sourceOrder i) (V i) A) ∧
      (∀ i, 2 ≤ i → i ≤ N →
        let S := D.lowerResidualCoeff p (fun j => liftSlow (f j)) V i
        D.shiftedAcoustic (i - 1) (liftSlow (f (i - 1))) =
          liftSlow (fun x => oscillatorTrialCoefficient v (S x) T) ∧
        V i = (fun x => oscillatorTrialProfile p P v (S x) T)) ∧
      ∀ i ≤ N, D.residualCoeff p (fun j => liftSlow (f j)) V i = 0 := by
  classical
  have hDP : D.angle (fun _ => P) = fun _ => v := by
    funext x
    rw [hAngle _ x (fun t => (hP t).differentiableAt)]
    exact funext fun t => (hP t).deriv
  have hOsc : D.angle (D.angle (fun _ => P)) + (fun _ : E => P) ^ p = 0 := by
    rw [hDP]
    funext x t
    change D.angle (fun _ => v) x t + P t ^ p = 0
    rw [hAngle _ x (fun t => (hv t).differentiableAt), (hv t).deriv, neg_add_cancel]
  have hRes₀ (f : ℕ → E → ℝ) (V : ℕ → E → ℝ → ℝ) (hV : V 0 = (fun _ => P)) :
      D.residualCoeff p (fun j => liftSlow (f j)) V 0 = 0 := by
    rw [D.residualCoeff_zero_degree, hV]
    exact hOsc
  have hRes₁ (f : ℕ → E → ℝ) (V : ℕ → E → ℝ → ℝ)
      (hV : V 0 = (fun _ => P)) (hV₁ : V 1 = 0) :
      D.residualCoeff p (fun j => liftSlow (f j)) V 1 = 0 := by
    apply D.residualCoeff_one_of_one_eq_zero p _ _ hV₁
    rw [hV, hDP]
    exact hDrift _ _
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun i => if i = 0 then (fun _ => P) else 0, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, fun i hi => ite_eq_right hi.ne', ?_, ?_, ?_, ?_⟩
    · intro i hi h
      omega
    · intro i hi h
      omega
    · intro i hi h
      omega
    · intro i hi
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      exact hRes₀ _ _ rfl
  | succ n ih =>
    obtain ⟨f, V, hf₀, hf₁, hV₀, hV₁, hfTail, hVTail, hfJets, hVJets, hCanonical, hRes⟩ :=
      ih (fun i hi hn => hAcoustic i hi (by omega)) (fun i hi hn => hSource i hi (by omega))
    by_cases hn : n = 0
    · subst n
      refine ⟨f, V, hf₀, hf₁, hV₀, hV₁, fun i _ => hfTail i (Nat.zero_le i),
        fun i hi => hVTail i (by omega), ?_, ?_, ?_, ?_⟩
      · intro i hi h
        omega
      · intro i hi h
        omega
      · intro i hi h
        omega
      · intro i hi
        have h : i = 0 ∨ i = 1 := by omega
        rcases h with rfl | rfl
        · exact hRes₀ f V hV₀
        · exact hRes₁ f V hV₀ hV₁
    · have hn₂ : 2 ≤ n + 1 := by omega
      let S := D.lowerResidualCoeff p (fun j => liftSlow (f j)) V (n + 1)
      obtain ⟨B, hB, hS⟩ := hSource (n + 1) hn₂ le_rfl f V hf₁ hV₀ hV₁
        (fun i hi hn' => hfJets i hi (by omega)) (fun i hi hn' => hVJets i hi (by omega))
      obtain ⟨C, hC, hSolve⟩ := exists_oscillator_trial_correction_jets
        (periods := periods) (sourceOrder (n + 1)) hp hodd hP hv h₀ hPT hT
      let b := fun x => oscillatorTrialCoefficient v (S x) T
      let W := fun x => oscillatorTrialProfile p P v (S x) T
      obtain ⟨hb, hW, hEq⟩ := hSolve (S := S) hB hS
      have hFirst : n = 1 → b = 0 := by
        intro h
        subst n
        let z : Fin 0 → E → ℝ → ℝ := fun i => liftSlow (f (i.val + 1))
        have hSplit := D.residualCoeff_eq_linear_add_lower p (fun j => liftSlow (f j)) V
          (n := 2) le_rfl (fun k c => by rw [hV₀, hDP]; exact hDrift k c)
        have hTwo := D.residualCoeff_two_of_first_corrections_eq_zero p
          (fun j => liftSlow (f j)) V hV₁ (by rw [hf₁]; rfl)
          (by rw [hV₀, hDP]; exact hDrift _ _)
          (by rw [hV₀]; exact hSlowWave _)
        have hS₂ : S = fun x t => D.slowWave 0 0 z 1 x 0 * P t := by
          have hcancel : D.angleLinearization p (V 0) (V 2) + S =
              D.angleLinearization p (V 0) (V 2) + V 0 * D.slowWave 0 0 z 1 := by
            rw [hSplit] at hTwo
            rw [show 2 - 1 = 1 by decide, hf₁] at hTwo
            simpa only [show liftSlow (0 : E → ℝ) = 0 from rfl, map_zero, mul_zero,
              add_zero] using hTwo
          rw [add_left_cancel hcancel, hV₀]
          funext x t
          change P t * D.slowWave 0 0 z 1 x t = _
          rw [hSlowWaveOne, mul_comm]
        funext x
        change oscillatorTrialCoefficient v (S x) T = 0
        rw [hS₂]
        exact oscillator_trial_coefficient_mul_profile_eq_zero hP
          (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt) hPT _
      have hPhase : ∃ u : E → ℝ, (n = 1 → u = 0) ∧
          (2 ≤ n → ∃ A ≥ 0, TrialSlowJets periods (phaseOrder n) u A) ∧
          D.shiftedAcoustic n (liftSlow u) = liftSlow b := by
        by_cases h : n = 1
        · refine ⟨0, fun _ => rfl, fun h' => by omega, ?_⟩
          rw [hFirst h]
          exact map_zero _
        · obtain ⟨u, A, hA, hu, hEq⟩ := hAcoustic n (by omega) (Nat.lt_succ_self _)
            b (C * B) (mul_nonneg hC hB) hb
          exact ⟨u, fun hn' => (h hn').elim, fun _ => ⟨A, hA, hu⟩, hEq⟩
      obtain ⟨u, hu₁, huJets, hu⟩ := hPhase
      let g := Function.update f n u
      let U := Function.update V (n + 1) W
      have hg (i : ℕ) (hi : i ≠ n) : g i = f i := Function.update_of_ne hi u f
      have hU (i : ℕ) (hi : i ≠ n + 1) : U i = V i := Function.update_of_ne hi W V
      have hgn : g n = u := Function.update_self _ _ _
      have hUn : U (n + 1) = W := Function.update_self _ _ _
      have hU₀ : U 0 = (fun _ => P) := (hU 0 (by omega)).trans hV₀
      have hU₁ : U 1 = 0 := (hU 1 (by omega)).trans hV₁
      have hLower (i : ℕ) (hi : i ≤ n + 1) :
          D.lowerResidualCoeff p (fun j => liftSlow (g j)) U i =
            D.lowerResidualCoeff p (fun j => liftSlow (f j)) V i :=
        D.lowerResidualCoeff_congr p (fun j hj => hU j (by omega))
          (fun j _ hj => congrArg liftSlow (hg j (by omega)))
      refine ⟨g, U, (hg 0 (by omega)).trans hf₀, ?_, hU₀, hU₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h : n = 1
        · rw [← h, hgn, hu₁ h]
        · exact (hg 1 (by omega)).trans hf₁
      · intro i hi
        rw [hg i (by omega)]
        exact hfTail i (by omega)
      · intro i hi
        rw [hU i (by omega)]
        exact hVTail i (by omega)
      · intro i hi hi'
        by_cases h : i = n
        · rw [h, hgn]
          exact huJets (h ▸ hi)
        · rw [hg i h]
          exact hfJets i hi (by omega)
      · intro i hi hi'
        by_cases h : i = n + 1
        · rw [h, hUn]
          exact ⟨C * B, mul_nonneg hC hB, hW⟩
        · rw [hU i h]
          exact hVJets i hi (by omega)
      · intro i hi hi'
        dsimp only
        rw [hLower i hi']
        by_cases h : i = n + 1
        · subst i
          rw [Nat.add_sub_cancel, hgn, hUn]
          exact ⟨hu, rfl⟩
        · rw [hg (i - 1) (by omega), hU i h]
          exact hCanonical i hi (by omega)
      · intro i hi
        by_cases h : i = n + 1
        · subst i
          rw [D.residualCoeff_eq_linear_add_lower p _ _ hn₂
            (fun k c => by rw [hU₀, hDP]; exact hDrift k c),
            hU₀, hDP, hUn, Nat.add_sub_cancel, hgn, hu, hLower _ le_rfl]
          funext x t
          change (D.angleLinearization p (fun _ => P) W x t + v t * b x + S x t) = 0
          rw [D.angleLinearization_apply_of_contDiff p P hAngle hW.fiberContDiff,
            mul_comm (v t)]
          exact hEq x t
        · by_cases hi₂ : 2 ≤ i
          · have hin : i ≤ n := by omega
            rw [D.residualCoeff_eq_linear_add_lower p _ _ hi₂
              (fun k c => by rw [hU₀, hDP]; exact hDrift k c),
              hU₀, hU i h, hg (i - 1) (by omega), hLower i hi, ← hV₀,
              ← D.residualCoeff_eq_linear_add_lower p (fun j => liftSlow (f j)) V hi₂
                (fun k c => by rw [hV₀, hDP]; exact hDrift k c)]
            exact hRes i hin
          · have hi' : i = 0 ∨ i = 1 := by omega
            rcases hi' with rfl | rfl
            · exact hRes₀ g U hU₀
            · exact hRes₁ g U hU₀ hU₁

end TrialFormalData

end NLW
