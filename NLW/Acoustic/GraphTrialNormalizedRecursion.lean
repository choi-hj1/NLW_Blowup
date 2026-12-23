module

public import NLW.Acoustic.GraphTrialBallRecursion
public import NLW.Acoustic.GraphTrialReflectedCancellation
public import NLW.Acoustic.GraphTrialRegularSourceData
import NLW.Acoustic.GraphTrialIndependentMargins
import NLW.Scalar.RegularSchedule
import all NLW.Acoustic.GraphTrialBallRecursion
import all NLW.Oscillator.TrialActualLowerJets
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Ring

/-! # Normalized recursion for reflected graph trials

The same coefficient families carry the normalizations, regularity and
periodicity of the induction and the exact equations after reflection.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Run the ball recursion while retaining the degree-one normalizations,
the leading oscillator, and the ambient regularity of the same coefficients. -/
theorem exists_graphTrialBall_recursion_normalized
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    {L₁ L₂ T R δ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hT : 0 < T) (hR : 0 < R)
    (rate : Angles) (base : Slow → ℝ)
    {P v : ℝ → ℝ} (hPC : ContDiff ℝ ∞ P)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Periodic P T)
    (hb : ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base) :
    let periods : Set Angles := {(L₁, 0), (0, L₂)}
    let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
    let baseAt := fun η ↦ graphTrialBallSlowSlice rate η base
    (∀ η ∈ periods, Periodic base (η, 0)) →
    (∀ η y, y ∈ closedBall (0 : Space) R →
      0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) = 0) →
    (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ps (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (baseAt η)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) →
    ∃ (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ),
      corr 1 = 0 ∧ wave 0 = (fun x ↦ P x.1.2) ∧ wave 1 = 0 ∧
      (∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (trialPhaseBallOrder i) (corr i)) ∧
      (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (trialWaveBallOrder i) (wave i)) ∧
      (∀ i ∈ Finset.Icc 2 199, ContDiffOn ℝ (trialPhaseBallOrder i) (corr i) (trialBallDomain Angles R)) ∧
      (∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ j ≤ trialPhaseBallOrder i,
        ∀ x ∈ trialBallDomain Angles R,
          ‖iteratedFDerivWithin ℝ j (corr i) (trialBallDomain Angles R) x‖ ≤ B) ∧
      (∀ i ∈ Finset.Icc 2 199, ∀ η ∈ periods, ∀ y ∈ closedBall (0 : Space) R,
        Periodic (fun b ↦ corr i (b, y)) η) ∧
      (∀ i ∈ Finset.Icc 2 200, ContDiffOn ℝ (trialWaveBallOrder i) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
      (∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ j ≤ trialWaveBallOrder i,
        ∀ x ∈ trialBallDomain (Angles × ℝ) R,
          ‖iteratedFDerivWithin ℝ j (wave i) (trialBallDomain (Angles × ℝ) R) x‖ ≤ B) ∧
      (∀ i ∈ Finset.Icc 2 200, ∀ a ∈ insert (0, T) ((fun b : Angles ↦ (b, (0 : ℝ))) '' periods),
        ∀ y ∈ closedBall (0 : Space) R, Periodic (fun b ↦ wave i (b, y)) a) ∧
      ∀ η y, y ∈ closedBall (0 : Space) R → ∀ θ i, i ≤ 200 →
        let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ (baseAt η)
        let f := fun j ↦ TrialFormalData.liftSlow (graphTrialBallSlowSlice rate η (corr j))
        let V := fun j (z : ST) t ↦ wave j ((z.1 • rate + η, t), z.2)
        D.residualCoeff p f V i (0, y) θ = 0 := by
  intro periods ps baseAt hbper hbranch hAcoustic
  let α : ℝ := 2 / ((p : ℝ) - 1)
  let Data := fun η ↦ graphTrialAlphaFormalData α δ (baseAt η)
  let F := fun (f : ℕ → Slow → ℝ) η j ↦ TrialFormalData.liftSlow
    (graphTrialBallSlowSlice rate η (f j))
  let U := fun (V : ℕ → Slow → ℝ → ℝ) η j ↦ graphTrialBallWaveSlice rate η (V j)
  have hb₃ : ContDiff ℝ 3 base := hb.of_le (Nat.cast_le.mpr (by omega : 3 ≤ trialWaveBallOrder 2 + 3))
  have hstate (x : Slow) : trialTorusBaseState rate base x =
      graphTrialActualSecondState δ (fun q : ST × ℝ ↦ baseAt x.1 q.1) ((0, x.2), 0) := by
    rw [trialTorusBaseState_eq rate δ hb₃]
    exact congrArg (fun g : ST → ℝ ↦ graphTrialActualSecondState δ (g ∘ Prod.fst) ((0, x.2), 0))
      (graphTrialBallSlowSlice_eq_torusDirection rate x.1 base).symm
  have hs (x : Slow) (hx : x ∈ trialBallDomain Angles R) :
      1 + (trialTorusBaseState rate base x).1.2.2 0 ≠ 0 := by
    rw [hstate]
    simpa only [graphTrialActualSecondState, graphTrialActualFirstState, graphTrialBasis,
      spacetimeBasisDirection_zero, graphTrialSlope] using (hbranch x.1 x.2 hx.2).1.ne'
  have hm (x : Slow) (hx : x ∈ trialBallDomain Angles R) :
      trialAcousticMassSq (trialTorusBaseState rate base x).1 ≠ 0 := by
    rw [hstate]
    simpa only [graphTrialActualSecondState, actual_state_mass] using (hbranch x.1 x.2 hx.2).2.1.ne'
  have hbEq (x : Slow) (hx : x ∈ trialBallDomain Angles R) :
      let s := trialTorusBaseState rate base x
      graphTrialAcousticJetMap α δ (0, x.2) (s.1.2.1, s.1.2.2, s.2) = 0 := by
    dsimp only
    rw [hstate]
    have hbc : ContDiffAt ℝ 2 (fun q : ST × ℝ ↦ baseAt x.1 q.1) ((0, x.2), 0) :=
      ((contDiff_graphTrialBallSlowSlice rate x.1 (hb₃.of_le (by decide : (2 : ℕ∞ω) ≤ 3))).comp
        contDiff_fst).contDiffAt
    exact (graphTrialAcoustic_eq_jetMap α δ hbc (hbranch x.1 x.2 hx.2).1.ne'
      (hbranch x.1 x.2 hx.2).2.1.ne').symm.trans (hbranch x.1 x.2 hx.2).2.2
  have hinv (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 200) (b : Slow → ℝ) (B : ℝ) (hB : 0 ≤ B)
      (hbJ : TrialSlowJets ps (trialWaveBallOrder n) b B) :
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization α δ (((n - 1 : ℕ) : ℝ) * δ)
            (baseAt η) (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y) := by
    obtain ⟨u, K, hK, hu, hsol⟩ := hAcoustic n hn hN b B hB hbJ
    obtain ⟨huOn, huJet, huPer⟩ := hu.contDiffOn_trialBall hR
    obtain ⟨hEq, C, hC, hExt⟩ := exists_trialSlowJets_trialBallCoefficientExtension hR hK
      huOn huJet huPer
    refine ⟨_, C, hC, hExt, fun η y hy ↦ ?_⟩
    have hord : (2 : ℕ) ≤ trialPhaseBallOrder (n - 1) := by
      unfold trialPhaseBallOrder trialWaveBallOrder
      omega
    exact (graphTrialShiftedPhaseLinearization_eqOn_closedBall α δ (((n - 1 : ℕ) : ℝ) * δ)
      0 (baseAt η) hR
      (contDiff_graphTrialBallSlowSlice rate η (hExt.contDiff.of_le (Nat.cast_le.mpr hord)))
      (contDiff_graphTrialBallSlowSlice rate η (hu.contDiff.of_le (Nat.cast_le.mpr hord)))
      (fun z hz ↦ hEq ⟨mem_univ _, ball_subset_closedBall hz⟩) hy).trans (hsol η y hy)
  have hind (k : ℕ) (hk : k + 1 ≤ 200) :
      ∃ (f : ℕ → Slow → ℝ) (V : ℕ → Slow → ℝ → ℝ),
        f 1 = 0 ∧ V 0 = (fun _ ↦ P) ∧ V 1 = 0 ∧
        (∀ j, 2 ≤ j → j < k + 1 → ∃ B ≥ 0, TrialSlowJets ps (trialPhaseBallOrder j) (f j) B) ∧
        (∀ j, 2 ≤ j → j ≤ k + 1 → ∃ B ≥ 0,
          TrialCorrectorJets ps T v (trialWaveBallOrder j) (V j) B) ∧
        ∀ η y, y ∈ closedBall (0 : Space) R → ∀ θ i, 2 ≤ i → i ≤ k + 1 →
          (Data η).residualCoeff p (F f η) (U V η) i (0, y) θ = 0 := by
    induction k with
    | zero =>
      refine ⟨0, fun j ↦ if j = 0 then fun _ ↦ P else 0, rfl, rfl, rfl,
        fun j h h' ↦ by omega, fun j h h' ↦ by omega, fun η y hy θ i h h' ↦ by omega⟩
    | succ k ih =>
      let n := k + 2
      have hn : 2 ≤ n := by omega
      have hN : n ≤ 200 := hk
      obtain ⟨f, V, hf₁, hV₀, hV₁, hf, hV, hres⟩ := ih (by omega)
      obtain ⟨S, B, hB, hSJ, hS⟩ := exists_trialTorusLowerSource_recursion_jets
        hn hN h₁ h₂ hT hR rate base f V hP hv hPT hf₁ hV₀ hV₁
        hb hbper (fun j hj hjn ↦ hf j hj (by omega)) (fun j hj hjn ↦ hV j hj (by omega)) hs hm hbEq
      obtain ⟨hSon, ⟨C, hC, hSjet⟩, _⟩ := hSJ.contDiffOn_trialBall hR hT hB
      have hSslow (a : Angles) (ha : a ∈ periods) (y : Space) (_ : y ∈ closedBall 0 R) (t : ℝ) :
          Periodic (fun b ↦ S (b, y) t) a := fun b ↦ by
        simpa only [Prod.mk_add_mk, add_zero] using congrFun (hSJ.slowPeriodic _ ⟨a, ha, rfl⟩ (b, y)) t
      have hVslice₀ (η : Angles) : U V η 0 = fun _ ↦ P := by
        rw [show U V η 0 = graphTrialBallWaveSlice rate η (V 0) from rfl, hV₀]
        rfl
      have hVslice₁ (η : Angles) : U V η 1 = 0 := by
        rw [show U V η 1 = graphTrialBallWaveSlice rate η (V 1) from rfl, hV₁]
        rfl
      have hmatch (η : Angles) (y : Space) (hy : y ∈ closedBall 0 R) (θ : ℝ) :
          S (η, y) θ = (Data η).lowerResidualCoeff p (F f η) (U V η) n (0, y) θ := by
        have ht := hS (η, y) ⟨mem_univ _, hy⟩ θ
        dsimp only at ht
        have hA (q : ST) : trialTorusDirection rate q + (η, (0 : Space)) =
            (q.1 • rate + η, q.2) := by
          change (q.1 • rate + η, q.2 + 0) = (q.1 • rate + η, q.2)
          rw [add_zero]
        simp only [hA] at ht
        refine ht.trans (graphTrialAlpha_lowerResidualCoeff_translate_angle hn δ (baseAt η)
          (fun j ↦ graphTrialBallSlowSlice rate η (f j)) (U V η) (0, y) θ ?_ ?_
          (hbranch η y hy).1.ne' (hbranch η y hy).2.1.ne' (hbranch η y hy).2.2)
        · intro j hj
          cases j with
          | zero =>
            exact (contDiff_graphTrialBallSlowSlice rate η
              (hb.of_le (Nat.cast_le.mpr (by unfold trialWaveBallOrder; omega)))).contDiffAt
          | succ j =>
            by_cases hc : j + 1 < n - 1
            · by_cases h₁' : j + 1 = 1
              · rw [graphTrialActualLowerGraphCoeff, ite_eq_left hc, h₁', hf₁]
                exact contDiffAt_const
              · obtain ⟨_, _, hh⟩ := hf (j + 1) (by omega) (by omega)
                have ho' : n + 2 ≤ trialPhaseBallOrder (j + 1) := by
                  unfold trialPhaseBallOrder trialWaveBallOrder
                  omega
                simpa only [graphTrialActualLowerGraphCoeff, ite_eq_left hc] using
                  (contDiff_graphTrialBallSlowSlice rate η
                    (hh.contDiff.of_le (Nat.cast_le.mpr ho'))).contDiffAt (x := (0, y))
            · simp only [graphTrialActualLowerGraphCoeff, ite_eq_right hc]
              exact contDiffAt_const
        · intro j hj
          rcases j with _ | j
          · rw [hVslice₀]
            exact (hPC.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp contDiff_snd
          rcases j with _ | j
          · rw [hVslice₁]
            exact contDiff_const
          · obtain ⟨_, _, hh⟩ := hV (j + 2) (by omega) (by omega)
            have ho' : 2 ≤ trialWaveBallOrder (j + 2) := by
              unfold trialWaveBallOrder
              omega
            exact contDiff_graphTrialBallWaveSlice rate η (hh.contDiff.of_le (Nat.cast_le.mpr ho'))
      obtain ⟨u, W, C', K, hC', hK, hu₂, hu, hW, hwEq⟩ :=
        exists_graphTrialBall_correction_step hp ho hn hR hT hP hv h₀ hPT
          rate base (fun η j ↦ graphTrialBallSlowSlice rate η (f j)) (U V) hVslice₀ hVslice₁
          hC hSon hSjet hSslow (fun a y _ ↦ hSJ.anglePeriodic (a, y)) hmatch
          (fun h₃ ↦ hinv n h₃ hN)
      let g := update f (n - 1) u
      let Z := update V n W
      have hg₁ : g 1 = 0 := by
        dsimp only [g]
        by_cases he : 1 = n - 1
        · exact (congrArg (update f (n - 1) u) he).trans
            ((update_self (n - 1) u f).trans (hu₂ (by omega)))
        · rw [update_of_ne he, hf₁]
      have hZ₀ : Z 0 = fun _ ↦ P := (update_of_ne (by omega) W V).trans hV₀
      have hZ₁ : Z 1 = 0 := (update_of_ne (by omega) W V).trans hV₁
      have hFg (η : Angles) : F g η =
          update (F f η) (n - 1) (TrialFormalData.liftSlow (graphTrialBallSlowSlice rate η u)) :=
        Function.comp_update (fun u ↦ TrialFormalData.liftSlow (graphTrialBallSlowSlice rate η u)) f _ _
      have hUZ (η : Angles) : U Z η =
          update (U V η) n (graphTrialBallWaveSlice rate η W) :=
        Function.comp_update (graphTrialBallWaveSlice rate η) V _ _
      refine ⟨g, Z, hg₁, hZ₀, hZ₁, ?_, ?_, ?_⟩
      · intro j hj hjn
        dsimp only [g]
        by_cases he : j = n - 1
        · rw [he, update_self]
          exact ⟨K, hK, hu⟩
        · rw [update_of_ne he]
          exact hf j hj (by omega)
      · intro j hj hjn
        dsimp only [Z]
        by_cases he : j = n
        · rw [he, update_self]
          exact ⟨C', hC', hW⟩
        · rw [update_of_ne he]
          exact hV j hj (by omega)
      · intro η y hy θ i hi hiN
        rw [hFg, hUZ]
        by_cases he : i = n
        · rw [he]
          exact hwEq η y hy θ
        · have hDrift (l : ℕ) (c : Fin l → ST → ℝ → ℝ) :
              (Data η).drift l 0 c ((Data η).angle (U V η 0)) = 0 := by
            rw [hVslice₀]
            have ha : (Data η).angle (fun _ ↦ P) = fun _ ↦ v :=
              funext fun _ ↦ funext fun t ↦
                (trialAngleDerivative_apply (hP t).differentiableAt).trans (hP t).deriv
            rw [ha]
            exact graphTrialActualFormalData_drift_zero α δ (baseAt η) l c v
          rw [(Data η).residualCoeff_update_step_of_lt p _ _ _ _ hi (by omega) hDrift]
          exact hres η y hy θ i hi (by omega)
  obtain ⟨f, V, hf₁, hV₀, hV₁, hf, hV, hres⟩ := hind 199 (by decide)
  choose BF hBF hfJ using fun i (hi : i ∈ Finset.Icc 2 199) ↦
    hf i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
  choose BV hBV hVJ using fun i (hi : i ∈ Finset.Icc 2 200) ↦
    hV i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hfj i hi := (hfJ i hi).contDiffOn_trialBall hR
  have hVj i hi := (hVJ i hi).toTrialMixedJets.contDiffOn_trialBall hR hT (hBV i hi)
  let wave : ℕ → Wave → ℝ := fun j x ↦ V j (x.1.1, x.2) x.1.2
  have hw₀ : wave 0 = fun x ↦ P x.1.2 := by
    funext x
    change V 0 (x.1.1, x.2) x.1.2 = P x.1.2
    rw [hV₀]
  have hw₁ : wave 1 = 0 := by
    funext x
    change V 1 (x.1.1, x.2) x.1.2 = 0
    rw [hV₁]
    rfl
  let reorder : Wave ≃L[ℝ] (Slow × ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ Angles ℝ Space).trans
      (((ContinuousLinearEquiv.refl ℝ Angles).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ ℝ Space)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ Angles Space ℝ).symm)
  refine ⟨f, wave, hf₁, hw₀, hw₁, fun i hi ↦ (hfJ i hi).contDiff,
    fun i hi ↦ (hVJ i hi).contDiff.comp reorder.contDiff,
    fun i hi ↦ (hfj i hi).1,
    fun i hi ↦ ⟨BF i hi, hBF i hi, (hfj i hi).2.1⟩,
    fun i hi ↦ (hfj i hi).2.2,
    fun i hi ↦ (hVj i hi).1, fun i hi ↦ (hVj i hi).2.1, fun i hi ↦ (hVj i hi).2.2,
    ?_⟩
  intro η y hy θ i hi
  change (Data η).residualCoeff p (F f η) (U V η) i (0, y) θ = 0
  by_cases h₂' : 2 ≤ i
  · exact hres η y hy θ i h₂' hi
  have hU₀ : U V η 0 = fun _ ↦ P := by
    rw [show U V η 0 = graphTrialBallWaveSlice rate η (V 0) from rfl, hV₀]
    rfl
  have hp' : (Data η).angle (U V η 0) = fun _ ↦ v := by
    rw [hU₀]
    funext z t
    exact (trialAngleDerivative_apply (x := z) (hP t).differentiableAt).trans (hP t).deriv
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · rw [(Data η).residualCoeff_zero_degree, hp', hU₀]
    change trialAngleDerivative (fun _ : ST ↦ v) (0, y) θ + P θ ^ p = 0
    rw [trialAngleDerivative_apply (hv θ).differentiableAt, (hv θ).deriv, neg_add_cancel]
  · have hU₁ : U V η 1 = 0 := by
      rw [show U V η 1 = graphTrialBallWaveSlice rate η (V 1) from rfl, hV₁]
      rfl
    rw [(Data η).residualCoeff_one_of_one_eq_zero p _ _ hU₁
      (by rw [hp']; exact graphTrialActualFormalData_drift_zero α δ (baseAt η) _ _ v)]
    rfl


/-- Compactness on one two-angle cell gives a common bound for all finite
within-ball jets of an ambient periodic function. -/
theorem exists_torus_ball_jet_bound
    {L₁ L₂ R : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hR : 0 < R)
    {m : ℕ} {f : Slow → ℝ} (hf : ContDiff ℝ m f)
    (hper₁ : Periodic f ((L₁, 0), 0)) (hper₂ : Periodic f ((0, L₂), 0)) :
    ∃ B ≥ 0, ∀ k ≤ m, ∀ x ∈ trialBallDomain Angles R,
      ‖iteratedFDerivWithin ℝ k f (trialBallDomain Angles R) x‖ ≤ B := by
  let K : Set Slow := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ closedBall 0 R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hjet (j : Fin (m + 1)) :
      ∃ B ≥ 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ j.val f x‖ ≤ B := by
    have hc := (hf.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc.continuousOn).bddAbove
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦
      (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hBound using hjet
  refine ⟨∑ j, B j, Finset.sum_nonneg (fun j _ ↦ hB j), fun j hj x hx ↦ ?_⟩
  have hreduce (L x : ℝ) (hL : 0 < L) : x - ⌊x / L⌋ * L ∈ Icc 0 L := by
    have hlo := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
    have hhi := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
    constructor <;> linarith only [hlo, hhi]
  let k₁ := ⌊x.1.1 / L₁⌋
  let k₂ := ⌊x.1.2 / L₂⌋
  let y : Slow := ((x.1.1 - k₁ * L₁, x.1.2 - k₂ * L₂), x.2)
  have hy : y ∈ K := ⟨⟨hreduce L₁ x.1.1 h₁, hreduce L₂ x.1.2 h₂⟩, hx.2⟩
  have htranslate : y = x - k₁ • ((L₁, 0), 0) - k₂ • ((0, L₂), 0) := by
    rcases x with ⟨⟨x₁, x₂⟩, z⟩
    simp [y, Prod.sub_def, zsmul_eq_mul]
  have hper {d : Slow} (hd : Periodic f d) : Periodic (iteratedFDeriv ℝ j f) d := by
    intro z
    rw [← iteratedFDeriv_comp_add_right]
    exact congrFun (congrArg (iteratedFDeriv ℝ j) hd.funext) z
  have hu : UniqueDiffOn ℝ (trialBallDomain Angles (Y := Space) R) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Space) R)
      ((nonempty_ball.mpr hR).mono ball_subset_interior_closedBall))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (Nat.cast_le.mpr hj)).contDiffAt hx,
    ← (hper hper₁).sub_zsmul_eq (x := x) k₁,
    ← (hper hper₂).sub_zsmul_eq (x := x - k₁ • ((L₁, 0), 0)) k₂, ← htranslate]
  exact (hBound ⟨j, by omega⟩ y hy).trans
    (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))

section RegularTrial

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- Construct a normalized smoothed graph trial and the exact reflected
polynomial equations on a common cylinder. The graph and cancellation use
the same coefficient families and oscillator. On a later tail, the same
trial supplies the scheduled residual and binomial source data. -/
theorem exists_normalized_regular_graph_trial_with_cancellation
    {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (rate : Angles) (eG : G ≃L[ℝ] Slow) (eW : W ≃L[ℝ] Wave)
    {L₁ L₂ h δ a₀ r R ε w M b : ℝ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hh : 0 < h) (hδ : 0 < δ)
    (hr : 1 < r) (hrR : r < R) (hε : 0 < ε) (hw : 0 < w)
    (base : Slow → ℝ)
    (hb : ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) base)
    (hbase : ∀ (η : Angles) (z : ST), z ∈ Ioi a₀ ×ˢ ball (0 : Space) r →
      (let u := gradient (fun y ↦ base (η, y)) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ∧
      phaseGraphSlope 1 (fun q : ST ↦ base (η + (q.1 - z.1) • rate, q.2)) z ≤ M) :
    let periods : Set Angles := {(L₁, 0), (0, L₂)}
    let ps := (fun a : Angles ↦ (a, (0 : Space))) '' periods
    let baseAt := fun η ↦ graphTrialBallSlowSlice rate η base
    (∀ η ∈ periods, Periodic base (η, 0)) →
    (∀ η y, y ∈ closedBall (0 : Space) R →
      0 < graphTrialSlope δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      0 < graphTrialMassSq δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) ∧
      graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : ST × ℝ ↦ baseAt η q.1) ((0, y), 0) = 0) →
    (∀ n, 3 ≤ n → n ≤ 200 → ∀ (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
      TrialSlowJets ps (trialWaveBallOrder n) b B →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ TrialSlowJets ps (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (baseAt η)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) →
    ∃ P v : ℝ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ v ∧ 0 < P 0 ∧ v 0 = 0 ∧
      (∀ θ, HasDerivAt P (v θ) θ) ∧ (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) ∧
      Function.Even P ∧ Antiperiodic P Real.pi ∧
      IsLeast {τ : ℝ | 0 < τ ∧ Periodic P τ} (2 * Real.pi) ∧
      ∃ (corr : ℕ → Slow → ℝ) (wave : ℕ → Wave → ℝ),
        corr 1 = 0 ∧ wave 0 = (fun x ↦ P x.1.2) ∧ wave 1 = 0 ∧
        (∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (trialPhaseBallOrder i) (corr i)) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (trialWaveBallOrder i) (wave i)) ∧
        (∀ i ∈ Finset.Icc 2 199, ContDiffOn ℝ (trialPhaseBallOrder i) (corr i) (trialBallDomain Angles R)) ∧
        (∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ j ≤ trialPhaseBallOrder i,
          ∀ x ∈ trialBallDomain Angles R,
            ‖iteratedFDerivWithin ℝ j (corr i) (trialBallDomain Angles R) x‖ ≤ B) ∧
        (∀ i ∈ Finset.Icc 2 199, ∀ η ∈ periods, ∀ y ∈ closedBall (0 : Space) R,
          Periodic (fun b ↦ corr i (b, y)) η) ∧
        (∀ i ∈ Finset.Icc 2 200, ContDiffOn ℝ (trialWaveBallOrder i) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
        (∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ j ≤ trialWaveBallOrder i,
          ∀ x ∈ trialBallDomain (Angles × ℝ) R,
            ‖iteratedFDerivWithin ℝ j (wave i) (trialBallDomain (Angles × ℝ) R) x‖ ≤ B) ∧
        (∀ i ∈ Finset.Icc 2 200, ∀ a ∈ insert (0, 2 * Real.pi) ((fun b : Angles ↦ (b, (0 : ℝ))) '' periods),
          ∀ y ∈ closedBall (0 : Space) R, Periodic (fun b ↦ wave i (b, y)) a) ∧
        let Bext := trialBallCoefficientExtension eG 2060 R base
        let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
        let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
        let L := graphTrialBallGraphChart eG
        let Q := graphTrialBallWaveChart eW
        let Lg := L.comp (graphTrialSlowArgument rate)
        let Lv := graphTrialCenteredProfileArgument rate Q
        (EqOn (Bext ∘ eG.symm) base (trialBallDomain Angles R) ∧
        (∀ i ∈ Finset.Icc 2 199, EqOn (Fext i ∘ eG.symm) (corr i) (trialBallDomain Angles R)) ∧
        (∀ i ∈ Finset.Icc 2 200, EqOn (Uext i ∘ eW.symm) (wave i) (trialBallDomain (Angles × ℝ) R)) ∧
        (∀ η ∈ periods, ∀ H > 0, Periodic (trialSmoothedGraph Bext Fext H) (eG.symm (η, 0))) ∧
        (∀ η ∈ insert (0, 2 * Real.pi) ((fun a : Angles ↦ (a, (0 : ℝ))) '' periods),
          ∀ H > 0, Periodic (trialSmoothedWave (P ∘ fun x ↦ (eW x).1.2) Uext H) (eW.symm (η, 0))) ∧
        ∃ t₀ ≥ a₀, ∃ graph : RegularGraphTrial h δ t₀,
          graph.r = r ∧ graph.ε = ε / 2 ∧ graph.wMin = w / 2 ∧ graph.wMax = max w M + 1 ∧
          graph.P = P ∧ graph.τ = 2 * Real.pi ∧
          graph.ψ = (fun z : ST ↦ trialSmoothedGraph Bext Fext (acousticScale h δ z.1)
            (eG.symm (z.1 • rate, z.2))) ∧
          graph.V = (fun z : ST ↦ trialSmoothedWave (P ∘ fun x ↦ (eW x).1.2) Uext
            (acousticScale h δ z.1)
            (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2))) ∧
          ∀ (g : GraphJoinCutoffGeometry graph.r) (C K₁ : ℝ) (centers : ℕ → ℝ),
            Tendsto centers atTop atTop → 1 ≤ C → 0 < K₁ →
            ∃ t₁, ∃ ht₁ : t₀ ≤ t₁, 0 ≤ t₁ ∧
              let later := graph.restrictTail ht₁
              let R := later.r
              let H := sourceScheduleScale h δ
              let χ := g.withScheduledSource.χ₀
              let residual := graphSourceExtend t₁ χ
                (graphCorrectionTrialSource p later.ψ h δ later.V)
              let coeff := fun l ↦ graphSourceExtend t₁ χ
                (graphPhysicalBinomial p later.ψ later.V l)
              let error := fun z : ST ↦ (later.V z - later.P (acousticFastPhase h δ z.1)) / H z.1 ^ 2
              GraphSpatialJets t₁ R (fun _ ↦ 1) 100 error ∧
              GraphSpatialJets t₁ R (fun a ↦ H a ^ (-1 / 2 : ℝ)) ⊤ error ∧
              ∃ (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
                StrictMono σ ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
                let K := centers ∘ σ
                StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧ (∀ i, K₁ ≤ K i) ∧
                (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
                ∀ (D E hShift b τ M εExtra : ℕ → ℝ) (γ c a₀ : ℝ),
                  (∀ i, 1 ≤ E i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
                  (∀ i, 0 < τ i) → (∀ i, 0 < εExtra i) →
                  (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
                  ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
                    ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
                    ∃ hstart : t₁ ≤ aₛ,
                    max a₀ 0 ≤ aₛ ∧
                    (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
                    (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
                    (∀ i, b i < A i / 2) ∧
                    (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
                    (∀ i a, A i - Real.sqrt (A i) ≤ a →
                      K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
                      H a < hShift i ∧ E i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
                      E i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
                      |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
                      (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
                        (10 ^ 6 : ℝ)⁻¹)) ∧
                    let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
                    let Δ := smoothStageIncrement A t δ
                    (∀ a, 0 ≤ a →
                      levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
                    (∀ a, aₛ ≤ a →
                      let i := (levels a).card
                      let n : ℕ := 365 + i
                      (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
                        H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
                    (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
                    (∀ (μ : Measure ℝ) s, aₛ ≤ s →
                      (∀ᵐ a ∂μ.restrict (Ioi s), H a ≤ min (ε (levels a).card) (εExtra (levels a).card)) ∧
                      ∀ᵐ a ∂μ.restrict (Ioi s), ∀ i ∈ levels a,
                        K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
                        Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ)) ∧
                    ∀ s (hs : aₛ ≤ s),
                      ∃ src : RegularGraphSourceData p h δ C s levels K Δ
                          ((later.restrictBall g.one_lt_r₀
                            ((g.r₀_lt_r₁.trans g.r₁_lt_R).le)).restrictTail (hstart.trans hs)),
                        src.residual = residual ∧ src.coeff = coeff ∧
                        src.R = graphSourceFourier residual ∧
                        src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
                        src.CR = CR ∧ src.Cc = Cc) ∧
        (∃ ρ, r < ρ ∧ ρ < R ∧
          let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) ρ
          IsOpen s ∧
          (∃ M ≥ 0, ∀ z ∈ s, ∀ H ∈ Set.Icc 0 b, ‖(z, H)‖ ≤ M) ∧
          (∀ x ∈ ball (0 : Space) r, (0, x) ∈ s) ∧
          ∀ (η : Angles) (a θ : ℝ) z, z ∈ s →
            let cg := L (η, (a, 0))
            let cv := Q ((η, 0), (a, 0))
            let B := graphTrialCenteredBase Lg cg Bext
            let f := graphTrialCenteredGraphCoeffs Lg cg Fext
            let U := graphTrialCenteredWaveCoeffs Lv cv P Uext
            let T := graphTrialActualFormalData p δ B
            let g := trialGraphCoefficientOrbit Lg cg
              (trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient Bext Fext))
            let v := trialProfileCoefficientOrbit Lv cv (fun H x ↦
              (P ∘ graphTrialBallFastAngle eW) x + trialUnsmoothedSum (Finset.Icc 2 200) id Uext H x)
            graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 ∧
            (∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g v θ (z, H)) n = 0) ∧
            ∀ n, 2 ≤ n → n ≤ 200 →
              graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
                (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
                  T.lowerResidualCoeff p f U n)) = 0) := by
  intro periods ps baseAt hbper hbranch hinv
  have hT : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hR : 0 < R := zero_lt_one.trans (hr.trans hrR)
  have hbC : ContDiff ℝ (2060 : ℕ) base := hb.of_le (Nat.cast_le.mpr (by
    unfold trialWaveBallOrder
    omega))
  have hbB := exists_torus_ball_jet_bound h₁ h₂ hR hbC
    (hbper (L₁, 0) (by simp [periods])) (hbper (0, L₂) (by simp [periods]))
  have hbPeriodic (η : Angles) (hη : η ∈ periods) (y : Space)
      (_ : y ∈ closedBall (0 : Space) R) : Periodic (fun a ↦ base (a, y)) η :=
    fun a ↦ by simpa only [Prod.mk_add_mk, add_zero] using hbper η hη (a, y)
  obtain ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, hEven, hAnti, hLeast, hTrial⟩ :=
    exists_normalized_regular_graph_trial_from_ball ho hp rate eG eW
      hh hδ hr hrR hε hw periods base hbC.contDiffOn hbB hbPeriodic hbase
  obtain ⟨corr, wave, hf₁, hV₀, hV₁, hfC, hVC, hfOn, hfB, hfPer, hVOn, hVB, hVPer, hrec⟩ :=
    exists_graphTrialBall_recursion_normalized hp ho h₁ h₂ hT hR rate base hPC hP hv
      (Or.inl hP₀.ne') hLeast.1.2 hb hbper hbranch hinv
  obtain ⟨hbeq, hfeq, hVeq, hGraphPer, hWavePer, t₀, ht₀, graph, hrad, hgap,
    hmin, hmax, hGraphP, hGraphT, hψ, hV⟩ :=
    hTrial corr wave hfOn hfB hfPer hVOn hVB hVPer
  obtain ⟨ρ, hrρ, hρR, hsρ, hBoundρ, hballρ, hcancel⟩ :=
    exists_graphTrialBall_reflected_cancellation_cylinder p δ rate eG eW
      (zero_lt_one.trans hr) hrR base corr wave P hbC hbB hfC hfB hVC hVB
      (b := b) (hPC.of_le (by simp)) hf₁ hV₀ hV₁ hbranch hrec
  refine ⟨P, v, hPC, hvC, hP₀, hv₀, hP, hv, hEven, hAnti, hLeast,
    corr, wave, hf₁, hV₀, hV₁, hfC, hVC, hfOn, hfB, hfPer, hVOn, hVB, hVPer,
    ⟨hbeq, hfeq, hVeq, hGraphPer, hWavePer, t₀, ht₀, graph, hrad, hgap,
      hmin, hmax, hGraphP, hGraphT, hψ, hV, ?_⟩,
    ⟨ρ, hrρ, hρR, hsρ, hBoundρ, hballρ, hcancel⟩⟩
  intro g C K₁ centers hcenters hC hK₁
  let Bext := trialBallCoefficientExtension eG 2060 R base
  let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
  let L := graphTrialBallGraphChart eG
  let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) r
  have hs : IsOpen s := isOpen_Ioo.prod isOpen_ball
  have hsρ' : s ⊆ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) ρ :=
    prod_mono Subset.rfl (ball_subset_ball hrρ.le)
  have hball (x : Space) (hx : x ∈ ball (0 : Space) r) : (0, x) ∈ s :=
    ⟨⟨by norm_num, zero_lt_one⟩, hx⟩
  obtain ⟨D, hD, hDjet⟩ := hbB
  obtain ⟨hBext, hBjet, _⟩ := trialBallCoefficientExtension_jets eG hR hD hbC.contDiffOn
    hDjet hbPeriodic
  have hF (i : ℕ) (hi : i ∈ Finset.Icc 2 199) :
      ContDiff ℝ (1101 : ℕ) (Fext i) ∧ ∀ k ≤ 1101, ∃ D : ℝ, ∀ x,
        ‖iteratedFDeriv ℝ k (Fext i) x‖ ≤ D := by
    obtain ⟨D, hD, hDjet⟩ := hfB i hi
    obtain ⟨hc, hjet, _⟩ := trialBallCoefficientExtension_jets eG hR hD
      (hfOn i hi) hDjet (hfPer i hi)
    have hi' : i ≤ 200 := (Finset.mem_Icc.mp hi).2.trans (by decide)
    have horder : 1101 ≤ trialPhaseBallOrder i :=
      (by decide : 1101 ≤ 2000).trans (trial_ball_order_budget hi').2.1
    exact ⟨hc.of_le (Nat.cast_le.mpr horder), fun k hk ↦ hjet k (hk.trans horder)⟩
  have hGeometry (η : Angles) (a : (univ : Set ℝ)) (z : ST) (hz : z ∈ s) :
      (let u := gradient
        (fun x ↦ Bext (L (η + z.1 • rate, ((a : ℝ) + z.1, x)))) z.2
       ‖u‖ + ε ≤ 1 - ⟪u, z.2⟫) ∧
      w ≤ phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z ∧
      phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z ≤ M := by
    let aRef := a₀ + 1
    let zRef : ST := (aRef, z.2)
    have hRef := hbase (η + z.1 • rate) zRef ⟨lt_add_of_pos_right a₀ zero_lt_one, hz.2⟩
    have hg : (fun x ↦ Bext (L (η + z.1 • rate, ((a : ℝ) + z.1, x)))) =ᶠ[𝓝 z.2]
        (fun x ↦ base (η + z.1 • rate, x)) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz.2) fun x hx ↦
        hbeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR.le hx)⟩
    have he : (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) =ᶠ[𝓝 z]
        (fun q : ST ↦ base (η + q.1 • rate, q.2)) :=
      eventuallyEq_of_mem ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hz.2⟩)
        fun q hq ↦ hbeq ⟨mem_univ _, ball_subset_closedBall (ball_subset_ball hrR.le hq.2)⟩
    let shift : ST := (aRef - z.1, 0)
    have htranslate : (fun q : ST ↦ base (η + q.1 • rate, q.2)) =
        (fun q : ST ↦ base (η + z.1 • rate + (q.1 - aRef) • rate, q.2)) ∘
          (fun q : ST ↦ q + shift) := by
      funext q
      have htime : z.1 + (q.1 + (aRef - z.1) - aRef) = q.1 := by ring
      change base (η + q.1 • rate, q.2) =
        base (η + z.1 • rate + (q.1 + (aRef - z.1) - aRef) • rate, q.2 + 0)
      rw [add_zero, add_assoc, ← add_smul, htime]
    have hzRef : z + shift = zRef := by
      apply Prod.ext
      · change z.1 + (aRef - z.1) = aRef
        ring
      · exact add_zero z.2
    have hSlope : phaseGraphSlope 1
        (fun q : ST ↦ Bext (L (η + q.1 • rate, ((a : ℝ) + q.1, q.2)))) z =
        phaseGraphSlope 1
          (fun q : ST ↦ base (η + z.1 • rate + (q.1 - aRef) • rate, q.2)) zRef := by
      unfold phaseGraphSlope
      rw [he.fderiv_eq (𝕜 := ℝ), htranslate]
      change 1 + 1 * fderiv ℝ
        (fun q : ST ↦ (fun u : ST ↦ base (η + z.1 • rate + (u.1 - aRef) • rate, u.2))
          (q + shift)) z (1, 0) = _
      rw [fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun u : ST ↦ base (η + z.1 • rate + (u.1 - aRef) • rate, u.2))
        (x := z) shift, hzRef]
    simpa only [gradient, hg.fderiv_eq (𝕜 := ℝ), hSlope] using hRef
  obtain ⟨b', μ, hb', hb'₁, hμ, hPoly, hSmooth, hAnchor⟩ :=
    exists_graphTrialIndependent_uniform_margins rate L
      (δ := δ) (J := univ) (s := s) (A := 1) (R := r)
      (hBext.of_le (by decide)) (fun k hk ↦ hBjet k (hk.trans (by decide)))
      (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2)
      (zero_lt_one.trans hr).le hε hw
      (fun z hz ↦ ⟨hz.1.1.le, (mem_ball_zero_iff.mp hz.2).le⟩) hball
      (fun η a z hz ↦ (hGeometry η a z hz).1)
      (fun η a z hz ↦ (hGeometry η a z hz).2.1)
      (fun η a z hz ↦ (hGeometry η a z hz).2.2)
  let threshold := -Real.log (min 1 b' / h) / δ
  let t₁ := max t₀ (max 0 threshold)
  have ht₁ : t₀ ≤ t₁ := le_max_left _ _
  have ht₁₀ : 0 ≤ t₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hscale : sourceScheduleScale h δ t₁ ≤ min 1 b' :=
    sourceScheduleScale_le_of_time_ge hh hδ (lt_min zero_lt_one hb')
      ((le_max_right _ _).trans (le_max_right _ _))
  let later := graph.restrictTail ht₁
  have hLaterP : later.P = P := hGraphP
  have hLaterPC : ContDiff ℝ ∞ later.P := hLaterP.symm ▸ hPC
  have hLaterP' : ∀ θ, HasDerivAt later.P (v θ) θ := hLaterP.symm ▸ hP
  have hLaterOsc : ∀ θ, HasDerivAt v (-(later.P θ ^ p)) θ := hLaterP.symm ▸ hv
  have hLaterV : later.V = (fun z : ST ↦
      trialSmoothedWave (later.P ∘ fun x ↦ (eW x).1.2)
        (fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i))
        (acousticScale h δ z.1)
        (eW.symm ((z.1 • rate, 1 / (δ * acousticScale h δ z.1)), z.2))) := by
    rw [hLaterP]
    exact hV
  have hRlater : later.r < R := hrad.symm ▸ hrR
  let bound := max (max 1 r) b'
  have hbound₀ : 0 ≤ bound :=
    (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hbound (z : ST) (hz : z ∈ s) (H : ℝ) (hH : H ∈ Icc 0 b') : ‖(z, H)‖ ≤ bound := by
    have htime : ‖z.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hz.1.1.le, hz.1.2.le⟩
    have hspace := (mem_ball_zero_iff.mp hz.2).le
    have hscaleNorm : ‖H‖ ≤ b' := by rw [Real.norm_of_nonneg hH.1]; exact hH.2
    exact norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨htime.trans ((le_max_left _ _).trans (le_max_left _ _)),
        hspace.trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
        hscaleNorm.trans (le_max_right _ _)⟩
  refine ⟨t₁, ht₁, ht₁₀, ?_⟩
  refine exists_scheduled_regular_graph_source_data_of_trial_from_ball hp rate eG eW
    hcenters hh hδ hC hK₁ ht₁₀ hb' hb'₁ (half_pos hw) hμ (half_pos hw)
    (sq_pos_of_pos (half_pos hε)) later g hRlater hscale base corr wave hbC.contDiffOn ⟨D, hD, hDjet⟩
    hfOn hfB hVOn hVB hLaterPC v hLaterP' hLaterOsc hs hbound₀ hbound
    (fun x hx ↦ hball x (hrad ▸ hx)) hψ hLaterV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨η, H, θ⟩, a, x⟩ hq
    change w / 2 ≤ phaseGraphSlope 1
      (graphTrialAnchoredGraph rate δ
        (fun u ↦ trialSmoothedGraph Bext Fext u.1.2 (L (u.1.1, u.2)))
        ((η, H, θ), (a, x))) (a, x)
    exact (hAnchor η ⟨a, mem_univ _⟩ θ x (hrad ▸ hq.2.2)
      H ⟨hq.2.1.1.le, hq.2.1.2⟩ _ (Or.inr ⟨hq.2.1.1, rfl⟩)).1.1
  · rintro ⟨⟨η, H, θ⟩, a, x⟩ hq
    change (ε / 2) ^ 2 ≤ physicalGraphRadicand
      (graphTrialAnchoredGraph rate δ
        (fun u ↦ trialSmoothedGraph Bext Fext u.1.2 (L (u.1.1, u.2)))
        ((η, H, θ), (a, x))) (a, x)
    exact (hAnchor η ⟨a, mem_univ _⟩ θ x (hrad ▸ hq.2.2)
      H ⟨hq.2.1.1.le, hq.2.1.2⟩ _ (Or.inr ⟨hq.2.1.1, rfl⟩)).2
  · intro i z hz H hH
    simpa only [L, graphTrialBallGraphChart, trialGraphOrbitPolynomial] using
      (hPoly i.1 ⟨i.2.1, mem_univ _⟩ z hz H hH).1
  · intro i z hz H hH
    simpa only [L, graphTrialBallGraphChart, trialGraphOrbitPolynomial] using
      (hPoly i.1 ⟨i.2.1, mem_univ _⟩ z hz H hH).2
  · intro η a z hz
    simpa only [graphTrialBallGraphChart] using (hcancel η a 0 z (hsρ' hz)).1
  · intro η a θ z hz
    simpa only [graphTrialBallGraphChart, graphTrialBallWaveChart, hLaterP] using (hcancel η a θ z (hsρ' hz)).2.2
  · intro i y hy H hH
    simpa only [L, graphTrialBallGraphChart] using
      (hSmooth i.1 ⟨i.2.1, mem_univ _⟩ y hy H hH).1
  · intro i y hy H hH
    simpa only [L, graphTrialBallGraphChart, trialGraphOrbitPolynomial] using
      (hSmooth i.1 ⟨i.2.1, mem_univ _⟩ y hy H hH).2

end RegularTrial

end NLW
