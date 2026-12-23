module

public import NLW.Acoustic.GraphTrialPrefixLocality
public import NLW.Oscillator.TrialRecursiveCosts
public import NLW.Oscillator.TrialGlobalLowerJets
import all NLW.Oscillator.TrialActualLowerJets
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The correction recursion on the physical ball -/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

/-- Inserting the phase and wave at the current step leaves every lower
forcing through that step unchanged. -/
theorem TrialFormalData.lowerResidualCoeff_update_step {A J : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
    (D : TrialFormalData A J) (p : ℕ) (f V : ℕ → A) (u W : A)
    {i n : ℕ} (hi : i ≤ n) :
    D.lowerResidualCoeff p (update f (n - 1) u) (update V n W) i =
      D.lowerResidualCoeff p f V i :=
  D.lowerResidualCoeff_congr p
    (fun j hj ↦ update_of_ne (by omega) W V)
    (fun j _ hj ↦ update_of_ne (by omega) u f)

/-- Inserting the next two coefficients leaves every earlier positive-degree
equation from degree two unchanged. -/
theorem TrialFormalData.residualCoeff_update_step_of_lt {A J : Type*}
    [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
    (D : TrialFormalData A J) (p : ℕ) (f V : ℕ → A) (u W : A)
    {i n : ℕ} (hi : 2 ≤ i) (hin : i < n)
    (hD : ∀ k (b : Fin k → A), D.drift k 0 b (D.angle (V 0)) = 0) :
    D.residualCoeff p (update f (n - 1) u) (update V n W) i =
      D.residualCoeff p f V i := by
  have h₀ : update V n W 0 = V 0 := update_of_ne (by omega) W V
  rw [D.residualCoeff_eq_linear_add_lower p _ _ hi (fun k b ↦ by rw [h₀]; exact hD k b),
    D.residualCoeff_eq_linear_add_lower p f V hi hD,
    D.lowerResidualCoeff_update_step p f V u W hin.le, h₀,
    update_of_ne (show i ≠ n by omega), update_of_ne (show i - 1 ≠ n - 1 by omega)]

section Centered

local notation "ST" => ℝ × Space
local notation "Profile" => ST → ℝ → ℝ

private theorem contDiff_trialDegreeField_chart {m : ℕ∞ω} {u : ST → ℝ}
    (δ : ℝ) (q : ℕ) (i : Fin 4) (hu : ContDiff ℝ (m + 1) u) :
    ContDiff ℝ m (trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) q u) :=
  ((hu.fderiv_right le_rfl).clm_apply contDiff_const).sub
    (contDiff_const.mul (hu.of_le le_self_add))

/-- The shifted inverse equation on the closed ball is preserved when a
globally twice differentiable phase coefficient is replaced by an extension
that agrees with it in the open ball. -/
theorem graphTrialShiftedPhaseLinearization_eqOn_closedBall
    (α δ γ a : ℝ) (base : ST → ℝ) {u w : ST → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (he : ∀ z : ST, z.2 ∈ ball (0 : Space) R → u z = w z) :
    EqOn (fun x ↦ graphTrialShiftedPhaseLinearization α δ γ base u (a, x))
      (fun x ↦ graphTrialShiftedPhaseLinearization α δ γ base w (a, x))
      (closedBall 0 R) := by
  let d := fun i : Fin 4 ↦ trialDegreeField γ (spacetimeBasisDirection i).1
    (trialChartDirection i) 1
  have hcont {f g : ST → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ z : ST, z.2 ∈ ball (0 : Space) R → f z = g z) :
      ∀ x ∈ closedBall (0 : Space) R, f (a, x) = g (a, x) := by
    have hz : EqOn (fun x ↦ f (a, x)) (fun x ↦ g (a, x)) (ball (0 : Space) R) :=
      fun x hx ↦ hfg (a, x) hx
    have hmap : Continuous (fun x : Space ↦ (a, x)) := continuous_const.prodMk continuous_id
    exact hz.of_subset_closure (hf.comp hmap).continuousOn (hg.comp hmap).continuousOn
      ball_subset_closedBall (by rw [closure_ball _ hR.ne'])
  have hgerm {f g : ST → ℝ} {z : ST} (hz : z.2 ∈ ball (0 : Space) R)
      (hfg : ∀ z : ST, z.2 ∈ ball (0 : Space) R → f z = g z) :
      f =ᶠ[𝓝 z] g :=
    (continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hz)).mono fun x hx ↦ hfg x hx
  have hd {f g : ST → ℝ} (hfg : ∀ z : ST, z.2 ∈ ball (0 : Space) R → f z = g z)
      (i : Fin 4) (z : ST) (hz : z.2 ∈ ball (0 : Space) R) : d i f z = d i g z := by
    have h := hgerm hz hfg
    simp only [d, trialDegreeField, acousticFieldDeriv, h.fderiv_eq (𝕜 := ℝ), hfg z hz]
  have hdu (i : Fin 4) : ContDiff ℝ 1 (d i u) :=
    contDiff_trialDegreeField_chart γ 1 i (show ContDiff ℝ (1 + 1 : ℕ∞ω) u from hu)
  have hdw (i : Fin 4) : ContDiff ℝ 1 (d i w) :=
    contDiff_trialDegreeField_chart γ 1 i (show ContDiff ℝ (1 + 1 : ℕ∞ω) w from hw)
  have hddu (i j : Fin 4) : Continuous (d i (d j u)) :=
    (contDiff_trialDegreeField_chart (m := 0) γ 1 i (hdu j)).continuous
  have hddw (i j : Fin 4) : Continuous (d i (d j w)) :=
    (contDiff_trialDegreeField_chart (m := 0) γ 1 i (hdw j)).continuous
  intro x hx
  change graphTrialShiftedPhaseLinearization α δ γ base u (a, x) =
    graphTrialShiftedPhaseLinearization α δ γ base w (a, x)
  unfold graphTrialShiftedPhaseLinearization
  apply congrArg (fun j ↦ fderiv ℝ (graphTrialAcousticJetMap α δ (a, x))
    (trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection 0 base (a, x)) j)
  apply Prod.ext (hcont hu.continuous hw.continuous he x hx)
  exact Prod.ext (funext fun i ↦ hcont (hdu i).continuous (hdw i).continuous (hd he i) x hx)
    (funext fun i ↦ funext fun j ↦ hcont (hddu i j) (hddw i j) (hd (hd he j) i) x hx)

/-- The Taylor forcing on the closed ball through the current step is
independent of the inserted profile and of the representative chosen for
the newly inserted phase coefficient. -/
theorem graphTrialPrefixSource_update_step_eqOn_closedBall
    (p : ℕ) (δ θ a : ℝ) {R : ℝ} (hR : 0 < R) {i n : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (base : ST → ℝ) (f V : ℕ → Profile) (u W : Profile)
    (hreg : ∀ x ∈ closedBall (0 : Space) R,
      (∀ j ≤ i - 2, ContDiffAt ℝ (i + 3 : ℕ) (graphTrialPhaseCoefficients base f θ j) (a, x)) ∧
      (∀ j ≤ i - 1, ContDiffAt ℝ (i + 2 : ℕ) (uncurry (V j)) ((a, x), θ)))
    (hbranch : ∀ x ∈ closedBall (0 : Space) R,
      0 < graphTrialSlope δ (graphTrialPhasePolynomial base f θ (i - 2)) ((a, x), 0) ∧
      0 < graphTrialMassSq δ (graphTrialPhasePolynomial base f θ (i - 2)) ((a, x), 0)) :
    EqOn (fun x ↦ graphTrialPrefixSource p δ base (update f (n - 1) u)
        (update V n W) i θ (a, x))
      (fun x ↦ graphTrialPrefixSource p δ base f V i θ (a, x)) (closedBall 0 R) := by
  have hphase (j : ℕ) (hj : j ≤ i - 2) :
      graphTrialPhaseCoefficients base (update f (n - 1) u) θ j =
        graphTrialPhaseCoefficients base f θ j := by
    cases j with
    | zero => rfl
    | succ j => simp only [graphTrialPhaseCoefficients, update_of_ne (show j + 1 ≠ n - 1 by omega)]
  have hpoly : graphTrialPhasePolynomial base (update f (n - 1) u) θ (i - 2) =
      graphTrialPhasePolynomial base f θ (i - 2) := by
    funext q
    apply Finset.sum_congr rfl
    intro j hj
    rw [hphase j (by have := Finset.mem_range.mp hj; omega)]
  have hwave (j : ℕ) (hj : j ≤ i - 1) : update V n W j = V j :=
    update_of_ne (by omega) W V
  apply graphTrialPrefixSource_eqOn_closedBall p δ i θ a hR (fun _ _ ↦ rfl)
  · intro j _ hj z _ t
    rw [update_of_ne (show j ≠ n - 1 by omega)]
  · intro j hj z _ t
    rw [hwave j hj]
  · intro x hx
    obtain ⟨hg, hV⟩ := hreg x hx
    exact ⟨fun j hj ↦ ⟨(hphase j hj).symm ▸ hg j hj, hg j hj⟩,
      fun j hj ↦ ⟨(hwave j hj).symm ▸ hV j hj, hV j hj⟩⟩
  · intro x hx
    rw [hpoly]
    exact ⟨hbranch x hx, hbranch x hx⟩

private theorem graphTrialPhysicalLowerTerms_translate_angle
    (p n N : ℕ) (δ : ℝ) (u : ℕ → ST → ℝ) (V : ℕ → Profile) (z : ST) (θ : ℝ) :
    graphTrialPhysicalLowerTerms p n N δ u (fun j x t ↦ V j x (θ + t)) (z, 0) =
      graphTrialPhysicalLowerTerms p n N δ u V (z, θ) := by
  let W : ℕ → Profile := fun j ↦ if j < n then V j else 0
  have hcut : (fun j ↦ if j < n then (fun x t ↦ V j x (θ + t)) else 0) =
      fun j x t ↦ W j x (θ + t) := by
    funext j x t
    by_cases h : j < n <;> simp [W, h]
  have hpow (l k : ℕ) :
      cauchyPowCoeff (fun j x t ↦ W j x (θ + t)) l k z 0 =
        cauchyPowCoeff W l k z θ := by
    induction l generalizing k with
    | zero => simp only [cauchyPowCoeff_zero]; split <;> rfl
    | succ l ih =>
      simp only [cauchyPowCoeff_succ, Finset.sum_apply, Pi.mul_apply, add_zero, ih]
  unfold graphTrialPhysicalLowerTerms
  dsimp only
  rw [hcut, hpow]
  have hd (j : ℕ) (x : ST) :
      deriv (fun t ↦ W j x (θ + t)) 0 = deriv (W j x) θ := by
    simpa only [add_zero] using deriv_comp_const_add (W j x) θ 0
  have hv (j : ℕ) (x : ST) : W j x (θ + 0) = W j x θ := by rw [add_zero]
  have hc (j : ℕ) : (if j < n then (fun x t ↦ V j x (θ + t)) else 0) =
      fun x t ↦ W j x (θ + t) := congrFun hcut j
  simp only [hc, hd, hv]
  rfl

/-- The lower residual on regular fibers commutes with a translation of the
oscillator angle. -/
theorem graphTrialAlpha_lowerResidualCoeff_translate_angle
    {p n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (base : ST → ℝ)
    (f : ℕ → ST → ℝ) (V : ℕ → Profile) (z : ST) (θ : ℝ)
    (hu : ∀ j ≤ n - 1, ContDiffAt ℝ (↑(n + 2) : ℕ∞ω)
      (graphTrialActualLowerGraphCoeff n base f j) z)
    (hV : ∀ j < n, ContDiff ℝ 2 (uncurry (V j)))
    (hs : graphTrialSlope δ (fun q : ST × ℝ ↦ base q.1) (z, 0) ≠ 0)
    (hm : graphTrialMassSq δ (fun q : ST × ℝ ↦ base q.1) (z, 0) ≠ 0)
    (hbase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : ST × ℝ ↦ base q.1) (z, 0) = 0) :
    let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ base
    let F := fun j ↦ TrialFormalData.liftSlow (f j)
    D.lowerResidualCoeff p F (fun j x t ↦ V j x (θ + t)) n z 0 =
      D.lowerResidualCoeff p F V n z θ := by
  intro D F
  let u := graphTrialActualLowerGraphCoeff n base f
  have hpoly (N : ℕ) : graphTrialPhasePolynomial base
      (fun j ↦ TrialFormalData.liftSlow (u j)) 0 N = trialGraphPolynomial N u := by
    funext q
    apply Finset.sum_congr rfl
    intro j _
    cases j <;> rfl
  have hb₀ : trialGraphPolynomial 0 u = fun q : ST × ℝ ↦ base q.1 := by
    funext q
    simp [trialGraphPolynomial, u, graphTrialActualLowerGraphCoeff]
  have hreg (N : ℕ) (hN : N ≤ n - 1) (j : ℕ) (hj : j ≤ N) :
      ContDiffAt ℝ 2 (graphTrialPhaseCoefficients base
        (fun j ↦ TrialFormalData.liftSlow (u j)) 0 j) z := by
    have h := (hu j (hj.trans hN)).of_le
      (Nat.cast_le.mpr (show 2 ≤ n + 2 by omega))
    cases j <;> exact h
  obtain ⟨hnear, heq⟩ := graphTrialPhasePolynomial_branch_of_frozen
    (α := 2 / ((p : ℝ) - 1)) (δ := δ)
    (hreg 0 (Nat.zero_le _)) (hreg (n - 1) le_rfl)
    (by simpa only [hpoly, hb₀, graphTrialSlope] using hs)
    (by simpa only [hpoly, hb₀] using hm)
  rw [hpoly] at hnear
  rw [hpoly, hpoly, hb₀, hbase] at heq
  have hsV (j : ℕ) (hj : j < n) : ContDiffAt ℝ 2
      (uncurry (fun x t ↦ V j x (θ + t))) (z, 0) :=
    ((hV j hj).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))).contDiffAt
  rw [← graphTrialPhysicalLowerTerms_eq_actualLowerResidual hn δ base f _ z 0 hu hsV hnear heq.symm,
    ← graphTrialPhysicalLowerTerms_eq_actualLowerResidual hn δ base f V z θ hu
      (fun j hj ↦ (hV j hj).contDiffAt) hnear heq.symm]
  exact graphTrialPhysicalLowerTerms_translate_angle p n (n - 1) δ u V z θ

/-- Evaluate the current coefficient after insertion of its phase and
wave. The old prefix is the only contribution to the forcing. -/
theorem graphTrialActual_residualCoeff_update_step
    {p n : ℕ} (hn : 2 ≤ n) (δ : ℝ) (base : ST → ℝ)
    (f : ℕ → ST → ℝ) (V : ℕ → Profile) (u : ST → ℝ) (W : Profile)
    {P v : ℝ → ℝ} (hV₀ : V 0 = fun _ ↦ P)
    (hP : ∀ t, HasDerivAt P (v t) t) {z : ST} (hu : ContDiffAt ℝ 2 u z)
    (hW : ContDiff ℝ 2 (W z)) (θ : ℝ) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let D := graphTrialAlphaFormalData α δ base
    let F := fun j ↦ TrialFormalData.liftSlow (f j)
    D.residualCoeff p (update F (n - 1) (TrialFormalData.liftSlow u))
        (update V n W) n z θ =
      deriv (deriv (W z)) θ + (p : ℝ) * P θ ^ (p - 1) * W z θ +
        graphTrialShiftedPhaseLinearization α δ (((n - 1 : ℕ) : ℝ) * δ) base u z * v θ +
        D.lowerResidualCoeff p F V n z θ := by
  intro α D F
  have h₀ : update V n W 0 = fun _ ↦ P :=
    (update_of_ne (by omega) W V).trans hV₀
  have hangle : D.angle (fun _ ↦ P) = fun _ ↦ v := by
    funext x t
    exact (trialAngleDerivative_apply (x := x) (hP t).differentiableAt).trans (hP t).deriv
  have hlin : D.angleLinearization p (fun _ ↦ P) W z θ =
      deriv (deriv (W z)) θ + (p : ℝ) * P θ ^ (p - 1) * W z θ := by
    have hd : D.angle W z = deriv (W z) :=
      funext fun t ↦ trialAngleDerivative_apply ((hW.differentiable (by decide)) t)
    have hW' : ContDiff ℝ (1 + 1 : ℕ∞ω) (W z) := hW
    have hdiff : Differentiable ℝ (D.angle W z) := by
      rw [hd]
      exact hW'.deriv'.differentiable (by decide)
    change trialAngleDerivative (D.angle W) z θ + (p : ℝ) * P θ ^ (p - 1) * W z θ = _
    rw [trialAngleDerivative_apply (hdiff θ), hd]
  rw [D.residualCoeff_eq_linear_add_lower p _ _ hn
    (fun k b ↦ by
      rw [h₀, hangle]
      exact graphTrialActualFormalData_drift_zero α δ base k b v),
    D.lowerResidualCoeff_update_step p F V (TrialFormalData.liftSlow u) W le_rfl,
    h₀, hangle, update_self, update_self]
  change D.angleLinearization p (fun _ ↦ P) W z θ +
    v θ * D.shiftedAcoustic (n - 1) (TrialFormalData.liftSlow u) z θ + _ = _
  rw [hlin, graphTrialActualFormalData_shiftedAcoustic_apply α δ base (n - 1) hu,
    mul_comm (v θ)]

end Centered

section BallJets

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem trialBallDomain_uniqueDiffOn {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (trialBallDomain A (Y := Y) R) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Y) R)
    ((nonempty_ball.mpr hR).mono ball_subset_interior_closedBall))

/-- Global slow jets restrict to within-ball jets with the same uniform bound. -/
theorem TrialSlowJets.contDiffOn_trialBall {periods : Set A} {m : ℕ} {R B : ℝ}
    (hR : 0 < R) {f : A × Y → ℝ}
    (hf : TrialSlowJets ((fun a : A ↦ (a, (0 : Y))) '' periods) m f B) :
    ContDiffOn ℝ m f (trialBallDomain A R) ∧
    (∀ j ≤ m, ∀ x ∈ trialBallDomain A R,
      ‖iteratedFDerivWithin ℝ j f (trialBallDomain A R) x‖ ≤ B) ∧
    ∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R, Periodic (fun b ↦ f (b, y)) a := by
  refine ⟨hf.contDiff.contDiffOn, ?_, ?_⟩
  · intro j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (trialBallDomain_uniqueDiffOn hR)
      (hf.contDiff.contDiffAt.of_le (Nat.cast_le.mpr hj)) hx]
    exact hf.bound x j hj
  · intro a ha y _ b
    simpa only [Prod.mk_add_mk, add_zero] using hf.periodic (a, 0) ⟨a, ha, rfl⟩ (b, y)

/-- Mixed jets give the joint within-ball wave jets used in the regular
trial construction. The angle period propagates the jet bound
from one period to every angle. -/
theorem TrialMixedJets.contDiffOn_trialBall {periods : Set A} {m gain : ℕ} {R T B : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hB : 0 ≤ B)
    {W : (A × Y) → ℝ → ℝ}
    (hW : TrialMixedJets ((fun a : A ↦ (a, (0 : Y))) '' periods) T m gain W B) :
    let w := fun x : (A × ℝ) × Y ↦ W (x.1.1, x.2) x.1.2
    ContDiffOn ℝ m w (trialBallDomain (A × ℝ) R) ∧
    (∃ C ≥ 0, ∀ j ≤ m, ∀ x ∈ trialBallDomain (A × ℝ) R,
      ‖iteratedFDerivWithin ℝ j w (trialBallDomain (A × ℝ) R) x‖ ≤ C) ∧
    ∀ a ∈ insert (0, T) ((fun b : A ↦ (b, (0 : ℝ))) '' periods),
      ∀ y ∈ closedBall (0 : Y) R, Periodic (fun b ↦ w (b, y)) a := by
  intro w
  let e : ((A × ℝ) × Y) ≃L[ℝ] ((A × Y) × ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ A ℝ Y).trans
      (((ContinuousLinearEquiv.refl ℝ A).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ ℝ Y)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ A Y ℝ).symm)
  let L : ((A × ℝ) × Y) →L[ℝ] ((A × Y) × ℝ) := e
  let F := uncurry W
  have hreg : ContDiff ℝ m w := hW.contDiff.comp e.contDiff
  have hper : Periodic F (0, T) := fun x ↦ by
    simpa only [F, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using
      hW.anglePeriodic x.1 x.2
  have hjet (j : ℕ) (hj : j ≤ m) (x : (A × Y) × ℝ) :
      ‖iteratedFDeriv ℝ j F x‖ ≤ 2 ^ m * B := by
    let t := toIcoMod hT 0 x.2
    let k := toIcoDiv hT 0 x.2
    have ht : t ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT _)
    have hx : (x.1, t) + k • ((0 : A × Y), T) = x := by
      apply Prod.ext
      · simp
      · exact toIcoMod_add_toIcoDiv_zsmul hT _ _
    have hp : Periodic (iteratedFDeriv ℝ j F) (0, T) := fun z ↦ by
      rw [← iteratedFDeriv_comp_add_right, hper.funext]
    rw [← hx, hp.zsmul k (x.1, t)]
    exact (hW.to_jointJets hB).bound x.1 t ht j hj
  let C := 2 ^ m * B * max 1 ‖L‖ ^ m
  refine ⟨hreg.contDiffOn, ⟨C, mul_nonneg (mul_nonneg (by positivity) hB)
    (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) _), ?_⟩, ?_⟩
  · intro j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (trialBallDomain_uniqueDiffOn hR)
      (hreg.contDiffAt.of_le (Nat.cast_le.mpr hj)) hx]
    change ‖iteratedFDeriv ℝ j (F ∘ L) x‖ ≤ C
    rw [L.iteratedFDeriv_comp_right hW.contDiff x (Nat.cast_le.mpr hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hjet j hj (L x)) ((pow_le_pow_left₀ (norm_nonneg L)
      (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hj))
      (pow_nonneg (norm_nonneg L) _) (mul_nonneg (by positivity) hB)
  · intro a ha y _ b
    rcases mem_insert_iff.mp ha with rfl | ha
    · simpa only [w, Prod.fst_add, Prod.snd_add, add_zero] using
        hW.anglePeriodic (b.1, y) b.2
    · obtain ⟨c, hc, rfl⟩ := ha
      have hp := congrFun (hW.slowPeriodic (c, 0) ⟨c, hc, rfl⟩ (b.1, y)) b.2
      simpa only [w, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk] using hp

/-- Reflect a slow coefficient from the ball and retain one common bound for
all of its ambient jets. -/
theorem exists_trialSlowJets_trialBallCoefficientExtension [ProperSpace Y]
    {periods : Set A} {m : ℕ} {R B : ℝ} {f : A × Y → ℝ}
    (hR : 0 < R) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ m f (trialBallDomain A R))
    (hjet : ∀ j ≤ m, ∀ x ∈ trialBallDomain A R,
      ‖iteratedFDerivWithin ℝ j f (trialBallDomain A R) x‖ ≤ B)
    (hper : ∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R,
      Periodic (fun b ↦ f (b, y)) a) :
    let u := trialBallCoefficientExtension (ContinuousLinearEquiv.refl ℝ (A × Y)) m R f
    EqOn u f (trialBallDomain A R) ∧
      ∃ C ≥ 0, TrialSlowJets ((fun a : A ↦ (a, (0 : Y))) '' periods) m u C := by
  intro u
  obtain ⟨hr, hbnd, heq, hp, _, _⟩ := trialBallCoefficientExtension_jets
    (ContinuousLinearEquiv.refl ℝ (A × Y)) hR hB hf hjet hper
  choose C hC using fun j : Fin (m + 1) ↦ hbnd j (Nat.le_of_lt_succ j.isLt)
  refine ⟨heq, ∑ j, max (C j) 0, Finset.sum_nonneg (fun _ _ ↦ le_max_right _ _),
    hr, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hp a ha
  · intro x j hj
    let k : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact ((hC k x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun i _ ↦ le_max_right (C i) 0) (Finset.mem_univ k))

end BallJets

section BallStep

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

local notation "ST" => ℝ × Space
local notation "Profile" => ST → ℝ → ℝ
local notation "Slow" => A × Space
local notation "Wave" => (A × ℝ) × Space

/-- A slow coefficient restricted along the orbit through the given angle. -/
@[expose] def graphTrialBallSlowSlice (rate η : A) (f : Slow → ℝ) (z : ST) : ℝ :=
  f (z.1 • rate + η, z.2)

/-- The angle remains free when a wave coefficient is restricted along the
slow orbit through the given angle. -/
@[expose] def graphTrialBallWaveSlice (rate η : A) (W : Slow → ℝ → ℝ)
    (z : ST) (t : ℝ) : ℝ :=
  W (z.1 • rate + η, z.2) t

/-- Solve the Hill equation on the physical ball and cancel its neutral
projection with the shifted acoustic solution. At degree two the projection
identity gives the identically zero phase coefficient. -/
theorem exists_graphTrialBall_correction_step
    {p n : ℕ} (hp : 1 < p) (ho : Odd p) (hn : 2 ≤ n)
    {δ R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {P v : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Periodic P T)
    {periods : Set A} (rate : A) (base : Slow → ℝ)
    (f : A → ℕ → ST → ℝ) (V : A → ℕ → Profile)
    (hV₀ : ∀ η, V η 0 = fun _ ↦ P) (hV₁ : ∀ η, V η 1 = 0)
    {S : Wave → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ContDiffOn ℝ (trialWaveBallOrder n) S (trialBallDomain (A × ℝ) R))
    (hjet : ∀ j ≤ trialWaveBallOrder n, ∀ x ∈ trialBallDomain (A × ℝ) R,
      ‖iteratedFDerivWithin ℝ j S (trialBallDomain (A × ℝ) R) x‖ ≤ B)
    (hslow : ∀ a ∈ periods, ∀ y ∈ closedBall (0 : Space) R, ∀ t,
      Periodic (fun b ↦ S ((b, t), y)) a)
    (hfast : ∀ a, ∀ y ∈ closedBall (0 : Space) R, Periodic (fun t ↦ S ((a, t), y)) T)
    (hsource : ∀ η y, y ∈ closedBall (0 : Space) R → ∀ θ,
      S ((η, θ), y) =
        (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ
          (graphTrialBallSlowSlice rate η base)).lowerResidualCoeff p
          (fun j ↦ TrialFormalData.liftSlow (f η j)) (V η) n (0, y) θ)
    (hsolve : 3 ≤ n → ∀ (b : Slow → ℝ) (C : ℝ), 0 ≤ C →
      TrialSlowJets ((fun a : A ↦ (a, (0 : Space))) '' periods) (trialWaveBallOrder n) b C →
      ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧
        TrialSlowJets ((fun a : A ↦ (a, (0 : Space))) '' periods)
          (trialPhaseBallOrder (n - 1)) u K ∧
        ∀ η y, y ∈ closedBall (0 : Space) R →
          graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
            (((n - 1 : ℕ) : ℝ) * δ) (graphTrialBallSlowSlice rate η base)
            (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y)) :
    ∃ (u : Slow → ℝ) (W : Slow → ℝ → ℝ), ∃ C K : ℝ,
      0 ≤ C ∧ 0 ≤ K ∧ (n = 2 → u = 0) ∧
      TrialSlowJets ((fun a : A ↦ (a, (0 : Space))) '' periods)
        (trialPhaseBallOrder (n - 1)) u K ∧
      TrialCorrectorJets ((fun a : A ↦ (a, (0 : Space))) '' periods)
        T v (trialWaveBallOrder n) W C ∧
      ∀ η y, y ∈ closedBall (0 : Space) R → ∀ θ,
        let D := graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ
          (graphTrialBallSlowSlice rate η base)
        let F := fun j ↦ TrialFormalData.liftSlow (f η j)
        D.residualCoeff p (update F (n - 1)
          (TrialFormalData.liftSlow (graphTrialBallSlowSlice rate η u)))
          (update (V η) n (graphTrialBallWaveSlice rate η W)) n (0, y) θ = 0 := by
  obtain ⟨D, hD, hcorr⟩ :=
    exists_trialBall_recursive_correction (Y := Space) (periods := periods) (n := n) hR hp ho hP hv h₀ hPT hT
  obtain ⟨b, W, hb, hW, heq⟩ := hcorr hB hS hjet hslow hfast
  have hphase : ∃ (u : Slow → ℝ) (K : ℝ), 0 ≤ K ∧ (n = 2 → u = 0) ∧
      TrialSlowJets ((fun a : A ↦ (a, (0 : Space))) '' periods)
        (trialPhaseBallOrder (n - 1)) u K ∧
      ∀ η y, y ∈ closedBall (0 : Space) R →
        graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ
          (((n - 1 : ℕ) : ℝ) * δ) (graphTrialBallSlowSlice rate η base)
          (graphTrialBallSlowSlice rate η u) (0, y) = b (η, y) := by
    by_cases h : n = 2
    · refine ⟨0, 0, le_rfl, fun _ ↦ rfl,
        ⟨contDiff_const, fun _ _ _ ↦ rfl, fun x j _ ↦ ?_⟩, ?_⟩
      · cases j with
        | zero => simp
        | succ j =>
          rw [show (0 : Slow → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedFDeriv_succ_const]
          simp
      · intro η y hy
        have hb0 := (heq (η, y) ⟨mem_univ _, hy⟩).1
        change b (η, y) = oscillatorTrialCoefficient v (fun t ↦ S ((η, t), y)) T at hb0
        have he : (fun t ↦ S ((η, t), y)) =
            (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ
              (graphTrialBallSlowSlice rate η base)).lowerResidualCoeff p
              (fun j ↦ TrialFormalData.liftSlow (f η j)) (V η) n (0, y) :=
          funext (hsource η y hy)
        rw [he, h, graphTrialActual_lowerResidual_two_projection_eq_zero _ _ _ hP
          (continuous_iff_continuousAt.mpr fun t ↦ (hv t).continuousAt) hPT (hV₀ η) (hV₁ η)] at hb0
        have hz : graphTrialBallSlowSlice rate η (0 : Slow → ℝ) = 0 := rfl
        rw [hz, hb0, ← graphTrialActualFormalData_shiftedAcoustic_apply _ δ _ (n - 1)
          (θ := 0) (u := TrialFormalData.liftSlow (0 : ST → ℝ)) contDiffAt_const]
        simp only [show TrialFormalData.liftSlow (0 : ST → ℝ) = (0 : Profile) from rfl,
          map_zero, Pi.zero_apply]
    · obtain ⟨u, K, hK, hu, huEq⟩ := hsolve (by omega) b (D * B) (mul_nonneg hD hB) hb
      exact ⟨u, K, hK, fun hn' ↦ (h hn').elim, hu, huEq⟩
  obtain ⟨u, K, hK, hu₂, hu, huEq⟩ := hphase
  refine ⟨u, W, D * B, K, mul_nonneg hD hB, hK, hu₂, hu, hW, ?_⟩
  intro η y hy θ
  have hu' : ContDiffAt ℝ 2 (graphTrialBallSlowSlice rate η u) (0, y) := by
    have horder : 2 ≤ trialPhaseBallOrder (n - 1) := by
      unfold trialPhaseBallOrder trialWaveBallOrder
      omega
    apply ((hu.contDiff.of_le (Nat.cast_le.mpr horder)).comp ?_).contDiffAt
    exact ((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd
  have hW' : graphTrialBallWaveSlice rate η W (0, y) = W (η, y) := by
    change (fun t ↦ W ((0 : ℝ) • rate + η, y) t) = W (η, y)
    rw [zero_smul, zero_add]
  dsimp only
  rw [graphTrialActual_residualCoeff_update_step hn δ _ _ _ _ _ (hV₀ η) hP hu'
    (hW'.symm ▸ hW.fiberContDiff (η, y)), huEq η y hy, hW', ← hsource η y hy θ]
  exact (heq (η, y) ⟨mem_univ _, hy⟩).2.2 θ

end BallStep

section TorusRecursion

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

private theorem contDiff_graphTrialBallSlowSlice (rate η : Angles) {m : ℕ∞ω}
    {f : Slow → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (graphTrialBallSlowSlice rate η f) :=
  hf.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

private theorem contDiff_graphTrialBallWaveSlice (rate η : Angles) {m : ℕ∞ω}
    {W : Slow → ℝ → ℝ} (hW : ContDiff ℝ m (uncurry W)) :
    ContDiff ℝ m (uncurry (graphTrialBallWaveSlice rate η W)) :=
  hW.comp ((((contDiff_fst.fst.smul contDiff_const).add contDiff_const).prodMk
    contDiff_fst.snd).prodMk contDiff_snd)

private theorem graphTrialBallSlowSlice_eq_torusDirection (rate η : Angles) (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η f =
      f ∘ fun q : ST ↦ trialTorusDirection rate q + (η, (0 : Space)) := by
  funext q
  change f (q.1 • rate + η, q.2) = f (q.1 • rate + η, q.2 + 0)
  rw [add_zero]

/-- Construct all phase and wave corrections on one closed physical ball.
The shifted right inverse is used at degrees three through two hundred with
the full source order and the corresponding sixty-order phase loss. The
output wave coefficients are in the coordinate order of the ball constructor. -/
theorem exists_graphTrialBall_recursion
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
  obtain ⟨f, V, _, hV₀, hV₁, hf, hV, hres⟩ := hind 199 (by decide)
  choose BF hBF hfJ using fun i (hi : i ∈ Finset.Icc 2 199) ↦
    hf i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
  choose BV hBV hVJ using fun i (hi : i ∈ Finset.Icc 2 200) ↦
    hV i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hfj i hi := (hfJ i hi).contDiffOn_trialBall hR
  have hVj i hi := (hVJ i hi).toTrialMixedJets.contDiffOn_trialBall hR hT (hBV i hi)
  refine ⟨f, fun j x ↦ V j (x.1.1, x.2) x.1.2,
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

end TorusRecursion

end NLW
