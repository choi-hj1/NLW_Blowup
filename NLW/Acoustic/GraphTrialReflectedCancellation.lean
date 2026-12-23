module

public import NLW.Acoustic.GraphTrialCenterTranslation
public import NLW.Acoustic.GraphTrialActualSource
public import NLW.Acoustic.GraphTrialFormalDataBridge
import NLW.Acoustic.GraphTrialPrefixLocality
import all NLW.Acoustic.TrialSmoothDifference
import all NLW.Acoustic.GraphTrialActualPhase

/-! # Cancellation for the reflected trial polynomials

The recursion is evaluated at the slow center. Translation and locality of
the actual residual carry its Taylor coefficients to the reflected trial.
-/

public section

namespace NLW

open Filter Function Metric Set
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Profile" => ST → ℝ → ℝ

private theorem reflected_polynomial_branch
    (δ : ℝ) (B : ST → ℝ) (f : ℕ → Profile) (θ : ℝ) (z : ST)
    (hf : ∀ j ≤ 200, ContDiff ℝ 203 (graphTrialPhaseCoefficients B f θ j))
    (hs : 0 < graphTrialSlope δ (fun q : Point ↦ B q.1) (z, 0))
    (hm : 0 < graphTrialMassSq δ (fun q : Point ↦ B q.1) (z, 0)) :
    let g := graphTrialPhasePolynomial B f θ 200
    (∀ᶠ q in 𝓝 (z, (0 : ℝ)), 0 < graphTrialMassSq δ g q) ∧
    ∀ n : ℕ, n ≤ 200 → ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (n + 1 + 1 + 1 : ℕ∞ω) g (z, H) ∧
      graphTrialSlope δ g (z, H) ≠ 0 ∧ 0 < graphTrialMassSq δ g (z, H) := by
  intro g
  have h₀ : g (z, 0) = B z := (graphTrialPhasePolynomial_zero_jet f z θ 200
    (fun j hj ↦ ((hf j hj).of_le (by decide)).contDiffAt)).1
  have hd := (graphTrialPhasePolynomial_zero_jet f z θ 200
    (fun j hj ↦ ((hf j hj).of_le (by decide)).contDiffAt)).2
  have hdB (v : ST) : fderiv ℝ (fun q : Point ↦ B q.1) (z, 0) (v, 0) =
      fderiv ℝ B z v := by
    have hB : ContDiff ℝ 203 B := hf 0 (Nat.zero_le _)
    have h := ((hB.differentiable (by decide) z).hasFDerivAt.comp (z, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))).fderiv
    exact DFunLike.congr_fun h (v, 0)
  have hD (v : ST) : fderiv ℝ g (z, 0) (v, 0) =
      fderiv ℝ (fun q : Point ↦ B q.1) (z, 0) (v, 0) :=
    (hd v).trans (hdB v).symm
  have hS : graphTrialSlope δ g (z, 0) = graphTrialSlope δ (fun q : Point ↦ B q.1) (z, 0) := by
    simp only [graphTrialSlope, acousticFieldDeriv, trialClockField, mul_zero, hD]
  have hv (d : ST) : graphTrialVector δ g d (z, 0) =
      graphTrialVector δ (fun q : Point ↦ B q.1) d (z, 0) := by
    have hClock : acousticFieldDeriv (trialClockField δ 1 (fun _ : ST ↦ (1, 0))) g (z, 0) =
        acousticFieldDeriv (trialClockField δ 1 (fun _ : ST ↦ (1, 0)))
          (fun q : Point ↦ B q.1) (z, 0) := by
      simpa only [acousticFieldDeriv, trialClockField, mul_zero] using hD (1, 0)
    simp only [graphTrialVector, h₀, hD, hClock]
  have hM : graphTrialMassSq δ g (z, 0) = graphTrialMassSq δ (fun q : Point ↦ B q.1) (z, 0) := by
    simp only [graphTrialMassSq, hv]
  have hg (q : Point) : ContDiffAt ℝ 203 g q :=
    contDiffAt_trialPolynomial_finite 200 _ (fun j hj ↦ (hf j hj).contDiffAt)
  have hSlope : ContinuousAt (graphTrialSlope δ g) (z, 0) :=
    continuousAt_const.add
      ((((hg (z, 0)).of_le (by decide : (0 : ℕ∞ω) + 1 ≤ 203)).fderiv_right_succ
        (n := 0)).continuousAt.clm_apply
        (continuousAt_const.prodMk (continuousAt_const.mul continuousAt_snd)))
  have hSpos : 0 < graphTrialSlope δ g (z, 0) := hS.symm ▸ hs
  have hMass := (contDiffAt_graphTrialMassSq_finite (n := 0) (δ := δ)
    (contDiffAt_graphTrialVector_finite ((hg (z, 0)).of_le (by decide)) hSpos.ne')).continuousAt
  have hpos := hMass (Ioi_mem_nhds (hM.symm ▸ hm))
  have hmap : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨hpos, fun n hn ↦ ?_⟩
  have hn' : (n + 1 + 1 + 1 : ℕ∞ω) ≤ 203 := by
    exact_mod_cast (show n + 1 + 1 + 1 ≤ 203 by omega)
  filter_upwards [hmap.eventually (hSlope (Ioi_mem_nhds hSpos)),
    hmap.eventually hpos] with H h₁ h₂
  exact ⟨(hg (z, H)).of_le hn', h₁.ne', h₂⟩


private theorem contDiff_reflected_graph_coefficient
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ST →L[ℝ] G) (c : G) (θ : ℝ) (j : ℕ)
    {base : G → ℝ} {corr : ℕ → G → ℝ} (hb : ContDiff ℝ 203 base)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ 203 (corr i)) :
    ContDiff ℝ 203 (graphTrialPhaseCoefficients (graphTrialCenteredBase L c base)
      (graphTrialCenteredGraphCoeffs L c corr) θ j) := by
  have hL : ContDiff ℝ 203 (fun x ↦ L x + c) := L.contDiff.add contDiff_const
  cases j with
  | zero => exact hb.comp hL
  | succ j =>
    by_cases hj : j + 1 ∈ Finset.Icc 2 199
    · simpa only [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_left hj,
        Function.comp_def] using (hc _ hj).comp hL
    · simp only [graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_right hj]
      exact contDiff_const

private theorem reflected_residual_realization
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (f U : ℕ → Profile) (θ : ℝ) (z : ST)
    (hf : ∀ j ≤ 200, ContDiff ℝ 203 (graphTrialPhaseCoefficients B f θ j))
    (hU : ∀ j ≤ 200, ContDiff ℝ 202 (uncurry (U j)))
    (hs : 0 < graphTrialSlope δ (fun q : Point ↦ B q.1) (z, 0))
    (hm : 0 < graphTrialMassSq δ (fun q : Point ↦ B q.1) (z, 0))
    (hB : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0)
    (n : ℕ) (hn : n ≤ 200) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ
      (graphTrialPhasePolynomial B f θ 200)
      (trialProfilePolynomial 200 (fun j t x ↦ U j x t)) θ (z, H)) n =
      graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ B).residualCoeff p f U n) := by
  exact trialTaylorCoeff_graphTrialActualResidual_eq_residualCoeff p δ B f U θ z hn
    (fun j hj ↦ ((hf j hj).of_le (by decide)).contDiffAt) hB
    ((reflected_polynomial_branch δ B f θ z hf hs hm).2 n hn)
    (fun j hj x ↦ ((hU j hj).comp (contDiff_const.prodMk contDiff_id)).of_le (by decide))
    (fun j hj ↦ ((hU j hj).comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
    (fun j hj ↦ ((contDiff_uncurry_trialAngleDerivative (n := 201) (hU j hj)).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt)

private theorem reflected_acoustic_timeShift (α b δ : ℝ) (g : Point → ℝ) (q : Point)
    (hm : ∀ᶠ r in 𝓝 q, 0 < graphTrialMassSq δ (g ∘ trialGraphTimeShift b) r) :
    graphTrialAcoustic α δ g (trialGraphTimeShift b q) =
      graphTrialAcoustic α δ (g ∘ trialGraphTimeShift b) q := by
  let e := trialGraphTimeShift b
  let C := Real.exp b ^ 2
  have hC : 0 < C := sq_pos_of_pos (Real.exp_pos b)
  have hlog : (fun r ↦ Real.log (graphTrialMassSq δ g (e r))) =ᶠ[𝓝 q]
      fun r ↦ Real.log (graphTrialMassSq δ (g ∘ e) r) + Real.log C := by
    filter_upwards [hm] with r hr
    rw [graphTrialMassSq_timeShift, Real.log_mul hC.ne' hr.ne', add_comm]
  have hphase : graphTrialPhasePair δ (g ∘ e) (fun r ↦ Real.log (graphTrialMassSq δ g (e r))) q =
      graphTrialPhasePair δ (g ∘ e) (fun r ↦ Real.log (graphTrialMassSq δ (g ∘ e) r)) q := by
    unfold graphTrialPhasePair
    exact congrArg graphWaveTrace (funext fun d ↦ by
      unfold acousticFieldDeriv
      rw [hlog.fderiv_eq, fderiv_add_const])
  unfold graphTrialAcoustic
  rw [graphTrialMassSq_timeShift, trialWave_timeShift, trialPhasePair_timeShift]
  change (C * graphTrialWave δ (g ∘ e) (fun r ↦ r.1.1 + b) q +
    α * (C * graphTrialPhasePair δ (g ∘ e) (fun r ↦ Real.log (graphTrialMassSq δ g (e r))) q)) /
      (C * graphTrialMassSq δ (g ∘ e) q) + _ = _
  rw [trialWave_add_const, hphase, ← mul_assoc, mul_comm α C, mul_assoc, ← mul_add,
    mul_div_mul_left _ _ hC.ne']


private theorem reflected_graph_germ (α δ : ℝ) {q : Point} {g g' : Point → ℝ}
    (h : g =ᶠ[𝓝 q] g') :
    graphTrialSlope δ g =ᶠ[𝓝 q] graphTrialSlope δ g' ∧
    graphTrialMassSq δ g =ᶠ[𝓝 q] graphTrialMassSq δ g' ∧
    graphTrialAcoustic α δ g =ᶠ[𝓝 q] graphTrialAcoustic α δ g' := by
  have hvec : ∀ᶠ r in 𝓝 q, ∀ d, graphTrialVector δ g d r = graphTrialVector δ g' d r := by
    filter_upwards [h, h.fderiv (𝕜 := ℝ)] with r he hd
    intro d
    simp only [graphTrialVector, acousticFieldDeriv, he, hd]
  have hS : graphTrialSlope δ g =ᶠ[𝓝 q] graphTrialSlope δ g' := (h.fderiv (𝕜 := ℝ)).mono fun r hr ↦ by
    simp only [graphTrialSlope, acousticFieldDeriv, hr]
  have hM : graphTrialMassSq δ g =ᶠ[𝓝 q] graphTrialMassSq δ g' :=
    hvec.mono fun r hr ↦ by simp only [graphTrialMassSq, hr]
  have hfield {u v : Point → ℝ} (hu : u =ᶠ[𝓝 q] v) (d : ST) :
      acousticFieldDeriv (graphTrialVector δ g d) u =ᶠ[𝓝 q]
        acousticFieldDeriv (graphTrialVector δ g' d) v := by
    filter_upwards [hvec, hu.fderiv (𝕜 := ℝ)] with r hr hd
    simp only [acousticFieldDeriv, hr, hd]
  have htrace {F G : ST → Point → ℝ} (he : ∀ d, F d =ᶠ[𝓝 q] G d) :
      (fun r ↦ graphWaveTrace (fun d ↦ F d r)) =ᶠ[𝓝 q]
        (fun r ↦ graphWaveTrace (fun d ↦ G d r)) := by
    have hn : ∀ᶠ r in 𝓝 q, ∀ j : Fin 3,
        F (0, EuclideanSpace.basisFun (Fin 3) ℝ j) r =
          G (0, EuclideanSpace.basisFun (Fin 3) ℝ j) r :=
      eventually_all.mpr fun j ↦ he _
    filter_upwards [he (1, 0), hn] with r ht hn
    simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, ht, hn]
  have hW : graphTrialWave δ g (fun r ↦ r.1.1) =ᶠ[𝓝 q]
      graphTrialWave δ g' (fun r ↦ r.1.1) :=
    htrace fun d ↦ hfield (hfield EventuallyEq.rfl d) d
  have hP : graphTrialPhasePair δ g (fun r ↦ Real.log (graphTrialMassSq δ g r)) =ᶠ[𝓝 q]
      graphTrialPhasePair δ g' (fun r ↦ Real.log (graphTrialMassSq δ g' r)) :=
    htrace fun d ↦ by
      filter_upwards [hvec, hfield (hM.mono fun _ hr ↦ congrArg Real.log hr) d] with r hr hd
      rw [hr, hd]
  refine ⟨hS, hM, ?_⟩
  filter_upwards [hW, hP, hM] with r hw hp hm
  simp only [graphTrialAcoustic, hw, hp, hm]

private theorem frozen_branch_of_timeShift_germ
    (α b δ : ℝ) (q : Point) {g g₀ : Point → ℝ}
    (he : g ∘ trialGraphTimeShift b =ᶠ[𝓝 q] g₀)
    (hreg : ContDiffAt ℝ 2 g₀ q)
    (hs : 0 < graphTrialSlope δ g₀ q) (hm : 0 < graphTrialMassSq δ g₀ q)
    (ha : graphTrialAcoustic α δ g₀ q = 0) :
    0 < graphTrialSlope δ g (trialGraphTimeShift b q) ∧
      0 < graphTrialMassSq δ g (trialGraphTimeShift b q) ∧
      graphTrialAcoustic α δ g (trialGraphTimeShift b q) = 0 := by
  obtain ⟨hsG, hmG, haG⟩ := reflected_graph_germ α δ he
  have hRawMass : ContinuousAt (graphTrialMassSq δ g₀) q :=
    (contDiffAt_graphTrialMassSq_finite (n := 0)
      (contDiffAt_graphTrialVector_finite (hreg.of_le (by decide)) hs.ne')).continuousAt
  have hShiftMass : ∀ᶠ r in 𝓝 q, 0 < graphTrialMassSq δ (g ∘ trialGraphTimeShift b) r := by
    filter_upwards [hmG, hRawMass (Ioi_mem_nhds hm)] with r he hr
    rw [he]
    exact hr
  refine ⟨?_, ?_, ?_⟩
  · rw [← graphTrialSlope_timeShift, hsG.eq_of_nhds]
    exact hs
  · rw [graphTrialMassSq_timeShift, hmG.eq_of_nhds]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) hm
  · rw [reflected_acoustic_timeShift α b δ g q hShiftMass, haG.eq_of_nhds]
    exact ha

private theorem trialTaylorCoeff_residual_eq_of_timeShift_germs
    (p : ℕ) (b δ θ : ℝ) (z : ST) {g g₀ : Point → ℝ} {v v₀ : ℝ → Point → ℝ}
    (hg : g ∘ trialGraphTimeShift b =ᶠ[𝓝 (z, (0 : ℝ))] g₀)
    (hv : (fun r t ↦ v t (trialGraphTimeShift b r)) =ᶠ[𝓝 (z, (0 : ℝ))]
      (fun r t ↦ v₀ t r))
    (hM : ∀ᶠ r in 𝓝 (z, (0 : ℝ)), 0 < graphTrialMassSq δ g₀ r) (n : ℕ) :
    trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g v θ (z + (b, 0), H)) n =
      trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g₀ v₀ θ (z, H)) n := by
  have hMass : ∀ᶠ r in 𝓝 (z, (0 : ℝ)), 0 < graphTrialMassSq δ (g ∘ trialGraphTimeShift b) r := by
    filter_upwards [(reflected_graph_germ (2 / ((p : ℝ) - 1)) δ hg).2.1, hM] with r he hr
    rw [he]
    exact hr
  have hMap : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨s, hsM, hs, hz⟩ := _root_.mem_nhds_iff.mp hMass
  apply trialTaylorCoeff_congr _ n
  filter_upwards [hMap.eventually (hs.mem_nhds hz),
    hMap.eventually (graphTrialResidual_eventuallyEq_of_germ p δ θ hg hv)] with H hH hEq
  have he : trialGraphTimeShift b (z, H) = (z + (b, 0), H) := by
    simp only [trialGraphTimeShift, Prod.mk_add_mk, add_zero]
  rw [← he]
  exact (graphTrialResidual_timeShift p b δ g v θ (z, H)
    (Filter.mem_of_superset (hs.mem_nhds hH) hsM)).trans hEq

private theorem normalized_residual_coeff_congr
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) {f f' U U' : ℕ → Profile}
    (hf : ∀ j, 0 < j → j ≤ 199 → f j = f' j)
    (hU : ∀ j ≤ 200, U j = U' j)
    (h₀ : U 0 = fun _ ↦ P) (h₁ : U 1 = 0) (hP : Differentiable ℝ P)
    (n : ℕ) (hn : n ≤ 200) :
    (graphTrialActualFormalData p δ B).residualCoeff p f U n =
      (graphTrialActualFormalData p δ B).residualCoeff p f' U' n := by
  let T := graphTrialActualFormalData p δ B
  change T.residualCoeff p f U n = T.residualCoeff p f' U' n
  have hD (k : ℕ) (b : Fin k → Profile) : T.drift k 0 b (T.angle (U 0)) = 0 := by
    rw [h₀]
    exact graphTrialActualFormalData_drift_angle_const p δ B k b hP
  have hD' (k : ℕ) (b : Fin k → Profile) : T.drift k 0 b (T.angle (U' 0)) = 0 := by
    rw [← hU 0 (by decide)]
    exact hD k b
  rcases n with _ | n
  · rw [T.residualCoeff_zero_degree, T.residualCoeff_zero_degree, hU 0 hn]
  rcases n with _ | n
  · rw [T.residualCoeff_one_of_one_eq_zero p f U h₁ (hD _ _),
      T.residualCoeff_one_of_one_eq_zero p f' U' ((hU 1 hn).symm.trans h₁) (hD' _ _)]
  rw [T.residualCoeff_eq_linear_add_lower p f U (by omega) hD,
    T.residualCoeff_eq_linear_add_lower p f' U' (by omega) hD',
    T.lowerResidualCoeff_congr p (fun j hj ↦ hU j (by omega))
      (fun j hj hj' ↦ hf j hj (by omega)),
    hU 0 (by decide), hU _ hn, hf _ (by omega) (by omega)]


section Reflected

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem graphTrialBall_original_taylor_cancellation
    (p : ℕ) (δ : ℝ) (rate : E)
    {R : ℝ} (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (wave : ℕ → (E × ℝ) × Space → ℝ) (P : ℝ → ℝ)
    (hb : ContDiff ℝ 203 base)
    (hc : ∀ j ∈ Finset.Icc 2 199, ContDiff ℝ 203 (corr j))
    (hV : ∀ j ∈ Finset.Icc 2 200, ContDiff ℝ 202 (wave j))
    (hP : ContDiff ℝ 202 P)
    (hf₁ : corr 1 = 0) (hV₀ : wave 0 = fun x ↦ P x.1.2) (hV₁ : wave 1 = 0)
    (hbranch : ∀ (η : E) y, y ∈ closedBall (0 : Space) R →
      let B := fun q : Point ↦ base (q.1.1 • rate + η, q.1.2)
      0 < graphTrialSlope δ B ((0, y), 0) ∧ 0 < graphTrialMassSq δ B ((0, y), 0) ∧
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ B ((0, y), 0) = 0)
    (hrec : ∀ (η : E) y, y ∈ closedBall (0 : Space) R → ∀ θ n, n ≤ 200 →
      let B := fun z : ST ↦ base (z.1 • rate + η, z.2)
      let f := fun j (z : ST) (_ : ℝ) ↦ corr j (z.1 • rate + η, z.2)
      let U := fun j (z : ST) t ↦ wave j ((z.1 • rate + η, t), z.2)
      (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ B).residualCoeff p f U n (0, y) θ = 0)
    (ξ : E) (a θ : ℝ) (y : Space) (hy : y ∈ closedBall (0 : Space) R) :
    let L := graphTrialBallGraphChart (ContinuousLinearEquiv.refl ℝ (E × Space))
    let Q := graphTrialBallWaveChart (ContinuousLinearEquiv.refl ℝ ((E × ℝ) × Space))
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialSlowProfileChart rate Q
    let cg := L (ξ, (a, 0))
    let cv := Q ((ξ, 0), (a, 0))
    let B := graphTrialCenteredBase Lg cg base
    let f := graphTrialCenteredGraphCoeffs Lg cg corr
    let U := graphTrialCenteredWaveCoeffs Lv cv P wave
    ∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ
      (graphTrialPhasePolynomial B f θ 200)
      (trialProfilePolynomial 200 (fun j t x ↦ U j x t)) θ ((0, y), H)) n = 0 := by
  let eG₀ := ContinuousLinearEquiv.refl ℝ (E × Space)
  let eW₀ := ContinuousLinearEquiv.refl ℝ ((E × ℝ) × Space)
  let L₀ := graphTrialBallGraphChart eG₀
  let Q₀ := graphTrialBallWaveChart eW₀
  let Lg₀ := L₀.comp (graphTrialSlowArgument rate)
  let Lv₀ := graphTrialSlowProfileChart rate Q₀
  let cg₀ := L₀ (ξ, (a, 0))
  let cv₀ := Q₀ ((ξ, 0), (a, 0))
  let B₀ := graphTrialCenteredBase Lg₀ cg₀ base
  let f₀ := graphTrialCenteredGraphCoeffs Lg₀ cg₀ corr
  let U₀ := graphTrialCenteredWaveCoeffs Lv₀ cv₀ P wave
  let F j (x : ST) (_ : ℝ) := corr j (x.1 • rate + ξ, x.2)
  let A j (x : ST) t := wave j ((x.1 • rate + ξ, t), x.2)
  let z₀ : ST := (0, y)
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have hchartG (x : ST) : Lg₀ x + cg₀ = (x.1 • rate + ξ, x.2) :=
    graphTrialBallGraphChart_translate eG₀ rate ξ a x
  have hchartW (t : ℝ) (x : ST) : Lv₀ (t, x) + cv₀ = ((x.1 • rate + ξ, t), x.2) :=
    graphTrialBallWaveChart_translate eW₀ rate ξ a t x
  have hB₀ (x : ST) : B₀ x = base (x.1 • rate + ξ, x.2) :=
    congrArg base (hchartG x)
  have hB₀eq : (fun q : Point ↦ B₀ q.1) = fun q ↦ base (q.1.1 • rate + ξ, q.1.2) :=
    funext fun q ↦ hB₀ q.1
  have hA₀ : A 0 = fun _ ↦ P := by
    funext x t
    simp only [A, hV₀]
  have hA₁ : A 1 = 0 := by
    funext x t
    simp only [A, hV₁, Pi.zero_apply]
  have hF (j : ℕ) (hj : 0 < j) (hj' : j ≤ 199) : F j = f₀ j := by
    funext x t
    by_cases h : j ∈ Finset.Icc 2 199
    · simp only [F, f₀, graphTrialCenteredGraphCoeffs, ite_eq_left h, hchartG]
    · have h₁ : j = 1 := by
        have h₂ : ¬ 2 ≤ j := fun h₂ ↦ h (Finset.mem_Icc.mpr ⟨h₂, hj'⟩)
        omega
      have hnot : 1 ∉ Finset.Icc 2 199 := by decide
      simp only [F, f₀, graphTrialCenteredGraphCoeffs, h₁, hf₁, Pi.zero_apply, ite_eq_right hnot]
  have hA (j : ℕ) (hj : j ≤ 200) : A j = U₀ j := by
    funext x t
    by_cases h : j ∈ Finset.Icc 2 200
    · have hn : j ≠ 0 := by have := (Finset.mem_Icc.mp h).1; omega
      simp only [A, U₀, graphTrialCenteredWaveCoeffs, ite_eq_right hn, ite_eq_left h, hchartW]
    · rcases j with _ | j
      · simp only [hA₀, U₀, graphTrialCenteredWaveCoeffs, ↓reduceIte]
      · have h₁ : j + 1 = 1 := by
          have h₂ : ¬ 2 ≤ j + 1 := fun h₂ ↦ h (Finset.mem_Icc.mpr ⟨h₂, hj⟩)
          omega
        rw [h₁, hA₁]
        exact congrFun (congrFun (graphTrialCenteredWaveCoeffs_one Lv₀ cv₀ P wave).symm x) t
  have hRegA (j : ℕ) (hj : j ≤ 200) : ContDiff ℝ 202 (uncurry (A j)) := by
    rw [hA j hj]
    exact contDiff_graphTrialCenteredWave Lv₀ cv₀ j hP hV
  have hRegF j (_ : j ≤ 200) : ContDiff ℝ 203 (graphTrialPhaseCoefficients B₀ f₀ θ j) :=
    contDiff_reflected_graph_coefficient Lg₀ cg₀ θ j hb hc
  have hraw := hbranch ξ y hy
  rw [← hB₀eq] at hraw
  intro L Q Lg Lv cg cv B f U n hn
  have hRec := hrec ξ y hy θ n hn
  change (graphTrialAlphaFormalData α δ (fun x : ST ↦ base (x.1 • rate + ξ, x.2))).residualCoeff
    p F A n z₀ θ = 0 at hRec
  rw [← funext hB₀] at hRec
  have hbridge := graphTrialPhaseEval_residualCoeff_eq p δ B₀ F A n z₀ θ
    (fun j hj ↦ (((hRegA j (by omega)).comp (contDiff_id.prodMk
      (contDiff_const (c := θ)))).of_le (by decide)).contDiffAt)
  change _ = graphTrialPhaseEval z₀ θ ((graphTrialActualFormalData p δ B₀).residualCoeff p F A n)
    at hbridge
  rw [reflected_residual_realization p δ B₀ f₀ U₀ θ z₀ hRegF
    (fun j _ ↦ contDiff_graphTrialCenteredWave Lv₀ cv₀ j hP hV)
    hraw.1 hraw.2.1 hraw.2.2 n hn,
    ← normalized_residual_coeff_congr p δ B₀ hF hA hA₀ hA₁ (hP.differentiable (by decide)) n hn,
    ← hbridge]
  exact hRec

/-- The normalized recursion witnesses give all Taylor cancellations for the
reflected polynomials at every point of the open ball. The same coefficients
satisfy the evaluated correction equations and the frozen acoustic equation. -/
theorem graphTrialBall_reflected_cancellation
    (p : ℕ) (δ : ℝ) (rate : E)
    (eG : G ≃L[ℝ] (E × Space)) (eW : W ≃L[ℝ] ((E × ℝ) × Space))
    {R : ℝ} (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (wave : ℕ → (E × ℝ) × Space → ℝ) (P : ℝ → ℝ)
    (hb : ContDiff ℝ 203 base)
    (hc : ∀ j ∈ Finset.Icc 2 199, ContDiff ℝ 203 (corr j))
    (hV : ∀ j ∈ Finset.Icc 2 200, ContDiff ℝ 202 (wave j))
    (hP : ContDiff ℝ 202 P)
    (hf₁ : corr 1 = 0) (hV₀ : wave 0 = fun x ↦ P x.1.2) (hV₁ : wave 1 = 0)
    (hbranch : ∀ (η : E) y, y ∈ closedBall (0 : Space) R →
      let B := fun q : Point ↦ base (q.1.1 • rate + η, q.1.2)
      0 < graphTrialSlope δ B ((0, y), 0) ∧ 0 < graphTrialMassSq δ B ((0, y), 0) ∧
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ B ((0, y), 0) = 0)
    (hrec : ∀ (η : E) y, y ∈ closedBall (0 : Space) R → ∀ θ n, n ≤ 200 →
      let B := fun z : ST ↦ base (z.1 • rate + η, z.2)
      let f := fun j (z : ST) (_ : ℝ) ↦ corr j (z.1 • rate + η, z.2)
      let U := fun j (z : ST) t ↦ wave j ((z.1 • rate + η, t), z.2)
      (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ B).residualCoeff p f U n (0, y) θ = 0)
    (b : G → ℝ) (c : ℕ → G → ℝ) (V : ℕ → W → ℝ)
    (hbC : ContDiff ℝ 203 b)
    (hcC : ∀ j ∈ Finset.Icc 2 199, ContDiff ℝ 203 (c j))
    (hVC : ∀ j ∈ Finset.Icc 2 200, ContDiff ℝ 202 (V j))
    (hbe : EqOn (b ∘ eG.symm) base (trialBallDomain E R))
    (hce : ∀ j ∈ Finset.Icc 2 199, EqOn (c j ∘ eG.symm) (corr j) (trialBallDomain E R))
    (hVe : ∀ j ∈ Finset.Icc 2 200, EqOn (V j ∘ eW.symm) (wave j) (trialBallDomain (E × ℝ) R))
    (η : E) (a θ : ℝ) (z : ST) (hz : z.2 ∈ ball (0 : Space) R) :
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialSlowProfileChart rate Q
    let cg := L (η, (a, 0))
    let cv := Q ((η, 0), (a, 0))
    let B := graphTrialCenteredBase Lg cg b
    let f := graphTrialCenteredGraphCoeffs Lg cg c
    let U := graphTrialCenteredWaveCoeffs Lv cv P V
    let T := graphTrialActualFormalData p δ B
    let g := trialGraphCoefficientOrbit Lg cg
      (trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient b c))
    let v := trialProfileCoefficientOrbit Lv cv (fun H x ↦
      (P ∘ graphTrialBallFastAngle eW) x + trialUnsmoothedSum (Finset.Icc 2 200) id V H x)
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 ∧
    (∀ n ≤ 200, trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g v θ (z, H)) n = 0) ∧
    ∀ n, 2 ≤ n → n ≤ 200 →
      graphTrialPhaseEval z θ (T.angleLinearization p (U 0) (U n) +
        (T.angle (U 0) * T.shiftedAcoustic (n - 1) (f (n - 1)) +
          T.lowerResidualCoeff p f U n)) = 0 := by
  intro L Q Lg Lv cg cv B f U T g v
  let eG₀ := ContinuousLinearEquiv.refl ℝ (E × Space)
  let eW₀ := ContinuousLinearEquiv.refl ℝ ((E × ℝ) × Space)
  let L₀ := graphTrialBallGraphChart eG₀
  let Q₀ := graphTrialBallWaveChart eW₀
  let Lg₀ := L₀.comp (graphTrialSlowArgument rate)
  let Lv₀ := graphTrialSlowProfileChart rate Q₀
  let ξ := η + z.1 • rate
  let cg₀ := L₀ (ξ, (a, 0))
  let cv₀ := Q₀ ((ξ, 0), (a, 0))
  let B₀ := graphTrialCenteredBase Lg₀ cg₀ base
  let f₀ := graphTrialCenteredGraphCoeffs Lg₀ cg₀ corr
  let U₀ := graphTrialCenteredWaveCoeffs Lv₀ cv₀ P wave
  let z₀ : ST := (0, z.2)
  let e := trialGraphTimeShift z.1
  let g₀ := graphTrialPhasePolynomial B₀ f₀ θ 200
  let v₀ := trialProfilePolynomial 200 (fun j t x ↦ U₀ j x t)
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have hchartG (x : ST) : Lg₀ x + cg₀ = (x.1 • rate + ξ, x.2) :=
    graphTrialBallGraphChart_translate eG₀ rate ξ a x
  have hB₀ (x : ST) : B₀ x = base (x.1 • rate + ξ, x.2) :=
    congrArg base (hchartG x)
  have hB₀eq : (fun q : Point ↦ B₀ q.1) = fun q ↦ base (q.1.1 • rate + ξ, q.1.2) :=
    funext fun q ↦ hB₀ q.1
  have hRegF j (_ : j ≤ 200) : ContDiff ℝ 203 (graphTrialPhaseCoefficients B₀ f₀ θ j) :=
    contDiff_reflected_graph_coefficient Lg₀ cg₀ θ j hb hc
  have hraw := hbranch ξ z.2 (ball_subset_closedBall hz)
  rw [← hB₀eq] at hraw
  have hrawTaylor (n : ℕ) (hn : n ≤ 200) :
      trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g₀ v₀ θ (z₀, H)) n = 0 :=
    graphTrialBall_original_taylor_cancellation p δ rate base corr wave P hb hc hV hP
      hf₁ hV₀ hV₁ hbranch hrec ξ a θ z.2 (ball_subset_closedBall hz) n hn
  have hePos (r : Point) : e r = ((r.1.1 + z.1, r.1.2), r.2) := by
    rcases r with ⟨⟨t, x⟩, H⟩
    simp only [e, trialGraphTimeShift, Prod.mk_add_mk, add_zero]
  have hξ (r : Point) : (r.1.1 + z.1) • rate + η = r.1.1 • rate + ξ := by
    change (r.1.1 + z.1) • rate + η = r.1.1 • rate + (η + z.1 • rate)
    rw [add_smul, add_assoc, add_comm (z.1 • rate) η]
  have hsp : ∀ᶠ r : Point in 𝓝 (z₀, (0 : ℝ)), r.1.2 ∈ ball (0 : Space) R :=
    continuous_fst.snd.continuousAt.eventually (isOpen_ball.mem_nhds hz)
  have hgEq : graphTrialPhasePolynomial B f θ 200 = g :=
    graphTrialPhasePolynomial_centered_eq Lg cg b c θ
  have hvEq : trialProfilePolynomial 200 (fun j t x ↦ U j x t) = v :=
    trialProfilePolynomial_centered_eq Lv cv _ P V fun t x ↦ by
      rw [Function.comp_apply, graphTrialBallWaveChart_translate eW rate η a,
        show graphTrialBallFastAngle eW (eW.symm ((x.1 • rate + η, t), x.2)) = t from
          congrArg (fun r : (E × ℝ) × Space ↦ r.1.2) (eW.apply_symm_apply _)]
  have hg₀Eq : g₀ = trialGraphCoefficientOrbit Lg₀ cg₀
      (trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)) :=
    graphTrialPhasePolynomial_centered_eq Lg₀ cg₀ base corr θ
  have hv₀Eq : v₀ = trialProfileCoefficientOrbit Lv₀ cv₀ (fun H x ↦
      (P ∘ graphTrialBallFastAngle eW₀) x + trialUnsmoothedSum (Finset.Icc 2 200) id wave H x) :=
    trialProfilePolynomial_centered_eq Lv₀ cv₀ _ P wave fun t x ↦ by
      rw [Function.comp_apply, graphTrialBallWaveChart_translate eW₀ rate ξ a]
      rfl
  have hgerm : g ∘ e =ᶠ[𝓝 (z₀, (0 : ℝ))] g₀ := by
    filter_upwards [hsp] with r hr
    have he := (graphTrialBall_centered_unsmoothed_eq eG eW rate η a θ r.2 R
      (z := (r.1.1 + z.1, r.1.2)) (ball_subset_closedBall hr) P hbe hce hVe).1
    have he₀ := (graphTrialBall_centered_unsmoothed_eq eG₀ eW₀ rate ξ a θ r.2 R
      (z := r.1) (ball_subset_closedBall hr) (b := base) (c := corr) (V := wave)
      P (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).1
    change g (e r) = g₀ r
    rw [hePos, hg₀Eq]
    refine he.trans (?_ : _ = _)
    exact (congrArg (fun a' ↦ trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id
      (trialGraphCoefficient base corr) r.2 (a', r.1.2)) (hξ r)).trans he₀.symm
  have hvgerm : (fun r t ↦ v t (e r)) =ᶠ[𝓝 (z₀, (0 : ℝ))] (fun r t ↦ v₀ t r) := by
    filter_upwards [hsp] with r hr
    funext t
    have he := (graphTrialBall_centered_unsmoothed_eq eG eW rate η a t r.2 R
      (z := (r.1.1 + z.1, r.1.2)) (ball_subset_closedBall hr) P hbe hce hVe).2
    have he₀ := (graphTrialBall_centered_unsmoothed_eq eG₀ eW₀ rate ξ a t r.2 R
      (z := r.1) (ball_subset_closedBall hr) (b := base) (c := corr) (V := wave)
      P (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).2
    change v t (e r) = v₀ t r
    rw [hePos, hv₀Eq]
    refine he.trans (?_ : _ = _)
    exact (congrArg (fun a' ↦ P t + trialUnsmoothedSum (Finset.Icc 2 200) id wave r.2
      ((a', t), r.1.2)) (hξ r)).trans he₀.symm
  have hcenter : z₀ + (z.1, 0) = z := by
    rcases z with ⟨t, x⟩
    simp only [z₀, Prod.mk_add_mk, zero_add, add_zero]
  have hTaylor (n : ℕ) (hn : n ≤ 200) :
      trialTaylorCoeff (fun H ↦ graphTrialResidual p δ g v θ (z, H)) n = 0 := by
    have hEq := trialTaylorCoeff_residual_eq_of_timeShift_germs p z.1 δ θ z₀ hgerm hvgerm
      (reflected_polynomial_branch δ B₀ f₀ θ z₀ hRegF hraw.1 hraw.2.1).1 n
    rw [hcenter] at hEq
    exact hEq.trans (hrawTaylor n hn)
  let bFrozen : Point → ℝ := fun q ↦ B q.1
  let rawFrozen : Point → ℝ := fun q ↦ B₀ q.1
  have hFrozenGerm : bFrozen ∘ e =ᶠ[𝓝 (z₀, (0 : ℝ))] rawFrozen := by
    filter_upwards [hsp] with r hr
    change b (Lg (e r).1 + cg) = B₀ r.1
    rw [hePos, graphTrialBallGraphChart_translate eG rate η a, hB₀, ← hξ]
    exact hbe ⟨mem_univ _, ball_subset_closedBall hr⟩
  have hRawReg : ContDiff ℝ 203 rawFrozen :=
    (hb.comp (Lg₀.contDiff.add contDiff_const)).comp contDiff_fst
  have he₀ : e (z₀, 0) = (z, 0) := by
    rw [hePos]
    rcases z with ⟨t, x⟩
    simp only [z₀, zero_add]
  have hFrozenData := frozen_branch_of_timeShift_germ α z.1 δ (z₀, 0) hFrozenGerm
    (hRawReg.contDiffAt.of_le (by decide)) hraw.1 hraw.2.1 hraw.2.2
  change 0 < graphTrialSlope δ bFrozen (e (z₀, 0)) ∧
    0 < graphTrialMassSq δ bFrozen (e (z₀, 0)) ∧
    graphTrialAcoustic α δ bFrozen (e (z₀, 0)) = 0 at hFrozenData
  rw [he₀] at hFrozenData
  obtain ⟨hSlope, hMass₀, hFrozen⟩ := hFrozenData
  refine ⟨hFrozen, hTaylor, fun n hn hn' ↦ ?_⟩
  have hformal := reflected_residual_realization p δ B f U θ z
    (fun j _ ↦ contDiff_reflected_graph_coefficient Lg cg θ j hbC hcC)
    (fun j _ ↦ contDiff_graphTrialCenteredWave Lv cv j hP hVC)
    hSlope hMass₀ hFrozen n hn'
  rw [hgEq, hvEq, hTaylor n hn'] at hformal
  have hU₀ : U 0 = fun _ ↦ P := by
    funext x t
    rfl
  have hDrift (k : ℕ) (d : Fin k → Profile) : T.drift k 0 d (T.angle (U 0)) = 0 := by
    rw [hU₀]
    exact graphTrialActualFormalData_drift_angle_const p δ B k d (hP.differentiable (by decide))
  rw [T.residualCoeff_eq_linear_add_lower p f U hn hDrift, add_assoc] at hformal
  exact hformal.symm

end Reflected


section Cylinder

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Reflection at the recursion radius gives the source constructor's exact
frozen and evaluated correction equations on a bounded open cylinder.
Its spatial radius lies strictly between the trial and recursion radii. -/
theorem exists_graphTrialBall_reflected_cancellation_cylinder
    (p : ℕ) (δ : ℝ) (rate : E)
    (eG : G ≃L[ℝ] (E × Space)) (eW : W ≃L[ℝ] ((E × ℝ) × Space))
    {r R b : ℝ} (hr : 0 < r) (hrR : r < R)
    (base : E × Space → ℝ) (corr : ℕ → E × Space → ℝ)
    (wave : ℕ → (E × ℝ) × Space → ℝ) (P : ℝ → ℝ)
    (hbC : ContDiff ℝ (2060 : ℕ) base)
    (hbB : ∃ B ≥ 0, ∀ k ≤ 2060, ∀ x ∈ trialBallDomain E R,
      ‖iteratedFDerivWithin ℝ k base (trialBallDomain E R) x‖ ≤ B)
    (hfC : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (trialPhaseBallOrder i) (corr i))
    (hfB : ∀ i ∈ Finset.Icc 2 199, ∃ B ≥ 0, ∀ k ≤ trialPhaseBallOrder i,
      ∀ x ∈ trialBallDomain E R, ‖iteratedFDerivWithin ℝ k (corr i) (trialBallDomain E R) x‖ ≤ B)
    (hvC : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (trialWaveBallOrder i) (wave i))
    (hvB : ∀ i ∈ Finset.Icc 2 200, ∃ B ≥ 0, ∀ k ≤ trialWaveBallOrder i,
      ∀ x ∈ trialBallDomain (E × ℝ) R,
        ‖iteratedFDerivWithin ℝ k (wave i) (trialBallDomain (E × ℝ) R) x‖ ≤ B)
    (hP : ContDiff ℝ 202 P)
    (hf₁ : corr 1 = 0) (hV₀ : wave 0 = fun x ↦ P x.1.2) (hV₁ : wave 1 = 0)
    (hbranch : ∀ (η : E) y, y ∈ closedBall (0 : Space) R →
      let B := fun q : Point ↦ base (q.1.1 • rate + η, q.1.2)
      0 < graphTrialSlope δ B ((0, y), 0) ∧ 0 < graphTrialMassSq δ B ((0, y), 0) ∧
        graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ B ((0, y), 0) = 0)
    (hrec : ∀ (η : E) y, y ∈ closedBall (0 : Space) R → ∀ θ n, n ≤ 200 →
      let B := fun z : ST ↦ base (z.1 • rate + η, z.2)
      let f := fun j (z : ST) (_ : ℝ) ↦ corr j (z.1 • rate + η, z.2)
      let U := fun j (z : ST) t ↦ wave j ((z.1 • rate + η, t), z.2)
      (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ B).residualCoeff p f U n (0, y) θ = 0) :
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let Uext := fun i ↦ trialBallCoefficientExtension eW (trialWaveBallOrder i) R (wave i)
    let L := graphTrialBallGraphChart eG
    let Q := graphTrialBallWaveChart eW
    let Lg := L.comp (graphTrialSlowArgument rate)
    let Lv := graphTrialCenteredProfileArgument rate Q
    ∃ ρ, r < ρ ∧ ρ < R ∧
      let s : Set ST := Ioo (-1 : ℝ) 1 ×ˢ ball (0 : Space) ρ
      IsOpen s ∧
      (∃ M ≥ 0, ∀ z ∈ s, ∀ H ∈ Set.Icc 0 b, ‖(z, H)‖ ≤ M) ∧
      (∀ x ∈ ball (0 : Space) r, (0, x) ∈ s) ∧
      ∀ (η : E) (a θ : ℝ) z, z ∈ s →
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
              T.lowerResidualCoeff p f U n)) = 0 := by
  intro Bext Fext Uext L Q Lg Lv
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  refine ⟨ρ, hrρ, hρR, isOpen_Ioo.prod isOpen_ball, ?_, ?_, ?_⟩
  · refine ⟨max (max 1 ρ) b, (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
    intro z hz H hH
    have hz₁ : ‖z.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨hz.1.1.le, hz.1.2.le⟩
    have hz₂ : ‖z.2‖ ≤ ρ := (mem_ball_zero_iff.mp hz.2).le
    have hH' : ‖H‖ ≤ b := by
      rw [Real.norm_of_nonneg hH.1]
      exact hH.2
    exact norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨hz₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
        hz₂.trans ((le_max_right _ _).trans (le_max_left _ _))⟩, hH'.trans (le_max_right _ _)⟩
  · exact fun x hx ↦ ⟨⟨by norm_num, zero_lt_one⟩, ball_subset_ball hrρ.le hx⟩
  · intro η a θ z hz
    obtain ⟨D, hD, hDb⟩ := hbB
    have hBext := trialBallCoefficientExtension_jets eG (hr.trans hrR) hD hbC.contDiffOn hDb
      (periods := ∅) (fun _ h ↦ False.elim h)
    have hFext (j : ℕ) (hj : j ∈ Finset.Icc 2 199) :
        ContDiff ℝ (trialPhaseBallOrder j) (Fext j) ∧
          EqOn (Fext j ∘ eG.symm) (corr j) (trialBallDomain E R) := by
      obtain ⟨D, hD, hDb⟩ := hfB j hj
      have h := trialBallCoefficientExtension_jets eG (hr.trans hrR) hD (hfC j hj).contDiffOn hDb
        (periods := ∅) (fun _ h ↦ False.elim h)
      exact ⟨h.1, h.2.2.1⟩
    have hUext (j : ℕ) (hj : j ∈ Finset.Icc 2 200) :
        ContDiff ℝ (trialWaveBallOrder j) (Uext j) ∧
          EqOn (Uext j ∘ eW.symm) (wave j) (trialBallDomain (E × ℝ) R) := by
      obtain ⟨D, hD, hDb⟩ := hvB j hj
      have h := trialBallCoefficientExtension_jets eW (hr.trans hrR) hD (hvC j hj).contDiffOn hDb
        (periods := ∅) (fun _ h ↦ False.elim h)
      exact ⟨h.1, h.2.2.1⟩
    have hfOrd (j : ℕ) (hj : j ∈ Finset.Icc 2 199) : 203 ≤ trialPhaseBallOrder j :=
      (by decide : 203 ≤ 2000).trans
        (trial_ball_order_budget ((Finset.mem_Icc.mp hj).2.trans (by decide))).2.1
    have hvOrd (j : ℕ) (hj : j ∈ Finset.Icc 2 200) : 202 ≤ trialWaveBallOrder j :=
      (by decide : 202 ≤ 2060).trans (trial_ball_order_budget (Finset.mem_Icc.mp hj).2).1
    exact graphTrialBall_reflected_cancellation p δ rate eG eW base corr wave P
      (hbC.of_le (by decide)) (fun j hj ↦ (hfC j hj).of_le (Nat.cast_le.mpr (hfOrd j hj)))
      (fun j hj ↦ (hvC j hj).of_le (Nat.cast_le.mpr (hvOrd j hj))) hP
      hf₁ hV₀ hV₁ hbranch hrec Bext Fext Uext
      (hBext.1.of_le (by decide))
      (fun j hj ↦ (hFext j hj).1.of_le (Nat.cast_le.mpr (hfOrd j hj)))
      (fun j hj ↦ (hUext j hj).1.of_le (Nat.cast_le.mpr (hvOrd j hj)))
      hBext.2.2.1 (fun j hj ↦ (hFext j hj).2) (fun j hj ↦ (hUext j hj).2)
      η a θ z (ball_subset_ball hρR.le hz.2)

end Cylinder

end NLW
