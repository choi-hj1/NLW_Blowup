module

public import NLW.Acoustic.GraphTrialActualSource

import all NLW.Acoustic.GraphTrialResidualDecay
import all NLW.Acoustic.GraphTrialActualPhase

/-! # Local forcing from the graph trial prefix

The recursive forcing is the Taylor coefficient of the residual of the earlier
graph and profile polynomials. This representation makes locality and covariance
under changes of the centered slow chart accessible to differential calculus.
-/

public section

open Filter Finset Metric
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "A" => ST → ℝ → ℝ

/-- The degree-`i` source from the graph through degree `i-2` and the profile
through degree `i-1`, with independent oscillator angle and scale. -/
@[expose] noncomputable def graphTrialPrefixSource (p : ℕ) (δ : ℝ)
    (B : ST → ℝ) (f U : ℕ → A) (i : ℕ) (θ : ℝ) (z : ST) : ℝ :=
  trialTaylorCoeff (fun H ↦ graphTrialResidual p δ
    (graphTrialPhasePolynomial B f θ (i - 2))
    (trialProfilePolynomial (i - 1) (fun m t x ↦ U m x t)) θ (z, H)) i

private theorem sum_prefix_eq_sum_cutoff {a : ℕ → ℝ} {M N : ℕ} (h : M ≤ N) :
    (∑ j ∈ range (N + 1), if j ≤ M then a j else 0) = ∑ j ∈ range (M + 1), a j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun hj ↦ ⟨hj.trans h, hj⟩⟩

/-- On the regular timelike branch, the actual lower residual coefficient
is the Taylor coefficient of the two strictly earlier polynomials. -/
theorem graphTrialPrefixSource_eq_lowerResidualCoeff
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (f U : ℕ → A) (θ : ℝ) (z : ST)
    {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 200)
    (hf : ∀ j ≤ i - 2, ContDiffAt ℝ 203 (graphTrialPhaseCoefficients B f θ j) z)
    (hU : ∀ j < i, ContDiff ℝ 202 (Function.uncurry (U j)))
    (hbase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ B q.1) (z, 0) = 0)
    (hs : 0 < graphTrialSlope δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0))
    (hm : 0 < graphTrialMassSq δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0)) :
    graphTrialPrefixSource p δ B f U i θ z =
      graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ B).lowerResidualCoeff p f U i) := by
  let g : ℕ → A := fun j ↦ if 0 < j ∧ j < i - 1 then f j else 0
  let V : ℕ → A := fun j ↦ if j < i then U j else 0
  have hgc (j : ℕ) (x : ST) : graphTrialPhaseCoefficients B g θ j x =
      if j ≤ i - 2 then graphTrialPhaseCoefficients B f θ j x else 0 := by
    cases j with
    | zero => simp [graphTrialPhaseCoefficients]
    | succ j =>
      have he : (0 < j + 1 ∧ j + 1 < i - 1) ↔ j + 1 ≤ i - 2 := by omega
      simp only [graphTrialPhaseCoefficients, g, he]
      split <;> rfl
  have hg : graphTrialPhasePolynomial B g θ 200 = graphTrialPhasePolynomial B f θ (i - 2) := by
    funext q
    simp only [graphTrialPhasePolynomial, hgc, mul_ite, mul_zero]
    exact sum_prefix_eq_sum_cutoff (by omega)
  have hv : trialProfilePolynomial 200 (fun j t x ↦ V j x t) =
      trialProfilePolynomial (i - 1) (fun j t x ↦ U j x t) := by
    funext t q
    have he (j : ℕ) : j < i ↔ j ≤ i - 1 := by omega
    have hterm (j : ℕ) : V j q.1 t = if j ≤ i - 1 then U j q.1 t else 0 := by
      simp only [V, he]
      split <;> rfl
    simp only [trialProfilePolynomial, hterm, mul_ite, mul_zero]
    exact sum_prefix_eq_sum_cutoff (M := i - 1) (by omega)
  have hgc' (j : ℕ) : ContDiffAt ℝ 203 (graphTrialPhaseCoefficients B g θ j) z := by
    by_cases hj : j ≤ i - 2
    · convert hf j hj using 1
      exact funext fun x ↦ by rw [hgc, ite_eq_left hj]
    · have he : graphTrialPhaseCoefficients B g θ j = 0 :=
        funext fun x ↦ by rw [hgc, ite_eq_right hj]; rfl
      rw [he]
      exact contDiffAt_const
  have hv' (j : ℕ) : ContDiff ℝ 202 (Function.uncurry (V j)) := by
    by_cases hj : j < i
    · simpa only [V, ite_eq_left hj] using hU j hj
    · rw [show V j = 0 from ite_eq_right hj]
      exact contDiff_const
  let ψ := graphTrialPhasePolynomial B g θ 200
  have hψ : ContDiffAt ℝ 203 ψ (z, 0) :=
    contDiffAt_trialPolynomial_finite 200 _ (fun j _ ↦ hgc' j)
  rw [← hg] at hs hm
  have hsC : ContinuousAt (graphTrialSlope δ ψ) (z, 0) :=
    continuousAt_const.add
      ((hψ.of_le (by decide : (0 : ℕ∞ω) + 1 ≤ 203)).fderiv_right_succ (n := 0)
        |>.continuousAt.clm_apply (continuousAt_const.prodMk
          (continuousAt_const.mul continuousAt_snd)))
  have hmC : ContinuousAt (graphTrialMassSq δ ψ) (z, 0) :=
    (contDiffAt_graphTrialMassSq_finite (n := 0)
      (contDiffAt_graphTrialVector_finite (hψ.of_le (by decide)) hs.ne')).continuousAt
  have hmap : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hi₃ : (i + 1 + 1 + 1 : ℕ∞ω) ≤ 203 := by
    exact_mod_cast (show i + 1 + 1 + 1 ≤ 203 by omega)
  have hNear : ∀ᶠ H : ℝ in 𝓝 0,
      ContDiffAt ℝ (i + 1 + 1 + 1 : ℕ∞ω) ψ (z, H) ∧
      graphTrialSlope δ ψ (z, H) ≠ 0 ∧ 0 < graphTrialMassSq δ ψ (z, H) := by
    filter_upwards [hmap.eventually (hψ.eventually (by decide)),
      hmap.eventually (hsC (Ioi_mem_nhds hs)),
      hmap.eventually (hmC (Ioi_mem_nhds hm))] with H h₁ h₂ h₃
    exact ⟨h₁.of_le hi₃, h₂.ne', h₃⟩
  unfold graphTrialPrefixSource TrialFormalData.lowerResidualCoeff
  rw [← hg, ← hv]
  exact trialTaylorCoeff_graphTrialActualResidual_eq_residualCoeff p δ B g V θ z hi'
    (fun j _ ↦ (hgc' j).of_le (by decide)) hbase hNear
    (fun j _ x ↦ ((hv' j).comp (contDiff_const.prodMk contDiff_id)).of_le (by decide))
    (fun j _ ↦ ((hv' j).comp (contDiff_id.prodMk contDiff_const)).contDiffAt)
    (fun j _ ↦ (((contDiff_uncurry_trialAngleDerivative (n := 201) (hv' j)).comp
      (contDiff_id.prodMk contDiff_const))).contDiffAt)

private theorem graphTrialPrefix_at_zero_margins
    (δ : ℝ) (B : ST → ℝ) (f : ℕ → A) (θ : ℝ) (z : ST) (N : ℕ)
    (hf : ∀ j ≤ N, ContDiffAt ℝ 2 (graphTrialPhaseCoefficients B f θ j) z) :
    let ψ := graphTrialPhasePolynomial B f θ N
    let g := fun q : Point ↦ B q.1
    graphTrialSlope δ ψ (z, 0) = graphTrialSlope δ g (z, 0) ∧
      graphTrialMassSq δ ψ (z, 0) = graphTrialMassSq δ g (z, 0) := by
  intro ψ g
  have h := graphTrialPhasePolynomial_zero_jet (ψ₀ := B) f z θ N hf
  have hB : ContDiffAt ℝ 2 B z := hf 0 (Nat.zero_le _)
  have hd (v : ST) : fderiv ℝ g (z, 0) (v, 0) = fderiv ℝ B z v := by
    have hder := (hB.differentiableAt (by decide)).hasFDerivAt.comp (z, (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (z, (0 : ℝ))))
    exact DFunLike.congr_fun hder.fderiv (v, 0)
  have hs : graphTrialSlope δ ψ (z, 0) = graphTrialSlope δ g (z, 0) := by
    simp only [graphTrialSlope, acousticFieldDeriv, trialClockField, mul_zero, ψ, h.2, hd]
  have hv (v : ST) : graphTrialVector δ ψ v (z, 0) = graphTrialVector δ g v (z, 0) := by
    unfold graphTrialVector
    dsimp only
    rw [show ψ (z, 0) = g (z, 0) from h.1, h.2, hd]
    exact congrArg (fun c : ℝ ↦
      let w := v.2 + v.1 • z.2
      let T := Real.exp (-(z.1 + g (z, 0)))
      let τ := (v.1 - fderiv ℝ B z (0, w)) / (T * c)
      ((τ, T⁻¹ • w), -δ * τ * 0)) hs
  exact ⟨hs, by simp only [graphTrialMassSq, hv]⟩

/-- The formal prefix identity holds on the entire closed ball. The frozen
acoustic equation on the open ball extends to its edge by continuity. -/
theorem graphTrialPrefixSource_eq_lowerResidualCoeff_on_closedBall
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (f U : ℕ → A) (θ a : ℝ)
    {R : ℝ} (hR : 0 < R) {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 200)
    (hf : ∀ x ∈ closedBall (0 : Space) R, ∀ j ≤ i - 2,
      ContDiffAt ℝ 203 (graphTrialPhaseCoefficients B f θ j) (a, x))
    (hU : ∀ j < i, ContDiff ℝ 202 (Function.uncurry (U j)))
    (hbase : ∀ x ∈ ball (0 : Space) R, graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
      (fun q : Point ↦ B q.1) ((a, x), 0) = 0)
    (hbranch : ∀ x ∈ closedBall (0 : Space) R,
      0 < graphTrialSlope δ (fun q : Point ↦ B q.1) ((a, x), 0) ∧
      0 < graphTrialMassSq δ (fun q : Point ↦ B q.1) ((a, x), 0)) :
    Set.EqOn (fun x ↦ graphTrialPrefixSource p δ B f U i θ (a, x))
      (fun x ↦ graphTrialPhaseEval (a, x) θ
        ((graphTrialActualFormalData p δ B).lowerResidualCoeff p f U i)) (closedBall 0 R) := by
  let F := fun x : Space ↦ graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ
    (fun q : Point ↦ B q.1) ((a, x), 0)
  have hc : ContinuousOn F (closedBall 0 R) := by
    intro x hx
    have hB : ContDiffAt ℝ 203 B (a, x) := hf x hx 0 (Nat.zero_le _)
    have hg : ContDiffAt ℝ ((0 : ℕ∞ω) + 1 + 1) (fun q : Point ↦ B q.1) ((a, x), 0) :=
      (hB.of_le (by decide)).comp ((a, x), (0 : ℝ)) contDiffAt_fst
    have hA := (contDiffAt_graphTrialAcoustic_finite (α := 2 / ((p : ℝ) - 1)) (n := 0)
      hg (hbranch x hx).1.ne' (hbranch x hx).2.ne').continuousAt
    have hmap : ContinuousAt (fun y : Space ↦ ((a, y), (0 : ℝ))) x :=
      (continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const
    exact (hA.comp_of_eq hmap rfl).continuousWithinAt
  have hb : Set.EqOn F (fun _ ↦ (0 : ℝ)) (ball 0 R) := hbase
  have hbc := hb.of_subset_closure hc continuousOn_const ball_subset_closedBall
    (by rw [closure_ball _ hR.ne'])
  intro x hx
  have h := graphTrialPrefix_at_zero_margins δ B f θ (a, x) (i - 2)
    (fun j hj ↦ (hf x hx j hj).of_le (by decide))
  exact graphTrialPrefixSource_eq_lowerResidualCoeff p δ B f U θ (a, x) hi hi'
    (hf x hx) hU (hbc hx) (h.1.symm ▸ (hbranch x hx).1) (h.2.symm ▸ (hbranch x hx).2)

private theorem trialField_eventuallyEq {q : Point} {v w : Point → Point} {F G : Point → ℝ}
    (hv : v =ᶠ[𝓝 q] w) (hF : F =ᶠ[𝓝 q] G) :
    acousticFieldDeriv v F =ᶠ[𝓝 q] acousticFieldDeriv w G := by
  filter_upwards [hv, hF.fderiv (𝕜 := ℝ)] with r he hd
  rw [acousticFieldDeriv, acousticFieldDeriv, he, hd]

/-- The independent-angle residual depends only on the local graph and the
local profile with its angle variable left free. -/
theorem graphTrialResidual_eventuallyEq_of_germ
    (p : ℕ) (δ θ : ℝ) {q : Point} {g g' : Point → ℝ} {V V' : ℝ → Point → ℝ}
    (hg : g =ᶠ[𝓝 q] g')
    (hV : (fun r t ↦ V t r) =ᶠ[𝓝 q] (fun r t ↦ V' t r)) :
    graphTrialResidual p δ g V θ =ᶠ[𝓝 q] graphTrialResidual p δ g' V' θ := by
  have hvec : ∀ᶠ r in 𝓝 q, ∀ d, graphTrialVector δ g d r = graphTrialVector δ g' d r := by
    filter_upwards [hg, hg.fderiv (𝕜 := ℝ)] with r he hd
    intro d
    simp only [graphTrialVector, acousticFieldDeriv, he, hd]
  have hv (d : ST) : graphTrialVector δ g d =ᶠ[𝓝 q] graphTrialVector δ g' d :=
    hvec.mono fun _ h ↦ h d
  have hm : graphTrialMassSq δ g =ᶠ[𝓝 q] graphTrialMassSq δ g' :=
    hvec.mono fun r h ↦ by simp only [graphTrialMassSq, h]
  have htrace {F G : ST → Point → ℝ} (h : ∀ d, F d =ᶠ[𝓝 q] G d) :
      (fun r ↦ graphWaveTrace (fun d ↦ F d r)) =ᶠ[𝓝 q]
        (fun r ↦ graphWaveTrace (fun d ↦ G d r)) := by
    have hs : ∀ᶠ r in 𝓝 q, ∀ j : Fin 3,
        F (0, EuclideanSpace.basisFun (Fin 3) ℝ j) r =
          G (0, EuclideanSpace.basisFun (Fin 3) ℝ j) r :=
      eventually_all.mpr fun j ↦ h _
    filter_upwards [h (1, 0), hs] with r ht hs
    simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, ht, hs]
  have hw {F G : Point → ℝ} (h : F =ᶠ[𝓝 q] G) :
      graphTrialWave δ g F =ᶠ[𝓝 q] graphTrialWave δ g' G :=
    htrace fun d ↦ trialField_eventuallyEq (hv d) (trialField_eventuallyEq (hv d) h)
  have hp {F G : Point → ℝ} (h : F =ᶠ[𝓝 q] G) :
      graphTrialPhasePair δ g F =ᶠ[𝓝 q] graphTrialPhasePair δ g' G :=
    htrace fun d ↦ by
      filter_upwards [hv d, trialField_eventuallyEq (hv d) h] with r hd hr
      rw [hd, hr]
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have ha : graphTrialAcoustic α δ g =ᶠ[𝓝 q] graphTrialAcoustic α δ g' := by
    filter_upwards [hw (EventuallyEq.rfl (f := fun r : Point ↦ r.1.1)),
      hp (hm.mono fun _ h ↦ congrArg Real.log h), hm] with r hw' hp' hm'
    simp only [graphTrialAcoustic, hw', hp', hm']
  have hA : graphTrialRegularAmplitude α δ g =ᶠ[𝓝 q] graphTrialRegularAmplitude α δ g' :=
    hm.mono fun _ h ↦ by simp only [graphTrialRegularAmplitude, h]
  have hV₀ : V θ =ᶠ[𝓝 q] V' θ := hV.mono fun _ h ↦ congrFun h θ
  have hV₁ : (fun r ↦ deriv (fun t ↦ V t r) θ) =ᶠ[𝓝 q]
      (fun r ↦ deriv (fun t ↦ V' t r) θ) :=
    hV.mono fun _ h ↦ congrArg (fun v ↦ deriv v θ) h
  have hww : graphTrialSlowWave α δ g (V θ) =ᶠ[𝓝 q] graphTrialSlowWave α δ g' (V' θ) := by
    filter_upwards [hw (hA.mul hV₀), hm, hA] with r hw' hm' hA'
    change graphTrialWave δ g (graphTrialRegularAmplitude α δ g * V θ) r / _ = _
    rw [hw', graphTrialSlowWave, hm', hA']
    rfl
  filter_upwards [hV, hV₁, hp hV₁, hm, ha, hww] with r he h₁ hpair hmass hac hwave
  have h₀ := congrFun he θ
  have h₂ := congrArg (fun v : ℝ → ℝ ↦ deriv (deriv v) θ) he
  change deriv (deriv (fun t ↦ V t r)) θ + V θ r ^ p +
      r.2 * (2 * graphTrialLiftedDrift δ g (fun w ↦ deriv (fun t ↦ V t w) θ) r +
        graphTrialAcoustic α δ g r * deriv (fun t ↦ V t r) θ) +
      r.2 * (r.2 * graphTrialSlowWave α δ g (V θ) r) = _
  simp only [graphTrialResidual, graphTrialLiftedDrift, h₀, h₁, h₂, hpair, hmass, hac, hwave]
  rfl

/-- Agreement of the preceding coefficients on an open spatial set fixes the
recursive Taylor source there, even for different exterior extensions. -/
theorem graphTrialPrefixSource_eq_of_eqOn
    (p : ℕ) (δ : ℝ) (i : ℕ) (θ : ℝ)
    {B B' : ST → ℝ} {f f' U U' : ℕ → A} {s : Set Space} (hs : IsOpen s)
    (hB : ∀ z : ST, z.2 ∈ s → B z = B' z)
    (hf : ∀ j, 0 < j → j ≤ i - 2 → ∀ z : ST, z.2 ∈ s → ∀ t, f j z t = f' j z t)
    (hU : ∀ j ≤ i - 1, ∀ z : ST, z.2 ∈ s → ∀ t, U j z t = U' j z t)
    {z : ST} (hz : z.2 ∈ s) :
    graphTrialPrefixSource p δ B f U i θ z = graphTrialPrefixSource p δ B' f' U' i θ z := by
  apply trialTaylorCoeff_congr _ i
  apply Eventually.of_forall
  intro H
  have hs' : ∀ᶠ r : Point in 𝓝 (z, H), r.1.2 ∈ s :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually (hs.mem_nhds hz)
  apply (graphTrialResidual_eventuallyEq_of_germ p δ θ (q := (z, H)) ?_ ?_).eq_of_nhds
  · filter_upwards [hs'] with r hr
    apply sum_congr rfl
    intro j hj
    congr 1
    cases j with
    | zero => exact hB r.1 hr
    | succ j =>
      exact hf (j + 1) (Nat.succ_pos _) (Nat.lt_succ_iff.mp (mem_range.mp hj)) r.1 hr θ
  · filter_upwards [hs'] with r hr
    funext t
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun a ↦ r.2 ^ j * a)
      (hU j (Nat.lt_succ_iff.mp (mem_range.mp hj)) r.1 hr t)


/-- A jointly regular residual has a continuous scale Taylor coefficient
as a function of the slow point. -/
theorem continuousAt_trialTaylorCoeff_slice {F : Point → ℝ} {i : ℕ} {z : ST}
    (hF : ContDiffAt ℝ i F (z, 0)) :
    ContinuousAt (fun x : ST ↦ trialTaylorCoeff (fun H ↦ F (x, H)) i) z := by
  let L := ContinuousLinearMap.inr ℝ ST ℝ
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ Point) ℝ
    (fun _ ↦ (0, 1))
  have hmap : ContinuousAt (fun x : ST ↦ (x, (0 : ℝ))) z :=
    continuousAt_id.prodMk continuousAt_const
  have hJ : ContinuousAt (fun x : ST ↦ iteratedFDeriv ℝ i F (x, 0)) z :=
    (hF.continuousAt_iteratedFDeriv (k := i) le_rfl).comp_of_eq hmap rfl
  have hE : ContinuousAt (fun x : ST ↦ ev (iteratedFDeriv ℝ i F (x, 0))) z :=
    ev.continuous.continuousAt.comp hJ
  exact (hE.div_const (i.factorial : ℝ)).congr (by
    filter_upwards [hmap.eventually (hF.eventually (by simp))] with x hx
    have ha : ∀ H : ℝ, L H + (x, 0) = (x, H) := fun H ↦ by simp [L]
    have hd := iteratedFDeriv_trialAffine (F := F) (m := i) (x := (0 : ℝ)) L (x, 0)
      (by simpa only [ha] using hx)
    unfold trialTaylorCoeff
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ i F (x, 0) (fun _ ↦ L 1) / (i.factorial : ℝ) = _
    simpa only [ha, ContinuousMultilinearMap.compContinuousLinearMap_apply] using
      congrArg (fun D : ℝ [×i]→L[ℝ] ℝ ↦ D (fun _ ↦ 1) / (i.factorial : ℝ)) hd.symm)

/-- The recursive source is continuous in the slow variables on the timelike
branch, including at points approached from inside the physical ball. -/
theorem continuousAt_graphTrialPrefixSource
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (f U : ℕ → A) (θ : ℝ) (z : ST) (i : ℕ)
    (hf : ∀ j ≤ i - 2, ContDiffAt ℝ (i + 3 : ℕ) (graphTrialPhaseCoefficients B f θ j) z)
    (hU : ∀ j ≤ i - 1, ContDiffAt ℝ (i + 2 : ℕ) (Function.uncurry (U j)) (z, θ))
    (hs : 0 < graphTrialSlope δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0))
    (hm : 0 < graphTrialMassSq δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0)) :
    ContinuousAt (graphTrialPrefixSource p δ B f U i θ) z := by
  apply continuousAt_trialTaylorCoeff_slice
  refine contDiffAt_graphTrialResidual_of_joint
    (contDiffAt_trialPolynomial_finite (i - 2) _ hf) ?_ hs hm
  refine ContDiffAt.sum fun j hj ↦ (contDiffAt_snd.pow j).mul ?_
  have hswap : ContDiffAt ℝ (i + 2 : ℕ) (fun q : (ℝ × ST) × ℝ ↦ (q.1.2, q.1.1))
      ((θ, z), 0) := contDiffAt_fst.snd.prodMk contDiffAt_fst.fst
  exact (hU j (Nat.lt_succ_iff.mp (mem_range.mp hj))).comp ((θ, z), 0) hswap

/-- Extensions that agree in the open ball give the same Taylor forcing on
the closed ball when both prefixes are regular and timelike there. -/
theorem graphTrialPrefixSource_eqOn_closedBall
    (p : ℕ) (δ : ℝ) (i : ℕ) (θ : ℝ) (a : ℝ) {R : ℝ} (hR : 0 < R)
    {B B' : ST → ℝ} {f f' U U' : ℕ → A}
    (hB : ∀ z : ST, z.2 ∈ ball 0 R → B z = B' z)
    (hf : ∀ j, 0 < j → j ≤ i - 2 → ∀ z : ST, z.2 ∈ ball 0 R → ∀ t, f j z t = f' j z t)
    (hU : ∀ j ≤ i - 1, ∀ z : ST, z.2 ∈ ball 0 R → ∀ t, U j z t = U' j z t)
    (hreg : ∀ x ∈ closedBall (0 : Space) R,
      (∀ j ≤ i - 2,
        ContDiffAt ℝ (i + 3 : ℕ) (graphTrialPhaseCoefficients B f θ j) (a, x) ∧
        ContDiffAt ℝ (i + 3 : ℕ) (graphTrialPhaseCoefficients B' f' θ j) (a, x)) ∧
      (∀ j ≤ i - 1, ContDiffAt ℝ (i + 2 : ℕ) (Function.uncurry (U j)) ((a, x), θ) ∧
        ContDiffAt ℝ (i + 2 : ℕ) (Function.uncurry (U' j)) ((a, x), θ)))
    (hbranch : ∀ x ∈ closedBall (0 : Space) R,
      (0 < graphTrialSlope δ (graphTrialPhasePolynomial B f θ (i - 2)) ((a, x), 0) ∧
        0 < graphTrialMassSq δ (graphTrialPhasePolynomial B f θ (i - 2)) ((a, x), 0)) ∧
      (0 < graphTrialSlope δ (graphTrialPhasePolynomial B' f' θ (i - 2)) ((a, x), 0) ∧
        0 < graphTrialMassSq δ (graphTrialPhasePolynomial B' f' θ (i - 2)) ((a, x), 0))) :
    Set.EqOn (fun x ↦ graphTrialPrefixSource p δ B f U i θ (a, x))
      (fun x ↦ graphTrialPrefixSource p δ B' f' U' i θ (a, x)) (closedBall 0 R) := by
  have he : Set.EqOn (fun x ↦ graphTrialPrefixSource p δ B f U i θ (a, x))
      (fun x ↦ graphTrialPrefixSource p δ B' f' U' i θ (a, x)) (ball 0 R) :=
    fun _ hx ↦ graphTrialPrefixSource_eq_of_eqOn p δ i θ isOpen_ball hB hf hU hx
  apply he.of_subset_closure _ _ ball_subset_closedBall
    (by rw [closure_ball _ hR.ne'])
  · intro x hx
    obtain ⟨hg, hv⟩ := hreg x hx
    obtain ⟨⟨hs, hm⟩, _⟩ := hbranch x hx
    exact ((continuousAt_graphTrialPrefixSource p δ B f U θ (a, x) i
      (fun j hj ↦ (hg j hj).1) (fun j hj ↦ (hv j hj).1) hs hm).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · intro x hx
    obtain ⟨hg, hv⟩ := hreg x hx
    obtain ⟨_, ⟨hs, hm⟩⟩ := hbranch x hx
    exact ((continuousAt_graphTrialPrefixSource p δ B' f' U' θ (a, x) i
      (fun j hj ↦ (hg j hj).2) (fun j hj ↦ (hv j hj).2) hs hm).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt


/-- A change of slow-time origin commutes with extraction of the prefix
coefficient. The fast angle and the independent scale are held fixed. -/
theorem graphTrialPrefixSource_timeShift
    (p : ℕ) (δ : ℝ) (B : ST → ℝ) (f U : ℕ → A) (i : ℕ) (θ b : ℝ) (z : ST)
    (hg : ContDiffAt ℝ 1
      (graphTrialPhasePolynomial B f θ (i - 2) ∘ trialGraphTimeShift b) (z, 0))
    (hs : graphTrialSlope δ
      (graphTrialPhasePolynomial B f θ (i - 2) ∘ trialGraphTimeShift b) (z, 0) ≠ 0)
    (hm : 0 < graphTrialMassSq δ
      (graphTrialPhasePolynomial B f θ (i - 2) ∘ trialGraphTimeShift b) (z, 0)) :
    graphTrialPrefixSource p δ B f U i θ (z + (b, 0)) =
      graphTrialPrefixSource p δ (fun x ↦ B (x + (b, 0)))
        (fun j x ↦ f j (x + (b, 0))) (fun j x ↦ U j (x + (b, 0))) i θ z := by
  let ψ := graphTrialPhasePolynomial B f θ (i - 2)
  let V := trialProfilePolynomial (i - 1) (fun j t x ↦ U j x t)
  let e := trialGraphTimeShift b
  have hψ : graphTrialPhasePolynomial (fun x ↦ B (x + (b, 0)))
      (fun j x ↦ f j (x + (b, 0))) θ (i - 2) = ψ ∘ e := by
    funext q
    simp only [graphTrialPhasePolynomial, ψ, Function.comp_apply, e, trialGraphTimeShift,
      Prod.fst_add, Prod.snd_add, add_zero]
    apply sum_congr rfl
    intro j _
    cases j <;> rfl
  have hV : trialProfilePolynomial (i - 1) (fun j t x ↦ U j (x + (b, 0)) t) =
      fun t ↦ V t ∘ e := by
    funext t q
    simp only [trialProfilePolynomial, V, Function.comp_apply, e, trialGraphTimeShift,
      Prod.fst_add, Prod.snd_add, add_zero]
  have hmC : ContinuousAt (graphTrialMassSq δ (ψ ∘ e)) (z, 0) :=
    (contDiffAt_graphTrialMassSq_finite (n := 0)
      (contDiffAt_graphTrialVector_finite (by simpa only [zero_add] using hg) hs)).continuousAt
  have hlocal : ∀ᶠ q : Point in 𝓝 (z, 0), 0 < graphTrialMassSq δ (ψ ∘ e) q :=
    hmC (Ioi_mem_nhds hm)
  obtain ⟨s, hss, hsopen, hzs⟩ := _root_.mem_nhds_iff.mp hlocal
  have hmap : ContinuousAt (fun H : ℝ ↦ (z, H)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  unfold graphTrialPrefixSource
  rw [hψ, hV]
  apply trialTaylorCoeff_congr _ i
  filter_upwards [hmap.eventually (hsopen.mem_nhds hzs)] with H hH
  have he : e (z, H) = (z + (b, 0), H) := by
    simp only [e, trialGraphTimeShift, Prod.mk_add_mk, add_zero]
  rw [← he]
  exact graphTrialResidual_timeShift p b δ ψ V θ (z, H)
    (Filter.mem_of_superset (hsopen.mem_nhds hH) hss)

section Centered

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The forcing on the centered affine graph and profile slices used in the
trial construction. -/
@[expose] noncomputable def graphTrialCenteredPrefixSource
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : G) (cv : W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (i : ℕ) (θ : ℝ) (z : ST) : ℝ :=
  graphTrialPrefixSource p δ (graphTrialCenteredBase Lg cg base)
    (graphTrialCenteredGraphCoeffs Lg cg corr) (graphTrialCenteredWaveCoeffs Lv cv P wave) i θ z

/-- On a centered slice, the Taylor source is the forcing in the actual
formal recursion, with the oscillator in degree zero. -/
theorem graphTrialCenteredPrefixSource_eq_lowerResidualCoeff
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : G) (cv : W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 200) (θ : ℝ) (z : ST)
    (hb : ContDiff ℝ 203 base)
    (hc : ∀ j ∈ Icc 2 199, j ≤ i - 2 → ContDiff ℝ 203 (corr j))
    (hP : ContDiff ℝ 202 P)
    (hw : ∀ j ∈ Icc 2 200, j < i → ContDiff ℝ 202 (wave j)) :
    let B := graphTrialCenteredBase Lg cg base
    let f := graphTrialCenteredGraphCoeffs Lg cg corr
    let U := graphTrialCenteredWaveCoeffs Lv cv P wave
    graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ (fun q : Point ↦ B q.1) (z, 0) = 0 →
    0 < graphTrialSlope δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0) →
    0 < graphTrialMassSq δ (graphTrialPhasePolynomial B f θ (i - 2)) (z, 0) →
    graphTrialCenteredPrefixSource p δ Lg Lv cg cv base corr P wave i θ z =
      graphTrialPhaseEval z θ ((graphTrialActualFormalData p δ B).lowerResidualCoeff p f U i) := by
  intro B f U hbase hs hm
  apply graphTrialPrefixSource_eq_lowerResidualCoeff p δ B f U θ z hi hi' _ _ hbase hs hm
  · intro j hj
    have ha : ContDiff ℝ 203 (fun x : ST ↦ Lg x + cg) := Lg.contDiff.add contDiff_const
    cases j with
    | zero => exact (hb.comp ha).contDiffAt
    | succ j =>
      by_cases h : j + 1 ∈ Icc 2 199
      · simpa only [f, graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_left h, Function.comp_apply, Function.comp_def]
          using ((hc _ h hj).comp ha).contDiffAt (x := z)
      · simp only [f, graphTrialPhaseCoefficients, graphTrialCenteredGraphCoeffs, ite_eq_right h]
        exact contDiffAt_const
  · intro j hj
    change ContDiff ℝ 202 (fun q : Point ↦ graphTrialCenteredWaveCoeffs Lv cv P wave j q.1 q.2)
    by_cases h₀ : j = 0
    · simpa only [graphTrialCenteredWaveCoeffs, ite_eq_left h₀, Function.comp_def]
        using hP.comp (contDiff_snd : ContDiff ℝ 202 (Prod.snd : Point → ℝ))
    · by_cases h : j ∈ Icc 2 200
      · have ha : ContDiff ℝ 202 (fun q : Point ↦ Lv (q.2, q.1) + cv) :=
          (Lv.contDiff.comp (contDiff_snd.prodMk contDiff_fst)).add contDiff_const
        simpa only [graphTrialCenteredWaveCoeffs, ite_eq_right h₀, ite_eq_left h, Function.comp_def]
          using (hw j h hj).comp ha
      · simp only [graphTrialCenteredWaveCoeffs, ite_eq_right h₀, ite_eq_right h]
        exact contDiff_const


/-- Moving the center by slow time `b` adds the corresponding affine
increments to the two offsets and leaves the physical forcing unchanged. -/
theorem graphTrialCenteredPrefixSource_recenter
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : G) (cv : W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (i : ℕ) (θ b : ℝ) (z : ST) :
    let cg' := Lg (b, 0) + cg
    let cv' := Lv (0, (b, 0)) + cv
    let g' := graphTrialPhasePolynomial (graphTrialCenteredBase Lg cg' base)
      (graphTrialCenteredGraphCoeffs Lg cg' corr) θ (i - 2)
    ContDiffAt ℝ 1 g' (z, 0) →
    graphTrialSlope δ g' (z, 0) ≠ 0 →
    0 < graphTrialMassSq δ g' (z, 0) →
    graphTrialCenteredPrefixSource p δ Lg Lv cg cv base corr P wave i θ (z + (b, 0)) =
      graphTrialCenteredPrefixSource p δ Lg Lv cg' cv' base corr P wave i θ z := by
  intro cg' cv' g' hg hs hm
  let B := graphTrialCenteredBase Lg cg base
  let f := graphTrialCenteredGraphCoeffs Lg cg corr
  let U := graphTrialCenteredWaveCoeffs Lv cv P wave
  have hB : (fun x : ST ↦ B (x + (b, 0))) = graphTrialCenteredBase Lg cg' base := by
    funext x
    simp only [B, graphTrialCenteredBase, cg', map_add, add_assoc]
  have hf : (fun j (x : ST) ↦ f j (x + (b, 0))) = graphTrialCenteredGraphCoeffs Lg cg' corr := by
    funext j x t
    simp only [f, graphTrialCenteredGraphCoeffs, cg', map_add, add_assoc]
  have hU : (fun j (x : ST) ↦ U j (x + (b, 0))) = graphTrialCenteredWaveCoeffs Lv cv' P wave := by
    funext j x t
    have he : (t, x + (b, 0)) = (t, x) + (0, (b, 0)) := by
      simp only [Prod.mk_add_mk, add_zero]
    simp only [U, graphTrialCenteredWaveCoeffs, cv', he, map_add, add_assoc]
  have hpoly : graphTrialPhasePolynomial B f θ (i - 2) ∘ trialGraphTimeShift b = g' := by
    rw [← show graphTrialPhasePolynomial (fun x ↦ B (x + (b, 0)))
      (fun j x ↦ f j (x + (b, 0))) θ (i - 2) = g' by rw [hB, hf]]
    funext q
    simp only [graphTrialPhasePolynomial, Function.comp_apply, trialGraphTimeShift,
      Prod.fst_add, Prod.snd_add, add_zero]
    apply sum_congr rfl
    intro j _
    cases j <;> rfl
  unfold graphTrialCenteredPrefixSource
  rw [graphTrialPrefixSource_timeShift p δ B f U i θ b z
    (hpoly.symm ▸ hg) (hpoly.symm ▸ hs) (hpoly.symm ▸ hm), hB, hf, hU]

/-- A slow-period translation acts by an offset in each centered affine
pullback. Periods of the earlier coefficients on the physical ball induce
the same period of the Taylor forcing there. -/
theorem graphTrialCenteredPrefixSource_period_on_ball
    (p : ℕ) (δ : ℝ) (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W)
    (cg dg : G) (cv dv : W) (base : G → ℝ) (corr : ℕ → G → ℝ)
    (P : ℝ → ℝ) (wave : ℕ → W → ℝ) (i : ℕ) (θ R : ℝ)
    (hb : ∀ z : ST, z.2 ∈ ball 0 R → base (Lg z + cg + dg) = base (Lg z + cg))
    (hc : ∀ j ∈ Icc 2 199, j ≤ i - 2 → ∀ z : ST, z.2 ∈ ball 0 R →
      corr j (Lg z + cg + dg) = corr j (Lg z + cg))
    (hw : ∀ j ∈ Icc 2 200, j ≤ i - 1 → ∀ z : ST, z.2 ∈ ball 0 R → ∀ t,
      wave j (Lv (t, z) + cv + dv) = wave j (Lv (t, z) + cv))
    {z : ST} (hz : z.2 ∈ ball 0 R) :
    graphTrialCenteredPrefixSource p δ Lg Lv (cg + dg) (cv + dv) base corr P wave i θ z =
      graphTrialCenteredPrefixSource p δ Lg Lv cg cv base corr P wave i θ z := by
  apply graphTrialPrefixSource_eq_of_eqOn p δ i θ isOpen_ball _ _ _ hz
  · intro x hx
    simpa only [graphTrialCenteredBase, ← add_assoc] using hb x hx
  · intro j _ hj x hx t
    simp only [graphTrialCenteredGraphCoeffs, ← add_assoc]
    split
    next h => exact hc j h hj x hx
    next => rfl
  · intro j hj x hx t
    simp only [graphTrialCenteredWaveCoeffs, ← add_assoc]
    split
    next => rfl
    next =>
      split
      next h => exact hw j h hj x hx t
      next => rfl


end Centered

section Torus

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The forcing on the slow torus orbit centered at the independent angles
`η` and slow time `a`. Evaluation at local time zero gives the forcing at
the center. -/
@[expose] noncomputable def graphTrialTorusSlicePrefixSource
    (p : ℕ) (δ : ℝ) (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (η : E) (a : ℝ) (i : ℕ) (θ : ℝ) (z : ST) : ℝ :=
  graphTrialCenteredPrefixSource p δ (L.comp (graphTrialSlowArgument rate))
    (graphTrialCenteredProfileArgument rate Q) (L (η, (a, 0))) (Q ((η, 0), (a, 0)))
    base corr P wave i θ z

/-- Every slow period of the preceding torus data is a period of the same
centered forcing. Taking the period set to consist of the two coordinate
periods gives both translation identities simultaneously. -/
theorem graphTrialTorusSlicePrefixSource_periodic
    (p : ℕ) (δ : ℝ) (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (a : ℝ) (i : ℕ) (θ : ℝ) (z : ST) {periods : Set E}
    (hb : ∀ k ∈ periods, Function.Periodic base (L (k, 0)))
    (hc : ∀ k ∈ periods, ∀ j ∈ Icc 2 199, j ≤ i - 2 →
      Function.Periodic (corr j) (L (k, 0)))
    (hw : ∀ k ∈ periods, ∀ j ∈ Icc 2 200, j ≤ i - 1 →
      Function.Periodic (wave j) (Q ((k, 0), 0))) :
    ∀ k ∈ periods, Function.Periodic
      (fun η ↦ graphTrialTorusSlicePrefixSource p δ rate L Q base corr P wave η a i θ z) k := by
  intro k hk η
  have hL : L (η + k, (a, 0)) = L (η, (a, 0)) + L (k, 0) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero]
  have hQ : Q ((η + k, 0), (a, 0)) = Q ((η, 0), (a, 0)) + Q ((k, 0), 0) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero]
  unfold graphTrialTorusSlicePrefixSource
  dsimp only
  rw [hL, hQ]
  exact graphTrialCenteredPrefixSource_period_on_ball p δ _ _ _ _ _ _ base corr P wave i θ
    (dist z.2 0 + 1) (fun x _ ↦ hb k hk _) (fun j hj hi x _ ↦ hc k hk j hj hi _)
    (fun j hj hi x _ t ↦ hw k hk j hj hi _) (mem_ball.mpr (lt_add_one _))

/-- Advancing the anchor along the slow torus flow gives the same source as
advancing the slow coordinate in the original centered chart. -/
theorem graphTrialTorusSlicePrefixSource_recenter
    (p : ℕ) (δ : ℝ) (rate : E) (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : ℝ → ℝ) (wave : ℕ → W → ℝ)
    (η : E) (a b : ℝ) (i : ℕ) (θ : ℝ) (z : ST) :
    let Lg := L.comp (graphTrialSlowArgument rate)
    let cg := L (η + b • rate, (a + b, 0))
    let g := graphTrialPhasePolynomial (graphTrialCenteredBase Lg cg base)
      (graphTrialCenteredGraphCoeffs Lg cg corr) θ (i - 2)
    ContDiffAt ℝ 1 g (z, 0) →
    graphTrialSlope δ g (z, 0) ≠ 0 →
    0 < graphTrialMassSq δ g (z, 0) →
    graphTrialTorusSlicePrefixSource p δ rate L Q base corr P wave η a i θ (z + (b, 0)) =
      graphTrialTorusSlicePrefixSource p δ rate L Q base corr P wave
        (η + b • rate) (a + b) i θ z := by
  intro Lg cg g hg hs hm
  let Lv := graphTrialCenteredProfileArgument rate Q
  have hL : Lg (b, 0) + L (η, (a, 0)) = cg := by
    change L (b • rate, (b, 0)) + L (η, (a, 0)) = _
    rw [← map_add]
    simp only [cg, Prod.mk_add_mk, zero_add, add_comm]
  have hQ : Lv (0, (b, 0)) + Q ((η, 0), (a, 0)) =
      Q ((η + b • rate, 0), (a + b, 0)) := by
    change Q ((b • rate, 0), (b, 0)) + Q ((η, 0), (a, 0)) = _
    rw [← map_add]
    simp only [Prod.mk_add_mk, zero_add, add_comm]
  have h := graphTrialCenteredPrefixSource_recenter p δ Lg Lv
    (L (η, (a, 0))) (Q ((η, 0), (a, 0))) base corr P wave i θ b z
  dsimp only at h
  rw [hL, hQ] at h
  exact h hg hs hm

end Torus

end NLW
