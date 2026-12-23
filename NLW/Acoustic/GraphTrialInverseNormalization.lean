module

public import NLW.Acoustic.GraphTrialActualPhase
public import NLW.Acoustic.AcousticOverlapConjugation
public import NLW.Acoustic.ScaledEquation
import NLW.Angular.ConeSurface
import NLW.Physical.LocalBalance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Acoustic source normalization for graph trial coefficients -/

public section

open Filter
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rate" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

private theorem degreeJet_zero_affine {ψ u : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ z) (hu : ContDiffAt ℝ 2 u z) (δ c : ℝ) :
    trialDegreeJet δ rate trialChartDirection 0 (fun y ↦ ψ y + c * u y) z =
      trialDegreeJet δ rate trialChartDirection 0 ψ z +
        c • trialDegreeJet 0 rate trialChartDirection 1 u z := by
  have hfirst (i : Fin 4) :
      acousticFieldDeriv (trialChartDirection i) (fun y ↦ ψ y + c * u y) =ᶠ[𝓝 z]
        fun y ↦ acousticFieldDeriv (trialChartDirection i) ψ y +
          c * acousticFieldDeriv (trialChartDirection i) u y := by
    filter_upwards [hψ.eventually (by simp),
      hu.eventually (by simp)] with y hp hy
    unfold acousticFieldDeriv
    rw [((hp.differentiableAt (by simp)).hasFDerivAt.fun_add
      ((hy.differentiableAt (by simp)).hasFDerivAt.const_mul c)).fderiv]
    rfl
  have hsecond (i j : Fin 4) :
      acousticFieldDeriv (trialChartDirection i)
          (acousticFieldDeriv (trialChartDirection j) (fun y ↦ ψ y + c * u y)) z =
        acousticFieldDeriv (trialChartDirection i)
          (acousticFieldDeriv (trialChartDirection j) ψ) z +
        c * acousticFieldDeriv (trialChartDirection i)
          (acousticFieldDeriv (trialChartDirection j) u) z := by
    have hp := ((hψ.fderiv_right_succ (n := 1)).clm_apply
      (contDiffAt_const (c := spacetimeBasisDirection j))).differentiableAt_one
    have hv := ((hu.fderiv_right_succ (n := 1)).clm_apply
      (contDiffAt_const (c := spacetimeBasisDirection j))).differentiableAt_one
    unfold acousticFieldDeriv trialChartDirection at *
    rw [(hfirst j).fderiv_eq, (hp.hasFDerivAt.fun_add (hv.hasFDerivAt.const_mul c)).fderiv]
    rfl
  have hd₀ (i : Fin 4) : trialDegreeField δ (rate i) (trialChartDirection i) 0 =
      acousticFieldDeriv (trialChartDirection i) := by
    funext g y
    simp only [trialDegreeField, Nat.cast_zero, zero_mul, sub_zero]
  have hd₁ (i : Fin 4) : trialDegreeField 0 (rate i) (trialChartDirection i) 1 =
      acousticFieldDeriv (trialChartDirection i) := by
    funext g y
    simp only [trialDegreeField, Nat.cast_one, one_mul, zero_mul, sub_zero]
  simp only [trialDegreeJet, hd₀, hd₁]
  exact Prod.ext rfl (Prod.ext (funext fun i ↦ (hfirst i).eq_of_nhds)
    (funext fun i ↦ funext fun j ↦ hsecond i j))

private theorem clockJet_of_independent (δ : ℝ) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) :
    trialClockJet δ rate trialChartDirection (fun q : Point ↦ g q.1) (z, 0) =
      trialDegreeJet δ rate trialChartDirection 0 g z := by
  let u : ℕ → ST → ℝ := fun _ ↦ g
  have h := trialClockJet_polynomial_at_zero δ rate trialChartDirection 0 u z
    (fun _ _ ↦ hg) (fun _ ↦ differentiableAt_const _)
  simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, u] using h

private theorem clockJet_mass (δ : ℝ) (g : Point → ℝ) (z : ST) :
    let j := trialClockJet δ rate trialChartDirection g (z, 0)
    trialAcousticMassSq (z, j.1, j.2.1) = graphTrialMassSq δ g (z, 0) := by
  intro j
  have hj (i : Fin 4) : j.2.1 i =
      fderiv ℝ g (z, 0) (spacetimeBasisDirection i, 0) := by
    simp [j, trialClockJet, trialClockField, trialChartDirection, acousticFieldDeriv]
  have hsum (w : ST) : ∑ i : Fin 4, boxCoordinates w i • spacetimeBasisDirection i = w := by
    apply boxCoordinates.injective
    rw [map_sum]
    simp only [map_smul, boxCoordinates_spacetimeBasisDirection]
    ext i
    simp [Pi.single_apply]
  have hd (w : ST) : ∑ i : Fin 4, boxCoordinates w i * j.2.1 i =
      fderiv ℝ g (z, 0) (w, 0) := by
    let D := (fderiv ℝ g (z, 0)).comp (ContinuousLinearMap.inl ℝ ST ℝ)
    calc
      _ = D (∑ i : Fin 4, boxCoordinates w i • spacetimeBasisDirection i) := by
        simp only [hj, map_sum, map_smul, smul_eq_mul]
        rfl
      _ = _ := by rw [hsum]; rfl
  unfold trialAcousticMassSq graphTrialMassSq
  congr 1
  funext v
  unfold trialAcousticVelocity graphTrialVector
  dsimp only
  rw [hd]
  have h0 := hj 0
  rw [spacetimeBasisDirection_zero] at h0
  rw [h0]
  simp only [j, trialClockJet, trialClockField, mul_zero, acousticFieldDeriv]

private theorem continuousAt_trial_mass {J : Jet} {z : ST}
    (hs : 1 + J.2.1 0 ≠ 0) :
    ContinuousAt (fun j : Jet ↦ trialAcousticMassSq (z, j.1, j.2.1)) J := by
  have h (v : ST) : ContinuousAt (fun j : Jet ↦
      (trialAcousticVelocity v (z, j.1, j.2.1)).1 ^ 2) J := by
    simp only [trialAcousticVelocity]
    fun_prop (disch := exact mul_ne_zero (Real.exp_ne_zero _) hs)
  unfold trialAcousticMassSq graphWaveTrace
  change ContinuousAt (fun j : Jet ↦
    (trialAcousticVelocity (1, 0) (z, j.1, j.2.1)).1 ^ 2 -
      ∑ i : Fin 3, (trialAcousticVelocity
        (0, EuclideanSpace.basisFun (Fin 3) ℝ i) (z, j.1, j.2.1)).1 ^ 2) J
  simp_rw [Fin.sum_univ_three]
  exact (h (1, 0)).sub (((h _).add (h _)).add (h _))

private theorem fderiv_lift_at {g : ST → ℝ} {q : Point}
    (hg : DifferentiableAt ℝ g q.1) (v : Point) :
    fderiv ℝ (fun r : Point ↦ g r.1) q v = fderiv ℝ g q.1 v.1 :=
  DFunLike.congr_fun (hg.hasFDerivAt.comp q hasFDerivAt_fst).fderiv v

private theorem graphTrialVector_fst_of_lift {ψ : ST → ℝ} {q : Point}
    (hψ : DifferentiableAt ℝ ψ q.1) (δ : ℝ) (v : ST) :
    (graphTrialVector δ (fun w : Point ↦ ψ w.1) v q).1 = graphPhysicalVector ψ v q.1 := by
  unfold graphTrialVector graphPhysicalVector phaseGraphSlope acousticFieldDeriv trialClockField
  dsimp only
  rw [fderiv_lift_at hψ, fderiv_lift_at hψ, one_mul]

private theorem lorentzPair_eq_graphWaveTrace {U V : ST → ℝ} {p : ST}
    (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    lorentzPair (fun t x ↦ U (t, x)) (fun t x ↦ V (t, x)) p.1 p.2 =
      graphWaveTrace (fun v ↦ fderiv ℝ U p v * fderiv ℝ V p v) := by
  have ht (f : ST → ℝ) (hf : DifferentiableAt ℝ f p) :
      deriv (fun t ↦ f (t, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  have hx (f : ST → ℝ) (hf : DifferentiableAt ℝ f p) (v : Space) :
      fderiv ℝ (fun x ↦ f (p.1, x)) p.2 v = fderiv ℝ f p (0, v) := by
    have hline := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
    exact DFunLike.congr_fun (hf.hasFDerivAt.comp p.2 hline).fderiv v
  rw [lorentzPair, ht U hU, ht V hV, ← sum_directional_deriv_mul_eq_inner_gradient]
  simp only [graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, hx U hU, hx V hV]

private theorem contDiffAt_graphPhysicalVector_one {ψ : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ z) (hw : phaseGraphSlope 1 ψ z ≠ 0) (v : ST) :
    ContDiffAt ℝ 1 (graphPhysicalVector ψ v) z := by
  have hψ₁ : ContDiffAt ℝ 1 ψ z := hψ.of_le (by simp)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ ψ) z := hψ.fderiv_right le_rfl
  have hs : 1 + fderiv ℝ ψ z (1, 0) ≠ 0 := by
    simpa only [phaseGraphSlope, one_mul] using hw
  change ContDiffAt ℝ 1 (fun y : ST ↦
    ((v.1 - fderiv ℝ ψ y (0, v.2 + v.1 • y.2)) /
      (Real.exp (-(y.1 + ψ y)) * (1 + 1 * fderiv ℝ ψ y (1, 0))),
      (Real.exp (-(y.1 + ψ y)))⁻¹ • (v.2 + v.1 • y.2))) z
  simp only [one_mul]
  fun_prop (disch := first | exact hs | exact Real.exp_ne_zero _ |
    exact mul_ne_zero (Real.exp_ne_zero _) hs)

/-- On an inverse graph chart the lifted graph acoustic residual equals the
Cartesian phase operator. The inverse relation is local in physical spacetime. -/
theorem graphTrialAcoustic_eq_phaseOperator_of_inverse {α δ : ℝ}
    {ψ A : ST → ℝ} {p : ST} (ht : p.1 < 0)
    (hA : ContDiffAt ℝ 2 A p) :
    let X := physicalGraphCoordinates A
    let z := X p
    ContDiffAt ℝ 2 ψ z → phaseGraphSlope 1 ψ z ≠ 0 →
    phaseLorentzSquare (fun t x ↦ A (t, x)) p.1 p.2 ≠ 0 →
    (∀ᶠ q in 𝓝 p, A q + ψ (X q) = (physicalToSimilarity q).1) →
    graphTrialAcoustic α δ (fun q : Point ↦ ψ q.1) (z, 0) =
      phaseOperator α δ (fun t x ↦ A (t, x)) p.1 p.2 := by
  intro X z hψ hw hMne hgraph
  let V := graphPhysicalVector ψ
  let Ψ : Point → ℝ := fun q ↦ ψ q.1
  let M : ST → ℝ := fun y ↦ graphWaveTrace (fun v ↦ (V v y).1 ^ 2)
  have hX : ContDiffAt ℝ 2 X p := by
    have ht' := (neg_pos.mpr ht).ne'
    change ContDiffAt ℝ 2 (fun q : ST ↦ (A q, (-q.1)⁻¹ • q.2)) p
    exact hA.prodMk (((contDiffAt_fst (p := p)).neg.inv ht').smul contDiffAt_snd)
  have hnearψ := hψ.eventually (by simp)
  have hnearw : ∀ᶠ y in 𝓝 z, phaseGraphSlope 1 ψ y ≠ 0 := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ ψ) z := hψ.fderiv_right le_rfl
    have hc : ContinuousAt (phaseGraphSlope 1 ψ) z := by
      change ContinuousAt (fun y : ST ↦ 1 + 1 * fderiv ℝ ψ y (1, 0)) z
      simp only [one_mul]
      exact continuousAt_const.add (hD.continuousAt.clm_apply continuousAt_const)
    exact hc.eventually_ne hw
  have hX' (v : ST) :
      (fun q ↦ fderiv ℝ X q v) =ᶠ[𝓝 p] fun q ↦ V v (X q) := by
    filter_upwards [hA.eventually (by simp), hX.continuousAt.tendsto.eventually hnearψ,
      hX.continuousAt.tendsto.eventually hnearw,
      (continuous_fst.continuousAt (x := p)).eventually_lt continuousAt_const ht,
      eventually_eventually_nhds.mpr hgraph] with q hAq hψq hwq htq hq
    have htq' := (neg_pos.mpr htq).ne'
    have hneg : DifferentiableAt ℝ (fun r : ST ↦ -r.1) q := differentiableAt_fst.neg
    have hy : DifferentiableAt ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q :=
      (hneg.inv htq').smul differentiableAt_snd
    have hd := (hAq.differentiableAt (by simp)).hasFDerivAt.prodMk hy.hasFDerivAt
    change HasFDerivAt X _ q at hd
    have hs : -q.1 = Real.exp (-(A q + ψ (X q))) := by
      rw [hq.self_of_nhds]
      simpa only [physicalToSimilarity, neg_neg] using (Real.exp_log (neg_pos.mpr htq)).symm
    have hsnd : fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v =
        (-q.1)⁻¹ • (v.2 + v.1 • (X q).2) := by
      have hsim : DifferentiableAt ℝ (physicalToSimilarity (E := Space)) q := by
        unfold physicalToSimilarity
        exact ((hneg.log htq').neg).prodMk hy
      rw [show fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v =
        (fderiv ℝ physicalToSimilarity q v).2 from
          DFunLike.congr_fun hsim.hasFDerivAt.snd.fderiv v,
        fderiv_physicalToSimilarity_apply htq]
      rfl
    rw [hd.fderiv]
    change (fderiv ℝ A q v, fderiv ℝ (fun q : ST ↦ (-q.1)⁻¹ • q.2) q v) = _
    rw [hsnd, fderiv_physical_graph_phase_apply htq (hAq.differentiableAt (by simp))
      (hψq.differentiableAt (by simp)) hwq hq]
    change (_, _) = graphPhysicalVector ψ v (X q)
    unfold graphPhysicalVector
    dsimp only
    have hscale : Real.exp (-((X q).1 + ψ (X q))) = -q.1 := hs.symm
    rw [hscale]
    rfl
  have hfirst (v : ST) :
      (fun q ↦ fderiv ℝ A q v) =ᶠ[𝓝 p] fun q ↦ (V v (X q)).1 := by
    filter_upwards [hX' v, hX.eventually (by simp)] with q hq hXq
    calc
      _ = (fderiv ℝ X q v).1 :=
        DFunLike.congr_fun ((hXq.differentiableAt (by simp)).hasFDerivAt.fst.fderiv) v
      _ = _ := congrArg Prod.fst hq
  have hnear (v : ST) :
      (fun q ↦ (graphTrialVector δ Ψ v q).1) =ᶠ[𝓝 ((z, 0) : Point)]
        fun q ↦ V v q.1 :=
    (continuous_fst.continuousAt.tendsto.eventually hnearψ).mono fun _ hy ↦
      graphTrialVector_fst_of_lift (hy.differentiableAt (by simp)) δ v
  have hM : ContDiffAt ℝ 1 M z := by
    have h (v : ST) : ContDiffAt ℝ 1 (fun y ↦ (V v y).1 ^ 2) z :=
      (contDiffAt_graphPhysicalVector_one hψ hw v).fst.pow 2
    unfold M graphWaveTrace
    exact (h _).sub (ContDiffAt.sum fun _ _ ↦ h _)
  have hmassCart :
      (fun q ↦ phaseLorentzSquare (fun t x ↦ A (t, x)) q.1 q.2) =ᶠ[𝓝 p] M ∘ X := by
    have hAll := Filter.eventually_all.mpr
      (fun i : Fin 4 ↦ hfirst (spacetimeBasisDirection i))
    filter_upwards [hAll, hA.eventually (by simp)] with q hq hAq
    have hd := hAq.differentiableAt (by simp)
    rw [← lorentz_pair_self, lorentzPair_eq_graphWaveTrace hd hd]
    simp only [M, Function.comp_apply, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk, pow_two]
    rw [← spacetimeBasisDirection_zero, hq 0]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : spacetimeBasisDirection i.succ = (0, EuclideanSpace.basisFun (Fin 3) ℝ i) :=
        by rw [spacetimeBasisDirection_succ, EuclideanSpace.basisFun_apply]; rfl
      rw [← hi, hq i.succ]
  have hmassLift : graphTrialMassSq δ Ψ =ᶠ[𝓝 ((z, 0) : Point)] M ∘ Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hnearψ] with q hq
    have hv (v : ST) : (graphTrialVector δ Ψ v q).1 = V v q.1 :=
      graphTrialVector_fst_of_lift (hq.differentiableAt (by simp)) δ v
    simp only [M, graphTrialMassSq, Function.comp_apply, hv]
  have hMass : graphTrialMassSq δ Ψ (z, 0) =
      phaseLorentzSquare (fun t x ↦ A (t, x)) p.1 p.2 :=
    hmassLift.eq_of_nhds.trans hmassCart.eq_of_nhds.symm
  have hsecond (v : ST) :
      acousticFieldDeriv (graphTrialVector δ Ψ v)
        (acousticFieldDeriv (graphTrialVector δ Ψ v) (fun q ↦ q.1.1)) (z, 0) =
      fderiv ℝ (fun q ↦ fderiv ℝ A q v) p v := by
    have hh : acousticFieldDeriv (graphTrialVector δ Ψ v) (fun q ↦ q.1.1) =ᶠ[𝓝 ((z, 0) : Point)]
        fun q ↦ (V v q.1).1 := by
      filter_upwards [hnear v] with q hq
      change fderiv ℝ (fun r : Point ↦ r.1.1) q (graphTrialVector δ Ψ v q) = _
      rw [fderiv_lift_at differentiableAt_fst, hasFDerivAt_fst.fderiv]
      exact congrArg Prod.fst hq
    have hv := (contDiffAt_graphPhysicalVector_one hψ hw v).fst.differentiableAt_one
    change fderiv ℝ (acousticFieldDeriv (graphTrialVector δ Ψ v) (fun q ↦ q.1.1))
      (z, 0) (graphTrialVector δ Ψ v (z, 0)) = _
    rw [hh.fderiv_eq, fderiv_lift_at (q := (z, 0)) hv, (hnear v).eq_of_nhds,
      (hfirst v).fderiv_eq]
    change fderiv ℝ (fun y ↦ (V v y).1) z (V v z) =
      fderiv ℝ ((fun y ↦ (V v y).1) ∘ X) p v
    rw [fderiv_comp p hv (hX.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, (hX' v).eq_of_nhds]
  have hwave : graphTrialWave δ Ψ (fun q ↦ q.1.1) (z, 0) =
      waveOperator (fun t x ↦ A (t, x)) p.1 p.2 := by
    have hh : ContDiffAt ℝ 2 (Function.uncurry (fun t x ↦ A (t, x))) (p.1, p.2) := hA
    rw [waveOperator_eq_directional_trace hh, graphTrialWave, funext hsecond]
    rfl
  have hpLog : DifferentiableAt ℝ (fun y ↦ Real.log (M y)) z :=
    hM.differentiableAt_one.log (hmassCart.eq_of_nhds.symm.trans_ne hMne)
  have hlogLift : (fun q ↦ Real.log (graphTrialMassSq δ Ψ q)) =ᶠ[𝓝 (z, 0)]
      fun q ↦ Real.log (M q.1) := hmassLift.fun_comp Real.log
  have hlogCart : (fun q ↦ Real.log (phaseLorentzSquare
      (fun t x ↦ A (t, x)) q.1 q.2)) =ᶠ[𝓝 p] (fun y ↦ Real.log (M y)) ∘ X :=
    hmassCart.fun_comp Real.log
  have hlogD := hpLog.comp p (hX.differentiableAt (by simp))
  have hpair : graphTrialPhasePair δ Ψ (fun q ↦ Real.log (graphTrialMassSq δ Ψ q)) (z, 0) =
      lorentzPair (fun t x ↦ Real.log (phaseLorentzSquare (fun s y ↦ A (s, y)) t x))
        (fun t x ↦ A (t, x)) p.1 p.2 := by
    rw [lorentzPair_eq_graphWaveTrace (hlogD.congr_of_eventuallyEq hlogCart)
      (hA.differentiableAt (by simp)), graphTrialPhasePair]
    congr 1
    funext v
    unfold acousticFieldDeriv
    rw [(hnear v).eq_of_nhds, hlogLift.fderiv_eq, hlogCart.fderiv_eq,
      fderiv_lift_at (q := (z, 0)) hpLog, fderiv_comp p hpLog (hX.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, (hX' v).eq_of_nhds, (hfirst v).eq_of_nhds, mul_comm]
    rw [show (graphTrialVector δ Ψ v (z, 0)).1 = V v z from (hnear v).eq_of_nhds]
  change graphTrialAcoustic α δ Ψ (z, 0) = _
  rw [graphTrialAcoustic, phaseOperator, hMass, hwave, hpair]

private theorem outerSimilarityGraph_at_physical {α L : ℝ} (G : ℝ × ℝ × Space → ℝ)
    {q : ST} (ht : q.1 < 0) (hx : q.2 ≠ 0) (a : ℝ) :
    outerSimilarityGraph α L G (a, (physicalToSimilarity q).2) =
      α * G (a, (nullPlaneCoords (α * L) (-q.1) ‖q.2‖).2, (sphereNormalize q.2 : Space)) +
        (physicalToSimilarity q).1 - (nullPlaneCoords (α * L) (-q.1) ‖q.2‖).1 := by
  let T := -q.1
  have hT : 0 < T := neg_pos.mpr ht
  have hr : 0 < ‖q.2‖ := norm_pos_iff.mpr hx
  have hnorm : ‖(physicalToSimilarity q).2‖ = ‖q.2‖ / T := by
    change ‖T⁻¹ • q.2‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le), div_eq_inv_mul]
  have hang : sphereNormalize ((physicalToSimilarity q).2) = sphereNormalize q.2 := by
    change sphereNormalize (T⁻¹ • q.2) = _
    have he : T⁻¹ • q.2 = (‖q.2‖ / T) • (sphereNormalize q.2 : Space) := by
      rw [coe_sphereNormalize_of_ne_zero hx, smul_smul]
      congr 1
      field_simp [hT.ne', hr.ne']
    rw [he, sphereNormalize_pos_smul _ (div_pos hr hT)]
  have hκ : (nullPlaneCoords (α * L) 1 (‖q.2‖ / T)).2 =
      (nullPlaneCoords (α * L) T ‖q.2‖).2 := by
    change (1 - ‖q.2‖ / T) / (α * L * (1 + ‖q.2‖ / T)) =
      (T - ‖q.2‖) / (α * L * (T + ‖q.2‖))
    rw [show 1 - ‖q.2‖ / T = (T - ‖q.2‖) / T by field_simp [hT.ne'],
      show 1 + ‖q.2‖ / T = (T + ‖q.2‖) / T by field_simp [hT.ne'],
      ← mul_div_assoc, div_div_div_cancel_right₀ hT.ne']
  have hlog : Real.log (1 + ‖q.2‖ / T) = Real.log (T + ‖q.2‖) - Real.log T := by
    rw [show 1 + ‖q.2‖ / T = (T + ‖q.2‖) / T by field_simp [hT.ne'],
      Real.log_div (add_pos hT hr).ne' hT.ne']
  unfold outerSimilarityGraph
  rw [hnorm, hang, hκ, hlog]
  change _ = _ + -Real.log T - -Real.log (T + ‖q.2‖)
  ring

/-- In the regular outer chart, the lifted phase residual is the scaled
residual times the actual scalar prefactor. This identity also holds at the
light cone. -/
theorem graphTrialAcoustic_eq_outerPhaseOperator {α L δ T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize x : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hT : 0 < T) (hx : x ≠ 0) :
    let k := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (k.1, k.2, (ang : Space))
    let q := (a y, y.2)
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let ψ := outerSimilarityGraph α L G
    let z := physicalGraphCoordinates (Function.uncurry A) (-T, x)
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G q.1 k.2 ang e
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 a y → ContDiffAt ℝ 2 ψ z →
    phaseGraphSlope 1 ψ z ≠ 0 →
    (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G q.1 k.2 ang →
    graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) (z, 0) =
      acousticOuterPrefactor α L k.2 (acousticOuterFirst j) *
        scaledAcousticGraphRhs α L δ G q.1 k.2 ang := by
  intro k ang y q A ψ z j hG ha hψ hw hgraph hGw hN
  have ht := neg_lt_zero.mpr hT
  have hq : 0 < T + ‖x‖ := hT.trans_le (le_add_of_nonneg_right (norm_nonneg x))
  have hlam := (mul_pos hα hL).ne'
  let Y : ST → ℝ × ℝ × Space := fun p ↦
    ((nullPlaneCoords (α * L) (-p.1) ‖p.2‖).1,
      (nullPlaneCoords (α * L) (-p.1) ‖p.2‖).2, (sphereNormalize p.2 : Space))
  have hY : ContDiffAt ℝ 2 Y (-T, x) := by
    have hn : ContDiffAt ℝ 2 (fun p : ST ↦ ‖p.2‖) (-T, x) :=
      (contDiffAt_norm ℝ hx).comp (-T, x) contDiffAt_snd
    have hk₀ := contDiffAt_nullPlaneCoords (n := 2) (T := -(-T)) (r := ‖x‖) hlam
      (by simpa only [neg_neg] using hq.ne')
    have hk := hk₀.comp ((-T, x) : ST) ((contDiffAt_fst.neg).prodMk hn)
    have hang₀ : ContDiffAt ℝ 2 (fun w : Space ↦ (sphereNormalize w : Space)) x :=
      (contDiffAt_sphereNormalize hx).of_le (by simp)
    have hang := hang₀.comp ((-T, x) : ST) contDiffAt_snd
    exact hk.fst.prodMk (hk.snd.prodMk hang)
  have hy : Y (-T, x) = y := by simp only [Y, y, k, ang, neg_neg]
  have hA : ContDiffAt ℝ 2 (Function.uncurry A) (-T, x) := by
    rw [← hy] at ha
    exact ha.comp (-T, x) hY
  have hYt : Tendsto Y (𝓝 (-T, x)) (𝓝 y) := hy ▸ hY.continuousAt
  have hgeom : ∀ᶠ p in 𝓝 ((-T, x) : ST), Function.uncurry A p +
      ψ (physicalGraphCoordinates (Function.uncurry A) p) = (physicalToSimilarity p).1 := by
    filter_upwards [hYt.eventually hgraph,
      continuousAt_fst.eventually_lt continuousAt_const ht,
      continuousAt_snd.eventually_ne hx] with p hp htp hxp
    rw [show ψ (physicalGraphCoordinates (Function.uncurry A) p) =
        outerSimilarityGraph α L G (Function.uncurry A p, (physicalToSimilarity p).2) from rfl,
      outerSimilarityGraph_at_physical G htp hxp]
    change a (Y p) + (α * G (a (Y p), (Y p).2) +
      (physicalToSimilarity p).1 - (Y p).1) = _
    linarith only [hp]
  have hM := (phaseGraph_lorentzSquare hα hL hLam₁ hq hx
      (ha.of_le (by simp)) (hG.differentiableAt (by simp)) hGw.ne' hgraph).2.mpr hN
  rw [graphTrialAcoustic_eq_phaseOperator_of_inverse ht hA hψ hw hM.ne' hgeom]
  have hs := scaled_acoustic_graph_eq (δ := δ) hα hL hLam₁ hq hx hG ha hgraph hGw hN
  change phaseGraphMetricNumerator α L G q.1 k.2 ang * phaseOperator α δ A (-T) x /
    (2 * phaseGraphSlope α G q) = _ at hs
  rw [← hs]
  have hnum : acousticOuterNumerator α L k.2 (acousticOuterFirst j) =
      phaseGraphMetricNumerator α L G q.1 k.2 ang :=
    scaledAcousticGraphJet_numerator_eq he (hG.differentiableAt (by simp))
  change phaseOperator α δ A (-T) x = _ * _
  rw [acousticOuterPrefactor, hnum]
  change _ = (2 * phaseGraphSlope α G q / phaseGraphMetricNumerator α L G q.1 k.2 ang) * _
  field_simp [hGw.ne', hN.ne']

/-- The outer phase operator evaluated at a fixed similarity point.
The local inverse in Cartesian coordinates is constructed from the outer graph. -/
theorem graphTrialAcoustic_eq_outerPhaseOperator_at {α L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0) :
    let ψ := outerSimilarityGraph α L G
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G z.1 κ ang e
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 ψ z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) (z, 0) =
      acousticOuterPrefactor α L κ (acousticOuterFirst j) *
        scaledAcousticGraphRhs α L δ G z.1 κ ang := by
  intro ψ κ ang q j hG hψ hw hN
  let T := Real.exp (-(z.1 + ψ z))
  let x := T • z.2
  have hT : 0 < T := Real.exp_pos _
  have hx : x ≠ 0 := smul_ne_zero hT.ne' hy
  have hq : 0 < T + ‖x‖ := hT.trans_le (le_add_of_nonneg_right (norm_nonneg x))
  have hsim : physicalToSimilarity ((-T, x) : ST) = (z.1 + ψ z, z.2) :=
    physicalToSimilarity_similarityToPhysical (z.1 + ψ z, z.2)
  have hang : sphereNormalize x = ang := by
    have heq : x = (T * ‖z.2‖) • (ang : Space) := by
      change T • z.2 = _
      rw [coe_sphereNormalize_of_ne_zero hy, smul_smul]
      congr 1
      field_simp [(norm_pos_iff.mpr hy).ne']
    rw [heq, sphereNormalize_pos_smul _ (mul_pos hT (norm_pos_iff.mpr hy))]
  have hκ : (nullPlaneCoords (α * L) T ‖x‖).2 = κ := by
    change (T - ‖T • z.2‖) / (α * L * (T + ‖T • z.2‖)) = _
    rw [norm_smul, Real.norm_of_nonneg hT.le,
      show T - T * ‖z.2‖ = T * (1 - ‖z.2‖) by ring,
      show α * L * (T + T * ‖z.2‖) = T * (α * L * (1 + ‖z.2‖)) by ring,
      mul_div_mul_left _ _ hT.ne']
    rfl
  let k := nullPlaneCoords (α * L) T ‖x‖
  have hbase : z.1 + α * G q = k.1 := by
    have h := outerSimilarityGraph_at_physical (α := α) (L := L) G (q := ((-T, x) : ST))
      (neg_lt_zero.mpr hT) hx z.1
    rw [hsim] at h
    change ψ z = α * G (z.1, (nullPlaneCoords (α * L) (-(-T)) ‖x‖).2,
      (sphereNormalize x : Space)) + (z.1 + ψ z) -
        (nullPlaneCoords (α * L) (-(-T)) ‖x‖).1 at h
    rw [neg_neg, hκ, hang] at h
    linarith only [h]
  obtain ⟨a, ha₀, ha, hgraph, _⟩ := exists_phase_graph_inverse_at (n := 2)
    (by simp) hG hbase hw.ne'
  let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  have hy' : (k.1, k.2, (sphereNormalize x : Space)) = (k.1, κ, (ang : Space)) := by
    change (k.1, (nullPlaneCoords (α * L) T ‖x‖).2, (sphereNormalize x : Space)) = _
    rw [hκ, hang]
  have ha' : a (k.1, k.2, (sphereNormalize x : Space)) = z.1 := by rw [hy', ha₀]
  have hA : A (-T) x = z.1 := by
    unfold A nullPullback phaseGraphChartProfile
    rw [neg_neg]
    exact ha'
  have hz : physicalGraphCoordinates (Function.uncurry A) (-T, x) = z := by
    apply Prod.ext hA
    have hh := congrArg Prod.snd hsim
    exact hh
  have hpoint : (a (k.1, k.2, (sphereNormalize x : Space)), k.2,
      (sphereNormalize x : Space)) = q := by
    rw [hy', ha₀]
    rw [show k.2 = κ from hκ, hang]
  have hG' : ContDiffAt ℝ 2 G
      (a (k.1, k.2, (sphereNormalize x : Space)), k.2, (sphereNormalize x : Space)) :=
    hpoint.symm ▸ hG
  have hws := phaseGraphSlope_one_outerSimilarityGraph hy (mul_ne_zero hα.ne' hL.ne')
    (hG.differentiableAt (by simp))
  have h := graphTrialAcoustic_eq_outerPhaseOperator (δ := δ) (G := G) (a := a)
    (e := e) (hang.symm ▸ he) hα hL hLam₁ hT hx hG' (hy'.symm ▸ ha) (hz.symm ▸ hψ)
    (hz.symm ▸ (hws.trans_ne hw.ne')) (hy'.symm ▸ hgraph) (hpoint.symm ▸ hw)
    (by
      change 0 < phaseGraphMetricNumerator α L G
        (a (k.1, k.2, (sphereNormalize x : Space))) k.2 (sphereNormalize x)
      rwa [ha', show k.2 = κ from hκ, hang])
  change graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1)
    (physicalGraphCoordinates (Function.uncurry A) (-T, x), 0) =
    acousticOuterPrefactor α L k.2 (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) G (a (k.1, k.2, (sphereNormalize x : Space))) k.2 (sphereNormalize x) e)) *
      scaledAcousticGraphRhs α L δ G (a (k.1, k.2, (sphereNormalize x : Space))) k.2 (sphereNormalize x) at h
  simpa only [hz, ha₀, show k.2 = κ from hκ, hang, j] using h

/-- In the common chart the trial phase residual also equals the interior
residual with its own scalar prefactor and covariant Hessian. -/
theorem graphTrialAcoustic_eq_interiorPhaseOperator_on_overlap {α L δ σ C : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0) :
    let ψ := outerSimilarityGraph α L G
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G z.1 κ ang e
    let p := acousticOverlapBallFirst α κ σ j
    let H := acousticOverlapBallSecond α κ σ C j
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 ψ z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    κ ≠ 0 → ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ →
    C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ →
    graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) (z, 0) =
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H := by
  intro ψ κ ang q j p H hG hψ hw hN hκ hd hσ hC
  have hn : j.numerator α L κ ≠ 0 :=
    (scaledAcousticGraphJet_numerator_eq he (hG.differentiableAt (by simp))).trans_ne hN.ne'
  rw [graphTrialAcoustic_eq_outerPhaseOperator_at he hα hL hLam₁ hy hG hψ hw hN,
    ← scaledAcousticGraphJet_scaledRhs_eq he hG hd hw.ne']
  exact (acoustic_overlap_phase_residual j hα.ne' hκ hd hσ hC hn hw.ne').symm

/-- The lifted acoustic residual depends only on the local graph germ. -/
theorem graphTrialAcoustic_congr {α δ : ℝ} {ψ φ : Point → ℝ} {z : Point}
    (h : ψ =ᶠ[𝓝 z] φ) :
    graphTrialAcoustic α δ ψ z = graphTrialAcoustic α δ φ z := by
  have hv (v : ST) : graphTrialVector δ ψ v =ᶠ[𝓝 z] graphTrialVector δ φ v := by
    filter_upwards [h, h.fderiv (𝕜 := ℝ)] with q hval hD
    unfold graphTrialVector acousticFieldDeriv
    rw [hval, hD]
  have hf (v : ST) {U V : Point → ℝ} (hu : U =ᶠ[𝓝 z] V) :
      acousticFieldDeriv (graphTrialVector δ ψ v) U =ᶠ[𝓝 z]
        acousticFieldDeriv (graphTrialVector δ φ v) V := by
    filter_upwards [hv v, hu.fderiv (𝕜 := ℝ)] with q hvec hD
    unfold acousticFieldDeriv
    rw [hvec, hD]
  have hm : graphTrialMassSq δ ψ =ᶠ[𝓝 z] graphTrialMassSq δ φ := by
    have hall := Filter.eventually_all.mpr (fun i : Fin 4 ↦ hv (spacetimeBasisDirection i))
    filter_upwards [hall] with q hq
    simp only [graphTrialMassSq, graphWaveTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← spacetimeBasisDirection_zero, hq 0]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : spacetimeBasisDirection i.succ = (0, EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      rw [spacetimeBasisDirection_succ, EuclideanSpace.basisFun_apply]
      rfl
    rw [← hi, hq i.succ]
  have hw : graphTrialWave δ ψ (fun q ↦ q.1.1) z =
      graphTrialWave δ φ (fun q ↦ q.1.1) z := by
    unfold graphTrialWave
    exact congrArg graphWaveTrace (funext fun v ↦ (hf v (hf v EventuallyEq.rfl)).eq_of_nhds)
  have hpair : graphTrialPhasePair δ ψ (fun q ↦ Real.log (graphTrialMassSq δ ψ q)) z =
      graphTrialPhasePair δ φ (fun q ↦ Real.log (graphTrialMassSq δ φ q)) z := by
    unfold graphTrialPhasePair
    apply congrArg graphWaveTrace
    funext v
    have hl : (fun q ↦ Real.log (graphTrialMassSq δ ψ q)) =ᶠ[𝓝 z]
        fun q ↦ Real.log (graphTrialMassSq δ φ q) := hm.fun_comp Real.log
    rw [(hv v).eq_of_nhds, (hf v hl).eq_of_nhds]
  rw [graphTrialAcoustic, graphTrialAcoustic, hm.eq_of_nhds, hw, hpair]

/-- Express an interior profile in regular null coordinates on the punctured
timelike ball by subtracting the hyperbolic radius and dividing by alpha. -/
@[expose] noncomputable def acousticInteriorPolarProfile (α L : ℝ) (g : ST → ℝ)
    (q : ℝ × ℝ × Space) : ℝ :=
  let r := (1 - α * L * q.2.1) / (1 + α * L * q.2.1)
  (g (q.1, similarityToHyperboloid (r • q.2.2)) -
    (Real.log (1 + r) - Real.log (1 - r)) / 2) / α

/-- The regular null representation built from an interior profile gives the
same similarity displacement at every nonaxis point inside the cone. -/
theorem interiorSimilarityGraph_eq_outerSimilarityGraph_polar
    {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (g : ST → ℝ) {z : ST}
    (hy : z.2 ≠ 0) (hr : ‖z.2‖ < 1) :
    interiorSimilarityGraph g z = outerSimilarityGraph α L (acousticInteriorPolarProfile α L g) z := by
  apply interiorSimilarityGraph_eq_outerSimilarityGraph hr
  let r := ‖z.2‖
  let κ := (nullPlaneCoords (α * L) 1 r).2
  have hlam : α * L ≠ 0 := mul_ne_zero hα.ne' hL.ne'
  have hden : 1 + r ≠ 0 := by dsimp [r]; positivity
  have hκ : α * L * κ = (1 - r) / (1 + r) := by
    change α * L * ((1 - r) / (α * L * (1 + r))) = _
    field_simp [hlam, hden]
  have hrad : (1 - α * L * κ) / (1 + α * L * κ) = r := by
    rw [hκ]
    have hp : 0 < 1 + (1 - r) / (1 + r) :=
      add_pos_of_pos_of_nonneg (by simp) (div_nonneg (sub_nonneg.mpr hr.le)
        (by dsimp [r]; positivity))
    apply (div_eq_iff hp.ne').2
    field_simp [hden]
    ring
  have hang : r • (sphereNormalize z.2 : Space) = z.2 := by
    rw [coe_sphereNormalize_of_ne_zero hy, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]
  change _ = α * acousticInteriorPolarProfile α L g (z.1, κ, (sphereNormalize z.2 : Space)) + _
  unfold acousticInteriorPolarProfile
  dsimp only
  rw [hrad, hang, mul_div_cancel₀ _ hα.ne']
  ring

/-- An actual interior graph has the ball phase operator wherever its
hyperbolic radius relation identifies its graph germ with the outer chart. -/
theorem graphTrialAcoustic_eq_interiorPhaseOperator_of_chart_relation {α L δ σ C : ℝ}
    {g : ST → ℝ} {G : ℝ × ℝ × Space → ℝ} {z : ST}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    (hchart : ∀ᶠ y in 𝓝 z, ‖y.2‖ < 1 ∧ g (y.1, similarityToHyperboloid y.2) =
      α * G (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2, (sphereNormalize y.2 : Space)) +
        (Real.log (1 + ‖y.2‖) - Real.log (1 - ‖y.2‖)) / 2) :
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G z.1 κ ang e
    let p := acousticOverlapBallFirst α κ σ j
    let H := acousticOverlapBallSecond α κ σ C j
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 (interiorSimilarityGraph g) z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    κ ≠ 0 → ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ →
    C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ →
    graphTrialAcoustic α δ (fun w : Point ↦ interiorSimilarityGraph g w.1) (z, 0) =
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H := by
  intro κ ang q j p H hG hg hw hN hκ hd hσ hC
  have hm : interiorSimilarityGraph g =ᶠ[𝓝 z] outerSimilarityGraph α L G :=
    hchart.mono fun _ h ↦ interiorSimilarityGraph_eq_outerSimilarityGraph h.1 h.2
  have hl : (fun w : Point ↦ interiorSimilarityGraph g w.1) =ᶠ[𝓝 (z, 0)]
      fun w ↦ outerSimilarityGraph α L G w.1 := by
    have hfst : Tendsto (Prod.fst : Point → ST) (𝓝 (z, 0)) (𝓝 z) :=
      continuous_fst.continuousAt
    exact hfst.eventually hm
  rw [graphTrialAcoustic_congr hl]
  exact graphTrialAcoustic_eq_interiorPhaseOperator_on_overlap he hα hL hLam₁ hy
    hG (hg.congr_of_eventuallyEq hm.symm) hw hN hκ hd hσ hC

/-- On the punctured interior ball the polar jets of an interior graph
recover its physical phase operator. -/
theorem graphTrialAcoustic_eq_interiorPhaseOperator_polar {α L δ σ C : ℝ}
    {g : ST → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0) (hr : ‖z.2‖ < 1) :
    let G := acousticInteriorPolarProfile α L g
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G z.1 κ ang e
    let p := acousticOverlapBallFirst α κ σ j
    let H := acousticOverlapBallSecond α κ σ C j
    ContDiffAt ℝ 2 G q → ContDiffAt ℝ 2 (interiorSimilarityGraph g) z →
    0 < phaseGraphSlope α G q → 0 < phaseGraphMetricNumerator α L G z.1 κ ang →
    κ ≠ 0 → ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ →
    C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ →
    graphTrialAcoustic α δ (fun w : Point ↦ interiorSimilarityGraph g w.1) (z, 0) =
      (seedSlope p / seedSpacelike p) * acousticInteriorResidual α δ p H := by
  intro G κ ang q j p H hG hg hw hN hκ hd hσ hC
  have hnorm : ContinuousAt (fun y : ST ↦ ‖y.2‖) z := continuous_snd.norm.continuousAt
  have hm : interiorSimilarityGraph g =ᶠ[𝓝 z] outerSimilarityGraph α L G := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy,
      hnorm.eventually_lt continuousAt_const hr] with y hy' hr'
    exact interiorSimilarityGraph_eq_outerSimilarityGraph_polar hα hL g hy' hr'
  have hfst : Tendsto (Prod.fst : Point → ST) (𝓝 (z, 0)) (𝓝 z) :=
    continuous_fst.continuousAt
  have hh : (fun w : Point ↦ interiorSimilarityGraph g w.1) =ᶠ[𝓝 (z, 0)]
      fun w ↦ outerSimilarityGraph α L G w.1 := hfst.eventually hm
  rw [graphTrialAcoustic_congr hh]
  exact graphTrialAcoustic_eq_interiorPhaseOperator_on_overlap he hα hL hLam₁ hy
    hG (hg.congr_of_eventuallyEq hm.symm) hw hN hκ hd hσ hC

/-- The phase residual differentiated along an affine graph path at zero
scale. Both time-derivative slots of the variation are unshifted. -/
theorem hasDerivAt_graphTrialAcoustic_affine {α δ : ℝ} {ψ u : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ z) (hu : ContDiffAt ℝ 2 u z)
    (hs : 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0)
    (hm : let j := trialDegreeJet δ rate trialChartDirection 0 ψ z
          trialAcousticMassSq (z, j.1, j.2.1) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ graphTrialAcoustic α δ
      (fun q : Point ↦ ψ q.1 + s * u q.1) (z, 0))
      (graphTrialShiftedPhaseLinearization α δ 0 ψ u z) 0 := by
  let J := trialDegreeJet δ rate trialChartDirection 0 ψ z
  let V := trialDegreeJet 0 rate trialChartDirection 1 u z
  have hj : HasDerivAt (fun s : ℝ ↦ J + s • V) V 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add J
  have hbase : HasFDerivAt (graphTrialAcousticJetMap α δ z)
      (fderiv ℝ (graphTrialAcousticJetMap α δ z) J) (J + (0 : ℝ) • V) := by
    simpa only [zero_smul, add_zero] using
      (analyticAt_graphTrialAcousticJetMap α δ z J hs hm).differentiableAt.hasFDerivAt
  apply (hbase.comp_hasDerivAt 0 hj).congr_of_eventuallyEq
  have hJ : Continuous (fun s : ℝ ↦ J + s • V) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsNear : ∀ᶠ s in 𝓝 (0 : ℝ), 1 + (J + s • V).2.1 0 ≠ 0 := by
    have hc : ContinuousAt (fun s : ℝ ↦ 1 + (J + s • V).2.1 0) 0 :=
      (continuous_const.add (continuous_pi_iff.mp hJ.snd.fst 0)).continuousAt
    exact hc.eventually_ne (by simpa only [zero_smul, add_zero] using hs)
  have hmNear : ∀ᶠ s in 𝓝 (0 : ℝ),
      trialAcousticMassSq (z, (J + s • V).1, (J + s • V).2.1) ≠ 0 := by
    have hzero : J + (0 : ℝ) • V = J := by simp only [zero_smul, add_zero]
    have hc : ContinuousAt (fun s : ℝ ↦
        trialAcousticMassSq (z, (J + s • V).1, (J + s • V).2.1)) 0 :=
      (continuousAt_trial_mass (z := z) hs).comp_of_eq hJ.continuousAt hzero
    exact hc.eventually_ne (by rw [hzero]; exact hm)
  filter_upwards [hsNear, hmNear] with s hss hms
  let g : ST → ℝ := fun y ↦ ψ y + s * u y
  have hg : ContDiffAt ℝ 2 g z := hψ.add (hu.const_smul s)
  have hl : ContDiffAt ℝ 2 (fun q : Point ↦ g q.1) (z, 0) := hg.comp (z, 0) contDiffAt_fst
  have hj' : trialClockJet δ rate trialChartDirection (fun q : Point ↦ g q.1) (z, 0) =
      J + s • V := (clockJet_of_independent δ hg).trans (degreeJet_zero_affine hψ hu δ s)
  have hsl : 1 + acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
      (fun q : Point ↦ g q.1) (z, 0) ≠ 0 := by
    have h0 := congrArg (fun j : Jet ↦ j.2.1 0) hj'
    change acousticFieldDeriv (trialClockField δ (rate 0) (trialChartDirection 0))
      (fun q : Point ↦ g q.1) (z, 0) = _ at h0
    have h0' : acousticFieldDeriv (trialClockField δ 1 (fun _ ↦ (1, 0)))
        (fun q : Point ↦ g q.1) (z, 0) = (J + s • V).2.1 0 := by
      have hv : trialChartDirection (0 : Fin 4) = (fun _ : ST ↦ (1, 0)) :=
        funext fun _ ↦ spacetimeBasisDirection_zero
      rw [hv] at h0
      exact h0
    rwa [h0']
  have hmass : graphTrialMassSq δ (fun q : Point ↦ g q.1) (z, 0) ≠ 0 := by
    rw [← clockJet_mass δ (fun q : Point ↦ g q.1) z]
    rwa [hj']
  exact (graphTrialAcoustic_eq_jetMap α δ hl hsl hmass).trans
    (congrArg (graphTrialAcousticJetMap α δ z) hj')

/-- A physical time lift of a torus field through the specified center angle.
Spatial variables stay fixed under the clock translation. -/
@[expose] noncomputable def acousticCenteredTorusLift (Ω Θ : ℝ × ℝ) (ε a : ℝ)
    (f : (ℝ × ℝ) × Space → ℝ) (y : ST) : ℝ :=
  f (Θ + ((y.1 - a) / ε) • Ω, y.2)

/-- On the centered lift the affine phase derivative with graph amplitude
`c` is `c` times the shifted trial linearization. -/
theorem hasDerivAt_graphTrialAcoustic_centered {α δ γ c : ℝ} {ψ u : ST → ℝ} {z : ST}
    (hψ : ContDiffAt ℝ 2 ψ z) (hu : ContDiffAt ℝ 2 u z)
    (hs : 1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0)
    (hm : let j := trialDegreeJet δ rate trialChartDirection 0 ψ z
          trialAcousticMassSq (z, j.1, j.2.1) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ graphTrialAcoustic α δ
      (fun q : Point ↦ ψ q.1 + s * c * Real.exp (-γ * (q.1.1 - z.1)) * u q.1) (z, 0))
      (c * graphTrialShiftedPhaseLinearization α δ γ ψ u z) 0 := by
  let w : ST → ℝ := fun y ↦ Real.exp (-γ * y.1) * u y
  have hw : ContDiffAt ℝ 2 w z :=
    ((contDiffAt_fst (p := z)).const_smul (-γ)).exp.mul hu
  have hd := hasDerivAt_graphTrialAcoustic_affine (α := α) hψ hw hs hm
  have hl := hd.scomp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_mul (c * Real.exp (γ * z.1))) (mul_zero _).symm
  simp only [mul_one, smul_eq_mul] at hl
  rw [graphTrialShiftedPhaseLinearization_eq_conjugation α δ γ ψ hu]
  refine (hl.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  change graphTrialAcoustic α δ _ _ = graphTrialAcoustic α δ _ _
  congr 1
  funext q
  change ψ q.1 + s * c * Real.exp (-γ * (q.1.1 - z.1)) * u q.1 =
    ψ q.1 + c * Real.exp (γ * z.1) * s * (Real.exp (-γ * q.1.1) * u q.1)
  rw [show -γ * (q.1.1 - z.1) = γ * z.1 + -γ * q.1.1 by ring, Real.exp_add]
  ring

/-- The center-normalized variation has physical time derivative `∂_τ u - γ u`, with the derivative
along the centered torus orbit. -/
theorem hasDerivAt_acousticCenteredTorusLift_shift
    {Ω Θ : ℝ × ℝ} {ε a γ v : ℝ} {y : Space} {f : (ℝ × ℝ) × Space → ℝ}
    (hf : HasDerivAt (fun t ↦ f (Θ + ((t - a) / ε) • Ω, y)) v a) :
    HasDerivAt (fun t ↦ Real.exp (-γ * (t - a)) *
      acousticCenteredTorusLift Ω Θ ε a f (t, y)) (v - γ * f (Θ, y)) a := by
  simpa only [acousticCenteredTorusLift, sub_self, zero_div, zero_smul, add_zero] using
    hasDerivAt_acoustic_overlap_shift (γ := γ) hf

/-- An outer graph variation of amplitude `ε/2` has physical displacement
amplitude `αε/2` on the same centered time lift. -/
theorem outerSimilarityGraph_acousticOverlapTrialGraph
    (Ω Θ : ℝ × ℝ) (α L ε γ a s : ℝ) (ξ : ℝ → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (f : (ℝ × ℝ) × ℝ × Space → ℝ) :
    outerSimilarityGraph α L (acousticOverlapTrialGraph Ω ε γ a ξ G f Θ s) =
      fun y ↦ outerSimilarityGraph α L G y + s * (α * ε / 2) *
        Real.exp (-γ * (y.1 - a)) *
        acousticCenteredTorusLift Ω Θ ε a
          (fun q ↦ f (q.1, ξ (nullPlaneCoords (α * L) 1 ‖q.2‖).2,
            (sphereNormalize q.2 : Space))) y := by
  funext y
  unfold outerSimilarityGraph acousticOverlapTrialGraph acousticCenteredTorusLift
  ring

/-- An interior graph variation retains its amplitude `αε/2` in
similarity coordinates. The hyperboloid coordinate is held fixed in time. -/
theorem interiorSimilarityGraph_acousticCenteredTorusLift
    (Ω Θ : ℝ × ℝ) (α ε γ a s : ℝ) (g : ST → ℝ)
    (f : (ℝ × ℝ) × Space → ℝ) :
    interiorSimilarityGraph (fun q ↦ g q + s * (α * ε / 2) *
      Real.exp (-γ * (q.1 - a)) * acousticCenteredTorusLift Ω Θ ε a f q) =
      fun y ↦ interiorSimilarityGraph g y + s * (α * ε / 2) *
        Real.exp (-γ * (y.1 - a)) * acousticCenteredTorusLift Ω Θ ε a
          (fun q ↦ f (q.1, similarityToHyperboloid q.2)) y := by
  funext y
  unfold interiorSimilarityGraph acousticCenteredTorusLift
  ring

/-- At a frozen interior solution the differentiated prefactor term vanishes. -/
theorem hasDerivAt_acousticInteriorPhaseOperator_of_residual_eq_zero
    {n : ℕ} {α δ : ℝ} {p : ℝ → SeedFirstJet n} {H : ℝ → SeedHessianJet n}
    {v : SeedFirstJet n} {K : SeedHessianJet n}
    (hp : HasDerivAt p v 0) (hH : HasDerivAt H K 0)
    (hW : seedSpacelike (p 0) ≠ 0) (hw : seedSlope (p 0) ≠ 0)
    (hzero : (seedSlope (p 0) / seedSpacelike (p 0)) *
      acousticInteriorResidual α δ (p 0) (H 0) = 0) :
    HasDerivAt (fun s ↦ (seedSlope (p s) / seedSpacelike (p s)) *
      acousticInteriorResidual α δ (p s) (H s))
      ((seedSlope (p 0) / seedSpacelike (p 0)) *
        acousticInteriorVariation α δ (p 0) v (H 0) K) 0 := by
  have hr := (mul_eq_zero.mp hzero).resolve_left (div_ne_zero hw hW)
  simpa only [hr, mul_zero, add_zero] using
    hasDerivAt_acousticInteriorPhaseOperator (α := α) (δ := δ) hp hH hW hw

/-- At a frozen outer solution the differentiated prefactor term vanishes. -/
theorem hasDerivAt_acousticOuterPhaseOperator_of_residual_eq_zero
    {α L κ δ a : ℝ} {ang : UnitSphere} {e : OrthonormalBasis (Fin 3) ℝ Space}
    {G : ℝ → ℝ × ℝ × Space → ℝ} (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hslope : ∀ᶠ s in 𝓝 (0 : ℝ), phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let j := fun s ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    acousticOuterNumerator α L κ (p 0) ≠ 0 → acousticOuterSlope α (p 0) ≠ 0 →
    acousticOuterPrefactor α L κ (p 0) * scaledAcousticGraphRhs α L δ (G 0) a κ ang = 0 →
    HasDerivAt (fun s ↦ acousticOuterPrefactor α L κ (p s) *
      scaledAcousticGraphRhs α L δ (G s) a κ ang)
      (acousticOuterPrefactor α L κ (p 0) *
        (acousticOuterPrincipal α L κ (p 0) K +
          fderiv ℝ (fun q ↦ acousticOuterResidual α L κ δ q (H 0)) (p 0) v)) 0 := by
  intro j p H hp hH hN hw hzero
  have hf : acousticOuterPrefactor α L κ (p 0) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hw) hN
  have hr := (mul_eq_zero.mp hzero).resolve_left hf
  simpa only [hr, mul_zero, add_zero] using
    hasDerivAt_acousticOuterPhaseOperator (δ := δ) he hG hd hslope hp hH hN hw

/-- Dividing by the ball graph amplitude and removing the frozen prefactor
converts the physical phase source to the source used by the ball inverse. -/
theorem acousticInterior_normalizedSource_eq {α ε w W F B : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (hw : w ≠ 0) (hW : W ≠ 0)
    (h : (α * ε / 2) * F = (w / W) * B) :
    B / (α * ε / 2) = (W / w) * F := by
  apply (div_eq_iff (div_ne_zero (mul_ne_zero hα hε) two_ne_zero)).2
  apply (mul_left_cancel₀ (div_ne_zero hw hW))
  rw [← h]
  field_simp [hw, hW]

/-- The continuation source for a physical variation of outer graph amplitude
`ε/2`, including the radial conjugation factor `d`. -/
theorem acousticOuter_normalizedSource_eq {α ε d w N F O : ℝ}
    (hw : w ≠ 0) (hN : N ≠ 0)
    (h : (α * ε / 2) * F = (2 * w / N) * O) :
    d * ε * O = (d * ε ^ 2 / 4) * (α * N / w) * F := by
  have hO : O = (α * ε / 4) * (N / w) * F := by
    apply (mul_left_cancel₀ (div_ne_zero (mul_ne_zero two_ne_zero hw) hN))
    rw [← h]
    field_simp [hw, hN]
    ring
  rw [hO]
  ring

/-- At the frozen outer graph the shifted trial operator supplies the
continuation source with both the graph amplitude and radial conjugation. -/
theorem graphTrialShiftedPhaseLinearization_outer_source {α L δ γ ε d : ℝ}
    {G V : ℝ × ℝ × Space → ℝ} {z : ST} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let ψ := outerSimilarityGraph α L G
    let u : ST → ℝ := fun y ↦ V (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2,
      (sphereNormalize y.2 : Space))
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ℝ × ℝ × Space) ↦ G x +
      s * (ε / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let j := fun s ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) (P s) z.1 κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ rate trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P s) q ∧
      0 < phaseGraphSlope α (P s) q ∧ 0 < phaseGraphMetricNumerator α L (P s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) (z, 0) = 0 →
    d * ε * (acousticOuterPrincipal α L κ (p 0) K +
      fderiv ℝ (fun b ↦ acousticOuterResidual α L κ δ b (H 0)) (p 0) v) =
      (d * ε ^ 2 / 4) * (α * acousticOuterNumerator α L κ (p 0) / acousticOuterSlope α (p 0)) *
        graphTrialShiftedPhaseLinearization α δ γ ψ u z := by
  intro ψ u κ ang q P j p H hψ hu hs hm hd hnear hp hH hzero
  have hpath (s : ℝ) : outerSimilarityGraph α L (P s) =
      fun y ↦ ψ y + s * (α * ε / 2) * Real.exp (-γ * (y.1 - z.1)) * u y := by
    funext y
    unfold ψ P u outerSimilarityGraph
    ring
  have hnear' : ∀ᶠ s in 𝓝 (0 : ℝ),
      graphTrialAcoustic α δ (fun w : Point ↦ outerSimilarityGraph α L (P s) w.1) (z, 0) =
        acousticOuterPrefactor α L κ (p s) * scaledAcousticGraphRhs α L δ (P s) z.1 κ ang := by
    filter_upwards [hnear] with s ⟨hGs, hws, hNs⟩
    have hps : ContDiffAt ℝ 2 (outerSimilarityGraph α L (P s)) z := by
      rw [hpath]
      have ht : ContDiffAt ℝ 2 (fun y : ST ↦ y.1 - z.1) z :=
        contDiffAt_fst.sub contDiffAt_const
      have hv : ContDiffAt ℝ 2 (fun y : ST ↦ Real.exp (-γ * (y.1 - z.1)) * u y) z :=
        (ht.const_smul (-γ)).exp.mul hu
      have hh : ContDiffAt ℝ 2 (fun y : ST ↦ ψ y + (s * (α * ε / 2)) *
          (Real.exp (-γ * (y.1 - z.1)) * u y)) z := hψ.add (contDiffAt_const.mul hv)
      refine hh.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring
    exact graphTrialAcoustic_eq_outerPhaseOperator_at he hα hL hLam₁ hy hGs hps hws hNs
  have hP0 : P 0 = G := by
    funext x
    simp only [P, zero_mul, add_zero]
  have h0 := hnear'.self_of_nhds
  rw [hP0] at h0
  have heq : acousticOuterPrefactor α L κ (p 0) * scaledAcousticGraphRhs α L δ (P 0) z.1 κ ang = 0 := by
    rw [hP0]
    exact h0.symm.trans hzero
  have hGnear := hnear.mono fun _ hs ↦ hs.1
  have hwNear := hnear.mono fun _ hs ↦ hs.2.1.ne'
  have hw₀ : acousticOuterSlope α (p 0) ≠ 0 := hnear.self_of_nhds.2.1.ne'
  have hN₀ : acousticOuterNumerator α L κ (p 0) ≠ 0 :=
    (scaledAcousticGraphJet_numerator_eq he
      (hnear.self_of_nhds.1.differentiableAt (by simp))).trans_ne hnear.self_of_nhds.2.2.ne'
  have hOuter := hasDerivAt_acousticOuterPhaseOperator_of_residual_eq_zero (δ := δ)
    he hGnear hd hwNear hp hH hN₀ hw₀ heq
  have hTrial := hasDerivAt_graphTrialAcoustic_centered (α := α) (γ := γ)
    (c := α * ε / 2) hψ hu hs hm
  have h := hTrial.unique (hOuter.congr_of_eventuallyEq
    (hnear'.mono fun s h ↦ by rw [hpath] at h; exact h))
  exact acousticOuter_normalizedSource_eq hw₀ hN₀ h

/-- On the punctured interior ball the hyperbolic graph variation gives the
normalized source for the shifted trial operator. -/
theorem graphTrialShiftedPhaseLinearization_interior_source
    {α L δ γ ε σ C : ℝ} {g V : ST → ℝ} {z : ST}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    (hr : ‖z.2‖ < 1) (hε : ε ≠ 0)
    {v : SeedFirstJet 3} {K : SeedHessianJet 3} :
    let ψ := interiorSimilarityGraph g
    let u : ST → ℝ := fun y ↦ V (y.1, similarityToHyperboloid y.2)
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ST) ↦ g x + s * (α * ε / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let G := fun s ↦ acousticInteriorPolarProfile α L (P s)
    let j := fun s ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) z.1 κ ang e
    let p := acousticOverlapBallFirst α κ σ ∘ j
    let H := acousticOverlapBallSecond α κ σ C ∘ j
    ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ rate trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ rate trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    κ ≠ 0 → ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    σ ^ 2 = κ * ScaledAcousticJet.angularCoeff α L κ →
    C = 1 + 2 * α * L * κ / ScaledAcousticJet.chartDenom α L κ →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (G s) q ∧
      0 < phaseGraphSlope α (G s) q ∧ 0 < phaseGraphMetricNumerator α L (G s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : Point ↦ ψ w.1) (z, 0) = 0 →
    acousticInteriorVariation α δ (p 0) v (H 0) K / (α * ε / 2) =
      (seedSpacelike (p 0) / seedSlope (p 0)) *
        graphTrialShiftedPhaseLinearization α δ γ ψ u z := by
  intro ψ u κ ang q P G j p H hψ hu hs hm hκ hd hσ hC hnear hp hH hzero
  have hpath (s : ℝ) : interiorSimilarityGraph (P s) =
      fun y ↦ ψ y + s * (α * ε / 2) * Real.exp (-γ * (y.1 - z.1)) * u y := by
    funext y
    unfold ψ P u interiorSimilarityGraph
    ring
  have hnear' : ∀ᶠ s in 𝓝 (0 : ℝ),
      graphTrialAcoustic α δ (fun w : Point ↦ interiorSimilarityGraph (P s) w.1) (z, 0) =
        (seedSlope (p s) / seedSpacelike (p s)) * acousticInteriorResidual α δ (p s) (H s) := by
    filter_upwards [hnear] with s ⟨hGs, hws, hNs⟩
    have hps : ContDiffAt ℝ 2 (interiorSimilarityGraph (P s)) z := by
      rw [hpath]
      have ht : ContDiffAt ℝ 2 (fun y : ST ↦ y.1 - z.1) z :=
        contDiffAt_fst.sub contDiffAt_const
      have hv : ContDiffAt ℝ 2 (fun y : ST ↦ Real.exp (-γ * (y.1 - z.1)) * u y) z :=
        (ht.const_smul (-γ)).exp.mul hu
      have hh : ContDiffAt ℝ 2 (fun y : ST ↦ ψ y + (s * (α * ε / 2)) *
          (Real.exp (-γ * (y.1 - z.1)) * u y)) z := hψ.add (contDiffAt_const.mul hv)
      refine hh.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring
    exact graphTrialAcoustic_eq_interiorPhaseOperator_polar he hα hL hLam₁ hy hr
      hGs hps hws hNs hκ hd hσ hC
  have hP0 : P 0 = g := by
    funext x
    simp only [P, zero_mul, add_zero]
  have h0 := hnear'.self_of_nhds
  change graphTrialAcoustic α δ (fun w : Point ↦ interiorSimilarityGraph (P 0) w.1) (z, 0) =
    _ at h0
  rw [hP0] at h0
  have hw₀ : seedSlope (p 0) ≠ 0 := hnear.self_of_nhds.2.1.ne'
  have hN₀ : (j 0).numerator α L κ ≠ 0 :=
    (scaledAcousticGraphJet_numerator_eq he
      (hnear.self_of_nhds.1.differentiableAt (by simp))).trans_ne hnear.self_of_nhds.2.2.ne'
  have hW₀ : seedSpacelike (p 0) ≠ 0 := by
    change seedSpacelike (acousticOverlapBallFirst α κ σ (j 0)) ≠ 0
    rw [acoustic_overlap_ball_spacelike _ hσ]
    exact mul_ne_zero (mul_ne_zero hα.ne' hκ) hN₀
  have hInterior := hasDerivAt_acousticInteriorPhaseOperator_of_residual_eq_zero (δ := δ)
    hp hH hW₀ hw₀ (h0.symm.trans hzero)
  have hTrial := hasDerivAt_graphTrialAcoustic_centered (α := α) (γ := γ)
    (c := α * ε / 2) hψ hu hs hm
  have h := hTrial.unique (hInterior.congr_of_eventuallyEq
    (hnear'.mono fun s h ↦ by rw [hpath] at h; exact h))
  exact acousticInterior_normalizedSource_eq hα.ne' hε hw₀ hW₀ h

/-- The physical source normalized in the ball chart becomes the outer source
under the translated pullback. -/
theorem acoustic_inverse_physicalSource_overlap {α L ε : ℝ}
    (Ω : ℝ × ℝ) (x ξ H d κ σ : ℝ → ℝ)
    (j : ((ℝ × ℝ) × ℝ × Space) → ScaledAcousticJet)
    (F : ((ℝ × ℝ) × ℝ × Space) → ℝ)
    (z : (ℝ × ℝ) × ℝ × Space)
    (hx : x (ξ z.2.1) = z.2.1) (hκ : κ z.2.1 ≠ 0)
    (hσ : σ z.2.1 ^ 2 = κ z.2.1 * ScaledAcousticJet.angularCoeff α L (κ z.2.1)) :
    let b := acousticOuterToBallChart Ω ε ξ H z
    acousticBallToOuterSource Ω ε ξ H d κ
      (fun u ↦ (seedSpacelike (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u)) /
        seedSlope (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u))) * F u) z =
      (d z.2.1 * ε ^ 2 / 4) *
        (α * (j b).numerator α L (κ z.2.1) / (j b).slope α) * F b := by
  intro b
  change (d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) *
    ((seedSpacelike (acousticOverlapBallFirst α (κ (x (ξ z.2.1)))
      (σ (x (ξ z.2.1))) (j b)) /
      seedSlope (acousticOverlapBallFirst α (κ (x (ξ z.2.1)))
        (σ (x (ξ z.2.1))) (j b))) * F b) = _
  rw [hx, acoustic_overlap_ball_spacelike _ hσ]
  change (d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) *
    ((α * κ z.2.1 * (j b).numerator α L (κ z.2.1) / (j b).slope α) * F b) = _
  have hf : (d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) * (α * κ z.2.1) =
      (d z.2.1 * ε ^ 2 / 4) * α := by
    field_simp [hκ]
  calc
    _ = ((d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) * (α * κ z.2.1)) *
        ((j b).numerator α L (κ z.2.1) / (j b).slope α) * F b := by ring
    _ = _ := by rw [hf]; ring

/-- At recursive degree i minus one, the same transported graph perturbation
gives both inverse sources on the overlap. -/
theorem acoustic_trial_inverse_sources_overlap {α L ε a δ : ℝ} (i : ℕ)
    (Ω : ℝ × ℝ) (x ξ H d κ rOfκ σ C : ℝ → ℝ)
    (G : ℝ × ℝ × Space → ℝ) (F : ((ℝ × ℝ) × ℝ × Space) → ℝ)
    (Θ : ℝ × ℝ) (r : ℝ) {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (ang : Space))
    (hα : α ≠ 0) (hε : ε ≠ 0) (hκ : κ r ≠ 0)
    (hd : ScaledAcousticJet.chartDenom α L (κ r) ≠ 0)
    (hσ : σ r ^ 2 = κ r * ScaledAcousticJet.angularCoeff α L (κ r))
    (hC : C r = 1 + 2 * α * L * κ r / ScaledAcousticJet.chartDenom α L (κ r)) :
    let f := acousticOuterFieldToBall Ω ε x H d F
    let z := (Θ, r, (ang : Space))
    let P := fun b s ↦ acousticOverlapTrialGraph Ω ε (((i - 1 : ℕ) : ℝ) * δ)
      a (ξ ∘ rOfκ) G f b.1 s
    let j := fun b s ↦ scaledAcousticGraphJet (nullSphereRadius (α * L)) (P b s)
      a (κ (x b.2.1)) (sphereNormalize b.2.2) e
    let b := acousticOuterToBallChart Ω ε ξ H z
    x (ξ r) = r →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P b s) (a, κ r, (ang : Space))) →
    (∀ᶠ s in 𝓝 (0 : ℝ), phaseGraphSlope α (P b s) (a, κ r, (ang : Space)) ≠ 0) →
    (∀ᶠ s in 𝓝 (0 : ℝ), (j b s).numerator α L (κ r) ≠ 0) →
    d r * ε * deriv (fun s ↦ scaledAcousticGraphRhs α L δ (P b s) a (κ r) ang) 0 =
      acousticBallToOuterSource Ω ε ξ H d κ (fun u ↦
        deriv (fun s ↦ acousticInteriorResidual α δ
          (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u s))
          (acousticOverlapBallSecond α (κ (x u.2.1)) (σ (x u.2.1)) (C (x u.2.1))
            (j u s))) 0 / (α * ε / 2)) z :=
  acoustic_overlap_source Ω x ξ H d κ rOfκ σ C G F Θ r he hα hε hκ hd hσ hC

end NLW
