module

public import NLW.Acoustic.BaseFamilySeedInputsReadout
public import NLW.Acoustic.BaseFamilyInteriorAssembly
public import NLW.Acoustic.BaseFamilyInteriorEquation
import NLW.Acoustic.GraphTrialSeedAssemblyActual
import NLW.Acoustic.ShiftedInteriorDirichlet
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior fields of the seed from one regular readout

Section 6.1. The physical correction is one function of the angles and of the hyperboloid coordinate
on all null heights `κ > low > 0`. The shell field is its conjugate by the radial translation and
amplitude of (5.2), so it agrees with the ball field on their common heights. This gives the Sobolev
charts, the first derivative bounds, the supremum bound and the regularity on the shell.
-/

public section

noncomputable section

open Filter Function Metric Set MeasureTheory
open scoped ContDiff Topology Nat

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

section Radius

/-- The hyperboloid radius at null height `κ`. -/
theorem sinh_radialXi_eq {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    Real.sinh (radialXi α L κ) =
      (1 - α * L * κ) / (2 * Real.sqrt (α * L * κ)) := by
  have hp : 0 < α * L * κ := mul_pos (mul_pos hα hL) hκ
  have hs : 0 < Real.sqrt (α * L * κ) := Real.sqrt_pos.2 hp
  have he : radialXi α L κ = -Real.log (Real.sqrt (α * L * κ)) := by
    rw [radialXi_eq_neg_log_div_two hα hL hκ, Real.log_sqrt hp.le]
    ring
  rw [he, Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hs]
  have h2 := Real.sq_sqrt hp.le
  field_simp
  rw [h2]

/-- The hyperboloid radius decreases with the null height. -/
theorem sinh_radialXi_lt {α L κ κ' : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (h : κ < κ') :
    Real.sinh (radialXi α L κ') < Real.sinh (radialXi α L κ) := by
  rw [Real.sinh_lt_sinh, radialXi_eq_neg_log_div_two hα hL hκ,
    radialXi_eq_neg_log_div_two hα hL (hκ.trans h)]
  have := Real.log_lt_log (mul_pos (mul_pos hα hL) hκ)
    (mul_lt_mul_of_pos_left h (mul_pos hα hL))
  linarith only [this]

/-- The similarity ball of null height `K` in hyperboloid coordinates. -/
theorem norm_similarityToHyperboloid_le_sinh {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    {y : Space} (hy : ‖y‖ ≤ interiorSimilarityRadius α L K) :
    ‖similarityToHyperboloid y‖ ≤ Real.sinh (radialXi α L K) := by
  have hp : 0 < α * L * K := mul_pos (mul_pos hα hL) hK
  have hd : 0 < 1 + α * L * K := by positivity
  have hs : 0 < Real.sqrt (α * L * K) := Real.sqrt_pos.2 hp
  have hr : interiorSimilarityRadius α L K < 1 := by
    rw [interiorSimilarityRadius, div_lt_one hd]
    linarith only [hp]
  refine (norm_similarityToHyperboloid_le hr hy).trans_eq ?_
  have h2 := Real.sq_sqrt hp.le
  have he : Real.sqrt (1 - interiorSimilarityRadius α L K ^ 2) =
      2 * Real.sqrt (α * L * K) / (1 + α * L * K) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), interiorSimilarityRadius]
    field_simp
    rw [h2]
    ring
  rw [he, sinh_radialXi_eq hα hL hK, interiorSimilarityRadius]
  field_simp

end Radius

section Charts

/-- The Euclidean coordinates of the five dimensional chart. -/
private theorem exists_slow_equiv : Nonempty (Slow ≃L[ℝ] E5) := by
  refine ⟨ContinuousLinearEquiv.ofFinrankEq ?_⟩
  simp [Module.finrank_prod, Space]

/-- Section 6.1, Sobolev readout: a linear readout with `51` continuous derivatives bounded by the
norm has the localized square bounds of `SeedAssemblyBallCharts`. -/
theorem nonempty_seedAssemblyBallCharts_of_iteratedFDeriv_bound {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {L₁ L₂ α L K ε : ℝ} (Ω : Angles) (tested : Set U)
    (rd : U →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (hαL : 0 < α * L * K) (hcut : α * L * K < 1)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ u, ContDiff ℝ (51 : ℕ) (graphTrialSeedLift (rd u)))
    (hb : ∀ u, ∀ i ≤ 51, ∀ z, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) :
    Nonempty (SeedAssemblyBallCharts α L K ε Ω tested rd) := by
  obtain ⟨e⟩ := exists_slow_equiv
  let R := interiorSimilarityRadius α L K
  have hR1 : R < 1 := by
    change (1 - α * L * K) / (1 + α * L * K) < 1
    rw [div_lt_one (by positivity)]
    linarith only [hαL]
  have hR0 : 0 < R := div_pos (sub_pos.mpr hcut) (by positivity)
  let r := (R + 1) / 2
  let s := (r + 1) / 2
  have hRr : R < r := by dsimp only [r]; linarith only [hR1]
  have hr1 : r < 1 := by dsimp only [r]; linarith only [hR1]
  have hr0 : 0 < r := hR0.trans hRr
  have hrs : r < s := by dsimp only [s]; linarith only [hr1]
  have hs1 : s < 1 := by dsimp only [s]; linarith only [hr1]
  let ext := seedAssemblySimilarityExtension hr0 hrs
  have hext : ContDiff ℝ ∞ ext := contDiff_seedAssemblySimilarityExtension hr0 hrs hs1
  have hextc : HasCompactSupport ext := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) s) fun x hx ↦ ?_
    let b : ContDiffBump (0 : Space) := ⟨r, s, hr0, hrs⟩
    change b x • similarityToHyperboloid x = 0
    rw [b.zero_of_le_dist (by simpa only [mem_closedBall, not_le] using (not_le.mp hx).le),
      zero_smul]
  obtain ⟨A, hA, hAb⟩ := HasCompactSupport.exists_bound_iteratedFDeriv hextc hext 51
  -- The tapered chart is a linear map plus a compactly supported one.
  let T : E5 →L[ℝ] Slow := ((ContinuousLinearMap.inl ℝ Angles Space).comp
    (ContinuousLinearMap.fst ℝ Angles Space)).comp e.symm.toContinuousLinearMap
  let P : E5 →L[ℝ] Space :=
    (ContinuousLinearMap.snd ℝ Angles Space).comp e.symm.toContinuousLinearMap
  let ι : Space →L[ℝ] Slow := ContinuousLinearMap.inr ℝ Angles Space
  let Ψ : E5 → Slow := fun q ↦ ((e.symm q).1, ext (e.symm q).2)
  have hΨ : Ψ = (fun q ↦ T q) + (ι ∘ (ext ∘ P)) := by
    funext q
    change ((e.symm q).1, ext (e.symm q).2) =
      (((e.symm q).1, (0 : Space)) + ((0 : Angles), ext (e.symm q).2) : Slow)
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hEP : ContDiff ℝ ∞ (ext ∘ P) := hext.comp P.contDiff
  have hΨs : ContDiff ℝ ∞ Ψ := hΨ ▸ T.contDiff.add (ι.contDiff.comp hEP)
  let D : ℝ := max 1 (‖T‖ + ‖ι‖ * (A * max 1 ‖P‖ ^ 51))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hT (i : ℕ) (hi : 1 ≤ i) (x : E5) : ‖iteratedFDeriv ℝ i (fun q ↦ T q) x‖ ≤ ‖T‖ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun q ↦ T q) = fun _ ↦ T from
      funext fun x ↦ T.fderiv]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hDb (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 51) (x : E5) : ‖iteratedFDeriv ℝ i Ψ x‖ ≤ D ^ i := by
    have hcd : ((i : ℕ) : ℕ∞ω) ≤ ∞ := by simp
    rw [hΨ, iteratedFDeriv_add_apply (T.contDiff.contDiffAt)
      ((ι.contDiff.comp (hEP.of_le hcd)).contDiffAt)]
    have h1 : ‖iteratedFDeriv ℝ i (ι ∘ (ext ∘ P)) x‖ ≤ ‖ι‖ * (A * max 1 ‖P‖ ^ 51) := by
      rw [ι.iteratedFDeriv_comp_left (hEP.of_le hcd).contDiffAt le_rfl,
        P.iteratedFDeriv_comp_right (hext.of_le hcd) x le_rfl]
      refine (ι.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hAb i hi' _) ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) hi')) (by positivity) hA
    calc
      _ ≤ ‖T‖ + ‖ι‖ * (A * max 1 ‖P‖ ^ 51) :=
        (norm_add_le _ _).trans (add_le_add (hT i hi x) h1)
      _ ≤ D := le_max_right _ _
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  let V : ℝ := volume.real (Metric.ball (0 : E5) (3 * 1))
  have hV : 0 ≤ V := measureReal_nonneg
  let M₀ : ℝ := ‖Complex.ofRealCLM‖ * ((51 ! : ℕ) * C * D ^ 51)
  have hM₀ : 0 ≤ M₀ := by positivity
  refine nonempty_seedAssemblyBallCharts_of_similarity_readout Ω tested rd e hr0 hrs hs1 hRr
    (d := 1) (M := M₀ * Real.sqrt V) one_pos (by positivity) (fun u _ ↦ hs u) ?_
  intro z u _ i hi
  have hcd : ((i : ℕ) : ℕ∞ω) ≤ (51 : ℕ) := by exact_mod_cast hi
  have hsup (x : E5) : ‖iteratedFDeriv ℝ i
      (Complex.ofRealCLM ∘ (graphTrialSeedLift (rd u) ∘ Ψ)) x‖ ≤ M₀ * ‖u‖ := by
    have hc : ContDiff ℝ (51 : ℕ) (graphTrialSeedLift (rd u) ∘ Ψ) :=
      (hs u).comp (hΨs.of_le (by simp))
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hc.contDiffAt hcd]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    simp only [M₀, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_iteratedFDeriv_comp_le (hs u) (hΨs.of_le (by simp)) hcd x
      (fun j hj ↦ hb u j (hj.trans hi) _) (fun j hj hj' ↦ hDb j hj (hj'.trans hi) x)).trans ?_
    have h1 : ((i ! : ℕ) : ℝ) ≤ (51 ! : ℕ) := by exact_mod_cast Nat.factorial_le hi
    have h2 : D ^ i ≤ D ^ 51 := pow_le_pow_right₀ hD1 hi
    have h3 : 0 ≤ C * ‖u‖ := by positivity
    calc
      _ ≤ (51 ! : ℕ) * (C * ‖u‖) * D ^ 51 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hint := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Metric.ball (e (z.1 • (ε⁻¹ • Ω), z.2)) (3 * 1))
    (f := fun x ↦ ‖iteratedFDeriv ℝ i
      (Complex.ofRealCLM ∘ (graphTrialSeedLift (rd u) ∘ Ψ)) x‖ ^ 2)
    (C := (M₀ * ‖u‖) ^ 2) measure_ball_lt_top (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsup x) 2)
  rw [Measure.addHaar_real_ball_center] at hint
  refine ((le_abs_self _).trans hint).trans_eq ?_
  change _ * V = _
  rw [show (M₀ * Real.sqrt V * ‖u‖) ^ 2 = M₀ ^ 2 * Real.sqrt V ^ 2 * ‖u‖ ^ 2 by ring,
    Real.sq_sqrt hV]
  ring

end Charts

section First

/-- The first derivatives of the orbit correction at one point, read from the
derivative of the torus lift. -/
theorem seedInputs_first_eq {L₁ L₂ : ℝ} (ε : ℝ) (Ω θ : Angles)
    {f : Torus[L₁,L₂] × Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ (graphTrialSeedLift f) (θ, x)) :
    let corr := fun q : ST ↦ graphTrialSeedLift f (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    gradient (fun w ↦ corr (0, w)) x = (InnerProductSpace.toDual ℝ Space).symm
      ((fderiv ℝ (graphTrialSeedLift f) (θ, x)).comp (ContinuousLinearMap.inr ℝ Angles Space)) ∧
    fderiv ℝ corr (0, x) (1, 0) = fderiv ℝ (graphTrialSeedLift f) (θ, x) (ε⁻¹ • Ω, 0) := by
  intro corr
  constructor
  · have he : (fun w ↦ corr (0, w)) = fun w ↦ graphTrialSeedLift f (θ, w) := by
      funext w
      simp only [corr, zero_smul, zero_add]
    have hs := hf.hasFDerivAt.comp x ((hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x))
    change HasFDerivAt (fun w ↦ graphTrialSeedLift f (θ, w)) _ x at hs
    rw [he, gradient, hs.fderiv]
    rfl
  · let S : ST →L[ℝ] Slow := ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight (ε⁻¹ • Ω)).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)
    have hφ : HasFDerivAt (fun q : ST ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2)) S (0, x) :=
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), x))).smul_const (ε⁻¹ • Ω)).add_const θ).prodMk
        hasFDerivAt_snd)
    have hp : ((0 : ℝ) • (ε⁻¹ • Ω) + θ, x) = (θ, x) := by rw [zero_smul, zero_add]
    have hf' := hf.hasFDerivAt
    rw [← hp] at hf'
    have hc : HasFDerivAt corr _ (0, x) :=
      HasFDerivAt.comp (g := graphTrialSeedLift f) (0, x) hf' hφ
    rw [hc.fderiv, hp]
    change fderiv ℝ (graphTrialSeedLift f) (θ, x) ((1 : ℝ) • (ε⁻¹ • Ω), 0) = _
    rw [one_smul]

/-- Section 6.1: a bound for the hyperbolic first derivatives of the smooth core at one point passes
to every slot vector. -/
theorem seedInputs_first_bound_of_core {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {L₁ L₂ : ℝ} (jet : V →ₗ[ℝ] W)
    (val : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ))
    {ρ C G ε : ℝ} (hG : 0 ≤ G) (Ω θ : Angles) {x : Space} (hx : ‖x‖ < ρ)
    (hval : ∀ v, ∀ z : Slow, ‖z.2‖ ≤ ρ →
      graphTrialSeedLift (rd (jet v)) z = graphTrialSeedLift (val v) z)
    (hproj : ∀ u, ∃ w ∈ joinedHigherSource jet, ‖w‖ ≤ ‖u‖ ∧ rd w = rd u)
    (hs : ∀ u, ContDiff ℝ 1 (graphTrialSeedLift (rd u)))
    (hb : ∀ u z, ‖fderiv ℝ (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    (hcore : ∀ v,
      let corr := fun q : ST ↦ graphTrialSeedLift (val v) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
      ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ G * ‖jet v‖ ∧
        |fderiv ℝ corr (0, x) (1, 0)| ≤ G * ‖jet v‖) (u : W) :
    let corr := fun q : ST ↦ graphTrialSeedLift (rd u) (q.1 • (ε⁻¹ • Ω) + θ, q.2)
    ‖hyperboloidDualVector x (gradient (fun w ↦ corr (0, w)) x)‖ ≤ G * ‖u‖ ∧
      |fderiv ℝ corr (0, x) (1, 0)| ≤ G * ‖u‖ := by
  obtain ⟨w, hw, hwu, hrd⟩ := hproj u
  obtain ⟨s, hsm, hlim⟩ := mem_closure_iff_seq_limit.mp (show w ∈ closure (Set.range jet) from hw)
  choose v hv using hsm
  let N₁ : (Slow →L[ℝ] ℝ) → ℝ := fun D ↦ ‖hyperboloidDualVector x
    ((InnerProductSpace.toDual ℝ Space).symm (D.comp (ContinuousLinearMap.inr ℝ Angles Space)))‖
  let N₂ : (Slow →L[ℝ] ℝ) → ℝ := fun D ↦ |D (ε⁻¹ • Ω, 0)|
  have hinr : Continuous fun D : Slow →L[ℝ] ℝ ↦ (InnerProductSpace.toDual ℝ Space).symm
      (D.comp (ContinuousLinearMap.inr ℝ Angles Space)) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ Space Slow ℝ).flip
        (ContinuousLinearMap.inr ℝ Angles Space)).continuous
  have hN₁ : Continuous N₁ := by
    have hd : Continuous fun f : Space ↦ hyperboloidDualVector x f := by
      unfold hyperboloidDualVector
      exact (WithLp.prod_continuous_toLp 2 Space ℝ).comp
        (continuous_id.prodMk (continuous_id.inner continuous_const))
    exact (hd.comp hinr).norm
  have hN₂ : Continuous N₂ := (ContinuousLinearMap.apply ℝ ℝ (ε⁻¹ • Ω, (0 : Space))).continuous.abs
  have hdiff (u : W) (z : Slow) : DifferentiableAt ℝ (graphTrialSeedLift (rd u)) z :=
    (hs u).differentiable (by simp) z
  have hD : Tendsto (fun k ↦ fderiv ℝ (graphTrialSeedLift (rd (jet (v k)))) (θ, x)) atTop
      (𝓝 (fderiv ℝ (graphTrialSeedLift (rd u)) (θ, x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun k ↦ C * ‖s k - w‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul C
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hz
    have he : graphTrialSeedLift (rd (s k - w)) = fun q ↦
        graphTrialSeedLift (rd (jet (v k))) q - graphTrialSeedLift (rd u) q := by
      funext q
      simp only [graphTrialSeedLift, map_sub, hv, hrd, Pi.sub_apply]
    have h := hb (s k - w) (θ, x)
    rwa [he, fderiv_fun_sub (hdiff _ _) (hdiff _ _)] at h
  have hnorm : Tendsto (fun k ↦ G * ‖jet (v k)‖) atTop (𝓝 (G * ‖w‖)) := by
    simpa only [hv] using hlim.norm.const_mul G
  have hloc (k : ℕ) : fderiv ℝ (graphTrialSeedLift (val (v k))) (θ, x) =
      fderiv ℝ (graphTrialSeedLift (rd (jet (v k)))) (θ, x) ∧
        DifferentiableAt ℝ (graphTrialSeedLift (val (v k))) (θ, x) := by
    have he : graphTrialSeedLift (val (v k)) =ᶠ[𝓝 (θ, x)] graphTrialSeedLift (rd (jet (v k))) := by
      have ho : IsOpen {w : Slow | ‖w.2‖ < ρ} := isOpen_lt continuous_snd.norm continuous_const
      filter_upwards [ho.mem_nhds hx] with q hq
      exact (hval (v k) q (le_of_lt hq)).symm
    exact ⟨he.fderiv_eq, (hdiff _ _).congr_of_eventuallyEq he⟩
  have hk (k : ℕ) : N₁ (fderiv ℝ (graphTrialSeedLift (rd (jet (v k)))) (θ, x)) ≤ G * ‖jet (v k)‖ ∧
      N₂ (fderiv ℝ (graphTrialSeedLift (rd (jet (v k)))) (θ, x)) ≤ G * ‖jet (v k)‖ := by
    obtain ⟨h1, h2⟩ := hcore (v k)
    obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ (hloc k).2
    dsimp only at e1 e2
    rw [e1, (hloc k).1] at h1
    rw [e2, (hloc k).1] at h2
    exact ⟨h1, h2⟩
  have hle : G * ‖w‖ ≤ G * ‖u‖ := mul_le_mul_of_nonneg_left hwu hG
  intro corr
  obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ (hdiff u (θ, x))
  dsimp only at e1 e2
  rw [e1, e2]
  exact ⟨(le_of_tendsto_of_tendsto' ((hN₁.tendsto _).comp hD) hnorm fun k ↦ (hk k).1).trans hle,
    (le_of_tendsto_of_tendsto' ((hN₂.tendsto _).comp hD) hnorm fun k ↦ (hk k).2).trans hle⟩

end First

section Shell

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {L₁ L₂ : ℝ}

/-- The conjugated outer field of the physical correction, at every null
height. -/
@[expose] def seedInputsShell (α L ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) :
    W →ₗ[ℝ] (Torus[L₁,L₂] × ℝ × Space → ℝ) where
  toFun u q := d q.2.1 * rd u
    ((q.1.1 - (((H q.2.1 / ε) • Ω).1 : AddCircle L₁),
      q.1.2 - (((H q.2.1 / ε) • Ω).2 : AddCircle L₂)),
      Real.sinh (radialXi α L q.2.1) • q.2.2)
  map_add' u v := by
    funext q
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' a u := by
    funext q
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The interior field in the unshifted clock is the physical correction. -/
theorem seedInteriorField_seedInputsShell (α L K ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (u : W) (θ : Angles) {κ : ℝ} (hd : d κ ≠ 0)
    (y : Space) :
    (d κ)⁻¹ * seedInteriorField α L K ε Ω H d rd (seedInputsShell α L ε Ω H d rd) u
        (θ + (H κ / ε) • Ω, κ, y) =
      graphTrialSeedLift (rd u) (θ, Real.sinh (radialXi α L κ) • y) := by
  have he : graphTrialSeedPolar α L (K / 2) ε Ω H d (rd u) (seedInputsShell α L ε Ω H d rd u) =
      seedInputsShell α L ε Ω H d rd u := by
    funext q
    simp only [graphTrialSeedPolar, seedInputsShell, LinearMap.coe_mk, AddHom.coe_mk, ite_self]
  rw [seedInteriorField, he]
  simp only [graphTrialSeedLift, seedInputsShell, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.fst_add, Prod.snd_add, AddCircle.coe_add, add_sub_cancel_right,
    ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The physical correction on an orbit in the null chart. -/
@[expose] def seedInputsNullField (α L ε : ℝ) (Ω : Angles) (f : Slow → ℝ) (θ : Angles)
    (q : Chart) : ℝ :=
  f (q.1 • (ε⁻¹ • Ω) + θ, Real.sinh (radialXi α L q.2.1) • q.2.2)

/-- The shell correction is the physical correction where the amplitude is
nonzero. -/
theorem seedShellCorrection_seedInputsShell (α L K ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (rd : W →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)) (u : W) (θ : Angles) {q : Chart}
    (hd : d q.2.1 ≠ 0) :
    seedShellCorrection ε Ω H d
        (seedInteriorField α L K ε Ω H d rd (seedInputsShell α L ε Ω H d rd) u) θ q =
      seedInputsNullField α L ε Ω (graphTrialSeedLift (rd u)) θ q :=
  seedInteriorField_seedInputsShell α L K ε Ω H d rd u _ hd _

/-- The physical correction is regular in the null chart at positive heights. -/
theorem contDiffAt_seedInputsNullField {α L ε : ℝ} (hα : 0 < α) (hL : 0 < L) (Ω : Angles)
    {n : ℕ∞ω} (hn : n ≤ ∞) {f : Slow → ℝ} (hf : ContDiff ℝ n f) (θ : Angles) {q : Chart}
    (hq : 0 < q.2.1) : ContDiffAt ℝ n (seedInputsNullField α L ε Ω f θ) q := by
  have hξ : ContDiffAt ℝ n (fun q : Chart ↦ radialXi α L q.2.1) q :=
    ContDiffAt.comp q ((contDiffAt_radial_xi hα hL hq).of_le hn) contDiffAt_snd.fst
  have hφ : ContDiffAt ℝ n (fun q : Chart ↦
      ((q.1 • (ε⁻¹ • Ω) + θ, Real.sinh (radialXi α L q.2.1) • q.2.2) : Slow)) q :=
    ((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk
      (hξ.sinh.smul contDiffAt_snd.snd)
  exact hf.contDiffAt.comp q hφ

end Shell

end NLW
