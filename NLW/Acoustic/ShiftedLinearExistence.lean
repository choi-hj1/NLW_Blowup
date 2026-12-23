module

public import NLW.Acoustic.GraphCarrierForwardSolve
public import NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.ShiftedOuterSobolevLimit
public import NLW.Acoustic.ShiftedCompletedGalerkin
import NLW.Acoustic.ShiftedRotationBracket
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Forward linear acoustic evolution (Lemma 6.5)

The coefficient predicate used in the energy estimate does not imply existence
in the pointwise strong solution class. A bounded lower-order coefficient can
change at one time, without changing the solution to its left, but the
pointwise equation then prescribes the wrong derivative at that time.

With bounded coefficient words and the corresponding forcing regularity,
the projected linear systems have uniform two-word energy bounds. Compactness
then gives genuine strong tangential derivatives, and stability of the
coercive projected mass solve recovers the time derivative on the closed
interval. The forward estimate applies to the resulting solution.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Id" => ContinuousLinearMap.id ℝ H

private theorem hasShiftedCoefficientDeriv_zero (J : ℝ) (j : Letter) :
    HasShiftedCoefficientDeriv J j (0 : H →L[ℝ] H) 0 := by
  refine ⟨fun _ => 0, rfl, hasDerivAt_const 0 0, fun x => Eventually.of_forall fun r => ?_⟩
  apply PiLp.ext
  intro i
  simp [shiftedAcousticPullback]

private noncomputable def isolatedLowerCoefficient (t : ℝ) : H →L[ℝ] H :=
  if t = 1 then Id else 0

private theorem isolatedLowerCoefficient_coefficients (J : ℝ) :
    ShiftedHyperbolicCoefficients J 0 2 1 0 0 1 (fun _ => Id) 0 0 0
      isolatedLowerCoefficient where
  continuousOn := continuousOn_const
  hasDerivAt t _ := hasDerivAt_const t Id
  coercive t _ z := by simp
  symm t _ x y := rfl
  flux_symm t _ j x y := by simp
  flux_deriv t _ j := hasShiftedCoefficientDeriv_zero J j
  deriv_bound t _ := by simp
  flux_deriv_bound t _ j := by simp
  lower_bound t _ := by
    unfold isolatedLowerCoefficient
    split
    · exact ContinuousLinearMap.norm_id_le
    · simp

/-- **Theorem 3(ii).** The coefficient package for the forward energy estimate alone is insufficient
for a right inverse in `IsShiftedHyperbolicSolution`. The mass is the identity, the flux vanishes,
and the lower-order term is zero except at one time. The source is smooth, stays away from time
zero, and can be taken in any fixed nonzero section direction (in particular a spatially constant
section). -/
theorem exists_shiftedHyperbolicCoefficients_no_solution (J : ℝ) (z : H) (hz : z ≠ 0) :
    ∃ (L : ℝ → H →L[ℝ] H) (f : ℝ → H),
      ShiftedHyperbolicCoefficients J 0 2 1 0 0 1 (fun _ => Id) 0 0 0 L ∧
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioi 0 ∧
      (∀ t, f t ∈ Submodule.span ℝ {z}) ∧
      ¬ ∃ w v d, IsShiftedHyperbolicSolution J 0 2 (fun _ => Id) 0 L f w v d ∧ w 0 = 0 := by
  let p (t : ℝ) := expNegInvGlue (t - 1 / 2)
  let F (t : ℝ) : H := p t • z
  let f (t : ℝ) : H := deriv p t • z
  have hp : ContDiff ℝ ∞ p := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    ((hp.differentiable (by simp) t).hasDerivAt).smul_const z
  have hps : tsupport p ⊆ Ici (1 / 2 : ℝ) := by
    apply closure_minimal _ isClosed_Ici
    intro t ht
    by_contra hn
    exact ht (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hn)))
  refine ⟨isolatedLowerCoefficient, f, isolatedLowerCoefficient_coefficients J,
    (contDiff_infty_iff_deriv.mp hp).2.smul contDiff_const, ?_, fun t => ?_, ?_⟩
  · exact (tsupport_smul_subset_left _ _).trans (tsupport_deriv_subset.trans
      (hps.trans fun t ht => lt_of_lt_of_le (by norm_num) ht))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  rintro ⟨w, v, d, h, hw₀⟩
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc_right (by norm_num)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : v t = isolatedLowerCoefficient t (w t) + f t := by
    simpa using h.equation t ht
  have hder (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => w s - F s) 0 (Icc 0 1) t := by
    have hv : v t = f t := by
      simpa [isolatedLowerCoefficient, ht.2.ne] using heq t (hsub ⟨ht.1, ht.2.le⟩)
    have hh := ((h.hasDerivWithinAt t (hsub ⟨ht.1, ht.2.le⟩)).mono hsub).sub
      (hF t).hasDerivWithinAt
    rw [hv, sub_self] at hh
    exact hh
  have hdiff : DifferentiableOn ℝ (fun s => w s - F s) (Icc 0 1) := fun t ht =>
    (((h.hasDerivWithinAt t (hsub ht)).mono hsub).sub (hF t).hasDerivWithinAt).differentiableWithinAt
  have hleft : EqOn w F (Icc 0 1) := by
    intro t ht
    apply sub_eq_zero.mp
    rw [constant_of_derivWithin_zero hdiff (fun s hs =>
      (hder s hs).derivWithin (uniqueDiffOn_Icc_zero_one s ⟨hs.1, hs.2.le⟩)) t ht,
      hw₀, show F 0 = 0 by
        have hp₀ : p 0 = 0 := expNegInvGlue.zero_of_nonpos (by norm_num)
        simp [F, hp₀], sub_zero]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv₁ : v 1 = f 1 := by
    have hu := uniqueDiffOn_Icc_zero_one 1 h1
    exact (((h.hasDerivWithinAt 1 (hsub h1)).mono hsub).derivWithin hu).symm.trans
      (((hF 1).hasDerivWithinAt.congr_of_mem hleft h1).derivWithin hu)
  have hzero : w 1 = 0 := by
    have hh := heq 1 (hsub h1)
    rw [hv₁] at hh
    simpa [isolatedLowerCoefficient] using hh
  have hp₁ : p 1 ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)).ne'
  exact (smul_ne_zero hp₁ hz) ((hleft h1).symm.trans hzero)

/-- The counterexample can be realized by a spatially constant smooth source. -/
theorem exists_shiftedHyperbolicCoefficients_no_solution_constant_section (J : ℝ) :
    ∃ (L : ℝ → H →L[ℝ] H) (f : ℝ → H),
      ShiftedHyperbolicCoefficients J 0 2 1 0 0 1 (fun _ => Id) 0 0 0 L ∧
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioi 0 ∧
      (∀ t, f t ∈ Submodule.span ℝ {(shiftedAcousticArrayToL2
        (ContinuousMap.const (OuterTorus × UnitSphere) (fun _ : Fin 6 => (1 : ℝ))))}) ∧
      ¬ ∃ w v d, IsShiftedHyperbolicSolution J 0 2 (fun _ => Id) 0 L f w v d ∧ w 0 = 0 := by
  apply exists_shiftedHyperbolicCoefficients_no_solution
  intro h
  have hn : ‖sphereNorthPole‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 ^ 2
    norm_num
  let pt : OuterTorus × UnitSphere := (0, ⟨sphereNorthPole, mem_sphere_zero_iff_norm.mpr hn⟩)
  rw [← map_zero shiftedAcousticArrayToL2] at h
  have hh := shiftedAcousticArrayToL2_injective h
  exact one_ne_zero (congrArg (fun g : C(OuterTorus × UnitSphere, Fin 6 → ℝ) => g pt 0) hh)

local notation "Trial" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv

/-- Linear Galerkin existence on every closed interval, for every cutoff.
No tangential regularity of the coefficients is needed at a fixed cutoff. -/
theorem exists_shiftedAcousticLinear_galerkin {J a b c K B L₀ : ℝ}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    {L : ℝ → H →L[ℝ] H} {f : ℝ → H}
    (hab : a ≤ b) (hc : 0 < c)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (hS : ∀ j, ContinuousOn (S j) (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (N : ℕ) :
    ∃ u v : ℝ → Trial N, u a = 0 ∧
      (∀ t ∈ Icc a b, HasDerivAt u (v t) t) ∧
      ∀ t ∈ Icc a b, (Trial N).orthogonalProjectionOnto (A t (v t)) =
        (Trial N).orthogonalProjectionOnto
          (L t (u t) + f t - ∑ j, S j t (D N J j (u t))) := by
  let V := Trial N
  let G (t : ℝ) : V →L[ℝ] H := (L t).comp V.subtypeL -
    ∑ j, (S j t).comp (V.subtypeL.comp (D N J j))
  have hG : ContinuousOn G (Icc a b) := (hL.clm_comp continuousOn_const).sub
    (continuousOn_finsetSum _ fun j _ => (hS j).clm_comp continuousOn_const)
  obtain ⟨u, v, h₀, he⟩ := exists_graph_galerkin_evolution V ⟨le_rfl, hab⟩ hc A G f 0
    hC.continuousOn hG hf (fun t ht z => hC.coercive t ht z)
  refine ⟨u, v, h₀.trans (map_zero _), fun t ht => (he t ht).1, fun t ht => ?_⟩
  rw [(he t ht).2]
  congr 1
  simp only [G, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  abel

private theorem continuousOn_linearProjectedVelocity {a b c : ℝ} {N : ℕ}
    {A : ℝ → H →L[ℝ] H} {g : ℝ → H} {v : ℝ → Trial N}
    (hc : 0 < c) (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcoer : ∀ t ∈ Icc a b, ∀ x : H, c * ‖x‖ ^ 2 ≤ inner ℝ x (A t x))
    (he : ∀ t ∈ Icc a b, (Trial N).orthogonalProjectionOnto (A t (v t)) =
      (Trial N).orthogonalProjectionOnto (g t)) : ContinuousOn v (Icc a b) := by
  intro t ht
  let V := Trial N
  let p := V.orthogonalProjectionOnto
  let r (s : ℝ) := p (g s - A s (v t))
  have hrc : ContinuousWithinAt r (Icc a b) t := p.continuous.continuousAt.comp_continuousWithinAt
    ((hg t ht).sub ((hA t ht).clm_apply continuousWithinAt_const))
  have hr₀ : r t = 0 := by
    change (Trial N).orthogonalProjectionOnto (g t - A t (v t)) = 0
    rw [map_sub, he t ht, sub_self]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hrc (c * ε) (mul_pos hc hε)]
    with s hs hsmall
  have hle := mul_norm_le_graphGalerkinCompression V (A s) (fun x => hcoer s hs x) (v s - v t)
  have hre : graphGalerkinCompression V (A s) (v s - v t) = r s := by
    change p (A s ((v s : H) - (v t : H))) = _
    simp only [r, map_sub]
    rw [he s hs]
  rw [hre] at hle
  rw [hr₀, dist_zero_right] at hsmall
  rw [dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ hc).mp (hle.trans_lt hsmall)

private theorem hasDerivWithinAt_of_uniform_galerkin_velocity {a b : ℝ}
    {u v : ℕ → ℝ → H} {U V : ℝ → H}
    (hU : TendstoUniformlyOn u U atTop (Icc a b))
    (hV : TendstoUniformlyOn v V atTop (Icc a b))
    (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hdu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t := by
  have hVc := hV.continuousOn (Eventually.of_forall hvc).frequently
  apply hasDerivWithinAt_of_shifted_normal_integral hVc
  intro s hs t ht
  have hsub : uIcc s t ⊆ Icc a b := by
    rw [uIcc]
    exact Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hconv : Tendsto (fun n => ∫ r in s..t, v n r) atTop (𝓝 (∫ r in s..t, V r)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := ε / (|t - s| + 1)
    have hd : 0 < d := div_pos hε (by positivity)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hV d hd] with n hn
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      ((hvc n).mono hsub).intervalIntegrable (hVc.mono hsub).intervalIntegrable]
    calc
      _ ≤ d * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
        rw [← dist_eq_norm, dist_comm]
        exact (hn r (hsub (uIoc_subset_uIcc hr))).le
      _ < d * (|t - s| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hd
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hei (n : ℕ) : (∫ r in s..t, v n r) = u n t - u n s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hdu n r (hsub hr))
      ((hvc n).mono hsub).intervalIntegrable
  have he := tendsto_nhds_unique ((hU.tendsto_at ht).sub (hU.tendsto_at hs))
    (hconv.congr hei)
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)

private theorem tendstoUniformlyOn_linear_flux_sum {ι : Type*} [Fintype ι]
    {a b : ℝ} {S : ι → ℝ → H →L[ℝ] H} {dₙ : ι → ℕ → ℝ → H} {d : ι → ℝ → H}
    (hS : ∀ j, ContinuousOn (S j) (Icc a b))
    (hdc : ∀ j, ContinuousOn (d j) (Icc a b))
    (hd : ∀ j, TendstoUniformlyOn (dₙ j) (d j) atTop (Icc a b)) :
    TendstoUniformlyOn (fun n t => ∑ j, S j t (dₙ j n t))
      (fun t => ∑ j, S j t (d j t)) atTop (Icc a b) := by
  classical
  have hj (j : ι) := tendstoUniformlyOn_variable_clm_apply isCompact_Icc (hS j) (hdc j)
    (tendstoUniformlyOn_same (S j) (Icc a b)) (hd j)
  suffices ∀ s : Finset ι, TendstoUniformlyOn (fun n t => ∑ j ∈ s, S j t (dₙ j n t))
      (fun t => ∑ j ∈ s, S j t (d j t)) atTop (Icc a b) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendstoUniformlyOn_same (fun _ => (0 : H)) (Icc a b)
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using tendstoUniformlyOn_pointwise_add (hj j) ih

private theorem exists_shiftedLinear_solution_of_galerkin_limits
    {J a b c K B L₀ : ℝ} {A A' : ℝ → H →L[ℝ] H}
    {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H} {f : ℝ → H}
    (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (hS : ∀ j, ContinuousOn (S j) (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hf : ContinuousOn f (Icc a b)) {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop)
    (u v : (n : ℕ) → ℝ → Trial (degree n)) (U : ℝ → H)
    (hU : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hinit : ∀ n, u n a = 0) (hdu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (he : ∀ n t, t ∈ Icc a b → (Trial (degree n)).orthogonalProjectionOnto (A t (v n t)) =
      (Trial (degree n)).orthogonalProjectionOnto
        (L t (u n t) + f t - ∑ j, S j t (D (degree n) J j (u n t))))
    {R : ℝ} (hR : 0 ≤ R) (hword : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J 2 (u n t) ≤ R) :
    ∃ v d, IsShiftedHyperbolicSolution J a b A S L f U v d ∧ U a = 0 := by
  let T n := Trial (degree n)
  let x n t := (u n t : H)
  let y j n t := (D (degree n) J j (u n t) : H)
  let I := Icc a b
  have hc' n : ContinuousOn (u n) I := HasDerivAt.continuousOn (hdu n)
  have hxc n : ContinuousOn (x n) I := (T n).subtypeL.continuous.comp_continuousOn (hc' n)
  have hUc : ContinuousOn U I := hU.continuousOn (Eventually.of_forall hxc).frequently
  obtain ⟨W, hW, hWc, _, hWder⟩ := exists_finiteAcoustic_strong_word_limits hJ hR u U hU hc' hword
  let d (j : Letter) := W [j]
  have hdc (j : Letter) : ContinuousOn (d j) I := hWc [j] (by simp)
  have hd (j : Letter) : TendstoUniformlyOn (y j) (d j) atTop I := by
    simpa only [y, d, graphTangentialWord, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hW [j] (by simp)
  let Fₙ n t := L t (x n t) + f t - ∑ j, S j t (y j n t)
  let F t := L t (U t) + f t - ∑ j, S j t (d j t)
  have hFc : ContinuousOn F I := ((hL.clm_apply hUc).add hf).sub
    (continuousOn_finsetSum _ fun j _ => (hS j).clm_apply (hdc j))
  have hFₙc n : ContinuousOn (Fₙ n) I := ((hL.clm_apply (hxc n)).add hf).sub
    (continuousOn_finsetSum _ fun j _ => (hS j).clm_apply
      (((T n).subtypeL.comp (D (degree n) J j)).continuous.comp_continuousOn (hc' n)))
  have hF : TendstoUniformlyOn Fₙ F atTop I := by
    simp only [Fₙ, F, sub_eq_add_neg]
    exact tendstoUniformlyOn_pointwise_add
      (tendstoUniformlyOn_pointwise_add
        (tendstoUniformlyOn_variable_clm_apply isCompact_Icc hL hUc
          (tendstoUniformlyOn_same L I) hU) (tendstoUniformlyOn_same f I))
      (tendstoUniformlyOn_pointwise_neg (tendstoUniformlyOn_linear_flux_sum hS hdc hd))
  obtain ⟨V, hVc, hVsolve⟩ := exists_finiteAcoustic_coercive_normal_solution hc hC.continuousOn hFc hC.coercive
  obtain ⟨ bound, hbound ⟩ := isCompact_Icc.exists_bound_of_continuousOn hC.continuousOn
  have hv : TendstoUniformlyOn (fun n t => (v n t : H)) V atTop I := by
    apply tendstoUniformlyOn_graphGalerkin_normal T (fun _ => A) A v V Fₙ F hc (le_max_right bound 0)
      (fun n t ht z => hC.coercive t ht z)
      (Eventually.of_forall fun n t ht => (hbound t ht).trans (le_max_left _ _))
      he (fun t ht => (hVsolve t ht).1) hF
    · simpa only [sub_self, zero_apply] using tendstoUniformlyOn_same (fun _ => (0 : H)) I
    · simpa only [T, Submodule.starProjection_apply] using
        tendstoUniformlyOn_shiftedAcousticProjection_of_continuousOn isCompact_Icc hVc hdeg
  have hvc (n : ℕ) : ContinuousOn (fun t => (v n t : H)) I :=
    (T n).subtypeL.continuous.comp_continuousOn
      (continuousOn_linearProjectedVelocity hc hC.continuousOn (hFₙc n) hC.coercive (he n))
  refine ⟨V, d, ⟨hasDerivWithinAt_of_uniform_galerkin_velocity hU hv hvc
    (fun n t ht => (T n).subtypeL.hasFDerivAt.comp_hasDerivAt t (hdu n t ht)), ?_, ?_⟩, ?_⟩
  · intro t ht j
    obtain ⟨z, hz, hz'⟩ := hWder [j] (by simp) t ht
    change U t = z at hz
    rwa [hz]
  · intro t ht
    exact (eq_sub_iff_add_eq.mp (hVsolve t ht).1)
  · exact tendsto_nhds_unique (hU.tendsto_at ⟨le_rfl, hab⟩)
      (tendsto_const_nhds.congr (fun n => by rw [hinit n]; rfl))

/-- **Theorem 3(ii).** Given a uniform two-word estimate for the linear Galerkin trajectories,
compactness gives a strong forward solution, including both endpoint equations, with the weighted
energy estimate. The word estimate is only on finite-dimensional projected solves. -/
theorem exists_shiftedHyperbolicSolution_of_galerkin_word_bound
    {J a b c K B L₀ : ℝ} {A A' : ℝ → H →L[ℝ] H}
    {S S' : Letter → ℝ → H →L[ℝ] H} {L : ℝ → H →L[ℝ] H} {f : ℝ → H}
    (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ A A' S S' L)
    (hS : ∀ j, ContinuousOn (S j) (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hf : ContinuousOn f (Icc a b)) {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ (N : ℕ) (u v : ℝ → Trial N), u a = 0 →
      (∀ t ∈ Icc a b, HasDerivAt u (v t) t) →
      (∀ t ∈ Icc a b, (Trial N).orthogonalProjectionOnto (A t (v t)) =
        (Trial N).orthogonalProjectionOnto (L t (u t) + f t - ∑ j, S j t (D N J j (u t)))) →
      ∀ t ∈ Icc a b, shiftedProjectedWordNorm J 2 (u t) ≤ R) :
    ∃ w v d, IsShiftedHyperbolicSolution J a b A S L f w v d ∧ w a = 0 ∧
      ∀ μ > (K + 5 * B + 2 * L₀) / (2 * c),
        (μ - (K + 5 * B + 2 * L₀) / (2 * c)) ^ 2 *
            ∫ t in a..b, Real.exp (-(2 * μ) * t) * inner ℝ (w t) (A t (w t)) ≤
          ∫ t in a..b, Real.exp (-(2 * μ) * t) * (‖f t‖ / Real.sqrt c) ^ 2 := by
  choose u v hinit hdu he using fun N => exists_shiftedAcousticLinear_galerkin hab hc hC hS hL hf N
  have hword N := hbound N (u N) (v N) (hinit N) (hdu N) (he N)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hSb (j : Letter) := isCompact_Icc.exists_bound_of_continuousOn (hS j)
  choose Q hQ using hSb
  let C : ℝ := L₀ * R + max M 0 + ∑ j, max (Q j) 0 * R
  have hC₀ : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (add_nonneg (mul_nonneg hL₀ hR) (le_max_right _ _))
      (Finset.sum_nonneg fun j _ => mul_nonneg (le_max_right _ _) hR)
  let Lip : ℝ≥0 := ⟨C / c, div_nonneg hC₀ hc.le⟩
  have hLip (N : ℕ) : LipschitzOnWith Lip (fun t => (u N t : H)) (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun t ht => ((Trial N).subtypeL.hasFDerivAt.comp_hasDerivAt t (hdu N t ht)).differentiableAt
    · intro t ht
      have hd : HasDerivAt (fun s => (u N s : H)) (v N t : H) t :=
        (Trial N).subtypeL.hasFDerivAt.comp_hasDerivAt t (hdu N t ht)
      rw [hd.deriv]
      change ‖v N t‖ ≤ C / c
      apply (le_div_iff₀ hc).mpr
      have h := mul_norm_le_graphGalerkinCompression (Trial N) (A t)
        (fun x => hC.coercive t ht x) (v N t)
      rw [mul_comm]
      apply h.trans
      change ‖(Trial N).orthogonalProjectionOnto (A t (v N t))‖ ≤ C
      rw [he N t ht]
      apply ((Trial N).norm_orthogonalProjectionOnto_apply_le _).trans
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · exact (norm_add_le _ _).trans (add_le_add
          (((L t).le_of_opNorm_le (hC.lower_bound t ht) _).trans
            (mul_le_mul_of_nonneg_left ((norm_le_shiftedProjectedWordNorm J 2 _).trans (hword N t ht)) hL₀))
          ((hM t ht).trans (le_max_left _ _)))
      · apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum fun j _ => ((S j t).le_of_opNorm_le ((hQ j t ht).trans (le_max_left _ _)) _).trans
          (mul_le_mul_of_nonneg_left
            ((norm_shifted_projected_word_le_word_norm (w := [j]) (by simp) (u N t)).trans (hword N t ht))
            (le_max_right _ _))
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit hab (by decide : 1 ≤ 2)
    hJ hR u hword hLip
  obtain ⟨V, d, hs, h₀⟩ := exists_shiftedLinear_solution_of_galerkin_limits hab hc hJ hC hS hL hf
    hφ.tendsto_atTop (fun n => u (φ n)) (fun n => v (φ n)) U hU (fun n => hinit (φ n))
    (fun n => hdu (φ n)) (fun n => he (φ n)) hR (fun n => hword (φ n))
  exact ⟨U, V, d, hs, h₀, fun μ hμ =>
    hs.sq_sub_mul_integral_exp_weight_energy_le hab hc hK hB hL₀ hC hf h₀ hμ⟩

/-- **Theorem 3(ii).** A frozen symmetric hyperbolic system with two bounded tangential coefficient
and forcing words has a strong forward solution on the entire compact interval. The coefficient
space is represented by bounded operators, and its derivations are realized by transport. No
time-support condition on the source is needed on `[a,b]`; in particular one may set `a = 0` for a
source supported in positive times. -/
theorem exists_shiftedHyperbolicSolution_of_coefficient_words
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] H →L[ℝ] H) (δ : Letter → E →ₗ[ℝ] E)
    (P Q : ℝ → E) (F : ℝ → Letter → E)
    {J a b c K B L₀ C G : ℝ} {A' : ℝ → H →L[ℝ] H}
    {S' : Letter → ℝ → H →L[ℝ] H} {f : ℝ → H}
    (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hL₀ : 0 ≤ L₀) (hC₀ : 0 ≤ C)
    (hC : ShiftedHyperbolicCoefficients J a b c K B L₀ (fun t => M (P t)) A'
      (fun j t => M (F t j)) S' (fun t => M (Q t)))
    (hAt : ∀ t ∈ Icc a b, HasDerivAt (fun s => M (P s)) (A' t) t ∧ ‖A' t‖ ≤ K)
    (hS : ∀ j, ContinuousOn (fun t => M (F t j)) (Icc a b))
    (hQ : ContinuousOn (fun t => M (Q t)) (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hder : ∀ j e, HasShiftedCoefficientDeriv J j (M e) (M (δ j e)))
    (hcoeff : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ 2 →
      ‖M (graphCoefficientWord δ w (P t))‖ ≤ C ∧
      ‖M (graphCoefficientWord δ w (Q t))‖ ≤ C ∧
      ∀ j, ‖M (graphCoefficientWord
        (graphFluxDerivation δ (shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J)))
        w (F t) j)‖ ≤ C)
    (hdiv : ∀ t ∈ Icc a b, ∀ j, ‖M (δ j (F t j))‖ ≤ C)
    (hforce : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ 2 →
      ∃ z, HasShiftedAcousticTangentialWord J w (f t) z ∧ ‖z‖ ≤ G) :
    ∃ w v d, IsShiftedHyperbolicSolution J a b (fun t => M (P t))
      (fun j t => M (F t j)) (fun t => M (Q t)) f w v d ∧ w a = 0 ∧
      ∀ μ > (K + 5 * B + 2 * L₀) / (2 * c),
        (μ - (K + 5 * B + 2 * L₀) / (2 * c)) ^ 2 *
            ∫ t in a..b, Real.exp (-(2 * μ) * t) * inner ℝ (w t) (M (P t) (w t)) ≤
          ∫ t in a..b, Real.exp (-(2 * μ) * t) * (‖f t‖ / Real.sqrt c) ^ 2 := by
  let β := shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J)
  obtain ⟨R, hR, hest⟩ := exists_uniform_shifted_projected_word_bound M δ β P Q F A' f 2
    (F := G) (J := J) hab hc hC₀ hK (fun t ht => (hAt t ht).1) (fun t ht => (hAt t ht).2)
    hf (fun t ht => ⟨hC.symm t ht, hC.flux_symm t ht⟩) hC.coercive hcoeff hdiv
  apply exists_shiftedHyperbolicSolution_of_galerkin_word_bound hab hc hJ hK hB hL₀ hC hS hQ hf hR
  intro N u v hinit hd he
  apply hest N u v (fun i e x => shifted_trial_deriv_compression (hder i e) N x)
    (shiftedAcousticTrialTangentialDeriv_bracket N J) hd
  · intro t ht
    change (Trial N).orthogonalProjectionOnto (M (P t) (v t)) +
      (∑ j, (Trial N).orthogonalProjectionOnto (M (F t j) (D N J j (u t)))) =
      (Trial N).orthogonalProjectionOnto (M (Q t) (u t)) +
        (Trial N).orthogonalProjectionOnto (f t)
    rw [← map_sum, he t ht, ← map_add, ← map_add]
    congr 1
    exact sub_add_cancel _ _
  · intro w hw
    obtain ⟨z, _, hz⟩ := hforce a ⟨le_rfl, hab⟩ w hw
    simpa only [hinit, map_zero, norm_zero] using (norm_nonneg z).trans hz
  · intro t ht w hw
    obtain ⟨z, hz, hzG⟩ := hforce t ht w hw
    exact (norm_shifted_projected_word_le_of_has_word hz N).trans hzG

end NLW
