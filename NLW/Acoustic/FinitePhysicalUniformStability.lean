module

public import NLW.Acoustic.FinitePhysicalParameterLimit
import all NLW.Acoustic.FiniteNonlinearUniqueness

/-! # Uniform L2 stability and parameter limit for finite nonlinear acoustic evolutions

Corollary 6.4, the limit `δ → 0` (uniform stability and continuous dependence in the damping
parameter `δ` for the continued outer graph, `SeedDampingFamily.outer_continuous` in
`NLW/Acoustic/GraphTrialSeedFamily.lean`).

`finite_acoustic_nonlinear_l2_stability_with_source` in
`FinitePhysicalStability.lean` chooses its operator, derivative, Lipschitz,
and Grönwall constants separately for each pair of evolutions `(u, v)`.

Here we fix:
* a common compact set `Kpt ⊆ finiteAcousticPointDomain mode ε α ℓ γ`
  containing the values `(B t x, u t x)` and `(B t x, v t x)` of the entire
  family,
* a common first-order bound `Mu ≥ 0` on the time and tangential-flow
  derivatives of the evolutions,
* a common mass margin `c > 0` for the principal mass matrix, and
* a common background `B` with first-order bounds on `deriv B` and `Bx` on
  `[a, b]`.

Extending the coefficients once near `Kpt`, bounding the multipliers and
their derivatives uniformly over `Kpt`, and bounding the residual difference
via a single local Lipschitz constant on the compact product domain yields
`finite_acoustic_nonlinear_l2_stability_with_source_uniform` with constants
`K, C₀, C ≥ 0` independent of the pair `(u, v)`.

Combining this uniform estimate with
`finiteAcoustic_parameter_limit_of_l2_stability` in
`FinitePhysicalParameterLimit.lean` yields
`finiteAcoustic_uniform_parameter_limit`: uniform convergence of all
tangential words up to the stated order as `δ → 0⁺` for a family of
evolutions whose initial data and sources converge.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

local instance finitePhysicalUniformStabilityCompactSpaceUnitSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem compact_norm_bounded {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ‖f q‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm
  exact ⟨max M 0, le_max_right _ _, fun q hq =>
    (hM (mem_image_of_mem _ hq)).trans (le_max_left _ _)⟩

private theorem norm_continuousMap_prodMk_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (p : C(X, E)) (q : C(X, F)) :
    ‖p.prodMk q‖ ≤ max ‖p‖ ‖q‖ := by
  refine (ContinuousMap.norm_le _ (le_trans (norm_nonneg p) (le_max_left _ _))).mpr fun x => ?_
  change max ‖p x‖ ‖q x‖ ≤ max ‖p‖ ‖q‖
  exact max_le_max (ContinuousMap.norm_coe_le_norm p x) (ContinuousMap.norm_coe_le_norm q x)

private theorem continuousMapPointwiseApply_comp_eq_at
    {f : FiniteAcousticPoint → Mat} (hf : ContDiff ℝ 1 f)
    {u : ℝ → C(X, FiniteAcousticPoint)} {v : C(X, FiniteAcousticPoint)} {t : ℝ}
    (hu : HasDerivAt u v t) :
    continuousMapPointwiseApply
      ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ :
        C(FiniteAcousticPoint, FiniteAcousticPoint →L[ℝ] Mat)).comp (u t)) v =
    ⟨fun x => fderiv ℝ f (u t x) (v x),
      ((hf.continuous_fderiv one_ne_zero).comp (u t).continuous).clm_apply v.continuous⟩ := by
  ext x : 1
  have h1 := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t (postcomp_derivative hf hu)
  have hux := (ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt t hu
  have h2 := (hf.differentiable one_ne_zero (u t x)).hasFDerivAt.comp_hasDerivAt t hux
  simpa only [Function.comp_def, ContinuousMap.comp_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.coe_mk] using h1.unique h2

private theorem actual_pointwise_equation_difference_with_source_uniform
    {C : FiniteAcousticSectionCoefficients} (Ω : ℝ × ℝ) {u ut vt f h : C(X, Vec)}
    {ux vx : Letter → C(X, Vec)}
    (hu : ∀ x, Matrix.of (C.1 x) *ᵥ ut x +
      ∑ j, Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 j x) *ᵥ ux j x =
        Matrix.of (C.2.2.1 x) *ᵥ u x + C.2.2.2 x + f x) :
    let r := act C.2.2.1 u + C.2.2.2 + h -
      (act C.1 vt + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (vx j))
    mult C.1 (lift (ut - vt)) +
      (∑ j, mult (finiteAcousticGeneratorFlux Ω C.2.1 j) (lift (ux j - vx j))) =
        lift r + lift (f - h) := by
  intro r
  have he :
      act C.1 ut + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (ux j) =
        act C.2.2.1 u + C.2.2.2 + f := by
    ext x i
    exact congrFun (hu x) i
  have hel := congrArg (fun q : C(X, Vec) => lift q) he
  simp only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier] at hel
  simp only [r, map_add, map_sub, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier, Finset.sum_sub_distrib]
  have hrearr :
      mult C.1 (lift ut) - mult C.1 (lift vt) +
        (∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (ux x)) -
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (vx x))) =
      (mult C.1 (lift ut) +
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (ux x))) -
        (mult C.1 (lift vt) +
          ∑ x, mult (finiteAcousticGeneratorFlux Ω C.2.1 x) (lift (vx x))) := by
    abel
  rw [hrearr, hel]
  abel

private theorem uniform_coefficient_operator_bounds
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F)
    {Kpt : Set FiniteAcousticPoint} (hKpt : IsCompact Kpt)
    {Mt Mx : ℝ} (hMt : 0 ≤ Mt) (hMx : 0 ≤ Mx) :
    ∃ Λ M₀ N₀ : ℝ, 0 ≤ Λ ∧ 0 ≤ M₀ ∧ 0 ≤ N₀ ∧
      ∀ {a b J : ℝ}
        {p pt : ℝ → C(X, FiniteAcousticPoint)} {px : Letter → ℝ → C(X, FiniteAcousticPoint)}
        {m : ℝ → C(X, Mat)} {s : Letter → ℝ → C(X, Mat)},
        ContinuousOn p (Icc a b) →
        (∀ t ∈ Ioo a b, HasDerivAt p (pt t) t) →
        (∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun r => (p t).comp (flow J j r)) (px j t) 0) →
        ContinuousOn pt (Icc a b) →
        (∀ j, ContinuousOn (px j) (Icc a b)) →
        (∀ t ∈ Icc a b, ∀ x, p t x ∈ Kpt) →
        (∀ t ∈ Icc a b, ‖pt t‖ ≤ Mt) →
        (∀ t ∈ Icc a b, ∀ j, ‖px j t‖ ≤ Mx) →
        (∀ t ∈ Icc a b, ∀ x, (F (p t x)).1 = m t x) →
        (∀ t ∈ Icc a b, ∀ j x, (F (p t x)).2.1 j = s j t x) →
        ∃ (A A' : ℝ → H →L[ℝ] H) (S S' : Letter → ℝ → H →L[ℝ] H),
          (∀ t ∈ Icc a b, A t = mult (m t)) ∧
          (∀ t ∈ Icc a b, ∀ j, S j t = mult (s j t)) ∧
          ContinuousOn A (Icc a b) ∧
          (∀ t ∈ Ioo a b, HasDerivAt A (A' t) t) ∧
          (∀ t ∈ Icc a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t)) ∧
          (∀ t ∈ Icc a b, ‖A t‖ ≤ Λ) ∧
          (∀ t ∈ Icc a b, ‖A' t‖ ≤ M₀) ∧
          (∀ t ∈ Icc a b, ∀ j, ‖S' j t‖ ≤ N₀) := by
  let f₀ (q : FiniteAcousticPoint) := (F q).1
  let fₓ (j : Letter) (q : FiniteAcousticPoint) := (F q).2.1 j
  have hf₀ : ContDiff ℝ 1 f₀ := hF.fst
  have hfₓ (j : Letter) : ContDiff ℝ 1 (fₓ j) := (contDiff_pi.mp hF.snd.fst) j
  obtain ⟨B₀, hB₀, hB₀_bd⟩ := compact_norm_bounded hKpt hf₀.continuous.continuousOn
  obtain ⟨D₀, hD₀, hD₀_bd⟩ :=
    compact_norm_bounded hKpt (hf₀.continuous_fderiv one_ne_zero).continuousOn
  have hfam : ∀ j : Letter, ∃ D : ℝ, 0 ≤ D ∧ ∀ q ∈ Kpt, ‖fderiv ℝ (fₓ j) q‖ ≤ D :=
    fun j => compact_norm_bounded hKpt ((hfₓ j).continuous_fderiv one_ne_zero).continuousOn
  choose Dₓ hDₓ hDₓ_bd using hfam
  let CM : ℝ := ‖finiteAcousticSectionMultiplier‖
  let Dsum : ℝ := ∑ j : Letter, Dₓ j
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg fun j _ => hDₓ j
  let Λ : ℝ := CM * B₀
  let M₀ : ℝ := CM * (D₀ * Mt)
  let N₀ : ℝ := CM * (Dsum * Mx)
  refine ⟨Λ, M₀, N₀, by positivity, by positivity, by positivity, ?_⟩
  intro a b J p pt px m s hp hpt hpx _hptc _hpxc hpK hptb hpxb hm hs
  let I := Icc a b
  let A (t : ℝ) := mult ((⟨f₀, hf₀.continuous⟩ : C(FiniteAcousticPoint, Mat)).comp (p t))
  let S (j : Letter) (t : ℝ) :=
    mult ((⟨fₓ j, (hfₓ j).continuous⟩ : C(FiniteAcousticPoint, Mat)).comp (p t))
  let A' (t : ℝ) := mult ⟨fun x => fderiv ℝ f₀ (p t x) (pt t x),
    ((hf₀.continuous_fderiv one_ne_zero).comp (p t).continuous).clm_apply (pt t).continuous⟩
  let S' (j : Letter) (t : ℝ) := mult ⟨fun x => fderiv ℝ (fₓ j) (p t x) (px j t x),
    (((hfₓ j).continuous_fderiv one_ne_zero).comp (p t).continuous).clm_apply (px j t).continuous⟩
  have hA (t : ℝ) (ht : t ∈ I) : A t = mult (m t) := by
    apply congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure))
    ext x : 1
    exact hm t ht x
  have hS (t : ℝ) (ht : t ∈ I) (j : Letter) : S j t = mult (s j t) := by
    apply congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure))
    ext x : 1
    exact hs t ht j x
  have hAc : ContinuousOn A I :=
    (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous.comp_continuousOn
      ((ContinuousMap.continuous_postcomp _).comp_continuousOn hp)
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (A' t) t := by
    have h := hasDerivAt_continuous_matrix_multiplier (ν := outerTransverseMeasure)
      (postcomp_derivative hf₀ (hpt t ht))
    rwa [continuousMapPointwiseApply_comp_eq_at hf₀ (hpt t ht)] at h
  have hSd (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedCoefficientDeriv J j (S j t) (S' j t) := by
    have heq := continuousMapPointwiseApply_comp_eq_at (hfₓ j) (hpx t ht j)
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at heq
    have h := coefficient_flow_derivative (hfₓ j) (hpx t ht j)
    rwa [heq] at h
  have hAup (t : ℝ) (ht : t ∈ I) : ‖A t‖ ≤ Λ := by
    have hcomp : ‖(⟨f₀, hf₀.continuous⟩ : C(FiniteAcousticPoint, Mat)).comp (p t)‖ ≤ B₀ :=
      (ContinuousMap.norm_le _ hB₀).mpr fun x => hB₀_bd (p t x) (hpK t ht x)
    exact (finiteAcousticSectionMultiplier.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hcomp (norm_nonneg _))
  have hAb (t : ℝ) (ht : t ∈ I) : ‖A' t‖ ≤ M₀ := by
    have hpw : ‖(⟨fun x => fderiv ℝ f₀ (p t x) (pt t x),
        ((hf₀.continuous_fderiv one_ne_zero).comp (p t).continuous).clm_apply
          (pt t).continuous⟩ : C(X, Mat))‖ ≤ D₀ * Mt :=
      (ContinuousMap.norm_le _ (mul_nonneg hD₀ hMt)).mpr fun x =>
        ((fderiv ℝ f₀ (p t x)).le_opNorm (pt t x)).trans
          (mul_le_mul (hD₀_bd (p t x) (hpK t ht x))
            ((ContinuousMap.norm_coe_le_norm (pt t) x).trans (hptb t ht))
            (norm_nonneg _) hD₀)
    exact (finiteAcousticSectionMultiplier.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hpw (norm_nonneg _))
  have hSb (t : ℝ) (ht : t ∈ I) (j : Letter) : ‖S' j t‖ ≤ N₀ := by
    have hDle : Dₓ j ≤ Dsum :=
      Finset.single_le_sum (fun k _ => hDₓ k) (Finset.mem_univ j)
    have hpw : ‖(⟨fun x => fderiv ℝ (fₓ j) (p t x) (px j t x),
        (((hfₓ j).continuous_fderiv one_ne_zero).comp (p t).continuous).clm_apply
          (px j t).continuous⟩ : C(X, Mat))‖ ≤ Dsum * Mx :=
      (ContinuousMap.norm_le _ (mul_nonneg hDsum hMx)).mpr fun x =>
        ((fderiv ℝ (fₓ j) (p t x)).le_opNorm (px j t x)).trans
          (mul_le_mul ((hDₓ_bd j (p t x) (hpK t ht x)).trans hDle)
            ((ContinuousMap.norm_coe_le_norm (px j t) x).trans (hpxb t ht j))
            (norm_nonneg _) hDsum)
    exact (finiteAcousticSectionMultiplier.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hpw (norm_nonneg _))
  exact ⟨A, A', S, S', hA, hS, hAc, hAd, hSd, hAup, hAb, hSb⟩

private theorem uniform_residual_diff_bound
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F)
    {Kpt : Set FiniteAcousticPoint} (hKpt : IsCompact Kpt)
    (Mu : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {a b : ℝ} {B : ℝ → C(X, FiniteAcousticBackground)}
        {u v r vt : ℝ → C(X, Vec)} {vx : Letter → ℝ → C(X, Vec)},
        (∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ Kpt) →
        (∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ Kpt) →
        (∀ t ∈ Icc a b, ‖vt t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ∀ j, ‖vx j t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ∀ x,
          r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
            point_residual F ((B t x, v t x), vt t x, fun j => vx j t x)) →
        ∀ t ∈ Icc a b, ‖lift (r t)‖ ≤ L * ‖lift (u t - v t)‖ := by
  let Kres : Set (FiniteAcousticPoint × (Vec × (Letter → Vec))) :=
    Kpt ×ˢ (Metric.closedBall (0 : Vec) Mu ×ˢ
      Set.univ.pi (fun _ : Letter => Metric.closedBall (0 : Vec) Mu))
  have hKres : IsCompact Kres :=
    hKpt.prod ((isCompact_closedBall (0 : Vec) Mu).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Vec) Mu))
  have hloc : LocallyLipschitzOn Kres (point_residual F) := by
    intro q _hq
    obtain ⟨L, s, hs, hl⟩ := (contDiff_point_residual hF).contDiffAt
      (x := q) |>.exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hKres
  refine ⟨6 * (6 * (L : ℝ)), by positivity, ?_⟩
  intro a b B u v r vt vx hpu hpv hvt hvx hr t ht
  refine norm_lift_le_of_pointwise L.coe_nonneg fun x => ?_
  have hmem_vt : vt t x ∈ Metric.closedBall (0 : Vec) Mu := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm (vt t) x).trans (hvt t ht)
  have hmem_vx : (fun j => vx j t x) ∈
      Set.univ.pi (fun _ : Letter => Metric.closedBall (0 : Vec) Mu) := by
    intro j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm (vx j t) x).trans (hvx t ht j)
  have hl := hL.dist_le_mul
    (x := ((B t x, u t x), vt t x, fun j => vx j t x))
    (y := ((B t x, v t x), vt t x, fun j => vx j t x))
    ⟨hpu t ht x, hmem_vt, hmem_vx⟩ ⟨hpv t ht x, hmem_vt, hmem_vx⟩
  rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
    max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
  change ‖point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
    point_residual F ((B t x, v t x), vt t x, fun j => vx j t x)‖ ≤
    (L : ℝ) * ‖u t x - v t x‖ at hl
  rw [← hr t ht x] at hl
  exact hl

/-- **Outer continuation, uniform L2 stability with source difference** (Corollary 6.4, the limit `δ
→ 0`, `SeedDampingFamily.outer_continuous`).

Uniform version of `finite_acoustic_nonlinear_l2_stability_with_source`
(`FinitePhysicalStability.lean`). The constants `K, C₀, C ≥ 0` depend only on
the common compact range `Kpt ⊆ finiteAcousticPointDomain mode ε α ℓ γ`, the
common first-order bound `Mu ≥ 0`, the common mass margin `c > 0`, the
interval `[a, b]`, the frequencies `Ω`, and the background `B` (with its
first-order derivatives `deriv B` and `Bx`), and not on the individual pair
of evolutions `(u, v)` or source bound `η`. -/
theorem finite_acoustic_nonlinear_l2_stability_with_source_uniform
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c Mu : ℝ} (hab : a ≤ b) (hc : 0 < c) (hMu : 0 ≤ Mu)
    {Kpt : Set FiniteAcousticPoint} (hKpt : IsCompact Kpt)
    (hKsub : Kpt ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0) :
    ∃ K C₀ C : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ 0 ≤ C ∧
      ∀ {η : ℝ} {u v ut vt f h : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)},
        0 ≤ η →
        ContinuousOn ut (Icc a b) →
        ContinuousOn vt (Icc a b) →
        (∀ j, ContinuousOn (ux j) (Icc a b)) →
        (∀ j, ContinuousOn (vx j) (Icc a b)) →
        (∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t) →
        (∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t) →
        (∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0) →
        (∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0) →
        (∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ Kpt) →
        (∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ Kpt) →
        (∀ t ∈ Icc a b, ‖ut t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ‖vt t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ∀ j, ‖ux j t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ∀ j, ‖vx j t‖ ≤ Mu) →
        (∀ t ∈ Icc a b, ∀ x z,
          let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
          c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) →
        (∀ t ∈ Icc a b, ∀ x,
          let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
          Matrix.of (C.1 x) *ᵥ ut t x +
            (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
              Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x + f t x) →
        (∀ t ∈ Icc a b, ∀ x,
          let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
          Matrix.of (C.1 x) *ᵥ vt t x +
            (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
              Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x + h t x) →
        (∀ t ∈ Icc a b, ‖lift (f t - h t)‖ ≤ η) →
        ∀ t ∈ Icc a b,
          ‖lift (u t - v t)‖ ≤
            C₀ * Real.exp (K * (t - a)) * ‖lift (u a - v a)‖ + C * η := by
  let I := Icc a b
  -- Extend the actual coefficients once on a neighborhood of the common compact set `Kpt`.
  obtain ⟨V, _, hKV, F₀, hF₀, hFV⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hKpt hKsub
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F :=
    (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  -- Common bounds on `deriv B` and `Bx` over `[a, b]`.
  obtain ⟨MBt, hMBt, hMBt_bd⟩ :=
    continuousOn_norm_bounded (hB.continuous_deriv le_rfl).continuousOn (a := a) (b := b)
  have hBxfam : ∀ j : Letter, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, ‖Bx j t‖ ≤ M :=
    fun j => continuousOn_norm_bounded (hBxc j)
  choose MBx hMBx hMBx_bd using hBxfam
  let MBx₀ : ℝ := ∑ j : Letter, MBx j
  have hMBx₀ : 0 ≤ MBx₀ := Finset.sum_nonneg fun j _ => hMBx j
  let Mt : ℝ := max MBt Mu
  let Mx : ℝ := max MBx₀ Mu
  have hMt : 0 ≤ Mt := le_trans hMu (le_max_right _ _)
  have hMx : 0 ≤ Mx := le_trans hMu (le_max_right _ _)
  -- Common operator, derivative, and residual-Lipschitz constants.
  obtain ⟨Λ, M₀, N₀, hΛ, hM₀, hN₀, hOps⟩ :=
    uniform_coefficient_operator_bounds hF hKpt hMt hMx
  obtain ⟨L₀, hL₀, hRes⟩ := uniform_residual_diff_bound hF hKpt Mu
  let M : ℝ := (M₀ + 5 * N₀ + 2 * L₀ + 1) / c
  refine ⟨M / 2, Real.sqrt (Λ / c), Real.sqrt ((b - a) / c) * Real.exp ((M / 2) * (b - a)),
    by positivity, by positivity, by positivity, ?_⟩
  intro η u v ut vt f h ux vx hη hutc hvtc huxc hvxc hut hvt hux hvx
    hpu hpv hutb hvtb huxb hvxb hm heu hev hsrc t ht
  let P (w : ℝ → C(X, Vec)) (s : ℝ) := (B s).prodMk (w s)
  let C (w : ℝ → C(X, Vec)) (s : ℝ) :=
    finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P w s)
  have hpuD (s : ℝ) (hs : s ∈ I) (x : X) : P u s x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    hKsub (hpu s hs x)
  have hpvD (s : ℝ) (hs : s ∈ I) (x : X) : P v s x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
    hKsub (hpv s hs x)
  have hFu (s : ℝ) (hs : s ∈ I) (x : X) :
      F (P u s x) = ((C u s).1 x, fun j => finiteAcousticGeneratorFlux Ω (C u s).2.1 j x,
        (C u s).2.2.1 x, (C u s).2.2.2 x) := by
    have hmem : P u s x ∈ V := hKV (hpu s hs x)
    change expandAcousticPointCoefficients Ω (F₀ (P u s x)) = _
    rw [hFV hmem,
      ← finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P u s) (hpuD s hs) x]
    exact expandAcousticPointCoefficients_readback Ω (C u s) x
  have hFv (s : ℝ) (hs : s ∈ I) (x : X) :
      F (P v s x) = ((C v s).1 x, fun j => finiteAcousticGeneratorFlux Ω (C v s).2.1 j x,
        (C v s).2.2.1 x, (C v s).2.2.2 x) := by
    have hmem : P v s x ∈ V := hKV (hpv s hs x)
    change expandAcousticPointCoefficients Ω (F₀ (P v s x)) = _
    rw [hFV hmem,
      ← finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P v s) (hpvD s hs) x]
    exact expandAcousticPointCoefficients_readback Ω (C v s) x
  have hu : ContinuousOn u I := fun s hs => (hut s hs).continuousWithinAt
  have hv : ContinuousOn v I := fun s hs => (hvt s hs).continuousWithinAt
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB.continuous.continuousOn hw
  let pt (s : ℝ) := (deriv B s).prodMk (ut s)
  let px (j : Letter) (s : ℝ) := (Bx j s).prodMk (ux j s)
  have hpt (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (P u) (pt s) s :=
    section_pair_derivative (hB.differentiable one_ne_zero s).hasDerivAt
      ((hut s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hpx (s : ℝ) (hs : s ∈ I) (j : Letter) :
      HasDerivAt (fun r => (P u s).comp (flow J j r)) (px j s) 0 :=
    section_pair_derivative (hBx s hs j) (hux s hs j)
  have hptb (s : ℝ) (hs : s ∈ I) : ‖pt s‖ ≤ Mt :=
    (norm_continuousMap_prodMk_le (deriv B s) (ut s)).trans
      (max_le_max (hMBt_bd s hs) (hutb s hs))
  have hpxb (s : ℝ) (hs : s ∈ I) (j : Letter) : ‖px j s‖ ≤ Mx :=
    (norm_continuousMap_prodMk_le (Bx j s) (ux j s)).trans
      (max_le_max
        ((hMBx_bd j s hs).trans (Finset.single_le_sum (fun k _ => hMBx k) (Finset.mem_univ j)))
        (huxb s hs j))
  obtain ⟨A, A', S, S', hA, hS, hAc, hAd, hSd, hAup, hAb, hSb⟩ :=
    hOps (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB.continuous_deriv le_rfl).continuousOn hutc)
      (fun j => section_pair_continuousOn (hBxc j) (huxc j))
      (fun s hs x => hpu s hs x) hptb hpxb
      (fun s hs x => congrArg Prod.fst (hFu s hs x))
      (fun s hs j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu s hs x))
  let r (s : ℝ) := act (C u s).2.2.1 (u s) + (C u s).2.2.2 + h s -
    (act (C u s).1 (vt s) + ∑ j, act (finiteAcousticGeneratorFlux Ω (C u s).2.1 j) (vx j s))
  have hru (s : ℝ) (hs : s ∈ I) (x : X) :
      r s x = point_residual F ((B s x, u s x), vt s x, fun j => vx j s x) -
        point_residual F ((B s x, v s x), vt s x, fun j => vx j s x) := by
    have hrv : point_residual F ((B s x, v s x), vt s x, fun j => vx j s x) = -h s x := by
      unfold point_residual
      rw [show (B s x, v s x) = P v s x from rfl, hFv s hs x]
      have hh := hev s hs x
      dsimp only at hh
      rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i s x) x] at hh
      dsimp only [C, P]
      rw [show ((B s).prodMk (v s) x).2 = v s x from rfl, hh]
      abel
    rw [hrv, sub_neg_eq_add]
    unfold point_residual
    rw [show (B s x, u s x) = P u s x from rfl, hFu s hs x]
    dsimp only [C, P]
    rw [show ((B s).prodMk (u s) x).2 = u s x from rfl]
    simp only [r, sub_apply, add_apply, sum_apply,
      acousticContinuousMatrixAction, ContinuousMap.coe_mk]
    abel
  have hL (s : ℝ) (hs : s ∈ I) : ‖lift (r s)‖ ≤ L₀ * ‖lift (u s - v s)‖ :=
    hRes hpu hpv hvtb hvxb hru s hs
  have hcoer (s : ℝ) (hs : s ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A s z) := by
    rw [hA s hs]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u s) (hpuD s hs)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u s) (hpuD s hs) x)]
    exact hm s hs x y
  have hsym (s : ℝ) (hs : s ∈ I) :
      (A s : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (S j s : H →ₗ[ℝ] H).IsSymmetric := by
    have hh := actual_section_symmetry mode hε α ℓ δ γ Ω (P u s) (hpuD s hs)
    exact ⟨(hA s hs).symm ▸ hh.1, fun j => (hS s hs j).symm ▸ hh.2 j⟩
  let w (s : ℝ) := lift (u s - v s)
  have hw : ContinuousOn w I := shiftedAcousticArrayToL2.continuous.comp_continuousOn (hu.sub hv)
  have hwd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt w (lift (ut s - vt s)) s :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt s
      (((hut s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
        ((hvt s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)))
  have hwdx (s : ℝ) (hs : s ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (w s) (lift (ux j s - vx j s)) :=
    strong_flow_derivative ((hux s hs j).sub (hvx s hs j))
  have he (s : ℝ) (hs : s ∈ I) :
      A s (lift (ut s - vt s)) + (∑ j, S j s (lift (ux j s - vx j s))) =
        lift (r s) + lift (f s - h s) := by
    simp only [hA s hs, hS s hs]
    apply actual_pointwise_equation_difference_with_source_uniform (C := C u s) Ω
    intro x
    have hh := heu s hs x
    dsimp only at hh
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i s x) x] at hh
    exact hh
  exact shifted_acoustic_norm_le_of_forcing hab hc hΛ hM₀ hN₀ hL₀ hη
    hw hAc hwd hAd hcoer hAup
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).1)
    (fun s hs => (hsym s (Ioo_subset_Icc_self hs)).2)
    (fun s hs => hSd s (Ioo_subset_Icc_self hs))
    (fun s hs => hwdx s (Ioo_subset_Icc_self hs))
    (fun s hs => he s (Ioo_subset_Icc_self hs))
    (fun s hs => hAb s (Ioo_subset_Icc_self hs))
    (fun s hs => hSb s (Ioo_subset_Icc_self hs))
    (fun s hs => hL s (Ioo_subset_Icc_self hs))
    (fun s hs => hsrc s (Ioo_subset_Icc_self hs))
    t ht

/-- **Outer continuation, uniform parameter limit as `δ → 0⁺`** (Corollary 6.4, the limit `δ → 0`,
`SeedDampingFamily.outer_continuous`).

Applies `finite_acoustic_nonlinear_l2_stability_with_source_uniform` to obtain
uniform stability constants over a family of evolutions indexed by
`δ ∈ (0, δ₁]` with a common compact range `Kpt`, common first-order bound `Mu`,
and common mass margin `c > 0`, and then invokes
`finiteAcoustic_parameter_limit_of_l2_stability`
(`FinitePhysicalParameterLimit.lean`) to conclude uniform convergence of all
words up to the stated order in `L²` (order `m - 1`) and in `C⁰`
(`w.length + 4 ≤ min k (m - 1)`). -/
theorem finiteAcoustic_uniform_parameter_limit
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δp γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c Mu R δ₁ : ℝ} {k m : ℕ}
    (hab : a ≤ b) (hc : 0 < c) (hMu : 0 ≤ Mu) (hJ : 4 ≤ J) (hδ₁ : 0 < δ₁)
    {Kpt : Set FiniteAcousticPoint} (hKpt : IsCompact Kpt)
    (hKsub : Kpt ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {G : ℝ → List Letter → ℝ → C(X, Vec)} {G₀ : List Letter → ℝ → C(X, Vec)}
    {ut : ℝ → ℝ → C(X, Vec)} {u₀t : ℝ → C(X, Vec)}
    {f : ℝ → ℝ → C(X, Vec)} {f₀ : ℝ → C(X, Vec)}
    {ux : ℝ → Letter → ℝ → C(X, Vec)} {u₀x : Letter → ℝ → C(X, Vec)}
    {η : ℝ → ℝ}
    (hutc : ∀ δ ∈ Ioc 0 δ₁, ContinuousOn (ut δ) (Icc a b))
    (hu₀tc : ContinuousOn u₀t (Icc a b))
    (huxc : ∀ δ ∈ Ioc 0 δ₁, ∀ j, ContinuousOn (ux δ j) (Icc a b))
    (hu₀xc : ∀ j, ContinuousOn (u₀x j) (Icc a b))
    (hut : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, HasDerivWithinAt (G δ []) (ut δ t) (Icc a b) t)
    (hu₀t : ∀ t ∈ Icc a b, HasDerivWithinAt (G₀ []) (u₀t t) (Icc a b) t)
    (hux : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ j,
      HasDerivAt (fun s => (G δ [] t).comp (flow J j s)) (ux δ j t) 0)
    (hu₀x : ∀ t ∈ Icc a b, ∀ j,
      HasDerivAt (fun s => (G₀ [] t).comp (flow J j s)) (u₀x j t) 0)
    (hpu : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ x, (B t x, G δ [] t x) ∈ Kpt)
    (hpu₀ : ∀ t ∈ Icc a b, ∀ x, (B t x, G₀ [] t x) ∈ Kpt)
    (hutb : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ‖ut δ t‖ ≤ Mu)
    (hu₀tb : ∀ t ∈ Icc a b, ‖u₀t t‖ ≤ Mu)
    (huxb : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ j, ‖ux δ j t‖ ≤ Mu)
    (hu₀xb : ∀ t ∈ Icc a b, ∀ j, ‖u₀x j t‖ ≤ Mu)
    (hm : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δp γ ((B t).prodMk (G δ [] t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δp γ ((B t).prodMk (G δ [] t))
      Matrix.of (C.1 x) *ᵥ ut δ t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux δ i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ G δ [] t x + C.2.2.2 x + f δ t x)
    (heu₀ : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δp γ ((B t).prodMk (G₀ [] t))
      Matrix.of (C.1 x) *ᵥ u₀t t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => u₀x i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ G₀ [] t x + C.2.2.2 x + f₀ t x)
    (hη : ∀ δ ∈ Ioc 0 δ₁, 0 ≤ η δ)
    (hsrc_bd : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ‖lift (f δ t - f₀ t)‖ ≤ η δ)
    (hGflow : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b, ∀ v : List Letter, v.length < k →
      ∀ (j : Letter) (p : ℝ),
        HasDerivAt (fun q => (G δ v t).comp (flow J j q)) ((G δ (j :: v) t).comp (flow J j p)) p)
    (hG₀flow : ∀ t ∈ Icc a b, ∀ v : List Letter, v.length < k → ∀ (j : Letter) (p : ℝ),
      HasDerivAt (fun q => (G₀ v t).comp (flow J j q)) ((G₀ (j :: v) t).comp (flow J j p)) p)
    (hinit : Tendsto (fun δ => ‖lift (G δ [] a - G₀ [] a)‖) (𝓝[>] 0) (𝓝 0))
    (hsrc_lim : Tendsto η (𝓝[>] 0) (𝓝 0))
    (hword : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b,
      FiniteAcousticWordBound J m (lift (G δ [] t - G₀ [] t)) R) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ t ∈ Icc a b,
      FiniteAcousticWordBound J (m - 1) (lift (G δ [] t - G₀ [] t)) τ ∧
      ∀ w : List Letter, w.length + 4 ≤ k → w.length + 4 ≤ m - 1 →
        ‖G δ w t - G₀ w t‖ ≤ τ := by
  obtain ⟨K, C₀, C, hK, hC₀, _hC, hstab_unif⟩ :=
    finite_acoustic_nonlinear_l2_stability_with_source_uniform mode hε α ℓ δp γ Ω
      hab hc hMu hKpt hKsub hB hBxc hBx
  have hstab : ∀ δ ∈ Ioc 0 δ₁, ∀ t ∈ Icc a b,
      ‖lift (G δ [] t - G₀ [] t)‖ ≤
        C₀ * Real.exp (K * (t - a)) * ‖lift (G δ [] a - G₀ [] a)‖ + C * η δ := by
    intro δ hδ t ht
    exact hstab_unif (hη δ hδ) (hutc δ hδ) hu₀tc (huxc δ hδ) hu₀xc
      (hut δ hδ) hu₀t (hux δ hδ) hu₀x (hpu δ hδ) hpu₀
      (hutb δ hδ) hu₀tb (huxb δ hδ) hu₀xb (hm δ hδ) (heu δ hδ) heu₀
      (hsrc_bd δ hδ) t ht
  exact finiteAcoustic_parameter_limit_of_l2_stability hJ hK hC₀ hδ₁
    hGflow hG₀flow hstab hinit hsrc_lim hword

end NLW
