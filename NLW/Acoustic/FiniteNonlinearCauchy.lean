module

public import NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.ShiftedHigherNormalLimits

/-! # The nonlinear acoustic Cauchy problem on the torus and sphere -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The actual transverse flow, obtained by translating the torus or
rotating the sphere according to the chosen generator. -/
noncomputable def finiteAcousticTangentialFlow (J : ℝ) (j : Letter) (s : ℝ) : C(X, X) :=
  torusSphereTransform (shiftedAcousticTangentialPhase j s)
    (shiftedAcousticTangentialRotation J j s)

theorem continuous_finiteAcousticTangentialFlow (J : ℝ) (j : Letter) :
    Continuous (fun p : ℝ × X => finiteAcousticTangentialFlow J j p.1 p.2) :=
  continuous_traceFlow J j

@[simp] theorem finiteAcousticTangentialFlow_zero (J : ℝ) (j : Letter) :
    finiteAcousticTangentialFlow J j 0 = ContinuousMap.id X :=
  traceFlow_zero J j

private theorem shiftedAcousticArrayToL2_comp_tangentialFlow
    (J : ℝ) (j : Letter) (s : ℝ) (g : C(X, Fin 6 → ℝ)) :
    shiftedAcousticArrayToL2 (g.comp (finiteAcousticTangentialFlow J j s)) =
      shiftedAcousticPullback (shiftedAcousticTangentialPhase j s)
        (shiftedAcousticTangentialRotation J j s) (shiftedAcousticArrayToL2 g) := by
  apply PiLp.ext
  intro i
  change shiftedAcousticArrayToL2 (g.comp (finiteAcousticTangentialFlow J j s)) i =
    torusSpherePullback _ _ (shiftedAcousticArrayToL2 g i)
  rw [shiftedAcousticArrayToL2_component, shiftedAcousticArrayToL2_component,
    torusSpherePullback_toLp]
  rfl

/-- Continuous representatives of a strong transverse derivative satisfy
the same differentiation identity in the section supremum norm and at
every point of the phase torus and sphere. -/
theorem HasShiftedAcousticTangentialDeriv.hasDerivAt_continuous_flow {J : ℝ} {j : Letter}
    {g g' : C(X, Fin 6 → ℝ)}
    (h : HasShiftedAcousticTangentialDeriv J j (shiftedAcousticArrayToL2 g)
      (shiftedAcousticArrayToL2 g')) (s : ℝ) :
    HasDerivAt (fun r => g.comp (finiteAcousticTangentialFlow J j r))
      (g'.comp (finiteAcousticTangentialFlow J j s)) s := by
  let F (r : ℝ) := g.comp (finiteAcousticTangentialFlow J j r)
  let V (r : ℝ) := g'.comp (finiteAcousticTangentialFlow J j r)
  have hV : Continuous V :=
    ContinuousMap.continuous_of_continuous_uncurry _ (g'.continuous.comp
      (continuous_finiteAcousticTangentialFlow J j))
  have hL (r : ℝ) : HasDerivAt (fun q => shiftedAcousticArrayToL2 (F q))
      (shiftedAcousticArrayToL2 (V r)) r := by
    simpa only [F, V, shiftedAcousticArrayToL2_comp_tangentialFlow] using
      shifted_orbit_hasDerivAt h r
  have hIntegral (t : ℝ) : ∫ r in s..t, V r = F t - F s := by
    apply shiftedAcousticArrayToL2_injective
    rw [← shiftedAcousticArrayToL2.intervalIntegral_comp_comm (hV.intervalIntegrable _ _), map_sub]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hL r)
      ((shiftedAcousticArrayToL2.continuous.comp hV).intervalIntegrable _ _)
  have he (t : ℝ) : F t = F s + ∫ r in s..t, V r := by
    rw [hIntegral, add_sub_cancel]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable s s)
    (hV.stronglyMeasurable.stronglyMeasurableAtFilter) hV.continuousAt).const_add (F s)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

theorem HasShiftedAcousticTangentialDeriv.hasDerivAt_pointwise_flow {J : ℝ} {j : Letter}
    {g g' : C(X, Fin 6 → ℝ)}
    (h : HasShiftedAcousticTangentialDeriv J j (shiftedAcousticArrayToL2 g)
      (shiftedAcousticArrayToL2 g')) (s : ℝ) (x : X) :
    HasDerivAt (fun r => g (finiteAcousticTangentialFlow J j r x))
      (g' (finiteAcousticTangentialFlow J j s x)) s := by
  let E : C(X, Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousMap.evalCLM ℝ x
  simpa only [E, Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply]
    using E.hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt_continuous_flow s)

/-- The spatial estimates needed for the nonlinear lifespan argument, on
bounded trial states whose substituted points stay in a compact admissible
set and whose mass multiplier has coercivity margin at least `c`. All quantities are taken from the actual Galerkin equation. -/
@[expose] def FiniteAcousticSpatialTame
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (B : ℝ → C(X, FiniteAcousticBackground)) (a c : ℝ) : Prop :=
  ∀ (R T : ℝ) (K : Set FiniteAcousticPoint), IsCompact K →
    K ⊆ finiteAcousticPointDomain mode ε α ℓ γ →
    ∃ M V : ℝ≥0, ∃ L G : ℝ, 0 ≤ L ∧ 0 ≤ G ∧
      ∀ N ≥ N₀, ∀ (p : ℝ × shiftedAcousticTrial N), p.1 ∈ Icc a (a + T) →
        (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
        p ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B →
        (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z
          (continuousMatrixMultiplier (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1 z)) →
        shiftedProjectedWordNorm J m p.2 ≤ R →
        let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
        let w := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B p
        ‖shiftedAcousticTrialArrayLift N w‖ ≤ M ∧ shiftedProjectedWordNorm J (m - 1) w ≤ V ∧
        (∃ F' : Letter → H →L[ℝ] H, ∀ j, ‖F' j‖ ≤ L ∧
          HasShiftedCoefficientDeriv J j
            (continuousMatrixMultiplier (finiteAcousticGeneratorFlux Ω C.2.1 j)) (F' j)) ∧
        ∀ z : List Letter, z.length ≤ m →
          ‖finiteAcousticTrialCommutedSource N J Ω C p.2 w z‖ ≤ G

/-- Smooth physical Cauchy data with a strict mass margin produce an
unprojected evolution on a positive time interval, given the spatial tame
estimates for the projected equation. The approximating degrees tend to
infinity. The retained continuous word lifts are actual derivatives along
the phase translations and sphere rotations. The initial mass is computed
with the background direction, which may agree with the geometric sphere
direction only on a patch. -/
theorem exists_finiteAcousticNonlinearCauchy_of_spatial_tame
    (N₀ m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ContDiff ℝ ∞ B) (a : ℝ)
    (g : C(X, Fin 6 → ℝ)) (f : ((ℝ × ℝ) × Space) → Fin 6 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hg : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      g (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (θ, y))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ (x : X) (z : Fin 6 → ℝ), let p : FiniteAcousticPoint := (B a x, g x)
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hTame : FiniteAcousticSpatialTame N₀ m mode hε α ℓ δ γ J Ω B a ((c / 2) / 2)) :
    ∃ T > (0 : ℝ), ∃ degree : ℕ → ℕ, StrictMono degree ∧ (∀ n, N₀ ≤ degree n) ∧
      ∃ (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
        (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
        let I := Icc a (a + T)
        (∀ n, u n a = (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto
          (shiftedAcousticArrayToL2 g)) ∧
        (∀ n t, t ∈ I →
          HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t) ∧
        G [] a = g ∧ ContinuousOn V I ∧
        TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n)
          (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t))) V atTop I ∧
        (∀ w, w.length ≤ m - 5 →
          TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n)
            (graphTangentialWord (D (degree n) J) w (u n t))) (G w) atTop I ∧
          ContinuousOn (G w) I ∧
          HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g)
            (shiftedAcousticArrayToL2 (G w a))) ∧
        (∀ t ∈ I, ∀ w : List Letter, w.length < m - 5 → ∀ (j : Letter) (s : ℝ),
          HasDerivAt (fun r => (G w t).comp (finiteAcousticTangentialFlow J j r))
            ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j s)) s) ∧
        ∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t ∧
          ∀ x : X, (B t x, G [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
            let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
            (∀ z : Fin 6 → ℝ, (c / 4) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
            (Matrix.of (C.1 x) *ᵥ V t x) +
              (∑ j, Matrix.of (C.2.1 j x) *ᵥ
                finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
              (Matrix.of (C.2.2.1 x) *ᵥ G [] t x) + C.2.2.2 x := by
  classical
  obtain ⟨d, hgd, hd⟩ := exists_shiftedAcousticTrace_words_of_smooth J g f hf hg
  obtain ⟨N₁, K₀, hK₀, hK₀U, hK₀init, hK₀mass, _⟩ :=
    exists_finiteAcousticInitialMargin_of_smooth_trace mode hε α ℓ δ γ
      (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z) B a g f hf hg hD hc hM
  let v₀ := shiftedAcousticArrayToL2 g
  let N₂ := max N₀ N₁
  have hin (N : ℕ) (hN : N₂ ≤ N) :=
    hK₀init N ((le_max_right N₀ N₁).trans hN)
  have htame : FiniteAcousticSpatialTame N₂ m mode hε α ℓ δ γ J Ω B a ((c / 2) / 2) := by
    intro R T K hK hKU
    obtain ⟨M, V, L, G, hL, hG, hbounds⟩ := hTame R T K hK hKU
    exact ⟨M, V, L, G, hL, hG, fun N hN => hbounds N ((le_max_left N₀ N₁).trans hN)⟩
  obtain ⟨T, hT, R, hR, _, _, M, L, hsol⟩ :=
    exists_uniform_finiteAcousticNonlinear_of_tame_bounds N₂ m mode hε α ℓ δ γ J Ω hB
      (half_pos hc) v₀ (fun w => shiftedAcousticArrayToL2 (d w)) (fun w _ => hd w)
      hK₀ hK₀U hin hK₀mass htame
  let degree (n : ℕ) := n + N₂
  have hdeg : StrictMono degree := fun _ _ h => Nat.add_lt_add_right h N₂
  have hN (n : ℕ) : N₂ ≤ degree n := Nat.le_add_left _ _
  have hsol' (n : ℕ) := hsol (degree n) (hN n)
  choose u huinit huLip _ hu using hsol'
  obtain ⟨S, hS, hST, K, hK, hKU, hPoint, hMass⟩ :=
    exists_finiteAcousticNonlinear_common_point_range mode hε α ℓ δ γ hB.continuous hT
      (half_pos hc) u huLip hK₀ hK₀U (fun n x => by rw [huinit n]; exact hin _ (hN n) x) hK₀mass
  let I := Icc a (a + S)
  have hI : I ⊆ Icc a (a + T) := fun _ ht => ⟨ht.1, ht.2.trans (add_le_add_right hST a)⟩
  obtain ⟨φ, hφ, G, V, hVc, hV, hG, hEq⟩ :=
    exists_subseq_finiteAcousticNonlinear_pointwise_evolution mode hε α ℓ δ γ Ω hB
      (le_add_of_nonneg_right hS.le) (show 6 ≤ m by omega) hJ (half_pos (half_pos hc)) hR.le
      hdeg.tendsto_atTop u (fun n t ht => (hu n t (hI ht)).2.1)
      (fun n t ht => (hu n t (hI ht)).2.2.2.1.le)
      (fun n t ht => (hu n t (hI ht)).2.2.2.2.2) d (fun w _ => by rw [hgd]; exact hd w)
      (fun n => by rw [hgd]; exact huinit n) hK hKU hPoint hMass
  let degree' := degree ∘ φ
  let u' (n : ℕ) : ℝ → shiftedAcousticTrial (degree' n) := u (φ n)
  have hnil : ([] : List Letter).length ≤ m - 5 := Nat.zero_le _
  have hG₀ : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree' n) (u' n t))
      (G []) atTop I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply, degree', u', I,
      Function.comp_apply] using (hG [] hnil).1
  have hPoint' := (tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ B u' (G [])
    hG₀ hK hKU (fun n => hPoint (φ n))).1
  refine ⟨S, hS, degree', hdeg.comp hφ, fun n => (le_max_left N₀ N₁).trans (hN (φ n)),
    u', G, V, fun n => huinit (φ n), fun n t ht => (hu (φ n) t (hI ht)).2.1,
    (hG [] hnil).2.2.1.trans hgd, hVc, hV, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨hWu, hWc, hWa, _⟩ := hG w hw
    exact ⟨hWu, hWc, hWa ▸ hd w⟩
  · intro t ht w hw j s
    have hW := (hG w hw.le).2.2.2 t ht
    obtain ⟨v, hv, hderiv⟩ := (hG (j :: w) (by simpa using hw)).2.2.2 t ht
    rw [hv.unique hW] at hderiv
    exact hderiv.hasDerivAt_continuous_flow s
  · intro t ht
    refine ⟨(hEq t ht).1, fun x => ⟨hKU (hPoint' t ht x), ?_, (hEq t ht).2 x⟩⟩
    intro z
    have hp : (B t x, G [] t x) ∈ K := hPoint' t ht x
    rw [show c / 4 = (c / 2) / 2 by ring]
    have he : (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
        ((B t).prodMk (G [] t))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).1 :=
      congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B t).prodMk (G [] t)) (fun y => hKU (hPoint' t ht y)) x)
    rw [he]
    exact hMass _ hp z

end NLW
