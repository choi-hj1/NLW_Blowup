module

public import NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSystemRealization
import NLW.Angular.SymmetricLifespan
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Short-time bounds for the nonlinear acoustic Galerkin equations -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "D" => shiftedAcousticTrialTangentialDeriv

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

noncomputable local instance : TopologicalSpace FiniteAcousticPoint :=
  (inferInstance : MetricSpace FiniteAcousticPoint).toUniformSpace.toTopologicalSpace

/-- The section normal operator after evaluation at the evolving jet. -/
noncomputable def finiteAcousticTrialMassOperator (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (p : ℝ × shiftedAcousticTrial N) : H →L[ℝ] H :=
  continuousMatrixMultiplier (ν := outerTransverseMeasure)
    (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1

/-- The derivative of the state fed to the nonlinear matrices includes the
normal velocity lifted from the actual six-component trial. -/
theorem hasDerivAt_finiteAcousticTrialPoint_along (N : ℕ)
    {B : ℝ → C(X, FiniteAcousticBackground)} {B' : C(X, FiniteAcousticBackground)}
    {u : ℝ → shiftedAcousticTrial N} {v : shiftedAcousticTrial N} {t : ℝ}
    (hB : HasDerivAt B B' t) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => finiteAcousticTrialPoint N B (s, u s))
      (B'.prodMk (shiftedAcousticTrialArrayLift N v)) t := by
  let T : C(X, FiniteAcousticBackground) × C(X, Fin 6 → ℝ) →L[ℝ] C(X, FiniteAcousticPoint) :=
    LinearMap.mkContinuous
      { toFun := fun v => v.1.prodMk v.2
        map_add' := fun u v => by ext x <;> rfl
        map_smul' := fun c u => by ext x <;> rfl } 1
      (fun v => by
        rw [one_mul]
        apply (ContinuousMap.norm_le (v.1.prodMk v.2) (norm_nonneg v)).2
        intro x
        exact max_le_max (v.1.norm_coe_le_norm x) (v.2.norm_coe_le_norm x))
  have he (s : ℝ) : finiteAcousticTrialPoint N B (s, u s) =
      T (B s, shiftedAcousticTrialArrayLift N (u s)) := by
    unfold finiteAcousticTrialPoint
    rfl
  simp only [he]
  exact T.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk hB ((shiftedAcousticTrialArrayLift N).hasFDerivAt.comp_hasDerivAt t hu))

/-- The actual mass derivative uses the background and trial normal
velocities, and lifting it differentiates the ambient operator. -/
theorem exists_hasDerivAt_finiteAcousticTrialMass_total
    (N : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    {u : ℝ → shiftedAcousticTrial N} {v : shiftedAcousticTrial N} {t : ℝ}
    (hu : HasDerivAt u v t)
    (ht : (t, u t) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B) :
    ∃ A' : C(X, Fin 6 → Fin 6 → ℝ),
      HasDerivAt (fun s => (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (s, u s)).1) A' t ∧
      HasDerivAt (fun s => finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s, u s))
        (continuousMatrixMultiplier A') t ∧
      ∀ x : X,
        A' x = fderiv ℝ (fun p => (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1)
          (finiteAcousticTrialPoint N B (t, u t) x)
          (deriv B t x, shiftedAcousticTrialArrayLift N v x) := by
  let U := finiteAcousticTrialDomain N mode ε α ℓ γ B
  let A (s : ℝ) := (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (s, u s)).1
  let p (s : ℝ) := finiteAcousticTrialPoint N B (s, u s)
  let F (q : FiniteAcousticPoint) := (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).1
  have hdt : HasDerivAt (fun s => (s, u s)) (1, v) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) hu
  have hAA := (contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hB ht).fst
  have hA : DifferentiableAt ℝ A t :=
    (hAA.differentiableAt (by simp)).comp (f := fun s => (s, u s)) t hdt.differentiableAt
  have hAd : HasDerivAt A (deriv A t) t := hA.hasDerivAt
  refine ⟨deriv A t, hAd, (continuousMatrixMultiplier (ν := outerTransverseMeasure)).hasFDerivAt
    |>.comp_hasDerivAt t hAd, fun x => ?_⟩
  have hU := isOpen_finiteAcousticTrialDomain N mode hε α ℓ γ hB
  have hnear : ∀ᶠ s in 𝓝 t, (s, u s) ∈ U :=
    hdt.continuousAt.eventually_mem (hU.mem_nhds ht)
  have he : (fun s => (A s) x) =ᶠ[𝓝 t] (fun s => F (p s x)) := by
    filter_upwards [hnear] with s hs
    exact congrArg Prod.fst (finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hs x)
  have hb : HasDerivAt B (deriv B t) t := (hB.differentiable (by simp) t).hasDerivAt
  let ev : C(X, FiniteAcousticPoint) →L[ℝ] FiniteAcousticPoint := ContinuousMap.evalCLM ℝ x
  have hp : HasDerivAt (fun s => p s x) (deriv B t x, shiftedAcousticTrialArrayLift N v x) t :=
    ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_finiteAcousticTrialPoint_along N hb hu)
  have hF : DifferentiableAt ℝ F (p t x) :=
    (((contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).fst).contDiffAt
      ((isOpen_finiteAcousticPointDomain mode hε α ℓ γ).mem_nhds
        (show p t x ∈ finiteAcousticPointDomain mode ε α ℓ γ from
          (show ∀ y, p t y ∈ finiteAcousticPointDomain mode ε α ℓ γ from ht) x))).differentiableAt (by simp)
  let evA : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (Fin 6 → Fin 6 → ℝ) :=
    ContinuousMap.evalCLM ℝ x
  have hval : HasDerivAt (fun s => A s x) (deriv A t x) t :=
    evA.hasFDerivAt.comp_hasDerivAt t hAd
  have hFd : HasFDerivAt F (fderiv ℝ F (p t x)) (p t x) := hF.hasFDerivAt
  have hchain : HasDerivAt (fun s => F (p s x))
      (fderiv ℝ F (p t x) (deriv B t x, shiftedAcousticTrialArrayLift N v x)) t := by
    simpa only [Function.comp_def] using hFd.comp_hasDerivAt (f := fun s => p s x) t hp
  exact hval.unique (hchain.congr_of_eventuallyEq he)

/-- On a compact pointwise domain the total normal operator derivative is
bounded by the actual lifted velocity and prescribed background derivative,
with a constant independent of the cutoff. -/
theorem exists_bound_finiteAcousticTrialMass_total
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) {B : ℝ → C(X, FiniteAcousticBackground)}, ContDiff ℝ ∞ B →
      ∀ {u : ℝ → shiftedAcousticTrial N} {v : shiftedAcousticTrial N} {t : ℝ},
        HasDerivAt u v t →
        (∀ x, finiteAcousticTrialPoint N B (t, u t) x ∈ K) →
        ∃ A' : H →L[ℝ] H,
          HasDerivAt (fun s => finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s, u s)) A' t ∧
          ‖A'‖ ≤ C * max ‖deriv B t‖ ‖shiftedAcousticTrialArrayLift N v‖ := by
  let F (p : FiniteAcousticPoint) := (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1
  let U := finiteAcousticPointDomain mode ε α ℓ γ
  let P : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
    continuousMatrixMultiplier (ν := outerTransverseMeasure)
  have hF : ContDiffOn ℝ ∞ F U := (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).fst
  have hFd : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) (by simp)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hFd.continuousOn.mono hKU).norm
  let M₀ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  refine ⟨‖P‖ * M₀, mul_nonneg P.opNorm_nonneg hM₀, ?_⟩
  intro N B hB u v t hu ht
  have htU : (t, u t) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B := by
    unfold finiteAcousticTrialDomain
    exact fun x => hKU (ht x)
  obtain ⟨A', _, hA, hpoint⟩ := exists_hasDerivAt_finiteAcousticTrialMass_total N mode hε α ℓ δ γ
    hB hu htU
  refine ⟨P A', hA, ?_⟩
  have hmax : 0 ≤ max ‖deriv B t‖ ‖shiftedAcousticTrialArrayLift N v‖ :=
    (norm_nonneg _).trans (le_max_left _ _)
  have hbound : ‖A'‖ ≤ M₀ * max ‖deriv B t‖ ‖shiftedAcousticTrialArrayLift N v‖ := by
    apply (ContinuousMap.norm_le A' (mul_nonneg hM₀ hmax)).2
    intro x
    rw [hpoint x]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((hM (mem_image_of_mem _ (ht x))).trans (le_max_left _ _))
      (max_le_max ((deriv B t).norm_coe_le_norm x)
        ((shiftedAcousticTrialArrayLift N v).norm_coe_le_norm x))
      (norm_nonneg _) hM₀)
  exact (P.le_opNorm A').trans ((mul_le_mul_of_nonneg_left hbound P.opNorm_nonneg).trans_eq
    (mul_assoc _ _ _).symm)

/-- The strict pointwise normal mass and all secant denominator margins
persist on a compact neighborhood of a compact set of initial jets. -/
theorem exists_finiteAcousticPointMass_margin (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) {K : Set FiniteAcousticPoint}
    (hK : IsCompact K) (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ r > (0 : ℝ), IsCompact (cthickening r K) ∧
      cthickening r K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      ∀ p ∈ cthickening r K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) := by
  let F (p : FiniteAcousticPoint) := (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1
  let U := finiteAcousticPointDomain mode ε α ℓ γ
  let K' := K ×ˢ closedBall (0 : FiniteAcousticPoint) 1
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hU : IsOpen U := isOpen_finiteAcousticPointDomain mode hε α ℓ γ
  have hF : ContinuousOn F U :=
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).fst.continuousOn
  let P (s : ℝ) (p : FiniteAcousticPoint × FiniteAcousticPoint) :
      Matrix (Fin 6) (Fin 6) ℝ := Matrix.of (F (p.1 + s • p.2))
  have hcont (p : FiniteAcousticPoint × FiniteAcousticPoint) (hp : p ∈ K') (i j : Fin 6) :
      ContinuousAt (fun y : ℝ × (FiniteAcousticPoint × FiniteAcousticPoint) => P y.1 y.2 i j)
        (0, p) := by
    have he : p.1 + (0 : ℝ) • p.2 ∈ U := by simpa using hKU hp.1
    let G (y : ℝ × (FiniteAcousticPoint × FiniteAcousticPoint)) := y.2.1 + y.1 • y.2.2
    have hg : Continuous G :=
      continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)
    have hFt : ContinuousAt F (G (0, p)) := hF.continuousAt (hU.mem_nhds he)
    have hf : ContinuousAt (F ∘ G) (0, p) := ContinuousAt.comp (f := G) hFt hg.continuousAt
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hf
  have hzero (p : FiniteAcousticPoint × FiniteAcousticPoint) (hp : p ∈ K') (z : Fin 6 → ℝ) :
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (P 0 p *ᵥ z) := by
    simpa only [P, zero_smul, add_zero, F] using hM p.1 hp.1 z
  obtain ⟨ρ, hρ, hnear⟩ := eventually_nhds_iff_ball.mp
    (eventually_finite_graph_mass_lower hK' P hc hcont hzero)
  obtain ⟨s, hs, hsU⟩ := hK.exists_cthickening_subset_open hU hKU
  let r := min s (ρ / 2)
  have hr : 0 < r := lt_min hs (half_pos hρ)
  refine ⟨r, hr, hK.cthickening, (cthickening_mono (min_le_left _ _) K).trans hsU, ?_⟩
  intro p hp z
  rw [hK.cthickening_eq_biUnion_closedBall hr.le] at hp
  obtain ⟨q, hq, hdist⟩ := mem_iUnion₂.mp hp
  let d := r⁻¹ • (p - q)
  have hd : d ∈ closedBall (0 : FiniteAcousticPoint) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by simpa [dist_eq_norm] using hdist)
  have hpert (p : FiniteAcousticPoint) (d : FiniteAcousticPoint) (hp : p ∈ K)
      (hd : d ∈ closedBall (0 : FiniteAcousticPoint) 1) :
      (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (F (p + r • d)) *ᵥ z) :=
    hnear r (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ)) (p, d) ⟨hp, hd⟩ z
  have he : q + r • d = p := by
    rw [show d = r⁻¹ • (p - q) from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  simpa only [he, F] using hpert q d hq hd

/-- The scalar trial word norm is continuous at each fixed cutoff. -/
theorem continuous_shiftedProjectedWordNorm (N m : ℕ) (J : ℝ) :
    Continuous (shiftedProjectedWordNorm (N := N) J m) := by
  unfold shiftedProjectedWordNorm
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun w _ =>
    (graphTangentialWord (D N J) w).continuous.norm.pow 2)

/-- The zeroth section norm is controlled termwise by the trial word norm. -/
theorem norm_le_shiftedProjectedWordNorm {N : ℕ} (J : ℝ) (m : ℕ) (u : shiftedAcousticTrial N) :
    ‖u‖ ≤ shiftedProjectedWordNorm J m u :=
  norm_shifted_projected_word_le_word_norm (w := []) (Nat.zero_le m) u

/-- A closed bootstrap range uses the higher word bound and the displacement
in section supremum norm from the projected trace. -/
def finiteAcousticTrialWindow (N m : ℕ) (J a T R η : ℝ) (u₀ : shiftedAcousticTrial N) :
    Set (ℝ × shiftedAcousticTrial N) :=
  {q | q.1 ∈ Icc a (a + T) ∧ shiftedProjectedWordNorm J m q.2 ≤ R ∧
    ‖shiftedAcousticTrialArrayLift N (q.2 - u₀)‖ ≤ η}

/-- The bootstrap range is compact at each fixed real cutoff. -/
theorem isCompact_finiteAcousticTrialWindow (N m : ℕ) (J a T R η : ℝ)
    (u₀ : shiftedAcousticTrial N) : IsCompact (finiteAcousticTrialWindow N m J a T R η u₀) := by
  let V := shiftedAcousticTrial N
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : V) R)).of_isClosed_subset
  · have hs : Continuous (Prod.snd : ℝ × V → V) := continuous_snd
    have hg : Continuous (fun q : ℝ × V => ‖shiftedAcousticTrialArrayLift N (q.2 - u₀)‖) :=
      ((shiftedAcousticTrialArrayLift N).continuous.comp (hs.sub continuous_const)).norm
    exact (isClosed_Icc.preimage (continuous_fst : Continuous (Prod.fst : ℝ × V → ℝ))).inter
      ((isClosed_le ((continuous_shiftedProjectedWordNorm N m J).comp hs)
        continuous_const).inter (isClosed_le hg continuous_const))
  · intro q hq
    change q.1 ∈ Icc a (a + T) ∧ shiftedProjectedWordNorm J m q.2 ≤ R ∧
      ‖shiftedAcousticTrialArrayLift N (q.2 - u₀)‖ ≤ η at hq
    refine ⟨hq.1, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_shiftedProjectedWordNorm J m q.2).trans hq.2.1

private theorem prefix_constraints_of_strict {a b R S : ℝ} (hab : a < b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Ico a b)) (hg : ContinuousOn g (Ico a b))
    (hfa : f a ≤ R) (hga : g a ≤ S)
    (hstrict : ∀ t ∈ Ico a b, (∀ s ∈ Icc a t, f s ≤ R ∧ g s ≤ S) → f t < R ∧ g t < S) :
    ∀ t ∈ Ico a b, f t ≤ R ∧ g t ≤ S := by
  let I := Ico a b
  let A : Set I := {t | ∀ s ∈ Icc a (t : ℝ), f s ≤ R ∧ g s ≤ S}
  let T (s : ℝ) (hs : a ≤ s) (t : I) : I :=
    ⟨min s t, le_min hs t.property.1, (min_le_right _ _).trans_lt t.property.2⟩
  have hT (s : ℝ) (hs : a ≤ s) : Continuous (T s hs) :=
    (continuous_const.min continuous_subtypeVal).subtype_mk _
  have hA : A = ⋂ s : Ici a, {t | f (T s s.property t) ≤ R ∧ g (T s s.property t) ≤ S} := by
    ext t
    simp only [A, mem_ofPred_eq, mem_iInter]
    constructor
    · intro ht s
      exact ht _ ⟨(T s s.property t).property.1, min_le_right _ _⟩
    · intro ht s hs
      have hh := ht ⟨s, hs.1⟩
      exact min_eq_left hs.2 ▸ hh
  have hcl : IsClosed A := by
    rw [hA]
    exact isClosed_iInter fun s => (isClosed_le (hf.domRestrict.comp (hT s s.property))
      continuous_const).inter (isClosed_le (hg.domRestrict.comp (hT s s.property)) continuous_const)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hlt := hstrict t t.property ht
    have hlocal : {s : I | f s < R ∧ g s < S} ∈ 𝓝 t := by
      exact ((isOpen_lt hf.domRestrict continuous_const).inter
        (isOpen_lt hg.domRestrict continuous_const)).mem_nhds hlt
    have hev : ∀ᶠ s : ℝ in 𝓝[I] (t : ℝ), f s < R ∧ g s < S :=
      (eventually_nhds_subtype_iff I t (fun s => f s < R ∧ g s < S)).mp hlocal
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    have hball : {s : I | (s : ℝ) ∈ ball (t : ℝ) r} ∈ 𝓝 t :=
      ((isOpen_ball : IsOpen (ball (t : ℝ) r)).preimage continuous_subtypeVal).mem_nhds
        (mem_ball_self hr)
    filter_upwards [hball] with s hs
    intro z hz
    by_cases hzt : z ≤ (t : ℝ)
    · exact ht z ⟨hz.1, hzt⟩
    · have hzB : z ∈ ball (t : ℝ) r :=
        (convex_ball _ _).ordConnected.out (mem_ball_self hr) hs ⟨le_of_not_ge hzt, hz.2⟩
      have hzI : z ∈ I := ⟨hz.1, hz.2.trans_lt s.property.2⟩
      exact ⟨(hsub ⟨hrU hzB, hzI⟩).1.le, (hsub ⟨hrU hzB, hzI⟩).2.le⟩
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Ico a b).isPreconnected
  have ha : (⟨a, le_rfl, hab⟩ : I) ∈ A := by
    intro t ht
    rw [le_antisymm ht.2 ht.1]
    exact ⟨hfa, hga⟩
  have hall : (univ : Set I) ⊆ A :=
    isPreconnected_univ.subset_isClopen ⟨hcl, hopen⟩ ⟨_, mem_univ _, ha⟩
  intro t ht
  exact hall (mem_univ (⟨t, ht⟩ : I)) t ⟨ht.1, le_rfl⟩

/-- The energy is evaluated with the actual mass at the current trial state. -/
noncomputable def finiteAcousticTrialEnergy (N m : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (p : ℝ × shiftedAcousticTrial N) : ℝ :=
  ∑ w ∈ graphWordsThrough ShiftedAcousticTangentialLetter m,
    let z := graphTangentialWord (D N J) w p.2
    inner ℝ (z : H) (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p z)

/-- Coercivity of the state-dependent mass controls the squared word norm. -/
theorem mul_shiftedProjectedWordNorm_sq_le_energy (N m : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (p : ℝ × shiftedAcousticTrial N) {c : ℝ}
    (hc : ∀ x : H, c * ‖x‖ ^ 2 ≤
      inner ℝ x (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p x)) :
    c * shiftedProjectedWordNorm J m p.2 ^ 2 ≤ finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B p := by
  unfold shiftedProjectedWordNorm finiteAcousticTrialEnergy
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => hc (graphTangentialWord (D N J) w p.2 : H)

/-- A uniform bound on the lower-order normal velocity makes every
corresponding tangential word trajectory uniformly Lipschitz in section L². -/
theorem lipschitzOnWith_finiteAcousticTrial_words {N m : ℕ} {J a b : ℝ}
    {u v : ℝ → shiftedAcousticTrial N} {M : ℝ≥0}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (v t) t)
    (hvel : ∀ t ∈ Icc a b, shiftedProjectedWordNorm J m (v t) ≤ M)
    (w : List ShiftedAcousticTangentialLetter) (hw : w.length ≤ m) :
    LipschitzOnWith M (fun t => (graphTangentialWord (D N J) w (u t) : H)) (Icc a b) := by
  let W := (shiftedAcousticTrial N).subtypeL.comp (graphTangentialWord (D N J) w)
  apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => W (v t))
  · exact fun t ht => (W.hasFDerivAt.comp_hasDerivAt t (hu t ht)).hasDerivWithinAt
  · exact fun t ht => (norm_shifted_projected_word_le_word_norm hw (v t)).trans (hvel t ht)

/-- The word energy and lifted velocity estimates on a closed bootstrap
range imply a common positive lifespan for the actual projected IVPs.
The assumptions concern pointwise estimates along solutions inside the
range, so no common interval of existence is needed. -/
theorem exists_uniform_finiteAcousticNonlinear_of_energy_rate
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    {a T₀ R η c E₀ K : ℝ} {M : ℝ≥0} (hT₀ : 0 < T₀) (hR : 0 < R) (hη : 0 < η)
    (hc : 0 < c) (hE₀ : E₀ < c * R ^ 2) (v₀ : H)
    (hTube : ∀ N ≥ N₀,
      finiteAcousticTrialWindow N m J a T₀ R η ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ⊆
        finiteAcousticPositiveTube N mode hε α ℓ δ γ B)
    (hcoer : ∀ N ≥ N₀, ∀ p ∈ finiteAcousticTrialWindow N m J a T₀ R η
      ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀), ∀ z : H, c * ‖z‖ ^ 2 ≤
        inner ℝ z (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p z))
    (hinitWord : ∀ N ≥ N₀, shiftedProjectedWordNorm J m
      ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ≤ R)
    (hinitEnergy : ∀ N ≥ N₀, finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B
      (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) ≤ E₀)
    (hRate : ∀ N ≥ N₀, ∀ (u : ℝ → shiftedAcousticTrial N) t,
      (t, u t) ∈ finiteAcousticTrialWindow N m J a T₀ R η
        ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀) →
      HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t →
      ∃ d, HasDerivAt (fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s)) d t ∧ d ≤ K)
    (hVelocity : ∀ N ≥ N₀, ∀ p ∈ finiteAcousticTrialWindow N m J a T₀ R η
      ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀),
        ‖shiftedAcousticTrialArrayLift N (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B p)‖ ≤ M) :
    ∃ T ∈ Ioc 0 T₀, ∀ N ≥ N₀, ∃ u : ℝ → shiftedAcousticTrial N,
      u a = (shiftedAcousticTrial N).orthogonalProjectionOnto v₀ ∧
      LipschitzOnWith M (fun t => shiftedAcousticTrialArrayLift N (u t)) (Icc a (a + T)) ∧
      ∀ t ∈ Icc a (a + T),
        (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t ∧
        FiniteAcousticProjectedEquation N J Ω
          (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t))
          (u t) (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) ∧
        shiftedProjectedWordNorm J m (u t) < R ∧
        ‖shiftedAcousticTrialArrayLift N (u t - (shiftedAcousticTrial N).orthogonalProjectionOnto v₀)‖ < η := by
  have hEcont : ContinuousAt (fun s : ℝ => E₀ + K * s) 0 := by fun_prop
  have hMcont : ContinuousAt (fun s : ℝ => (M : ℝ) * s) 0 := by fun_prop
  obtain ⟨r, hr, hsmall⟩ := eventually_nhds_iff_ball.mp
    ((hEcont.eventually_lt continuousAt_const (by simpa using hE₀)).and
      (hMcont.eventually_lt continuousAt_const (by simpa using hη)))
  let S := min T₀ (r / 2)
  have hS : 0 < S := lt_min hT₀ (half_pos hr)
  have hS₀ : S ≤ T₀ := min_le_left _ _
  have hcap (t : ℝ) (ht : t ∈ Icc a (a + S)) :
      E₀ + K * (t - a) < c * R ^ 2 ∧ (M : ℝ) * (t - a) < η := by
    apply hsmall (t - a)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (show t - a ≤ S by linarith [ht.2]).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hr))
  refine ⟨S / 2, ⟨half_pos hS, (half_le_self hS.le).trans hS₀⟩, fun N hN => ?_⟩
  let V := shiftedAcousticTrial N
  let u₀ := V.orthogonalProjectionOnto v₀
  let F := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B
  let U := finiteAcousticPositiveTube N mode hε α ℓ δ γ B
  let E := finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B
  let A := finiteAcousticTrialWindow N m J a T₀ R η u₀
  let lift := shiftedAcousticTrialArrayLift N
  have ha : (a, u₀) ∈ A := by
    change a ∈ Icc a (a + T₀) ∧ shiftedProjectedWordNorm J m u₀ ≤ R ∧ ‖lift (u₀ - u₀)‖ ≤ η
    exact ⟨⟨le_rfl, by linarith⟩, hinitWord N hN, by simp [hη.le]⟩
  have hstart : (a, u₀) ∈ U := hTube N hN ha
  have hCd := isCompact_finiteAcousticTrialWindow N m J a T₀ R η u₀
  have hprefix (u : ℝ → V) (hinit : u a = u₀) {b : ℝ} (hab : a < b) (hbS : b ≤ a + S)
      (hsol : ∀ t ∈ Ico a b, HasDerivAt u (F (t, u t)) t) :
      ∀ t ∈ Ico a b, (t, u t) ∈ A ∧
        shiftedProjectedWordNorm J m (u t) < R ∧ ‖lift (u t - u₀)‖ < η := by
    let f (t : ℝ) := shiftedProjectedWordNorm J m (u t)
    let g (t : ℝ) := ‖lift (u t - u₀)‖
    have hu : ContinuousOn u (Ico a b) := HasDerivAt.continuousOn hsol
    have hf : ContinuousOn f (Ico a b) :=
      (continuous_shiftedProjectedWordNorm N m J).comp_continuousOn hu
    have hg : ContinuousOn g (Ico a b) := (lift.continuous.comp_continuousOn
      (hu.sub continuousOn_const)).norm
    have hmem (t : ℝ) (ht : t ∈ Ico a b) (hfg : f t ≤ R ∧ g t ≤ η) : (t, u t) ∈ A := by
      exact ⟨⟨ht.1, ht.2.le.trans (hbS.trans (by linarith))⟩, hfg⟩
    have hstrict (t : ℝ) (ht : t ∈ Ico a b) (hfg : ∀ s ∈ Icc a t, f s ≤ R ∧ g s ≤ η) :
        f t < R ∧ g t < η := by
      have hsub : Icc a t ⊆ Ico a b := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hA (s : ℝ) (hs : s ∈ Icc a t) : (s, u s) ∈ A := hmem s (hsub hs) (hfg s hs)
      have hDer (s : ℝ) (hs : s ∈ Icc a t) := hRate N hN u s (hA s hs) (hsol s (hsub hs))
      choose d hd hdle using hDer
      let d' (s : ℝ) := if h : s ∈ Icc a t then d s h else 0
      have hd' (s : ℝ) (hs : s ∈ Icc a t) : HasDerivAt (fun r => E (r, u r)) (d' s) s := by
        simpa only [d', dite_eq_left hs] using hd s hs
      have hK' (s : ℝ) (hs : s ∈ Ico a t) : d' s ≤ K := by
        have hs' := Ico_subset_Icc_self hs
        simpa only [d', dite_eq_left hs'] using hdle s hs'
      let Γ (s : ℝ) := E₀ + K * (s - a)
      have hΓ (s : ℝ) : HasDerivAt Γ K s := by
        simpa only [Γ, id_eq, mul_one, zero_add] using
          ((hasDerivAt_id s).sub_const a).const_mul K |>.const_add E₀
      have hE : E (t, u t) ≤ Γ t :=
        image_le_of_deriv_right_le_deriv_boundary (HasDerivAt.continuousOn hd')
          (fun s hs => (hd' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
          (by simpa only [Γ, sub_self, mul_zero, add_zero, hinit] using hinitEnergy N hN)
          (HasDerivAt.continuousOn fun s _ => hΓ s)
          (fun s _ => (hΓ s).hasDerivWithinAt) hK' ⟨ht.1, le_rfl⟩
      have hco := mul_shiftedProjectedWordNorm_sq_le_energy N m mode hε α ℓ δ γ J B
        (t, u t) (hcoer N hN _ (hA t ⟨ht.1, le_rfl⟩))
      have hsT := hcap t ⟨ht.1, ht.2.le.trans hbS⟩
      refine ⟨(sq_lt_sq₀ (Real.sqrt_nonneg _) hR.le).mp
        ((mul_lt_mul_iff_right₀ hc).mp (hco.trans_lt (hE.trans_lt hsT.1))), ?_⟩
      have hL (s : ℝ) (hs : s ∈ Icc a t) :
          HasDerivAt (fun r => lift (u r)) (lift (F (s, u s))) s :=
        lift.hasFDerivAt.comp_hasDerivAt s (hsol s (hsub hs))
      have hdisp := norm_image_sub_le_of_norm_deriv_right_le_segment
        (HasDerivAt.continuousOn hL)
        (fun s hs => (hL s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => hVelocity N hN _ (hA s (Ico_subset_Icc_self hs))) t ⟨ht.1, le_rfl⟩
      simpa only [g, map_sub, ← hinit] using hdisp.trans_lt hsT.2
    have hcl := prefix_constraints_of_strict hab hf hg (by simpa only [f, hinit] using hinitWord N hN)
      (by simp [g, hinit, hη.le]) hstrict
    exact fun t ht => ⟨hmem t ht (hcl t ht),
      hstrict t ht (fun s hs => hcl s ⟨hs.1, hs.2.trans_lt ht.2⟩)⟩
  obtain ⟨u, hu, hg | ⟨b, hb, hloc, hmax, _⟩⟩ :=
    exists_maximal_finiteAcousticNonlinear N mode hε α ℓ δ γ J Ω hB (a := a) v₀ hstart
  · have hsm := hprefix u hu (show a < a + S by linarith) le_rfl
      (fun t ht => (hg t ht.1).2.1)
    have hsub : Icc a (a + S / 2) ⊆ Ico a (a + S) :=
      fun t ht => ⟨ht.1, ht.2.trans_lt (by linarith)⟩
    refine ⟨u, hu, ?_, fun t ht => ⟨(hg t ht.1).1, (hg t ht.1).2.1,
      (hg t ht.1).2.2, (hsm t (hsub ht)).2⟩⟩
    exact (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (lift.hasFDerivAt.comp_hasDerivAt t (hg t ht.1).2.1).hasDerivWithinAt)
      (fun t ht => hVelocity N hN _ (hsm t (hsub ht)).1)
  · have hbT : a + S / 2 < b := by
      by_contra! hbad
      have hsm := hprefix u hu hb (hbad.trans (by linarith)) (fun t ht => (hloc t ht).2.1)
      obtain ⟨d, hd, w, hew, hw⟩ := exists_extend_finiteAcousticNonlinear_of_isCompact
        N mode hε α ℓ δ γ J Ω hB hCd (hTube N hN) hb (fun t ht => (hsm t ht).1)
        (fun t ht => (hloc t ht).2.1)
      exact hmax d hd ⟨w, (hew ⟨le_rfl, hb⟩).trans hu, hw⟩
    let d := min b (a + S)
    have htd : a + S / 2 < d := lt_min hbT (by linarith)
    have hsub : Icc a (a + S / 2) ⊆ Ico a d := fun t ht => ⟨ht.1, ht.2.trans_lt htd⟩
    have hdsub : Ico a d ⊆ Ico a b := fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have hsm := hprefix u hu (by linarith) (min_le_right _ _)
      (fun t ht => (hloc t (hdsub ht)).2.1)
    refine ⟨u, hu, ?_, fun t ht => ⟨(hloc t (hdsub (hsub ht))).1,
      (hloc t (hdsub (hsub ht))).2.1, (hloc t (hdsub (hsub ht))).2.2, (hsm t (hsub ht)).2⟩⟩
    exact (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (lift.hasFDerivAt.comp_hasDerivAt t (hloc t (hdsub (hsub ht))).2.1).hasDerivWithinAt)
      (fun t ht => hVelocity N hN _ (hsm t (hsub ht)).1)

/-- The reconstructed point uses exactly the background and retained trial
components in the two factors. -/
theorem finiteAcousticTrialPoint_apply (N : ℕ) (B : ℝ → C(X, FiniteAcousticBackground))
    (t : ℝ) (u : shiftedAcousticTrial N) (x : X) :
    finiteAcousticTrialPoint N B (t, u) x = (B t x, shiftedAcousticTrialArrayLift N u x) := by
  unfold finiteAcousticTrialPoint
  rfl

/-- A pointwise margin on the actual substituted coefficient gives the same
mass estimate before Galerkin compression. -/
theorem finiteAcousticTrialMass_coercive (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    {p : ℝ × shiftedAcousticTrial N} (hp : p ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B)
    {c : ℝ} (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ
        (finiteAcousticTrialPoint N B p x)).1 *ᵥ z)) (z : H) :
    c * ‖z‖ ^ 2 ≤ inner ℝ z (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p z) := by
  unfold finiteAcousticTrialMassOperator continuousMatrixMultiplier
  change _ ≤ inner ℝ z (continuousMatrixAction _ z)
  unfold continuousMatrixAction
  apply mul_norm_sq_le_inner_l2MatrixMultiplier _ _ _ z
  intro x v
  have he := congrArg Prod.fst (finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hp x)
  change (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1 x =
    (finiteAcousticPointCoefficients mode ε α ℓ δ γ (finiteAcousticTrialPoint N B p x)).1 at he
  rw [he]
  exact hM x v

/-- From a compact set of admissible projected initial values with a strict
normal mass margin, one time window and one supremum displacement radius
retain the actual positive tube at every cutoff. The higher word threshold
does not affect these geometric margins. -/
theorem exists_finiteAcousticTrialWindows_in_positiveTube
    (N₀ : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : Continuous B)
    {a c : ℝ} (hc : 0 < c) (v₀ : H) {K : Set FiniteAcousticPoint}
    (hK : IsCompact K) (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hinit : ∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
      (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) x ∈ K)
    (hM : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ η > (0 : ℝ), ∃ K' : Set FiniteAcousticPoint,
      IsCompact K' ∧ K' ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      ∀ N ≥ N₀, ∀ (m : ℕ) (J R : ℝ) (p : ℝ × shiftedAcousticTrial N),
        p ∈ finiteAcousticTrialWindow N m J a T R η
          ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀) →
        (∀ x, finiteAcousticTrialPoint N B p x ∈ K') ∧
        p ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        ∀ z : H, (c / 2) * ‖z‖ ^ 2 ≤
          inner ℝ z (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p z) := by
  obtain ⟨r, hr, hcompact, hsub, hmargin⟩ :=
    exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ hK hKU hc hM
  have hcv : ContinuousAt (fun t => ‖B t - B a‖) a :=
    (hB.continuousAt.sub continuousAt_const).norm
  obtain ⟨s, hs, hsmall⟩ := eventually_nhds_iff_ball.mp
    (hcv.eventually_lt continuousAt_const (by simpa using hr))
  refine ⟨s / 2, half_pos hs, r, hr, cthickening r K, hcompact, hsub, ?_⟩
  intro N hN m J R p hp
  let V := shiftedAcousticTrial N
  let u₀ := V.orthogonalProjectionOnto v₀
  let lift := shiftedAcousticTrialArrayLift N
  change p.1 ∈ Icc a (a + s / 2) ∧ _ ∧ ‖lift (p.2 - u₀)‖ ≤ r at hp
  have htime : p.1 ∈ ball a s := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
    linarith [hp.1.2]
  have hpt (x : X) : finiteAcousticTrialPoint N B p x ∈ cthickening r K := by
    apply mem_cthickening_of_dist_le _ _ _ _ (hinit N hN x)
    rw [show p = (p.1, p.2) from rfl, finiteAcousticTrialPoint_apply,
      finiteAcousticTrialPoint_apply, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨((B p.1 - B a).norm_coe_le_norm x).trans (hsmall p.1 htime).le,
      by
        rw [show lift p.2 x - lift u₀ x = lift (p.2 - u₀) x by rw [map_sub]; rfl]
        exact ((lift (p.2 - u₀)).norm_coe_le_norm x).trans hp.2.2⟩
  have hpU : p ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B := by
    unfold finiteAcousticTrialDomain
    exact fun x => hsub (hpt x)
  exact ⟨hpt, mem_finiteAcousticPositiveTube_of_pointwise N mode hε α ℓ δ γ hpU (half_pos hc)
    (fun x => hmargin _ (hpt x)), finiteAcousticTrialMass_coercive N mode hε α ℓ δ γ B hpU
      (fun x => hmargin _ (hpt x))⟩

/-- The physical mass and each graph flux are symmetric at every admissible
trial state. -/
theorem finiteAcousticTrialOperators_symmetric (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    {p : ℝ × shiftedAcousticTrial N} (hp : p ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B) :
    let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
    ((continuousMatrixMultiplier (ν := outerTransverseMeasure) C.1 : H →ₗ[ℝ] H).IsSymmetric) ∧
      ∀ j, ((continuousMatrixMultiplier (ν := outerTransverseMeasure) (C.2.1 j) : H →ₗ[ℝ] H).IsSymmetric) := by
  intro C
  have hsym x : (Matrix.of (C.1 x)).IsSymm ∧ ∀ j, (Matrix.of (C.2.1 j x)).IsSymm := by
    let q := finiteAcousticTrialPoint N B p x
    have he : (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) =
        finiteAcousticPointCoefficients mode ε α ℓ δ γ q :=
      finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hp x
    let A := acousticOuterPhysicalSignedPrincipal mode ε q.speed α ℓ q.height
      (finiteAcousticPointJet mode ε γ q) q.shear (Matrix.of q.frame)
    have hA : A.2.2.IsSymm := acoustic_outer_signed_principal_isSymm mode ε q.speed α ℓ q.height
      (finiteAcousticPointJet mode ε γ q) q.shear (ε⁻¹ • Matrix.of q.frame)
    obtain ⟨hm, hf⟩ := finite_graph_completed_symmetrizer_isSymm mode ε q.speed A.1 A.2.1
      hA (shiftedRotationKernel q.sphere)
    constructor
    · rw [show C.1 x = (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).1 from congrArg Prod.fst he]
      exact hm
    · intro j
      rw [show C.2.1 j x = (finiteAcousticPointCoefficients mode ε α ℓ δ γ q).2.1 j
        from congrArg (fun z => z.2.1 j) he]
      exact hf j
  constructor
  · change (continuousMatrixAction (ν := outerTransverseMeasure) C.1 : H →ₗ[ℝ] H).IsSymmetric
    unfold continuousMatrixAction
    exact isSymmetric_l2MatrixMultiplier _ _ fun x => (hsym x).1
  · intro j
    change (continuousMatrixAction (ν := outerTransverseMeasure) (C.2.1 j) : H →ₗ[ℝ] H).IsSymmetric
    unfold continuousMatrixAction
    exact isSymmetric_l2MatrixMultiplier _ _ fun x => (hsym x).2 j

/-- The physical fluxes compressed after expansion to the five independent generators. -/
noncomputable def finiteAcousticTrialGeneratorFlux (N : ℕ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (i : ShiftedAcousticTangentialLetter) :
    shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N :=
  graphGalerkinCompression (shiftedAcousticTrial N) (continuousMatrixMultiplier
    (ν := outerTransverseMeasure) (finiteAcousticGeneratorFlux Ω C.2.1 i))

private theorem finiteAcousticProjectedEquation_expanded (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u v : shiftedAcousticTrial N)
    (h : FiniteAcousticProjectedEquation N J Ω C u v) :
    let V := shiftedAcousticTrial N
    let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
    graphGalerkinCompression V (P C.1) v +
      (∑ i, finiteAcousticTrialGeneratorFlux N Ω C i (D N J i u)) =
      V.orthogonalProjectionOnto (P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2) := by
  simp only [FiniteAcousticProjectedEquation] at h
  rw [sum_finiteAcousticTrialFlux_eq_generatorFlux N J Ω C u] at h
  simpa only [finiteAcousticTrialGeneratorFlux, graphGalerkinCompression, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_add, map_sum] using h

/-- The commuted right-hand side of the actual projected equation. It keeps
the mass commutator against the evolving normal velocity and the full
flux commutator, including the rotation brackets. -/
noncomputable def finiteAcousticTrialCommutedSource (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u v : shiftedAcousticTrial N)
    (w : List ShiftedAcousticTangentialLetter) : shiftedAcousticTrial N :=
  let V := shiftedAcousticTrial N
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let M := graphGalerkinCompression V (P C.1)
  let S (y : V) := ∑ j, finiteAcousticTrialGeneratorFlux N Ω C j (D N J j y)
  let W := graphTangentialWord (D N J) w
  let f := V.orthogonalProjectionOnto (P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2)
  W f - (W (M v) - M (W v)) - (W (S u) - S (W u))

/-- The actual differentiated projected energy has an upper bound in terms
of the supremum size of the mass derivative and flux divergences, and the
L² commuted sources. These are exactly the estimates needed in the
short-time bootstrap. -/
theorem exists_hasDerivAt_finiteAcousticTrialEnergy_le
    (N m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)}
    {u : ℝ → shiftedAcousticTrial N} {t : ℝ} {v : shiftedAcousticTrial N}
    (hu : HasDerivAt u v t) (hp : (t, u t) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B)
    {A' : H →L[ℝ] H}
    (hA : HasDerivAt (fun s => finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s, u s)) A' t)
    {P' : ShiftedAcousticTangentialLetter → H →L[ℝ] H} {R T L G : ℝ}
    (_hR : 0 ≤ R) (hT : 0 ≤ T) (hL : 0 ≤ L) (hG : 0 ≤ G) (hAt : ‖A'‖ ≤ T)
    (hP' : ∀ j, ‖P' j‖ ≤ L)
    (hword : shiftedProjectedWordNorm J m (u t) ≤ R)
    (hflux : ∀ j, HasShiftedCoefficientDeriv J j
      (continuousMatrixMultiplier (finiteAcousticGeneratorFlux Ω
        (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)).2.1 j)) (P' j))
    (heq : FiniteAcousticProjectedEquation N J Ω
      (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)) (u t) v)
    (hComm : ∀ w : List ShiftedAcousticTangentialLetter, w.length ≤ m →
      ‖finiteAcousticTrialCommutedSource N J Ω
        (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)) (u t) v w‖ ≤ G) :
    ∃ e', HasDerivAt (fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s)) e' t ∧
      e' ≤ (graphWordsThrough ShiftedAcousticTangentialLetter m).card *
        ((T + 5 * L) * R ^ 2 + 2 * G * R) := by
  let V := shiftedAcousticTrial N
  let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let M := graphGalerkinCompression V (P C.1)
  let S (x : V) := ∑ j, finiteAcousticTrialGeneratorFlux N Ω C j (D N J j x)
  let f := V.orthogonalProjectionOnto (P C.2.2.1 (u t : H) + shiftedAcousticArrayToL2 C.2.2.2)
  let g := finiteAcousticTrialCommutedSource N J Ω C (u t) v
  have he : M v + S (u t) = f := finiteAcousticProjectedEquation_expanded N J Ω C (u t) v heq
  obtain ⟨hsM, hsS⟩ := finiteAcousticTrialOperators_symmetric N mode hε α ℓ δ γ B hp
  have hsS' (i : ShiftedAcousticTangentialLetter) :
      ((P (finiteAcousticGeneratorFlux Ω C.2.1 i)) : H →ₗ[ℝ] H).IsSymmetric := by
    rcases i with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [finiteAcousticGeneratorFlux_inl_zero, map_smul]
        exact (hsS 0).smul (c := Ω.1) (by simp)
      · rw [show j.succ = (1 : Fin 2) by fin_cases j; rfl,
          finiteAcousticGeneratorFlux_inl_one, map_smul]
        exact (hsS 0).smul (c := Ω.2) (by simp)
    · simpa only [finiteAcousticGeneratorFlux_inr] using hsS i.succ
  have hsingle (w : List ShiftedAcousticTangentialLetter) := by
    let W := graphTangentialWord (D N J) w
    have hwe : M (W v) + S (W (u t)) = g w := by
      change _ = W f - (W (M v) - M (W v)) - (W (S (u t)) - S (W (u t)))
      rw [← he, map_add]
      abel
    exact hasDerivWithinAt_graph_projected_word_energy V (s := univ) hA.hasDerivWithinAt
      (W.hasFDerivAt.comp_hasDerivAt t hu).hasDerivWithinAt hsM hsS'
      (inner_shiftedAcousticTrialTangentialDeriv_eq_neg N J)
      (fun j x => (shifted_trial_deriv_compression (hflux j) N x).trans (add_comm _ _)) hwe
  let W := graphWordsThrough ShiftedAcousticTangentialLetter m
  let rate (w : List ShiftedAcousticTangentialLetter) :=
    let z := graphTangentialWord (D N J) w (u t)
    inner ℝ (z : H) (A' z) + (∑ j, inner ℝ (z : H) (P' j z)) + 2 * inner ℝ z (g w)
  refine ⟨∑ w ∈ W, rate w, ?_, ?_⟩
  · apply HasDerivAt.fun_sum
    intro w _
    exact (hsingle w).1.hasDerivAt univ_mem
  · have hsum : ‖A'‖ + (∑ j, ‖P' j‖) ≤ T + 5 * L := by
      apply add_le_add hAt
      calc
        _ ≤ ∑ _ : ShiftedAcousticTangentialLetter, L := Finset.sum_le_sum fun j _ => hP' j
        _ = _ := by simp
    have hpoint (w : List ShiftedAcousticTangentialLetter) (hw : w ∈ W) :
        rate w ≤ (T + 5 * L) * R ^ 2 + 2 * G * R := by
      let z := graphTangentialWord (D N J) w (u t)
      have hz : ‖z‖ ≤ R :=
        (norm_shifted_projected_word_le_word_norm (mem_graphWordsThrough.mp hw) (u t)).trans hword
      have hr := (le_abs_self (rate w)).trans (hsingle w).2
      exact hr.trans (add_le_add
        (mul_le_mul hsum (pow_le_pow_left₀ (norm_nonneg z) hz 2) (sq_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hComm w (mem_graphWordsThrough.mp hw)) (by norm_num))
          hz (norm_nonneg _) (by positivity)))
    calc
      _ ≤ ∑ _ ∈ W, ((T + 5 * L) * R ^ 2 + 2 * G * R) := Finset.sum_le_sum hpoint
      _ = _ := by simp [W, mul_add]

/-- A section multiplier bound follows from a compact pointwise range,
uniformly in the trial degree. -/
theorem exists_norm_finiteAcousticTrialMass_le
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) (B : ℝ → C(X, FiniteAcousticBackground))
      (p : ℝ × shiftedAcousticTrial N),
        (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
        ‖finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B p‖ ≤ C := by
  let F (p : FiniteAcousticPoint) := (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1
  let P : C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
    continuousMatrixMultiplier (ν := outerTransverseMeasure)
  have hF : ContinuousOn F K :=
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).fst.continuousOn.mono hKU
  obtain ⟨R, hR⟩ := hK.bddAbove_image hF.norm
  let R₀ := max R 0
  refine ⟨‖P‖ * R₀, mul_nonneg P.opNorm_nonneg (le_max_right _ _), fun N B p hp => ?_⟩
  let A := (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1
  have hpU : p ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B := by
    unfold finiteAcousticTrialDomain
    exact fun x => hKU (hp x)
  have ha : ‖A‖ ≤ R₀ := by
    apply (ContinuousMap.norm_le A (le_max_right _ _)).2
    intro x
    have he : A x = F (finiteAcousticTrialPoint N B p x) :=
      congrArg Prod.fst (finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hpU x)
    rw [he]
    exact (hR (mem_image_of_mem _ (hp x))).trans (le_max_left _ _)
  exact (P.le_opNorm A).trans (mul_le_mul_of_nonneg_left ha P.opNorm_nonneg)

/-- The unprojected trace controls the initial word norms of all projected
states. The same trace controls their true nonlinear energies whenever the
initial mass sections have an operator bound. -/
theorem finiteAcousticTrial_initial_energy_le (N m : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a : ℝ) (v₀ : H)
    (v : List ShiftedAcousticTangentialLetter → H)
    (hv : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w v₀ (v w))
    {A : ℝ} (hA : 0 ≤ A)
    (hM : ‖finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B
      (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀)‖ ≤ A) :
    let W := graphWordsThrough ShiftedAcousticTangentialLetter m
    let z := (shiftedAcousticTrial N).orthogonalProjectionOnto v₀
    shiftedProjectedWordNorm J m z ≤ Real.sqrt (∑ w ∈ W, ‖v w‖ ^ 2) ∧
    finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (a, z) ≤ A * ∑ w ∈ W, ‖v w‖ ^ 2 := by
  intro W z
  have ht (w : List ShiftedAcousticTangentialLetter) (hw : w ∈ W) :
      ‖graphTangentialWord (D N J) w z‖ ≤ ‖v w‖ :=
    norm_shifted_projected_word_le_of_has_word (hv w (mem_graphWordsThrough.mp hw)) N
  constructor
  · exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun w hw =>
      pow_le_pow_left₀ (norm_nonneg _) (ht w hw) 2)
  · unfold finiteAcousticTrialEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    let x := graphTangentialWord (D N J) w z
    let M := finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (a, z)
    calc
      inner ℝ (x : H) (M x) ≤ ‖x‖ * ‖M x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (A * ‖x‖) :=
        mul_le_mul_of_nonneg_left (M.le_of_opNorm_le hM (x : H)) (norm_nonneg _)
      _ = A * ‖x‖ ^ 2 := by ring
      _ ≤ A * ‖v w‖ ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (ht w hw) 2) hA

/-- Reduces the common nonlinear lifespan to the spatial commutator and
normal velocity estimates. It constructs the neighborhood, derives the
total mass derivative bound, and runs the energy bootstrap from the
projected trace on the maximal fixed-cutoff solutions. -/
theorem exists_uniform_finiteAcousticNonlinear_of_tame_bounds
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B) {a c : ℝ} (hc : 0 < c)
    (v₀ : H) (v : List ShiftedAcousticTangentialLetter → H)
    (hv : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w v₀ (v w))
    {K₀ : Set FiniteAcousticPoint} (hK₀ : IsCompact K₀)
    (hK₀U : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hinit : ∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
      (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) x ∈ K₀)
    (hM₀ : ∀ p ∈ K₀, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hTame : ∀ (R T : ℝ) (K : Set FiniteAcousticPoint), IsCompact K →
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ →
      ∃ M V : ℝ≥0, ∃ L G : ℝ, 0 ≤ L ∧ 0 ≤ G ∧
        ∀ N ≥ N₀, ∀ (p : ℝ × shiftedAcousticTrial N), p.1 ∈ Icc a (a + T) →
          (∀ x, finiteAcousticTrialPoint N B p x ∈ K) →
          p ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B →
          (∀ z : H, (c / 2) * ‖z‖ ^ 2 ≤ inner ℝ z
            (continuousMatrixMultiplier (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p).1 z)) →
          shiftedProjectedWordNorm J m p.2 ≤ R →
          let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B p
          let w := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B p
          ‖shiftedAcousticTrialArrayLift N w‖ ≤ M ∧ shiftedProjectedWordNorm J (m - 1) w ≤ V ∧
          (∃ F' : ShiftedAcousticTangentialLetter → H →L[ℝ] H, ∀ j, ‖F' j‖ ≤ L ∧
            HasShiftedCoefficientDeriv J j
              (continuousMatrixMultiplier (finiteAcousticGeneratorFlux Ω C.2.1 j)) (F' j)) ∧
          ∀ z : List ShiftedAcousticTangentialLetter, z.length ≤ m →
            ‖finiteAcousticTrialCommutedSource N J Ω C p.2 w z‖ ≤ G) :
    ∃ T > (0 : ℝ), ∃ R > (0 : ℝ), ∃ η > (0 : ℝ), ∃ M V : ℝ≥0, ∀ N ≥ N₀,
      ∃ u : ℝ → shiftedAcousticTrial N,
        u a = (shiftedAcousticTrial N).orthogonalProjectionOnto v₀ ∧
        LipschitzOnWith M (fun t => shiftedAcousticTrialArrayLift N (u t)) (Icc a (a + T)) ∧
        (∀ w : List ShiftedAcousticTangentialLetter, w.length ≤ m - 1 →
          LipschitzOnWith V (fun t => (graphTangentialWord (D N J) w (u t) : H)) (Icc a (a + T))) ∧
        ∀ t ∈ Icc a (a + T),
          (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
          HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t ∧
          FiniteAcousticProjectedEquation N J Ω (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t))
            (u t) (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) ∧
          shiftedProjectedWordNorm J m (u t) < R ∧
          ‖shiftedAcousticTrialArrayLift N (u t - (shiftedAcousticTrial N).orthogonalProjectionOnto v₀)‖ < η ∧
          shiftedProjectedWordNorm J (m - 1)
            (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) ≤ V := by
  obtain ⟨T₀, hT₀, η, hη, K, hK, hKU, hTube⟩ :=
    exists_finiteAcousticTrialWindows_in_positiveTube N₀ mode hε α ℓ δ γ hB.continuous hc
      v₀ hK₀ hK₀U hinit hM₀
  obtain ⟨A, hA, hmass⟩ := exists_norm_finiteAcousticTrialMass_le mode hε α ℓ δ γ hK₀ hK₀U
  obtain ⟨C, hC, hmassDt⟩ := exists_bound_finiteAcousticTrialMass_total mode hε α ℓ δ γ hK hKU
  let Q := ∑ w ∈ graphWordsThrough ShiftedAcousticTangentialLetter m, ‖v w‖ ^ 2
  let E₀ := A * Q
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ E₀ := mul_nonneg hA hQ
  let c' := c / 2
  have hc' : 0 < c' := half_pos hc
  let R := Real.sqrt (E₀ / c') + Real.sqrt Q + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : E₀ < c' * R ^ 2 := by
    have h := (sq_lt_sq₀ (Real.sqrt_nonneg (E₀ / c')) hR.le).mpr
      (show Real.sqrt (E₀ / c') < R by dsimp [R]; linarith [Real.sqrt_nonneg Q])
    rw [Real.sq_sqrt (div_nonneg hE₀ hc'.le)] at h
    exact (div_lt_iff₀ hc').mp h |>.trans_eq (mul_comm _ _)
  have htrace (N : ℕ) (hN : N₀ ≤ N) :=
    finiteAcousticTrial_initial_energy_le N m mode hε α ℓ δ γ J B a v₀ v hv hA
      (hmass N B _ (hinit N hN))
  obtain ⟨M, V, L, G, hL, hG, hsp⟩ := hTame R T₀ K hK hKU
  have hBc : Continuous (fun t => ‖deriv B t‖) :=
    (hB.continuous_deriv (by simp)).norm
  obtain ⟨D₀, hD₀⟩ := (isCompact_Icc (a := a) (b := a + T₀)).bddAbove_image hBc.continuousOn
  let D₁ := C * max (max D₀ 0) (M : ℝ)
  have hD₁ : 0 ≤ D₁ := mul_nonneg hC
    ((le_max_right _ _ : 0 ≤ max D₀ 0).trans (le_max_left _ _))
  let Kenergy : ℝ := (graphWordsThrough ShiftedAcousticTangentialLetter m).card *
    ((D₁ + 5 * L) * R ^ 2 + 2 * G * R)
  have hgeom N (hN : N₀ ≤ N) (p : ℝ × shiftedAcousticTrial N)
      (hp : p ∈ finiteAcousticTrialWindow N m J a T₀ R η
        ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀)) :=
    hTube N hN m J R p hp
  have hsp' N (hN : N₀ ≤ N) (p : ℝ × shiftedAcousticTrial N)
      (hp : p ∈ finiteAcousticTrialWindow N m J a T₀ R η
        ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀)) := by
    have htime : p.1 ∈ Icc a (a + T₀) := hp.1
    have hnorm : shiftedProjectedWordNorm J m p.2 ≤ R := hp.2.1
    obtain ⟨hKp, hUp, hcoer⟩ := hgeom N hN p hp
    exact hsp N hN p htime hKp hUp hcoer hnorm
  have hrate N (hN : N₀ ≤ N) (u : ℝ → shiftedAcousticTrial N) t
      (hp : (t, u t) ∈ finiteAcousticTrialWindow N m J a T₀ R η
        ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀))
      (hu : HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t) :
      ∃ d, HasDerivAt (fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s)) d t ∧
        d ≤ Kenergy := by
    obtain ⟨hv₁, _, ⟨P', hP'⟩, hG'⟩ := hsp' N hN (t, u t) hp
    obtain ⟨A', hAd, hAb⟩ := hmassDt N hB hu (hgeom N hN _ hp).1
    have hBdt : ‖deriv B t‖ ≤ max D₀ 0 :=
      (hD₀ (mem_image_of_mem _ (show t ∈ Icc a (a + T₀) from hp.1))).trans (le_max_left _ _)
    have hAb' : ‖A'‖ ≤ D₁ :=
      hAb.trans (mul_le_mul_of_nonneg_left (max_le_max hBdt hv₁) hC)
    exact exists_hasDerivAt_finiteAcousticTrialEnergy_le N m mode hε α ℓ δ γ J Ω hu
      (hgeom N hN _ hp).2.1.1 hAd hR.le hD₁ hL hG hAb' (fun j => (hP' j).1)
      hp.2.1 (fun j => (hP' j).2)
      (finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω (hgeom N hN _ hp).2.1) hG'
  obtain ⟨T, hT, hsol⟩ := exists_uniform_finiteAcousticNonlinear_of_energy_rate
    N₀ m mode hε α ℓ δ γ J Ω hB hT₀ hR hη hc' hsmall v₀ (fun N hN p hp => (hgeom N hN p hp).2.1)
    (fun N hN p hp => (hgeom N hN p hp).2.2)
    (fun N hN => (htrace N hN).1.trans (by dsimp [R]; linarith [Real.sqrt_nonneg (E₀ / c')]))
    (fun N hN => (htrace N hN).2) hrate (fun N hN p hp => (hsp' N hN p hp).1)
  refine ⟨T, hT.1, R, hR, η, hη, M, V, fun N hN => ?_⟩
  obtain ⟨u, hu, hLip, hsol⟩ := hsol N hN
  have hvel (t : ℝ) (ht : t ∈ Icc a (a + T)) :
      shiftedProjectedWordNorm J (m - 1)
        (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) ≤ V :=
    (hsp' N hN (t, u t) ⟨⟨ht.1, ht.2.trans (add_le_add_right hT.2 a)⟩,
      (hsol t ht).2.2.2.1.le, (hsol t ht).2.2.2.2.le⟩).2.1
  refine ⟨u, hu, hLip, fun w hw =>
    lipschitzOnWith_finiteAcousticTrial_words (fun t ht => (hsol t ht).2.1) hvel w hw, ?_⟩
  intro t ht
  obtain ⟨hU, hd, he, hs, hh⟩ := hsol t ht
  exact ⟨hU, hd, he, hs, hh, hvel t ht⟩

/-- On the actual projected equation the source used in the energy estimate
is the ordered commuted source used by the word-split and bracket identities. -/
theorem finiteAcousticTrialCommutedSource_eq_graph (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u v : shiftedAcousticTrial N)
    (h : FiniteAcousticProjectedEquation N J Ω C u v) (w : List ShiftedAcousticTangentialLetter) :
    let V := shiftedAcousticTrial N
    let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
    finiteAcousticTrialCommutedSource N J Ω C u v w =
      graphCommutedForcing (D N J) (graphGalerkinCompression V (P C.1))
        (finiteAcousticTrialGeneratorFlux N Ω C) u v
        (V.orthogonalProjectionOnto (P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2)) w := by
  intro V P
  let M := graphGalerkinCompression V (P C.1)
  let S (x : V) := ∑ j, finiteAcousticTrialGeneratorFlux N Ω C j (D N J j x)
  let f := V.orthogonalProjectionOnto (P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2)
  let W := graphTangentialWord (D N J) w
  have he : M v + S u = f := finiteAcousticProjectedEquation_expanded N J Ω C u v h
  have hg := graph_commuted_equation (D N J) M (finiteAcousticTrialGeneratorFlux N Ω C) u v f he w
  change W f - (W (M v) - M (W v)) - (W (S u) - S (W u)) = _
  rw [← hg, ← he, map_add]
  abel

/-- One tangential word controls the zeroth-order normal velocity through
coercivity of the projected mass. The estimate costs no cutoff-dependent
operator norms on trial generators. -/
theorem norm_finiteAcousticProjectedVelocity_le
    (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ) (C : FiniteAcousticSectionCoefficients) (u v : shiftedAcousticTrial N)
    {c L S F : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hcoer : ∀ z : H, c * ‖z‖ ^ 2 ≤
      inner ℝ z (continuousMatrixMultiplier C.1 z))
    (hl : ‖continuousMatrixMultiplier (ν := outerTransverseMeasure) C.2.2.1‖ ≤ L)
    (hs : ∀ j, ‖continuousMatrixMultiplier (ν := outerTransverseMeasure) (C.2.1 j)‖ ≤ S)
    (hf : ‖shiftedAcousticArrayToL2 C.2.2.2‖ ≤ F)
    (heq : FiniteAcousticProjectedEquation N J Ω C u v) :
    ‖v‖ ≤ ((L + 4 * S * finiteAcousticClockNormBound Ω) * shiftedProjectedWordNorm J 1 u + F) / c := by
  let V := shiftedAcousticTrial N
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let M := graphGalerkinCompression V (P C.1)
  let A := P C.2.2.1 (u : H) + shiftedAcousticArrayToL2 C.2.2.2
  let G := ∑ j, P (C.2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j u : H)
  let Q := shiftedProjectedWordNorm J 1 u
  have hu : ‖u‖ ≤ Q := norm_le_shiftedProjectedWordNorm J 1 u
  have hcomm : M v = V.orthogonalProjectionOnto (A - G) := by
    unfold FiniteAcousticProjectedEquation at heq
    change V.orthogonalProjectionOnto (P C.1 (v : H) + G) =
      V.orthogonalProjectionOnto A at heq
    rw [map_add] at heq
    have he : M v + V.orthogonalProjectionOnto G = V.orthogonalProjectionOnto A := heq
    exact (eq_sub_of_add_eq he).trans (map_sub _ _ _).symm
  have hF : ‖G‖ ≤ 4 * S * finiteAcousticClockNormBound Ω * Q := by
    calc
      _ ≤ ∑ j, ‖P (C.2.1 j) (finiteAcousticTrialFluxDeriv Ω N J j u : H)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 4, S * (finiteAcousticClockNormBound Ω * Q) := by
        apply Finset.sum_le_sum
        intro j _
        exact ((P (C.2.1 j)).le_of_opNorm_le (hs j) _).trans <|
          mul_le_mul_of_nonneg_left
            (norm_finiteAcousticTrialFluxDeriv_le_word_norm Ω le_rfl j u) hS
      _ = _ := by simp [mul_assoc]
  have hA : ‖A‖ ≤ L * Q + F :=
    (norm_add_le _ _).trans (add_le_add
      (((P C.2.2.1).le_of_opNorm_le hl (u : H)).trans (mul_le_mul_of_nonneg_left hu hL)) hf)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  have hMv : c * ‖v‖ ≤ ‖M v‖ :=
    mul_norm_le_graphGalerkinCompression V (P C.1) (fun z => hcoer (z : H)) v
  rw [hcomm] at hMv
  apply hMv.trans
  have hproj : ‖V.orthogonalProjectionOnto (A - G)‖ ≤ ‖A - G‖ :=
    V.norm_starProjection_apply_le (A - G)
  exact hproj.trans ((norm_sub_le _ _).trans ((add_le_add hA hF).trans_eq (by dsimp [Q]; ring)))

/-- Uniform convergence of the lifted projected trace transfers the actual
initial mass and denominator margins to every sufficiently large cutoff. -/
theorem exists_finiteAcousticInitialPointMargin_of_tendsto
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (a : ℝ) (v₀ : H)
    (g : C(X, Fin 6 → ℝ))
    (hg : Tendsto (fun N : ℕ =>
      shiftedAcousticTrialArrayLift N ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀))
      atTop (𝓝 g))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ N₀ : ℕ, ∃ K : Set FiniteAcousticPoint, IsCompact K ∧
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
        (a, (shiftedAcousticTrial N).orthogonalProjectionOnto v₀) x ∈ K) ∧
      ∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) := by
  let K₀ := Set.range (fun x : X => (B a x, g x))
  have h₀ : IsCompact K₀ := isCompact_range ((B a).continuous.prodMk g.continuous)
  have h₀D : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ := Set.range_subset_iff.mpr hD
  have h₀M : ∀ p ∈ K₀, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z) := by
    rintro _ ⟨x, rfl⟩ z
    exact hM x z
  obtain ⟨r, hr, hK, hKD, hKM⟩ :=
    exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ h₀ h₀D hc h₀M
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hg r hr)
  refine ⟨N₀, cthickening r K₀, hK, hKD, fun N hN x => ?_, hKM⟩
  apply mem_cthickening_of_dist_le _ (B a x, g x) _ _ (mem_range_self x)
  rw [finiteAcousticTrialPoint_apply, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  apply ((shiftedAcousticTrialArrayLift N ((shiftedAcousticTrial N).orthogonalProjectionOnto v₀) -
    g).norm_coe_le_norm x).trans
  exact by simpa only [dist_eq_norm] using (hN₀ N hN).le

end NLW
