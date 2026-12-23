module

public import NLW.Acoustic.PolynomialComparison
public import NLW.Acoustic.ScaledModelEstimate
public import NLW.Angular.ProjectionLaplacian
public import NLW.Angular.FrameChart
public import NLW.Angular.CharacterDerivative

import NLW.Acoustic.ParameterRange
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed-jet comparison for the scaled inward graph

The graph residuals are compared on closed slabs using their common scalar
jet coordinates. The phase pullback uses the physical time direction.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The physical graph obtained from the time-angle profile. Its spatial
argument already includes chart translations used in the reconstruction. -/
@[expose] noncomputable def inwardPhaseGraph (Ω : ℝ × ℝ) (ε : ℝ)
    (G : (ℝ × ℝ) × ℝ × Space → ℝ) (p : ℝ × ℝ × Space) : ℝ :=
  G ((p.1 / ε) • Ω, p.2)

/-- The phase evaluation is linear jointly in physical time, radius and space. -/
noncomputable def inwardPhaseMap (Ω : ℝ × ℝ) (ε : ℝ) :
    (ℝ × ℝ × Space) →L[ℝ] ((ℝ × ℝ) × ℝ × Space) :=
  ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ε⁻¹ • Ω)).comp
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space))).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))

/-- The phase map evaluates at the actual rapid time angle. -/
theorem inwardPhaseMap_apply (Ω : ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ × Space) :
    inwardPhaseMap Ω ε p = ((p.1 / ε) • Ω, p.2) := by
  change (p.1 • (ε⁻¹ • Ω), p.2) = _
  rw [smul_smul, div_eq_mul_inv]

/-- Every mixed jet of the phase-composed potential is the profile jet with
the time component of every direction sent through the phase map. -/
theorem iteratedFDeriv_inwardPhaseGraph {Ω : ℝ × ℝ} {ε : ℝ}
    {G : (ℝ × ℝ) × ℝ × Space → ℝ} {p : ℝ × ℝ × Space} {n : ℕ}
    (hG : ContDiff ℝ n G) (v : Fin n → ℝ × ℝ × Space) :
    iteratedFDeriv ℝ n (inwardPhaseGraph Ω ε G) p v =
      iteratedFDeriv ℝ n G (inwardPhaseMap Ω ε p) (fun i => inwardPhaseMap Ω ε (v i)) := by
  have he : inwardPhaseGraph Ω ε G = G ∘ inwardPhaseMap Ω ε := by
    funext q
    rw [Function.comp_apply, inwardPhaseMap_apply]
    rfl
  rw [he, (inwardPhaseMap Ω ε).iteratedFDeriv_comp_right hG p (i := n) le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- The round Laplacian on the projection lift is the planar trace of the
Hessian corrected by the spherical radial Hessian and drift. -/
theorem sphericalLaplaceAtRadius_frameProjection {J : ℝ} (hJ : J ≠ 0)
    (p ang : UnitSphere) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    let y := frameProjection p (J • (ang : Space))
    sphericalLaplaceAtRadius J (fun z => f (frameProjection p (J • z))) ang =
      iteratedFDeriv ℝ 2 f y ![(1, 0), (1, 0)] +
      iteratedFDeriv ℝ 2 f y ![(0, 1), (0, 1)] -
      (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 f y ![y, y] + 2 * fderiv ℝ f y y) := by
  exact inv_sq_mul_sphericalLaplaceAt_planeProjection_isometry (sphereFrame p) hf hJ ang

private theorem uniform_outer_jet_bound (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ i ≤ n,
      ∀ (q : AcousticJetParameters.Base) (α M : ℝ), 1 ≤ M →
        ‖AcousticJetParameters.withAlpha α q‖ ≤ M → M⁻¹ ≤ |q.1 0| →
        |α| ≤ (16 * M ^ 4)⁻¹ →
        ‖iteratedFDeriv ℝ i (AcousticJetParameters.rhsDifference α) q‖ ≤ C * M ^ N * |α| := by
  induction n with
  | zero =>
      obtain ⟨C, N, hC, h⟩ := AcousticJetParameters.norm_iteratedFDeriv_difference_le 0
      exact ⟨C, N, hC, fun i hi => Nat.le_zero.mp hi ▸ h⟩
  | succ n ih =>
      obtain ⟨C, N, hC, h⟩ := ih
      obtain ⟨D, P, hD, hd⟩ := AcousticJetParameters.norm_iteratedFDeriv_difference_le (n + 1)
      refine ⟨max C D, max N P, hC.trans (le_max_left _ _), ?_⟩
      intro i hi q α M hM hq hR hα
      have henlarge {c : ℝ} {k : ℕ} (hc : c ≤ max C D) (hk : k ≤ max N P) :
          c * M ^ k * |α| ≤ max C D * M ^ max N P * |α| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc (pow_le_pow_right₀ hM hk) (pow_nonneg (zero_le_one.trans hM) _)
            (zero_le_one.trans (hC.trans (le_max_left _ _)))) (abs_nonneg _)
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact (hd q α M hM hq hR hα).trans (henlarge (le_max_right _ _) (le_max_right _ _))
      · exact (h i (Nat.lt_succ_iff.mp hi) q α M hM hq hR hα).trans
          (henlarge (le_max_left _ _) (le_max_left _ _))

private theorem contDiff_withAlpha (α : ℝ) :
    ContDiff ℝ ∞ (AcousticJetParameters.withAlpha α) := by
  unfold AcousticJetParameters.withAlpha
  fun_prop

open AcousticJetParameters in
/-- Pulling the exact-minus-model formula back by a joint acoustic parameter
field preserves the scaling factor in all mixed jets, including one-sided jets. -/
theorem exists_norm_iteratedFDerivWithin_acoustic_rhsDifference_le (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {q : E → AcousticJetParameters.Base} {α M : ℝ},
        UniqueDiffOn ℝ s → x ∈ s → ContDiffOn ℝ ∞ q s →
        (∀ y ∈ s, withAlpha α (q y) ∈ nondegenerateDomain) →
        1 ≤ M → ‖withAlpha α (q x)‖ ≤ M → M⁻¹ ≤ |(q x).1 0| →
        |α| ≤ (16 * M ^ 4)⁻¹ →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i q s x‖ ≤ M) →
        ‖iteratedFDerivWithin ℝ n (rhsDifference α ∘ q) s x‖ ≤ C * M ^ N * |α| := by
  obtain ⟨C, N, hC, houter⟩ := uniform_outer_jet_bound n
  refine ⟨(n.factorial : ℝ) * C, N + n,
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) hC, ?_⟩
  intro E _ _ s x q α M hs hx hq hdomain hM hb hR hα hj
  let U := withAlpha α ⁻¹' nondegenerateDomain
  have hU : IsOpen U := isOpen_nondegenerateDomain.preimage (contDiff_withAlpha α).continuous
  have hg : ContDiffOn ℝ ∞ (rhsDifference α) U :=
    (contDiffOn_scaledRhs.sub contDiffOn_modelRhs).comp (contDiff_withAlpha α).contDiffOn (fun _ h => h)
  calc
    _ ≤ (n.factorial : ℝ) * (C * M ^ N * |α|) * M ^ n :=
      norm_iteratedFDerivWithin_comp_le hg hq (by simp) hU.uniqueDiffOn hs hdomain hx
        (fun i hi => by
          rw [iteratedFDerivWithin_of_isOpen _ hU (hdomain x hx)]
          exact houter i hi (q x) α M hM hb hR hα)
        (fun i hi hin => (hj i hi hin).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hM hi))
    _ = _ := by rw [pow_add]; ring

/-- The parameter field of an actual graph along a spherical parametrization.
The radial-adapted frame reads the physical angular jet. -/
@[expose] noncomputable def inwardAcousticParameters {E : Type*}
    (J L δ : ℝ) (G : ℝ × ℝ × Space → ℝ) (a κ : E → ℝ) (ang : E → UnitSphere)
    (e : E → OrthonormalBasis (Fin 3) ℝ Space) (y : E) : AcousticJetParameters.Base :=
  let j := scaledAcousticGraphJet J G (a y) (κ y) (ang y) (e y)
  (![j.R, j.Rκ, j.Ra, j.Ga, j.Gaa, j.G₁, j.G₂, j.Gκ₁, j.Gκ₂, j.Ga₁, j.Ga₂,
    j.G₁₁, j.G₁₂, j.G₂₂], L, κ y, δ)

private theorem ofTuple_inwardAcousticParameters {E : Type*}
    (J L δ : ℝ) (G : ℝ × ℝ × Space → ℝ) (a κ : E → ℝ) (ang : E → UnitSphere)
    (e : E → OrthonormalBasis (Fin 3) ℝ Space) (y : E) :
    ScaledAcousticJet.ofTuple (inwardAcousticParameters J L δ G a κ ang e y).1 =
      scaledAcousticGraphJet J G (a y) (κ y) (ang y) (e y) := by
  unfold inwardAcousticParameters
  generalize scaledAcousticGraphJet J G (a y) (κ y) (ang y) (e y) = j
  cases j
  rfl

open AcousticJetParameters in
/-- Exact graph residual identity on the common denominator domain. -/
theorem inward_acoustic_rhsDifference_eq {E : Type*} {α L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space} {y : E}
    (he : e y 0 = (ang y : Space)) (hG : ContDiffAt ℝ 2 G (a y, κ y, (ang y : Space)))
    (hdomain : withAlpha α (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ G a κ ang e y) ∈ nondegenerateDomain) :
    rhsDifference α (inwardAcousticParameters (nullSphereRadius (α * L)) L δ G a κ ang e y) =
      scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y) -
        acousticModelGraphRhs (nullSphereRadius (α * L)) L δ G (a y) (κ y) (ang y) := by
  have hd : ScaledAcousticJet.chartDenom α L (κ y) ≠ 0 := hdomain.2.1
  have hw := hdomain.2.2.1
  change (ScaledAcousticJet.ofTuple (inwardAcousticParameters (nullSphereRadius (α * L))
    L δ G a κ ang e y).1).slope α ≠ 0 at hw
  rw [ofTuple_inwardAcousticParameters] at hw
  have hw' : phaseGraphSlope α G (a y, κ y, (ang y : Space)) ≠ 0 := hw
  unfold rhsDifference scaledRhs modelRhs
  change (ScaledAcousticJet.ofTuple (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ G a κ ang e y).1).scaledRhs α L (κ y) δ -
    (ScaledAcousticJet.ofTuple (inwardAcousticParameters (nullSphereRadius (α * L))
      L δ G a κ ang e y).1).modelRhs L (κ y) δ = _
  rw [ofTuple_inwardAcousticParameters, scaledAcousticGraphJet_scaledRhs_eq he hG hd hw',
    scaledAcousticGraphJet_modelRhs_eq he hG]

open AcousticJetParameters in
/-- Mixed exact-minus-model comparison for the actual graph along a spherical
parametrization, with a common polynomial budget for its physical jet field. -/
theorem exists_norm_iteratedFDerivWithin_scaled_acoustic_graph_sub_model_le (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {α L δ M : ℝ} {G : ℝ × ℝ × Space → ℝ}
        {a κ : E → ℝ} {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let J := nullSphereRadius (α * L)
        let q := inwardAcousticParameters J L δ G a κ ang e
        UniqueDiffOn ℝ s → x ∈ s → (∀ y ∈ s, e y 0 = (ang y : Space)) →
        (∀ y ∈ s, ContDiffAt ℝ 2 G (a y, κ y, (ang y : Space))) →
        ContDiffOn ℝ ∞ q s → 1 ≤ M → |α| ≤ (16 * M ^ 4)⁻¹ →
        (∀ y ∈ s, ‖withAlpha α (q y)‖ ≤ M) →
        (∀ y ∈ s, M⁻¹ ≤ phaseGraphRadial G (a y, κ y, (ang y : Space))) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i q s x‖ ≤ M) →
        ‖iteratedFDerivWithin ℝ n (fun y =>
          scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y) -
            acousticModelGraphRhs J L δ G (a y) (κ y) (ang y)) s x‖ ≤ C * M ^ N * |α| := by
  obtain ⟨C, N, hC, h⟩ := exists_norm_iteratedFDerivWithin_acoustic_rhsDifference_le n
  refine ⟨C, N, hC, ?_⟩
  intro E _ _ s x α L δ M G a κ ang e J q hs hx he hG hq hM hα hsize hR hj
  have hR' (y : E) (hy : y ∈ s) : M⁻¹ ≤ |(q y).1 0| :=
    (hR y hy).trans (le_abs_self _)
  have hd (y : E) (hy : y ∈ s) : withAlpha α (q y) ∈ nondegenerateDomain :=
    (reciprocal_denominator_bounds hM (hsize y hy) (hR' y hy) hα).1
  have heq : EqOn (rhsDifference α ∘ q)
      (fun y => scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y) -
        acousticModelGraphRhs J L δ G (a y) (κ y) (ang y)) s :=
    fun y hy => inward_acoustic_rhsDifference_eq (he y hy) (hG y hy) (hd y hy)
  rw [← iteratedFDerivWithin_congr heq hx n]
  exact h hs hx hq hd hM (hsize x hx) (hR' x hx) hα hj


/-- Phase evaluation costs at most one inverse power of the phase scale
and one factor of the frequency size for each physical differentiation. -/
theorem norm_iteratedFDeriv_inwardPhaseGraph_le (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {G : (ℝ × ℝ) × ℝ × Space → ℝ} (p : ℝ × ℝ × Space) (n : ℕ)
    (hG : ContDiff ℝ n G) :
    ‖iteratedFDeriv ℝ n (inwardPhaseGraph Ω ε G) p‖ ≤
      ‖iteratedFDeriv ℝ n G (inwardPhaseMap Ω ε p)‖ * ((1 + ‖Ω‖) / ε) ^ n := by
  have hεinv : 1 ≤ ε⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hε).2 (by rwa [one_mul])
  have hc : 1 ≤ (1 + ‖Ω‖) / ε := (le_div_iff₀ hε).2
    ((show 1 * ε ≤ 1 by simpa only [one_mul] using hε₁).trans (le_add_of_nonneg_right (norm_nonneg _)))
  have hmap : ‖inwardPhaseMap Ω ε‖ ≤ (1 + ‖Ω‖) / ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hc)
    intro q
    rw [inwardPhaseMap_apply, Prod.norm_def]
    apply max_le
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      have hq : |q.1| ≤ ‖q‖ := by
        rw [← Real.norm_eq_abs, Prod.norm_def]
        exact le_max_left _ _
      calc
        |q.1| / ε * ‖Ω‖ ≤ ‖q‖ / ε * ‖Ω‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq hε.le) (norm_nonneg _)
        _ = (‖Ω‖ / ε) * ‖q‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε.le) (norm_nonneg _)
    · exact (show ‖q.2‖ ≤ ‖q‖ from le_max_right _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hc)
  have he :
      iteratedFDeriv ℝ n (inwardPhaseGraph Ω ε G) p =
        (iteratedFDeriv ℝ n G (inwardPhaseMap Ω ε p)).compContinuousLinearMap
          (fun _ => inwardPhaseMap Ω ε) := by
    ext v
    exact iteratedFDeriv_inwardPhaseGraph hG v
  rw [he]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmap _) (norm_nonneg _))

/-- A polynomial jet box in the inverse small parameter gives an error
linear in the scaling parameter with a fixed inverse power loss. -/
theorem scaled_transfer_power_loss {α ε C B d : ℝ} {N p : ℕ}
    (hd : d ≤ C * (B / ε ^ p) ^ N * |α|) :
    d ≤ C * B ^ N * |α| / ε ^ (p * N) := by
  convert hd using 1
  rw [div_pow, ← pow_mul]
  ring


open AcousticJetParameters in
/-- Transfer the mixed model residual estimate to the exact scaled operator.
The model jet can be estimated afterwards using the truncated inward history. -/
theorem exists_norm_iteratedFDerivWithin_scaled_acoustic_graph_le (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {s : Set E} {x : E} {α L δ M : ℝ} {G : ℝ × ℝ × Space → ℝ}
        {a κ : E → ℝ} {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let J := nullSphereRadius (α * L)
        let q := inwardAcousticParameters J L δ G a κ ang e
        UniqueDiffOn ℝ s → x ∈ s → (∀ y ∈ s, e y 0 = (ang y : Space)) →
        (∀ y ∈ s, ContDiffAt ℝ 2 G (a y, κ y, (ang y : Space))) →
        ContDiffOn ℝ ∞ q s → 1 ≤ M → |α| ≤ (16 * M ^ 4)⁻¹ →
        (∀ y ∈ s, ‖withAlpha α (q y)‖ ≤ M) →
        (∀ y ∈ s, M⁻¹ ≤ phaseGraphRadial G (a y, κ y, (ang y : Space))) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i q s x‖ ≤ M) →
        ‖iteratedFDerivWithin ℝ n (fun y => scaledAcousticGraphRhs α L δ G
            (a y) (κ y) (ang y)) s x‖ ≤
          ‖iteratedFDerivWithin ℝ n (fun y => acousticModelGraphRhs J L δ G
            (a y) (κ y) (ang y)) s x‖ + C * M ^ N * |α| := by
  obtain ⟨C, N, hC, h⟩ := exists_norm_iteratedFDerivWithin_scaled_acoustic_graph_sub_model_le n
  refine ⟨C, N, hC, ?_⟩
  intro E _ _ s x α L δ M G a κ ang e J q hs hx he hG hq hM hα hsize hR hj
  let F := fun y => scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y)
  let H := fun y => acousticModelGraphRhs J L δ G (a y) (κ y) (ang y)
  have hd (y : E) (hy : y ∈ s) : withAlpha α (q y) ∈ nondegenerateDomain :=
    (reciprocal_denominator_bounds hM (hsize y hy) ((hR y hy).trans (le_abs_self _)) hα).1
  have hqα := (contDiff_withAlpha α).comp_contDiffOn hq
  have hH : ContDiffOn ℝ ∞ H s := by
    refine (contDiffOn_modelRhs.comp hqα hd).congr ?_
    intro y hy
    change H y = (ScaledAcousticJet.ofTuple (q y).1).modelRhs L (κ y) δ
    dsimp only [q]
    rw [ofTuple_inwardAcousticParameters, scaledAcousticGraphJet_modelRhs_eq (he y hy) (hG y hy)]
  have hdiff : ContDiffOn ℝ ∞ (fun y => F y - H y) s := by
    refine ((contDiffOn_scaledRhs.sub contDiffOn_modelRhs).comp hqα hd).congr ?_
    intro y hy
    change F y - H y = rhsDifference α (q y)
    exact (inward_acoustic_rhsDifference_eq (he y hy) (hG y hy) (hd y hy)).symm
  have hsum : EqOn F (fun y => H y + (F y - H y)) s := fun y _ =>
    by ring
  have herror : ‖iteratedFDerivWithin ℝ n (fun y => F y - H y) s x‖ ≤ C * M ^ N * |α| :=
    h hs hx he hG hq hM hα hsize hR hj
  change ‖iteratedFDerivWithin ℝ n F s x‖ ≤ ‖iteratedFDerivWithin ℝ n H s x‖ + _
  rw [iteratedFDerivWithin_congr hsum hx n]
  change ‖iteratedFDerivWithin ℝ n (H + fun y => F y - H y) s x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((hH x hx).of_le (by simp))
    ((hdiff x hx).of_le (by simp)) hs hx]
  exact (norm_add_le _ _).trans (add_le_add le_rfl herror)


/-- Smooth graph derivatives and smooth frame vectors give a smooth acoustic
parameter field. The frame smoothness is phrased for its ambient vector entries. -/
theorem contDiffOn_inwardAcousticParameters {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {J L δ : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hG : ContDiff ℝ ∞ G) (ha : ContDiffOn ℝ ∞ a s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hang : ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun y => e y i) s) :
    ContDiffOn ℝ ∞ (inwardAcousticParameters J L δ G a κ ang e) s := by
  let p := fun y => (a y, κ y, (ang y : Space))
  have hp : ContDiffOn ℝ ∞ p s := ha.prodMk (hκ.prodMk hang)
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hKG : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by simp)
  have hD := hDG.comp_contDiffOn hp
  have hK := hKG.comp_contDiffOn hp
  have hW (i : Fin 3) : ContDiffOn ℝ ∞ (fun y => ((0, 0, e y i) : ℝ × ℝ × Space)) s :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk (he i))
  have hV : ContDiffOn ℝ ∞ (fun y => ((0, 0, (ang y : Space)) : ℝ × ℝ × Space)) s :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hang)
  apply ContDiffOn.prodMk _ (contDiffOn_const.prodMk (hκ.prodMk contDiffOn_const))
  apply contDiffOn_pi.mpr
  intro i
  have hd (v : ℝ × ℝ × Space) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ G (p y) v) s :=
    hD.clm_apply contDiffOn_const
  have hk (u v : ℝ × ℝ × Space) :
      ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ G) (p y) u v) s :=
    (hK.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hg (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y => J⁻¹ * fderiv ℝ G (p y) (0, 0, e y i)) s :=
    contDiffOn_const.mul (hD.clm_apply (hW i))
  have hb (u : ℝ × ℝ × Space) (i : Fin 3) : ContDiffOn ℝ ∞
      (fun y => J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) u (0, 0, e y i)) s :=
    contDiffOn_const.mul ((hK.clm_apply contDiffOn_const).clm_apply (hW i))
  have hh (i j : Fin 3) : ContDiffOn ℝ ∞
      (fun y => J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) (p y) (0, 0, e y i) (0, 0, e y j) -
        inner ℝ (e y i) (e y j) * fderiv ℝ G (p y) (0, 0, (ang y : Space)))) s := by
    have hinner : ContDiffOn ℝ ∞ (fun y => inner ℝ (e y i) (e y j)) s :=
      ContDiffOn.inner ℝ (he i) (he j)
    exact contDiffOn_const.mul (((hK.clm_apply (hW i)).clm_apply (hW j)).sub
      (hinner.mul (hD.clm_apply hV)))
  fin_cases i
  · exact contDiffOn_const.mul (hd (0, 1, 0))
  · exact contDiffOn_const.mul (hk (0, 1, 0) (0, 1, 0))
  · exact contDiffOn_const.mul (hk (1, 0, 0) (0, 1, 0))
  · exact hd (1, 0, 0)
  · exact hk (1, 0, 0) (1, 0, 0)
  · exact hg 1
  · exact hg 2
  · exact hb (0, 1, 0) 1
  · exact hb (0, 1, 0) 2
  · exact hb (1, 0, 0) 1
  · exact hb (1, 0, 0) 2
  · exact hh 1 1
  · exact hh 1 2
  · exact hh 2 2


private def WithinJetBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E) (x : E) (n : ℕ)
    (B : ℝ) (f : E → F) : Prop :=
  ContDiffOn ℝ ∞ f s ∧ ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ B

namespace WithinJetBound

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {s : Set E} {x : E} {n : ℕ} {A B : ℝ}

private theorem mono {f : E → F} (hf : WithinJetBound s x n A f) (h : A ≤ B) :
    WithinJetBound s x n B f :=
  ⟨hf.1, fun i hi => (hf.2 i hi).trans h⟩

private theorem const (c : F) (h : ‖c‖ ≤ B) : WithinJetBound s x n B (fun _ => c) := by
  refine ⟨contDiffOn_const, fun i _ => ?_⟩
  cases i with
  | zero => simpa only [norm_iteratedFDerivWithin_zero] using h
  | succ i =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    exact (norm_nonneg _).trans h

private theorem prod {f : E → F} {g : E → H} (hf : WithinJetBound s x n A f)
    (hg : WithinJetBound s x n B g) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    WithinJetBound s x n (max A B) (fun y => (f y, g y)) := by
  refine ⟨hf.1.prodMk hg.1, fun i hi => ?_⟩
  rw [iteratedFDerivWithin_prodMk (hf.1 x hx) (hg.1 x hx) hs hx (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (hf.2 i hi) (hg.2 i hi)

private theorem sub {f g : E → F} (hf : WithinJetBound s x n A f) (hg : WithinJetBound s x n B g)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    WithinJetBound s x n (A + B) (fun y => f y - g y) := by
  refine ⟨hf.1.sub hg.1, fun i hi => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (f - g) s x‖ ≤ _
  rw [iteratedFDerivWithin_sub_apply ((hf.1 x hx).of_le (by simp))
    ((hg.1 x hx).of_le (by simp)) hs hx]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 i hi) (hg.2 i hi))

private theorem eval {f : E → F →L[ℝ] H} {g : E → F} (hf : WithinJetBound s x n A f)
    (hg : WithinJetBound s x n B g) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    WithinJetBound s x n ((2 : ℝ) ^ n * A * B) (fun y => f y (g y)) := by
  have hA := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))
  have hB := (norm_nonneg _).trans (hg.2 0 (Nat.zero_le n))
  refine ⟨hf.1.clm_apply hg.1, fun i hi => ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * A * B := by
      refine (norm_iteratedFDerivWithin_clm_apply hf.1 hg.1 hs hx (by simp)).trans ?_
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hf.2 j (hj'.trans hi)) (Nat.cast_nonneg _))
        (hg.2 (i - j) ((Nat.sub_le ..).trans hi)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (2 : ℝ) ^ i * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hA) hB

private theorem scale {f : E → F} (hf : WithinJetBound s x n B f) (c : ℝ)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    WithinJetBound s x n (|c| * B) (fun y => c • f y) := by
  refine ⟨hf.1.const_smul c, fun i hi => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (c • f) s x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hf.1 x hx).of_le (by simp)) hs hx,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi) (abs_nonneg _)

private theorem pi {ι : Type} [Fintype ι] {f : E → ι → ℝ}
    (hf : ∀ i, WithinJetBound s x n B (fun y => f y i)) (hB : 0 ≤ B)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) : WithinJetBound s x n B f := by
  have hsm : ContDiffOn ℝ ∞ f s := contDiffOn_pi.mpr fun i => (hf i).1
  refine ⟨hsm, fun j hj => ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2
  intro i
  let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := P.iteratedFDerivWithin_comp_left (hsm x hx) hs hx (i := j) (by simp)
  have hcoord : iteratedFDerivWithin ℝ j (fun y => f y i) s x v =
      iteratedFDerivWithin ℝ j f s x v i := by
    exact DFunLike.congr_fun h v
  rw [← hcoord]
  exact ((iteratedFDerivWithin ℝ j (fun y => f y i) s x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hf i).2 j hj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end WithinJetBound


/-- Convert a direction measured at the physical radius to a direction in the
ambient coordinates of the unit angular label. -/
@[expose] noncomputable def inwardAngularDirection (J : ℝ) :
    (ℝ × ℝ × Space) →L[ℝ] (ℝ × ℝ × Space) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).prod
    (((ContinuousLinearMap.fst ℝ ℝ Space).prod
      (J⁻¹ • ContinuousLinearMap.snd ℝ ℝ Space)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))

/-- The first ambient graph differential evaluated on physical directions. -/
@[expose] noncomputable def inwardPhysicalDifferential (J : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × ℝ × Space) :
    (ℝ × ℝ × Space) →L[ℝ] ℝ :=
  (fderiv ℝ G z).comp (inwardAngularDirection J)

/-- The second ambient graph differential evaluated on two physical directions.
The intrinsic angular Hessian adds the curvature term separately. -/
@[expose] noncomputable def inwardPhysicalSecondDifferential (J : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (z : ℝ × ℝ × Space) :
    (ℝ × ℝ × Space) →L[ℝ] (ℝ × ℝ × Space) →L[ℝ] ℝ :=
  let P := ℝ × ℝ × Space
  let S := inwardAngularDirection J
  ((ContinuousLinearMap.compL ℝ P P ℝ).flip S).comp
    ((fderiv ℝ (fderiv ℝ G) z).comp S)

private theorem inwardAngularDirection_apply (J : ℝ) (v : ℝ × ℝ × Space) :
    inwardAngularDirection J v = (v.1, v.2.1, J⁻¹ • v.2.2) := rfl

/-- The acoustic parameter jets are controlled by the first and second graph
differentials and the moving angular coordinate vectors. The estimate includes
the curvature contribution to the graph Hessian. -/
theorem norm_iteratedFDerivWithin_inwardAcousticParameters_le {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E} {n : ℕ} {J L δ B : ℝ}
    {G : ℝ × ℝ × Space → ℝ} {a κ : E → ℝ} {ang : E → UnitSphere}
    {e : E → OrthonormalBasis (Fin 3) ℝ Space}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hG : ContDiff ℝ ∞ G)
    (ha : ContDiffOn ℝ ∞ a s) (hκ : ContDiffOn ℝ ∞ κ s)
    (hang : ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s)
    (he : ∀ i, ContDiffOn ℝ ∞ (fun y => e y i) s)
    (hB : 1 ≤ B) (hJ : |J⁻¹| ≤ B) (hL : |L| ≤ B) (hδ : |δ| ≤ B)
    (hg₁ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
      (fun y => inwardPhysicalDifferential J G (a y, κ y, (ang y : Space))) s x‖ ≤ B)
    (hg₂ : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
      (fun y => inwardPhysicalSecondDifferential J G (a y, κ y, (ang y : Space))) s x‖ ≤ B)
    (hκB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ B)
    (hangB : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun y => (ang y : Space)) s x‖ ≤ B)
    (heB : ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun y => e y j) s x‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (inwardAcousticParameters J L δ G a κ ang e) s x‖ ≤
      2 * (2 : ℝ) ^ (2 * n) * B ^ 3 := by
  let P := ℝ × ℝ × Space
  let D := fun y => inwardPhysicalDifferential J G (a y, κ y, (ang y : Space))
  let K := fun y => inwardPhysicalSecondDifferential J G (a y, κ y, (ang y : Space))
  let A : ℝ := (2 : ℝ) ^ n
  let T : ℝ := 2 * A ^ 2 * B ^ 3
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hp := ha.prodMk (hκ.prodMk hang)
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hKG : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by simp)
  let S := inwardAngularDirection J
  let C := (ContinuousLinearMap.compL ℝ P P ℝ).flip S
  have hD : WithinJetBound s x n B D :=
    ⟨(hDG.comp_contDiffOn hp).clm_comp (contDiffOn_const (c := S)), hg₁⟩
  have hKS := (hKG.comp_contDiffOn hp).clm_comp (contDiffOn_const (c := S))
  have hK : WithinJetBound s x n B K :=
    ⟨(contDiffOn_const (c := C)).clm_comp hKS, hg₂⟩
  have hz : WithinJetBound s x n B (fun _ => (0 : ℝ)) :=
    WithinJetBound.const _ (by simpa only [norm_zero] using zero_le_one.trans hB)
  have hspace {f : E → Space} (hf : WithinJetBound s x n B f) :
      WithinJetBound s x n B (fun y => ((0, 0, f y) : P)) := by
    simpa only [max_self] using hz.prod (hz.prod hf hs hx) hs hx
  have hAng := hspace ⟨hang, hangB⟩
  have hE (i : Fin 3) := hspace ⟨he i, heB i⟩
  have hv (v : P) (hv : ‖v‖ ≤ 1) : WithinJetBound s x n B (fun _ => v) :=
    WithinJetBound.const _ (hv.trans hB)
  have haDir : WithinJetBound s x n B (fun _ => ((1, 0, 0) : P)) :=
    hv _ (by norm_num [P, Prod.norm_def])
  have hκDir : WithinJetBound s x n B (fun _ => ((0, 1, 0) : P)) :=
    hv _ (by norm_num [P, Prod.norm_def])
  have hone : B ≤ T := by
    have hpow : B ≤ B ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ (3 : ℕ) by decide)
    exact hpow.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hA)))
  have hAB : A * B * B ≤ A ^ 2 * B ^ 3 := by
    calc
      A * B * B ≤ A ^ 2 * (B * B) := by
        rw [mul_assoc]
        gcongr
        simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ (2 : ℕ) by decide)
      _ ≤ _ := by
        rw [← pow_two B]
        gcongr; decide
  have hFirst : A * B * B ≤ T := by
    calc
      _ ≤ A ^ 2 * B ^ 3 := hAB
      _ ≤ 2 * (A ^ 2 * B ^ 3) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = T := (mul_assoc _ _ _).symm
  have hSecond : 2 * (A * (A * B * B) * B) = T := by
    dsimp only [T]
    ring
  have hbase : A * (A * B * B) * B ≤ T :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ A * (A * B * B) * B)
      (by norm_num : (1 : ℝ) ≤ 2)).trans_eq hSecond
  have hdiag (i j : Fin 3) : WithinJetBound s x n T
      (fun y => K y (0, 0, e y i) (0, 0, e y j) -
        (J⁻¹ * inner ℝ (e y i) (e y j)) * D y (0, 0, (ang y : Space))) := by
    have hinner (y : E) : inner ℝ (e y i) (e y j) = if i = j then 1 else 0 :=
      (e y).inner_eq_ite i j
    simp_rw [hinner]
    have hc : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split <;> norm_num
    have hcJ : |J⁻¹ * (if i = j then (1 : ℝ) else 0)| ≤ B := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hJ
    have hrad := (hD.eval hAng hs hx).scale (J⁻¹ * (if i = j then 1 else 0)) hs hx
    have hsum : A * (A * B * B) * B +
        |J⁻¹ * (if i = j then 1 else 0)| * (A * B * B) ≤ T := by
      calc
        _ ≤ A * (A * B * B) * B + B * (A * B * B) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcJ (by positivity))
        _ ≤ A * (A * B * B) * B + A * (A * B * B) * B := by
          apply add_le_add le_rfl
          rw [mul_comm B (A * B * B)]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hA) (by positivity)
        _ = T := by rw [← two_mul, hSecond]
    exact (((hK.eval (hE i) hs hx).eval (hE j) hs hx).sub hrad hs hx).mono hsum
  let p := fun y => (a y, κ y, (ang y : Space))
  have dEval (y : E) (v : P) : D y v =
      fderiv ℝ G (p y) (v.1, v.2.1, J⁻¹ • v.2.2) := rfl
  have kEval (y : E) (u v : P) : K y u v =
      fderiv ℝ (fderiv ℝ G) (p y) (u.1, u.2.1, J⁻¹ • u.2.2)
        (v.1, v.2.1, J⁻¹ • v.2.2) := rfl
  have hangular (u : Space) : ((0, 0, J⁻¹ • u) : P) = J⁻¹ • ((0, 0, u) : P) := by
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero]
  have hframe (y : E) (i j : Fin 3) :
      K y (0, 0, e y i) (0, 0, e y j) -
        (J⁻¹ * inner ℝ (e y i) (e y j)) * D y (0, 0, (ang y : Space)) =
      J⁻¹ ^ 2 * (fderiv ℝ (fderiv ℝ G) (p y) (0, 0, e y i) (0, 0, e y j) -
        inner ℝ (e y i) (e y j) * fderiv ℝ G (p y) (0, 0, (ang y : Space))) := by
    rw [dEval, kEval]
    have hsmul (c : ℝ) (f : P →L[ℝ] ℝ) (v : P) : (c • f) v = c * f v := rfl
    simp only [hangular, map_smul, hsmul, smul_eq_mul]
    ring
  have hcoords : WithinJetBound s x n T
      (fun y => (inwardAcousticParameters J L δ G a κ ang e y).1) := by
    apply WithinJetBound.pi _ (zero_le_one.trans (hB.trans hone)) hs hx
    intro i
    have hr : |(2 : ℝ)| * (A * B * B) ≤ T := by
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply le_trans _ hSecond.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hAB₀ : 0 ≤ A * B * B := by positivity
      exact (le_mul_of_one_le_left hAB₀ hA).trans
        (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) hAB₀) hB)
    have htwo : |(2 : ℝ)| * (A * (A * B * B) * B) ≤ T := by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using hSecond.le
    have hdg (y : E) (i : Fin 3) : D y (0, 0, e y i) =
        J⁻¹ * fderiv ℝ G (p y) (0, 0, e y i) := by
      rw [dEval]
      simp only [hangular, map_smul, smul_eq_mul]
    have hkg (y : E) (r t : ℝ) (i : Fin 3) : K y (r, t, 0) (0, 0, e y i) =
        J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) (r, t, 0) (0, 0, e y i) := by
      rw [kEval]
      simp only [smul_zero, hangular, map_smul, smul_eq_mul]
    have hrad := (hD.eval hκDir hs hx).scale 2 hs hx
    have hκκ := ((hK.eval hκDir hs hx).eval hκDir hs hx).scale 2 hs hx
    have haκ := ((hK.eval haDir hs hx).eval hκDir hs hx).scale 2 hs hx
    have ha' := hD.eval haDir hs hx
    have haa := (hK.eval haDir hs hx).eval haDir hs hx
    have hg (i : Fin 3) := hD.eval (hE i) hs hx
    have hκg (i : Fin 3) := (hK.eval hκDir hs hx).eval (hE i) hs hx
    have hag (i : Fin 3) := (hK.eval haDir hs hx).eval (hE i) hs hx
    fin_cases i
    · change WithinJetBound s x n T (fun y => 2 * fderiv ℝ G (p y) (0, 1, 0))
      simpa only [dEval, smul_zero, smul_eq_mul] using hrad.mono hr
    · change WithinJetBound s x n T
        (fun y => 2 * fderiv ℝ (fderiv ℝ G) (p y) (0, 1, 0) (0, 1, 0))
      simpa only [kEval, smul_zero, smul_eq_mul] using hκκ.mono htwo
    · change WithinJetBound s x n T
        (fun y => 2 * fderiv ℝ (fderiv ℝ G) (p y) (1, 0, 0) (0, 1, 0))
      simpa only [kEval, smul_zero, smul_eq_mul] using haκ.mono htwo
    · change WithinJetBound s x n T (fun y => fderiv ℝ G (p y) (1, 0, 0))
      simpa only [dEval, smul_zero] using ha'.mono hFirst
    · change WithinJetBound s x n T
        (fun y => fderiv ℝ (fderiv ℝ G) (p y) (1, 0, 0) (1, 0, 0))
      simpa only [kEval, smul_zero] using haa.mono hbase
    · change WithinJetBound s x n T (fun y => J⁻¹ * fderiv ℝ G (p y) (0, 0, e y 1))
      simpa only [hdg] using (hg 1).mono hFirst
    · change WithinJetBound s x n T (fun y => J⁻¹ * fderiv ℝ G (p y) (0, 0, e y 2))
      simpa only [hdg] using (hg 2).mono hFirst
    · change WithinJetBound s x n T
        (fun y => J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) (0, 1, 0) (0, 0, e y 1))
      simpa only [hkg] using (hκg 1).mono hbase
    · change WithinJetBound s x n T
        (fun y => J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) (0, 1, 0) (0, 0, e y 2))
      simpa only [hkg] using (hκg 2).mono hbase
    · change WithinJetBound s x n T
        (fun y => J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) (1, 0, 0) (0, 0, e y 1))
      simpa only [hkg] using (hag 1).mono hbase
    · change WithinJetBound s x n T
        (fun y => J⁻¹ * fderiv ℝ (fderiv ℝ G) (p y) (1, 0, 0) (0, 0, e y 2))
      simpa only [hkg] using (hag 2).mono hbase
    · exact (show WithinJetBound s x n T (fun y => J⁻¹ ^ 2 *
          (fderiv ℝ (fderiv ℝ G) (p y) (0, 0, e y 1) (0, 0, e y 1) -
            inner ℝ (e y 1) (e y 1) * fderiv ℝ G (p y) (0, 0, (ang y : Space)))) from
        by simpa only [hframe] using hdiag 1 1)
    · exact (show WithinJetBound s x n T (fun y => J⁻¹ ^ 2 *
          (fderiv ℝ (fderiv ℝ G) (p y) (0, 0, e y 1) (0, 0, e y 2) -
            inner ℝ (e y 1) (e y 2) * fderiv ℝ G (p y) (0, 0, (ang y : Space)))) from
        by simpa only [hframe] using hdiag 1 2)
    · exact (show WithinJetBound s x n T (fun y => J⁻¹ ^ 2 *
          (fderiv ℝ (fderiv ℝ G) (p y) (0, 0, e y 2) (0, 0, e y 2) -
            inner ℝ (e y 2) (e y 2) * fderiv ℝ G (p y) (0, 0, (ang y : Space)))) from
        by simpa only [hframe] using hdiag 2 2)
  have hL' : WithinJetBound s x n T (fun _ => L) :=
    WithinJetBound.const _ ((Real.norm_eq_abs L).symm ▸ hL.trans hone)
  have hδ' : WithinJetBound s x n T (fun _ => δ) :=
    WithinJetBound.const _ ((Real.norm_eq_abs δ).symm ▸ hδ.trans hone)
  have hκ' : WithinJetBound s x n T κ := (show WithinJetBound s x n B κ from ⟨hκ, hκB⟩).mono hone
  have hq : WithinJetBound s x n T (inwardAcousticParameters J L δ G a κ ang e) := by
    have hqeq : (fun y => ((inwardAcousticParameters J L δ G a κ ang e y).1,
        L, κ y, δ)) = inwardAcousticParameters J L δ G a κ ang e := by
      funext y
      rfl
    simpa only [max_self, hqeq] using hcoords.prod (hL'.prod (hκ'.prod hδ' hs hx) hs hx) hs hx
  have hT : T = 2 * (2 : ℝ) ^ (2 * n) * B ^ 3 := by
    dsimp only [T, A]
    rw [← pow_mul, Nat.mul_comm n 2]
  exact (hq.2 n le_rfl).trans_eq hT


/-- Radial velocity is taken after composition. The physical radial direction
lifts to the profile radial direction with zero torus-angle component. -/
theorem phaseGraphRadial_inwardPhaseGraph (Ω : ℝ × ℝ) (ε : ℝ)
    {G : (ℝ × ℝ) × ℝ × Space → ℝ} (hG : ContDiff ℝ 1 G)
    (p : ℝ × ℝ × Space) :
    phaseGraphRadial (inwardPhaseGraph Ω ε G) p =
      2 * fderiv ℝ G ((p.1 / ε) • Ω, p.2) (0, 1, 0) := by
  have h := iteratedFDeriv_inwardPhaseGraph (Ω := Ω) (ε := ε) (p := p) hG
    (fun _ : Fin 1 => ((0, 1, 0) : ℝ × ℝ × Space))
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, inwardPhaseMap_apply,
    inwardPhaseMap_apply, zero_div, zero_smul] at h
  exact congrArg (fun r : ℝ => 2 * r) h

/-- At fixed radial argument and chart location the rapid Fourier reconstruction
has the physical time derivative obtained by multiplying each line character
by its time-frequency multiplier. The chart translation is the fixed angle offset. -/
theorem hasDerivAt_inward_phase_series (d : ℕ) (θ Ω : ℝ × ℝ) (ε x a : ℝ)
    {f : WaveLattice → ℂ} (hf : RapidLattice f) :
    HasDerivAt (fun t : ℝ => latticeSeries f (latticeChar d (θ + (t / ε) • Ω) x))
      (latticeSeries (fun m => latticeCharDerivativeMultiplier d (ε⁻¹ • Ω) 0 m * f m)
        (latticeChar d (θ + (a / ε) • Ω) x)) a := by
  simpa only [mul_zero, add_zero, smul_smul, div_eq_mul_inv] using
    hasDerivAt_lattice_series_along d θ (ε⁻¹ • Ω) x 0 a hf


/-- On the inward slab the lower comparison with the inverse radial
coordinate supplies the reciprocal-entry bound of the acoustic box. -/
theorem inv_le_phaseGraphRadial_of_inward_slab {G : ℝ × ℝ × Space → ℝ}
    {a κ K c M : ℝ} {ang : UnitSphere}
    (hκ : 0 < κ) (hκK : κ ≤ 2 * K) (hM : 0 < M)
    (hbox : 2 * K ≤ c * M)
    (hR : c / κ ≤ phaseGraphRadial G (a, κ, (ang : Space))) :
    M⁻¹ ≤ phaseGraphRadial G (a, κ, (ang : Space)) := by
  apply le_trans _ hR
  rw [← one_div, div_le_div_iff₀ hM hκ, one_mul]
  exact hκK.trans hbox


private theorem inwardAngularDirection_inv_apply_direction {J : ℝ} (hJ : J ≠ 0)
    (v : ℝ × ℝ × Space) :
    inwardAngularDirection J⁻¹ (inwardAngularDirection J v) = v := by
  rw [inwardAngularDirection_apply, inwardAngularDirection_apply]
  simp only [inv_inv, smul_smul, mul_inv_cancel₀ hJ, one_smul, Prod.mk.eta]

/-- Express the scaled graph as the same physical profile evaluated at the
radius-J position. Its normalized ambient first and second differentials are
exactly the Euclidean differentials in that physical position. -/
theorem inward_physical_differentials_of_dilation {J : ℝ} (hJ : J ≠ 0)
    {H : ℝ × ℝ × Space → ℝ} (hH : ContDiff ℝ 2 H) (z : ℝ × ℝ × Space) :
    let F := H ∘ inwardAngularDirection J⁻¹
    let p := (z.1, z.2.1, J • z.2.2)
    inwardPhysicalDifferential J F z = fderiv ℝ H p ∧
      inwardPhysicalSecondDifferential J F z = fderiv ℝ (fderiv ℝ H) p := by
  intro F p
  let S := inwardAngularDirection J
  let T := inwardAngularDirection J⁻¹
  have hp : T z = p := by
    rw [inwardAngularDirection_apply, inv_inv]
  have hinv (v : ℝ × ℝ × Space) : T (S v) = v :=
    inwardAngularDirection_inv_apply_direction hJ v
  have hfirst (v : ℝ × ℝ × Space) : fderiv ℝ F z (S v) = fderiv ℝ H p v := by
    have ht := DFunLike.congr_fun
      (T.iteratedFDeriv_comp_right hH z (i := 1) (by norm_num)) (fun _ => S v)
    simpa only [iteratedFDeriv_one_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      hinv, hp] using ht
  have hsecond (u v : ℝ × ℝ × Space) :
      fderiv ℝ (fderiv ℝ F) z (S u) (S v) = fderiv ℝ (fderiv ℝ H) p u v := by
    have ht := DFunLike.congr_fun
      (T.iteratedFDeriv_comp_right hH z (i := 2) le_rfl) ![S u, S v]
    simpa only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hinv, hp]
      using ht
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    exact hfirst v
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hsecond u v


open AcousticJetParameters in
/-- The exact inward operator after physical phase evaluation has the same
mixed residual jets as the spherical model up to a polynomial loss times the
scaling parameter. The input budgets are for the graph differentials and
angular chart geometry. The estimate applies at a closed slab endpoint. -/
theorem exists_norm_iteratedFDerivWithin_inward_scaled_transfer (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
        {α L δ ε B : ℝ} {Ω : ℝ × ℝ} {V : (ℝ × ℝ) × ℝ × Space → ℝ}
        {a κ : E → ℝ} {ang : E → UnitSphere} {e : E → OrthonormalBasis (Fin 3) ℝ Space},
        let J := nullSphereRadius (α * L)
        let G := inwardPhaseGraph Ω ε V
        let p := fun y => (a y, κ y, (ang y : Space))
        UniqueDiffOn ℝ s → x ∈ s → ContDiff ℝ ∞ V →
        ContDiffOn ℝ ∞ a s → ContDiffOn ℝ ∞ κ s →
        ContDiffOn ℝ ∞ (fun y => (ang y : Space)) s →
        (∀ j, ContDiffOn ℝ ∞ (fun y => e y j) s) →
        (∀ y ∈ s, e y 0 = (ang y : Space)) →
        1 ≤ B → |J⁻¹| ≤ B → |L| ≤ B → |δ| ≤ B →
        |α| ≤ (16 * (2 * (2 : ℝ) ^ (2 * n) * B ^ 3) ^ 4)⁻¹ →
        (∀ y ∈ s, B⁻¹ ≤ phaseGraphRadial G (p y)) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalDifferential J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
          (fun w => inwardPhysicalSecondDifferential J G (p w)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s y‖ ≤ B) →
        (∀ y ∈ s, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun w => (ang w : Space)) s y‖ ≤ B) →
        (∀ y ∈ s, ∀ j i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun w => e w j) s y‖ ≤ B) →
        ‖iteratedFDerivWithin ℝ n (fun y =>
          scaledAcousticGraphRhs α L δ G (a y) (κ y) (ang y) -
            acousticModelGraphRhs J L δ G (a y) (κ y) (ang y)) s x‖ ≤ C * B ^ N * |α| := by
  obtain ⟨C, N, hC, hTransfer⟩ :=
    exists_norm_iteratedFDerivWithin_scaled_acoustic_graph_sub_model_le n
  let A : ℝ := 2 * (2 : ℝ) ^ (2 * n)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C * A ^ N, 3 * N, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA), ?_⟩
  intro E _ _ s x α L δ ε B Ω V a κ ang e J G p hs hx hV ha hκ hang he hea hB hJ hL hδ hα hR
    hg₁ hg₂ hκB hangB heB
  let q := inwardAcousticParameters J L δ G a κ ang e
  let M := A * B ^ 3
  have hBM : B ≤ M := by
    have hpB : B ≤ B ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hB (show 1 ≤ (3 : ℕ) by decide)
    exact hpB.trans (le_mul_of_one_le_left (by positivity) hA)
  have hM : 1 ≤ M := hB.trans hBM
  have hα' : |α| ≤ (16 * M ^ 4)⁻¹ := hα
  have hαM : |α| ≤ M := hα'.trans (by
    have h16 : 1 ≤ 16 * M ^ 4 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM)
    exact (inv_le_one_of_one_le₀ h16).trans hM)
  have hG : ContDiff ℝ ∞ G := by
    have hEq : G = V ∘ inwardPhaseMap Ω ε := by
      funext y
      rw [Function.comp_apply, inwardPhaseMap_apply]
      rfl
    rw [hEq]
    exact hV.comp (inwardPhaseMap Ω ε).contDiff
  have hq := contDiffOn_inwardAcousticParameters (J := J) (L := L) (δ := δ) hG ha hκ hang he
  have hqB (y : E) (hy : y ∈ s) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i q s y‖ ≤ M := by
    refine (norm_iteratedFDerivWithin_inwardAcousticParameters_le (J := J) (e := e)
      hs hy hG ha hκ hang he hB hJ hL hδ
      (fun j hj => hg₁ y hy j (hj.trans hi)) (fun j hj => hg₂ y hy j (hj.trans hi))
      (fun j hj => hκB y hy j (hj.trans hi)) (fun j hj => hangB y hy j (hj.trans hi))
      (fun k j hj => heB y hy k j (hj.trans hi))).trans ?_
    dsimp only [M, A]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hi))
        (by norm_num)) (by positivity)
  have hsize (y : E) (hy : y ∈ s) : ‖withAlpha α (q y)‖ ≤ M := by
    have hq0 := hqB y hy 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero] at hq0
    have hp := (show ‖(q y).1‖ ≤ M from (le_max_left _ _).trans hq0)
    have hκ0 := hκB y hy 0 (Nat.zero_le n)
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hκ0
    apply (norm_le_iff_coordinate_bounds (zero_le_one.trans hM)).2
    exact ⟨fun j => (Real.norm_eq_abs ((q y).1 j)) ▸ (norm_le_pi_norm (q y).1 j).trans hp,
      hL.trans hBM, hκ0.trans hBM, hδ.trans hBM, hαM⟩
  have hRb (y : E) (hy : y ∈ s) : M⁻¹ ≤ phaseGraphRadial G (p y) :=
    ((inv_le_inv₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hB)).2 hBM).trans (hR y hy)
  have hb := hTransfer hs hx hea (fun _ _ => (hG.of_le (by simp)).contDiffAt)
    hq hM hα' hsize hRb (fun i _ hi => hqB x hx i hi)
  refine hb.trans_eq ?_
  dsimp only [M]
  rw [mul_pow, pow_mul]
  ring


/-- The projection-coordinate formula for the round Laplacian holds in every
mixed jet, including within derivatives on a radial slab. Each planar slice
can already include the radial and rapid-angle substitutions of the history. -/
theorem iteratedFDerivWithin_sphericalLaplaceAtRadius_frameProjection
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    {J : ℝ} (hJ : J ≠ 0) (center : UnitSphere) (ang : E → UnitSphere)
    (F : E → (ℝ × ℝ) → ℝ) (hF : ∀ z ∈ s, ContDiff ℝ 2 (F z))
    (hx : x ∈ s) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun z => sphericalLaplaceAtRadius J
      (fun w => F z (frameProjection center (J • w))) (ang z)) s x =
      iteratedFDerivWithin ℝ n (fun z =>
        let y := frameProjection center (J • (ang z : Space))
        iteratedFDeriv ℝ 2 (F z) y ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 (F z) y ![(0, 1), (0, 1)] -
          (J ^ 2)⁻¹ * (iteratedFDeriv ℝ 2 (F z) y ![y, y] +
            2 * fderiv ℝ (F z) y y)) s x :=
  iteratedFDerivWithin_congr
    (fun z hz => sphericalLaplaceAtRadius_frameProjection hJ center (ang z) (hF z hz)) hx n

/-- The closed radial interval of a singleton history carries the within-jet
comparison in physical coordinates, including at its actual starting radius. -/
theorem uniqueDiffOn_inward_scaled_slab {κ₀ K : ℝ} (hK : κ₀ < 2 * K)
    {U : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ U) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Icc κ₀ (2 * K) ×ˢ U)) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc hK).prod hU)

end NLW
