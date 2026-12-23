module

public import NLW.Acoustic.JoinedLinearLineSeed
public import NLW.Acoustic.SeedLinearizedIdentity
import NLW.Acoustic.SeedLinearizedCartesian
import NLW.Acoustic.SeedLinearizedGraphGap
import NLW.Acoustic.SeedLinearizedLevel
import NLW.Acoustic.SeedLinearizedLineCauchy
import NLW.Acoustic.SeedLinearizedLineEval
import NLW.Acoustic.SeedLinearizedLineExtract
import NLW.Acoustic.SeedLinearizedLineLimit
import NLW.Acoustic.SeedLinearizedLineTrue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the seed for the directional joined problem

Theorem 3(ii), at fixed parameters. `SeedLinearizedSolution` records two conditions on the graph of
a function `f` on the ball: the glued base solves the undamped equation for `|y|` less than the
radius of the null height `low`, and its denominators are positive for `κ > low`. The auxiliary
lemmas of this file bound the coefficients of the linearizations at the smooth fields. The extension
of the linearization at the graph to the data `LineExtensionData` of the directional joined problem
is `seedLinearized_lineExtensionData` in `SeedLinearizedLineTheorem`, which assumes that `f` is the
limit of the smooth joined fields and that the small parts are small in the directional sense and
form a uniform Cauchy sequence.
-/

public section

open Finset Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Cell" => (ℝ × ℝ) × Space
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The glued base of the function `f` on the ball solves the undamped acoustic equation along the orbit of the time
through the origin of the torus, for `|y|` less than the radius of the null height `low`, and the denominators
`W` and `w` of its hyperboloidal graph are positive for `κ > low`. This is a definition, not an assertion. -/
structure SeedLinearizedSolution (q : JoinedParams) (low : ℝ) (g : ℝ → ℝ) (P : Cover → ℝ) (f : Cell → ℝ) : Prop where
  spacelike : ∀ y : Cell, low < q.ballKappa y.2 → 0 < seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis
    (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f)) y)
  slope : ∀ y : Cell, low < q.ballKappa y.2 → 0 < seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis
    (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f)) y)
  equation : ∀ (t : ℝ) (y : Space), ‖y‖ < levelRadius (q.α * q.L) low → graphTrialAcoustic q.α 0
    (fun s : ST × ℝ => seedTrialBase q.α q.L q.K q.ε g P f (s.1.1 • q.ε⁻¹ • q.Ω, s.1.2)) ((t, y), 0) = 0

section Points

variable {q : JoinedParams} {low : ℝ}

/-- The physical points in the ball of the radius of the null height `low` have `κ > low`. -/
private theorem lt_kappa (h₀ : 0 < low) (h₁ : q.α * q.L * low < 1) {p : Cell}
    (hp : ‖p.2‖ < levelRadius (q.α * q.L) low) : low < q.ballKappa (lineBallInverse p).2 := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hn := norm_nonneg p.2
  have hd : 0 < 1 + q.α * q.L * low := by positivity
  have h₂ := (lt_div_iff₀ hd).1 hp
  rw [seedLinearized_ballKappa_inverse q (hp.trans (levelRadius_mem hl h₀ h₁).2), lt_div_iff₀ (by positivity)]
  linarith only [h₂]

/-- The physical base near a point is the similarity graph of its hyperboloidal graph. -/
private theorem base_eventuallyEq (h₀ : 0 < low) (h₁ : q.α * q.L * low < 1) {base G : Cell → ℝ}
    (hG : ∀ y : Cell, low < q.ballKappa y.2 → hyperboloidBaseGraph base y = G y) {t : ℝ} {y : Space}
    (hy : ‖y‖ < levelRadius (q.α * q.L) low) :
    (fun s : ST => base (s.1 • q.ε⁻¹ • q.Ω, s.2)) =ᶠ[𝓝 (t, y)]
      interiorSimilarityGraph (graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) 0 G) := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hc : ContinuousAt (fun s : ST => ‖s.2‖) (t, y) := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hy)] with s hs
  have hs₁ : ‖s.2‖ < 1 := hs.trans (levelRadius_mem hl h₀ h₁).2
  have hinv : acousticHyperboloidToSimilarity (similarityToHyperboloid s.2) = s.2 :=
    congrArg Prod.snd (lineBallPoint_inverse (p := ((0 : ℝ × ℝ), s.2)) hs₁)
  have hκ : low < q.ballKappa (similarityToHyperboloid s.2) := lt_kappa h₀ h₁ (p := ((0 : ℝ × ℝ), s.2)) hs
  have h₂ := hG (s.1 • q.ε⁻¹ • q.Ω, similarityToHyperboloid s.2) hκ
  change _ = G (s.1 • (q.ε⁻¹ • q.Ω) + 0, similarityToHyperboloid s.2) + Real.log (1 - ‖s.2‖ ^ 2) / 2
  rw [add_zero, ← h₂]
  change _ = base (s.1 • q.ε⁻¹ • q.Ω, acousticHyperboloidToSimilarity (similarityToHyperboloid s.2)) +
    Real.log (1 + ‖similarityToHyperboloid s.2‖ ^ 2) / 2 + _
  have h₃ := one_sub_norm_acousticHyperboloidToSimilarity_sq (similarityToHyperboloid s.2)
  rw [hinv] at h₃ ⊢
  rw [h₃, Real.log_inv]
  ring

end Points

section Quotients

/-- The quotients of two sequences which are close. -/
private theorem abs_div_sub_le {a a' M M' m₀ D t s : ℝ} (hm : 0 < m₀) (hM : m₀ ≤ M) (hM' : m₀ ≤ M')
    (ha' : |a'| ≤ D) (h₁ : |a - a'| ≤ t) (h₂ : |M - M'| ≤ s) : |a / M - a' / M'| ≤ t / m₀ + D * s / (m₀ * m₀) := by
  have h₃ : 0 < M := hm.trans_le hM
  have h₄ : 0 < M' := hm.trans_le hM'
  have h₅ : a / M - a' / M' = (a - a') / M + a' * (M' - M) / (M * M') := by
    field_simp
    ring
  rw [h₅]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos h₃]
    exact div_le_div₀ ((abs_nonneg _).trans h₁) h₁ hm hM
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos h₃ h₄), abs_sub_comm M' M]
    have hD : 0 ≤ D := (abs_nonneg _).trans ha'
    exact div_le_div₀ (mul_nonneg hD ((abs_nonneg _).trans h₂)) (mul_le_mul ha' h₂ (abs_nonneg _) hD)
      (mul_pos hm hm) (mul_le_mul hM hM' hm.le h₃.le)

end Quotients

/-- The symmetrized physical coefficients of a joined operator are bounded on the closed unit ball. -/
private theorem exists_lineSym_le {q : JoinedParams} (c : LineChart q) (hΩ : q.Ω.1 ≠ 0) {P₁ : Smooth}
    (hP : P₁ ∈ smallPeriodic) (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    {E : JoinedSmallOperator} {η : ℝ} (hE : E.LineSmall q 44 η) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (a : Q) (p : Cell),
      ‖p.2‖ ≤ 1 → |lineSym (c.physical P₁ E) a p| ≤ D := by
  have hS : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have h (a : Q) := hS.bddAbove_image (c.continuous_physical hΩ hP' hE.transition a).abs.continuousOn
  choose B hB using h
  refine ⟨∑ a, |B a|, sum_nonneg fun a _ => abs_nonneg _, fun a p hp => ?_⟩
  obtain ⟨p', hp', hp₂, hper⟩ := seedLinearized_exists_unit_cell p
  rw [hper _ fun i y => lineSym_physical_periodic c hP hE.outer_periodic hE.ball_periodic a i y]
  exact ((hB a (mem_image_of_mem _ ⟨hp', mem_closedBall_zero_iff.2 (hp₂ ▸ hp)⟩)).trans (le_abs_self _)).trans
    (single_le_sum (fun a _ => abs_nonneg (B a)) (Finset.mem_univ a))

section Sequence

variable {q : JoinedParams} {a₀ M m k j : ℕ} {g : ℝ → ℝ} {A P₁ : Smooth} {z : ℕ → q.fieldSpace} {i₀ : Option UnitSphere}
  {low : ℝ} {P : Cover → ℝ} {f : Cell → ℝ}

/-- The background of the seed as a smooth function on the ball. -/
private noncomputable def background (q : JoinedParams) (hg : SeedTrialOpProfile q g) (A : Smooth) : Ball :=
  ⟨fun y => hyperboloidReferenceHeight g y.2 + q.α * (q.outerPull A : Cell → ℝ) y, mem_joinedSmoothAlgebra
    (((contDiff_hyperboloidReferenceHeight hg.smooth hg.even).comp contDiff_snd).add
      (contDiff_const.mul (joinedSmoothAlgebra_contDiff _)))⟩

private theorem background_periodic (hg : SeedTrialOpProfile q g) (hA : A ∈ smallPeriodic) :
    background q hg A ∈ joinedLinearBallPeriodic := fun i y => by
  have h₁ : (y + joinedLinearTorusUnit i).2 = y.2 := add_zero _
  change hyperboloidReferenceHeight g (y + joinedLinearTorusUnit i).2 + q.α * (q.outerPull A : Cell → ℝ) _ = _
  rw [h₁, q.outerPull_mem_periodic hA i y]
  rfl

/-- The seed of a smooth joined field as a smooth function on the ball. -/
private noncomputable def seedBall (q : JoinedParams) (hg : SeedTrialOpProfile q g) (A : Smooth) (z : q.fieldSpace) :
    Ball := background q hg A + (q.α * q.ε / 2) • q.readBall (z : Ball × Smooth)

private theorem seedBall_periodic (hg : SeedTrialOpProfile q g) (hA : A ∈ smallPeriodic) (z : q.fieldSpace) :
    seedBall q hg A z ∈ joinedLinearBallPeriodic :=
  add_mem (background_periodic hg hA) (Subalgebra.smul_mem _ (q.readBall_mem_periodic z.2) _)

/-- The derivatives of a bounded sequence of smooth fields on a compact set. -/
private theorem jetBound_seedBall (hg : SeedTrialOpProfile q g) (A : Smooth) (hk : j + 10 ≤ k)
    (hz : CauchySeq fun n => q.fieldJet k i₀ (z n)) {S : Set Cell} (hS : IsCompact S) (N : ℕ) :
    SeedLinearizedJetBound S j fun n => seedBall q hg A (z (n + N)) := by
  have hleft (y : Cell) : q.left + 1 ≤ q.ballOuter y.2 := by
    have e₁ : q.left = -3 * q.K / q.ε := rfl
    have e₂ : q.ballOuter y.2 = (q.ballKappa y.2 - 1) / q.ε := rfl
    rw [e₁, e₂, div_add_one q.eps_pos.ne']
    refine div_le_div_of_nonneg_right ?_ q.eps_pos.le
    linarith only [q.one_le_K, q.ballKappa_pos y.2, q.eps_lt_one]
  obtain ⟨C, hC, h⟩ := exists_seedLinearized_readBall_le q i₀ j hS fun y _ => hleft y
  obtain ⟨D, hD⟩ := hz.norm_bddAbove
  have hread : SeedLinearizedJetBound S j fun n => q.readBall (z (n + N) : Ball × Smooth) := by
    refine ⟨C * (‖q.lowerFieldSlots hk i₀‖ * |D|), by positivity, fun n y hy => (h _ y hy).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [show q.fieldJet (j + 10) i₀ (z (n + N)) = q.lowerFieldSlots hk i₀ (q.fieldJet k i₀ (z (n + N))) from
      (q.lowerFieldSlots_jet hk i₀ _).symm]
    exact ((q.lowerFieldSlots hk i₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hD (Set.mem_range_self (n + N))).trans (le_abs_self D)) (norm_nonneg _))
  exact (SeedLinearizedJetBound.const hS j _).add (hread.smul _)

/-- The points of the ball over the physical points with `|y| ≤ r`, up to translations of the torus. -/
private noncomputable def innerSet (r : ℝ) : Set Cell :=
  lineBallInverse '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.closedBall (0 : Space) r)

private theorem isCompact_innerSet {r : ℝ} (hr : r < 1) : IsCompact (innerSet r) :=
  ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).image_of_continuousOn fun _ hp =>
    (contDiffAt_lineBallInverse ((mem_closedBall_zero_iff.1 hp.2).trans_lt hr)).continuousAt.continuousWithinAt

/-- Periodic functions on the ball at a point over the physical ball of radius `r`. -/
private theorem exists_innerSet {r : ℝ} {p : Cell} (hp : ‖p.2‖ ≤ r) : ∃ y ∈ innerSet r,
    ∀ u ∈ joinedLinearBallPeriodic, (u : Cell → ℝ) (lineBallInverse p) = (u : Cell → ℝ) y := by
  obtain ⟨p', hp', hp₂, hper⟩ := seedLinearized_exists_unit_cell p
  refine ⟨lineBallInverse p', mem_image_of_mem _ ⟨hp', mem_closedBall_zero_iff.2 (hp₂ ▸ hp)⟩, fun u hu => ?_⟩
  refine hper (fun p => (u : Cell → ℝ) (lineBallInverse p)) fun i p => ?_
  have h₁ : (p + joinedLinearTorusUnit i).2 = p.2 := add_zero _
  have h₂ : lineBallInverse (p + joinedLinearTorusUnit i) = lineBallInverse p + joinedLinearTorusUnit i := by
    refine Prod.ext rfl ?_
    change (Real.sqrt (1 - ‖(p + joinedLinearTorusUnit i).2‖ ^ 2))⁻¹ • (p + joinedLinearTorusUnit i).2 = _ + 0
    rw [h₁, add_zero]
    rfl
  change (u : Cell → ℝ) (lineBallInverse (p + joinedLinearTorusUnit i)) = _
  rw [h₂]
  exact hu i _

end Sequence

end NLW
