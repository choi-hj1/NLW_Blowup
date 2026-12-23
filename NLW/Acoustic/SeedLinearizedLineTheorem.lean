module

public import NLW.Acoustic.SeedLinearizedLineCauchy
public import NLW.Acoustic.SeedLinearizedLineData
import all NLW.Acoustic.SeedLinearizedLineData
import NLW.Acoustic.JoinedLinearLineRadius
import NLW.Acoustic.SeedLinearizedCartesian
import NLW.Acoustic.SeedLinearizedContinuity
import NLW.Acoustic.SeedLinearizedGraphGap
import NLW.Acoustic.SeedLinearizedLineEval
import NLW.Acoustic.SeedLinearizedLineExtract
import NLW.Acoustic.SeedLinearizedLineLimit
import NLW.Acoustic.SeedLinearizedLineTrue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extended coefficients of the seed

Theorem 3(ii), at fixed parameters. The data `LineExtensionData` of the directional joined problem
from the operators of a sequence of smooth joined fields which converges to the trial field of the
seed.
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

variable {q : JoinedParams} {a₀ M m k : ℕ} {g : ℝ → ℝ} {A P₁ : Smooth} {z : ℕ → q.fieldSpace} {i₀ : Option UnitSphere}
  {low : ℝ} {P : Cover → ℝ} {f : Cell → ℝ}

section Limit

/-- The normalized coefficients converge along the orbit to the coefficients of the linearization at the graph. -/
private theorem tendsto_lineNormal (hz : CauchySeq fun n => q.fieldJet k i₀ (z n)) (hk : 12 ≤ k)
    (hlim : ∀ y : Cell, low < q.ballKappa y.2 →
      Tendsto (fun n => (q.readBall (z n : Ball × Smooth) : Cell → ℝ) y) atTop (𝓝 (f y))) (hf : ContDiff ℝ 2 f)
    (H : ∀ n, SeedLinearizedHopData m a₀ M q g A P₁ 0 0 (z n : Ball × Smooth)) (hΩ : q.Ω.1 ≠ 0)
    (hlow : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low) (h₀ : 0 < low) (h₁ : q.α * q.L * low < 1)
    (hrep : SeedLinearizedRepresents q low P A) (hsol : SeedLinearizedSolution q low g P f)
    {c : LineChart q} {a : ℝ} (hc : c.SeedLinearizedExact a) (ha : a < 1) (ha' : a ≤ q.lineRadiusOf (1 / 2))
    (hinv : ∀ r, 0 ≤ r → r ≤ a → c.inv r = q.lineOuterOf r) {N : ℕ} {F : ℕ → Ball} {d : ℝ} (hd : 0 < d) (i : Q)
    {t : ℝ} {y : Space} (hy : ‖y‖ < a) (hy' : ‖y‖ < levelRadius (q.α * q.L) low)
    (hden : ∀ n, d ≤ (seedLinearizedSpacelike q (seedBall q (H 0).profile A (z (n + N))) : Cell → ℝ)
        (lineBallInverse (t • q.ε⁻¹ • q.Ω, y)) ∧
      d ≤ (seedLinearizedSlope q (seedBall q (H 0).profile A (z (n + N))) : Cell → ℝ)
        (lineBallInverse (t • q.ε⁻¹ • q.Ω, y)))
    (hF : ∀ n, (F n : Cell → ℝ) (t • q.ε⁻¹ • q.Ω, y) =
      (seedLinearizedSpacelike q (seedBall q (H 0).profile A (z (n + N))) : Cell → ℝ)
          (lineBallInverse (t • q.ε⁻¹ • q.Ω, y)) /
        (seedLinearizedSlope q (seedBall q (H 0).profile A (z (n + N))) : Cell → ℝ)
          (lineBallInverse (t • q.ε⁻¹ • q.Ω, y))) :
    Tendsto (fun n => lineNormal c P₁ (seedLinearizedOperator q g A P₁ 0 0 (z (n + N) : Ball × Smooth)) (F n) i
      (t • q.ε⁻¹ • q.Ω, y)) atTop (𝓝 (lineSymm (graphTrialTimeLineCoefficient q.α 0 0
        fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) i (t, y))) := by
  have hg := (H 0).profile
  set p : Cell := (t • q.ε⁻¹ • q.Ω, y) with hp
  have hy₁ : ‖y‖ < 1 := hy.trans ha
  have hκ : low < q.ballKappa (lineBallInverse p).2 := lt_kappa h₀ h₁ (p := p) hy'
  have hcκ : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) (lineBallInverse p) :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  let B : Cell → ℝ := (background q hg A : Cell → ℝ)
  let v (n : ℕ) : Cell → ℝ := (q.readBall (z (n + N) : Ball × Smooth) : Cell → ℝ)
  let G : Cell → ℝ := fun y => B y + q.α * q.ε / 2 * f y
  have hB : ContDiff ℝ 2 B := (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hv (n : ℕ) : ContDiff ℝ 2 (v n) := (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hG : ContDiff ℝ 2 G := hB.add (contDiff_const.mul hf)
  -- the derivatives of the graphs
  have hleft : q.left + 1 < q.ballOuter (lineBallInverse p).2 := by
    have e₁ : q.left = -3 * q.K / q.ε := rfl
    have e₂ : q.ballOuter (lineBallInverse p).2 = (q.ballKappa (lineBallInverse p).2 - 1) / q.ε := rfl
    rw [e₁, e₂, div_add_one q.eps_pos.ne', div_lt_div_iff_of_pos_right q.eps_pos]
    linarith only [q.one_le_K, q.ballKappa_pos (lineBallInverse p).2, q.eps_lt_one]
  obtain ⟨f₁, f₂⟩ := seedLinearized_tendsto_readBall (m := k) hk hz hleft
    ((hcκ.eventually (lt_mem_nhds hκ)).mono fun y' h => hlim y' h)
  have f₁' := (tendsto_add_atTop_iff_nat N).2 f₁
  have f₂' := (tendsto_add_atTop_iff_nat N).2 f₂
  have hfirst := seedLinearized_tendsto_ballFirst q.ε (q.α * q.ε / 2) q.Ω stdBasis hB hf hv f₁'
  have hsp (n : ℕ) := seedLinearizedSpacelike_apply q (seedBall q hg A (z (n + N))) (lineBallInverse p)
  have hsl (n : ℕ) := seedLinearizedSlope_apply q (seedBall q hg A (z (n + N))) (lineBallInverse p)
  -- the graph of the seed
  have hgraph (y : Cell) (hy : low < q.ballKappa y.2) :
      hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f) =ᶠ[𝓝 y] G :=
    seedLinearized_graph_eventuallyEq hg.even hrep (H 0).support f hy
  have hWpos : 0 < seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis G (lineBallInverse p)) := by
    rw [← seedLinearized_ballFirst_congr (hgraph _ hκ)]
    exact hsol.spacelike _ hκ
  have hwpos : 0 < seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis G (lineBallInverse p)) := by
    rw [← seedLinearized_ballFirst_congr (hgraph _ hκ)]
    exact hsol.slope _ hκ
  set W := seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis G (lineBallInverse p)) with hW
  set w := seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis G (lineBallInverse p)) with hw
  -- the factor
  have hcW : Continuous fun p : SeedFirstJet 3 => seedSpacelike p := by
    unfold seedSpacelike
    fun_prop
  have hcw : Continuous fun p : SeedFirstJet 3 => seedSlope p := by
    unfold seedSlope
    fun_prop
  have hfactor : Tendsto (fun n => (F n : Cell → ℝ) p) atTop (𝓝 (W / w)) := by
    simp only [hF, hsp, hsl]
    exact ((hcW.tendsto _).comp hfirst).div ((hcw.tendsto _).comp hfirst) hwpos.ne'
  -- the numerator
  obtain ⟨g₁, hg₁, s, hs⟩ := exists_seedLinearized_periodic_lineSym hΩ i p
  have hu : ContDiff ℝ 2 (lineBallPull g₁ : Cell → ℝ) := (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hop := seedLinearized_tendsto_shiftedOperator q.alpha_pos.ne' 0 0 q.ε (q.α * q.ε / 2) q.Ω stdBasis hB hf hv hu
    f₁' f₂' hd (fun n => ((hden n).1.trans_eq (hsp n)).trans (le_abs_self _))
      fun n => ((hden n).2.trans_eq (hsl n)).trans (le_abs_self _)
  have heval (n : ℕ) := (H (n + N)).lineEval_eq hc ha ha' hinv (p := p) hy (hlow.trans_lt hκ)
    (graph := fun y => B y + q.α * q.ε / 2 * v n y) (Eventually.of_forall fun y' => by
      rw [q.readField_eq_readBall (z (n + N)).2]
      rfl) hg₁
  have htrue : shiftedInteriorChartOperator q.α 0 0 (q.ε⁻¹ • q.Ω) stdBasis
      (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η fun y => B y + q.α * q.ε / 2 * f y) (lineBallPull g₁)
        (lineBallInverse p) = W / w * lineEval q (seedLinearizedTrueCoefficients q.α
          (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) (t, y)) g₁ p :=
    seedLinearized_lineEval_true q (G := G) hy₁ (base_eventuallyEq h₀ h₁
    (fun y hy => (hgraph y hy).self_of_nhds) (t := t) hy') hG.contDiffAt hwpos hWpos (hsol.equation t y hy') g₁
  have hnum : Tendsto (fun n => lineSym (c.physical P₁
      (seedLinearizedOperator q g A P₁ 0 0 (z (n + N) : Ball × Smooth))) i p) atTop
        (𝓝 (s * (W / w * lineEval q (seedLinearizedTrueCoefficients q.α
          (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) (t, y)) g₁ p))) := by
    simp only [hs, heval]
    rw [← htrue]
    exact hop.const_mul s
  have hWw : W / w ≠ 0 := (div_pos hWpos hwpos).ne'
  have hquot := hnum.div hfactor hWw
  rw [← lineSym_seedLinearizedTrueCoefficients _ _ _ i p, hs]
  refine hquot.trans (le_of_eq (congrArg 𝓝 ?_))
  field_simp

end Limit

/-- Theorem 3(ii), at fixed parameters. Let `z n` be smooth joined fields whose derivatives of order
`k ≥ 55` form a Cauchy sequence, and whose functions converge for `κ > low` to a function `f` of
class `C²`, where `1 - ε ^ (1/8) / 2 ≤ low < K`. Suppose that the seeds of the `z n` satisfy
`SeedLinearizedHopData` without damping and shift, that the small parts of their linearizations are
small of size `η` in the directional sense through order `44`, and that these small parts form a
Cauchy sequence in the supremum norm. Suppose that `Ω₁ ≠ 0`, that `P₁` is periodic and vanishes for
`κ > K / 2`, that `A` is periodic and represents the approximation `P`, and that the glued base of
`f` satisfies `SeedLinearizedSolution`: it solves the undamped equation and its denominators are
positive for `κ > low`. Then for every radius `S ≥ 0` less than the one of `low` and every `R ≥ 1`
the data `LineExtensionData` of size `η` exist for this base. -/
theorem seedLinearized_lineExtensionData (hk : 55 ≤ k) (hz : CauchySeq fun n => q.fieldJet k i₀ (z n))
    (hlim : ∀ y : Cell, low < q.ballKappa y.2 →
      Tendsto (fun n => (q.readBall (z n : Ball × Smooth) : Cell → ℝ) y) atTop (𝓝 (f y))) (hf : ContDiff ℝ 2 f)
    (H : ∀ n, SeedLinearizedHopData m a₀ M q g A P₁ 0 0 (z n : Ball × Smooth)) (hA : A ∈ smallPeriodic) {η : ℝ}
    (hsmall : ∀ n, (seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth)).LineSmall q 44 η)
    (hnear : ∀ t > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ n' ≥ N, SeedLinearizedNear
      (seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth))
        (seedLinearizedOperator q g A P₁ 0 0 (z n' : Ball × Smooth)) t)
    (hΩ : q.Ω.1 ≠ 0) (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0)
    (hlow : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low) (hlowK : low < q.K) (hrep : SeedLinearizedRepresents q low P A)
    (hsol : SeedLinearizedSolution q low g P f) {e : ℝ × ℝ} {S R : ℝ} (hS₀ : 0 ≤ S)
    (hS : S < levelRadius (q.α * q.L) low) (hR : 1 ≤ R) :
    LineExtensionData q P₁ e q.α S R
      (fun s : ST => seedTrialBase q.α q.L q.K q.ε g P f (s.1 • q.ε⁻¹ • q.Ω, s.2)) η := by
  have hg := (H 0).profile
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hhalf : 1 / 2 ≤ low := by linarith only [hlow, (H 0).edge]
  have h₀ : 0 < low := by linarith only [hhalf]
  have h₁ : q.α * q.L * low < 1 := q.mul_L_mul_lt (by linarith only [hlowK, q.K_pos])
  set ρ := levelRadius (q.α * q.L) low with hρ
  have hρ₁ : ρ < 1 := (levelRadius_mem hl h₀ h₁).2
  -- the radii
  obtain ⟨r, r₁, a, hSr, hrr, hra, haρ⟩ : ∃ r r₁ a : ℝ, S < r ∧ r < r₁ ∧ r₁ < a ∧ a < ρ :=
    ⟨(3 * S + ρ) / 4, (S + ρ) / 2, (S + 3 * ρ) / 4, by linarith, by linarith, by linarith, by linarith⟩
  have hr₀ : 0 < r := hS₀.trans_lt hSr
  have hr₁ : r₁ < 1 := hra.trans (haρ.trans hρ₁)
  have ha₁ : a < 1 := haρ.trans hρ₁
  have ha' : a ≤ q.lineRadiusOf (1 / 2) := haρ.le.trans (q.lineRadiusOf_le one_half_pos hhalf)
  obtain ⟨c, hc, hinv⟩ := exists_seedLinearized_lineChart q ha₁ ha'
  -- the denominators on a compact set
  let G (n : ℕ) : Ball := seedBall q hg A (z n)
  have hset {y : Cell} (hy : y ∈ innerSet r₁) : low < q.ballKappa y.2 := by
    obtain ⟨p, hp, rfl⟩ := hy
    exact lt_kappa h₀ h₁ ((mem_closedBall_zero_iff.1 hp.2).trans_lt (hra.trans haρ))
  have hcκ (y : Cell) : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  obtain ⟨cW, cw, d, hd, D, N, hdD, hden⟩ := exists_seedLinearized_denominators (by omega : 12 ≤ k) hz
    (isCompact_innerSet hr₁) (fun y _ => by
      have e₁ : q.left = -3 * q.K / q.ε := rfl
      have e₂ : q.ballOuter y.2 = (q.ballKappa y.2 - 1) / q.ε := rfl
      rw [e₁, e₂, div_add_one q.eps_pos.ne', div_lt_div_iff_of_pos_right q.eps_pos]
      linarith only [q.one_le_K, q.ballKappa_pos y.2, q.eps_lt_one]) (background q hg A) (q.α * q.ε / 2) hf
    (fun y hy => ((hcκ y).eventually (lt_mem_nhds (hset hy))).mono fun y' h => hlim y' h) fun y hy => by
      have hgr := seedLinearized_graph_eventuallyEq (P := P) hg.even hrep (H 0).support f (hset hy)
      have h₂ := hsol.spacelike y (hset hy)
      have h₃ := hsol.slope y (hset hy)
      rw [seedLinearized_ballFirst_congr hgr] at h₂ h₃
      exact ⟨h₂, h₃⟩
  have hD : 0 < D := hd.trans_le hdD
  -- the factors
  have hab : r ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hrr hr₀.le two_ne_zero
  have hb : r₁ ^ 2 < 1 := pow_lt_one₀ (hr₀.trans hrr).le hr₁ two_ne_zero
  let F (n : ℕ) : Ball := seedLinearizedFactor q hab hb hd (G (n + N))
  have hGp (n : ℕ) : G n ∈ joinedLinearBallPeriodic := seedBall_periodic hg hA _
  have hWp (n : ℕ) : seedLinearizedSpacelike q (G n) ∈ joinedLinearBallPeriodic :=
    seedLinearizedSpacelike_periodic q (hGp n)
  have hwp (n : ℕ) : seedLinearizedSlope q (G n) ∈ joinedLinearBallPeriodic := seedLinearizedSlope_periodic q (hGp n)
  have hpt {p : Cell} (hp : ‖p.2‖ ^ 2 < r₁ ^ 2) : ‖p.2‖ ≤ r₁ :=
    (lt_of_pow_lt_pow_left₀ 2 (hr₀.trans hrr).le hp).le
  have hdenp (n : ℕ) {p : Cell} (hp : ‖p.2‖ ≤ r₁) :
      (d ≤ (seedLinearizedSpacelike q (G (n + N)) : Cell → ℝ) (lineBallInverse p) ∧
        (seedLinearizedSpacelike q (G (n + N)) : Cell → ℝ) (lineBallInverse p) ≤ D) ∧
      d ≤ (seedLinearizedSlope q (G (n + N)) : Cell → ℝ) (lineBallInverse p) ∧
        (seedLinearizedSlope q (G (n + N)) : Cell → ℝ) (lineBallInverse p) ≤ D := by
    obtain ⟨y, hy, hu⟩ := exists_innerSet hp
    rw [hu _ (hWp _), hu _ (hwp _)]
    exact hden (n + N) (Nat.le_add_left _ _) y hy
  have hm₀ : 0 < min 1 (d / D) := lt_min one_pos (div_pos hd hD)
  have hFl (n : ℕ) (p : Cell) : min 1 (d / D) ≤ (F n : Cell → ℝ) p :=
    seedLinearizedFactor_lower q hab hb hd hdD (fun p hp =>
      ⟨(hdenp n (hpt hp)).1.1, (hdenp n (hpt hp)).2.1, (hdenp n (hpt hp)).2.2⟩) p
  obtain ⟨Λ, hΛ⟩ := exists_seedLinearizedFactor_le q hab hb hd (k := 44) (fun n => hGp (n + N))
    (jetBound_seedBall hg A (j := 45) hk hz (isCompact_seedLinearizedCompact _) N)
  -- the Cauchy property
  obtain ⟨CL, hCL, hlip⟩ := exists_seedLinearized_lineSym_sub_le c hP
  have hlip' {n n' : ℕ} {t : ℝ} (h : SeedLinearizedNear (seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth))
      (seedLinearizedOperator q g A P₁ 0 0 (z n' : Ball × Smooth)) t) :=
    hlip (hsmall n).outer_periodic (hsmall n).ball_periodic (hsmall n').outer_periodic (hsmall n').ball_periodic h
  obtain ⟨N₁, hN₁⟩ := hnear 1 one_pos
  obtain ⟨D₁, hD₁, hbound⟩ := exists_lineSym_le c hΩ hP hP' (hsmall N₁)
  have hbound' {n : ℕ} (hn : N₁ ≤ n) (a : Q) {p : Cell} (hp : ‖p.2‖ ≤ 1) : |lineSym (c.physical P₁
      (seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth))) a p| ≤ D₁ + CL := by
    have h₂ := hlip' (hN₁ n hn N₁ le_rfl) a p hp
    have h₃ := hbound a p hp
    have h₄ := abs_sub_abs_le_abs_sub (lineSym (c.physical P₁
      (seedLinearizedOperator q g A P₁ 0 0 (z n : Ball × Smooth))) a p) (lineSym (c.physical P₁
        (seedLinearizedOperator q g A P₁ 0 0 (z N₁ : Ball × Smooth))) a p)
    linarith only [h₂, h₃, h₄]
  set m₀ := min 1 (d / D) with hm
  have hcauchy : ∀ δ > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ n' ≥ n₀, ∀ (a : Q) (y : Cell), ‖y.2‖ < 1 →
      |lineNormal c P₁ (seedLinearizedOperator q g A P₁ 0 0 (z (n + N) : Ball × Smooth)) (F n) a y -
        lineNormal c P₁ (seedLinearizedOperator q g A P₁ 0 0 (z (n' + N) : Ball × Smooth)) (F n') a y| ≤ δ := by
    intro δ hδ
    set T := CL / m₀ + (D₁ + CL) * (1 / d + D / (d * d)) / (m₀ * m₀) with hT
    have hT₀ : 0 ≤ T := by positivity
    set t := δ / (T + 1) with ht
    have ht₀ : 0 < t := by positivity
    obtain ⟨n₁, hn₁⟩ := hnear t ht₀
    obtain ⟨n₂, hn₂⟩ := cW t ht₀
    obtain ⟨n₃, hn₃⟩ := cw t ht₀
    refine ⟨N₁ + n₁ + n₂ + n₃, fun n hn n' hn' a y hy => ?_⟩
    have h₂ := hlip' (hn₁ (n + N) (by omega) (n' + N) (by omega)) a y hy.le
    have h₃ : |(F n : Cell → ℝ) y - (F n' : Cell → ℝ) y| ≤ (1 / d + D / (d * d)) * t := by
      refine abs_seedLinearizedFactor_sub_le q hab hb hd ht₀.le hD.le (fun p hp => ?_) y
      have h₄ := hdenp n (hpt hp)
      have h₅ := hdenp n' (hpt hp)
      refine ⟨h₄.2.1, h₅.2.1, ?_, ?_, ?_⟩
      · rw [abs_of_nonneg (hd.le.trans h₅.1.1)]
        exact h₅.1.2
      · obtain ⟨x, hx, hu⟩ := exists_innerSet (hpt hp)
        rw [hu _ (hWp _), hu _ (hWp _)]
        exact hn₂ (n + N) (by omega) (n' + N) (by omega) x hx
      · obtain ⟨x, hx, hu⟩ := exists_innerSet (hpt hp)
        rw [hu _ (hwp _), hu _ (hwp _)]
        exact hn₃ (n + N) (by omega) (n' + N) (by omega) x hx
    refine (abs_div_sub_le hm₀ (hFl n y) (hFl n' y) (hbound' (by omega) a hy.le) h₂ h₃).trans ?_
    calc CL * t / m₀ + (D₁ + CL) * ((1 / d + D / (d * d)) * t) / (m₀ * m₀) = T * t := by rw [hT]; ring
      _ ≤ (T + 1) * t := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht₀.le
      _ = δ := by rw [ht, mul_div_cancel₀ _ (by positivity)]
  -- the radius of `κ = 1/2`
  have hSc : S < c.rad (-(1 / 2) / q.ε) := by
    refine c.lt_rad_half hinv hS₀ (hSr.trans (hrr.trans hra)).le ?_
    have h₂ : (0 : ℝ) < 1 + q.α * q.L * low := by positivity
    have h₃ := (lt_div_iff₀ h₂).1 hS
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [h₃, hhalf, hS₀, hl, mul_nonneg hl.le hS₀, mul_le_mul_of_nonneg_left hhalf hl.le,
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg hl.le hS₀)]
  refine lineExtensionData_of_cauchy c hΩ hP hP' (fun n => hsmall (n + N))
    (fun n => seedLinearizedFactor_periodic q hab hb hd (hGp (n + N))) hm₀ hFl hΛ hcauchy hSr
    ((hrr.trans hr₁).le) hR hSc fun i t y hy => ?_
  refine tendsto_lineNormal hz (by omega) hlim hf H hΩ hlow h₀ h₁ hrep hsol hc ha₁ ha' hinv hd i
    (hy.trans (hrr.trans hra)) (hy.trans (hrr.trans (hra.trans haρ))) (fun n => ?_) fun n => ?_
  · have h₂ := hdenp n (p := (t • q.ε⁻¹ • q.Ω, y)) (hy.trans hrr).le
    exact ⟨h₂.1.1, h₂.2.1⟩
  · have h₂ := hdenp n (p := (t • q.ε⁻¹ • q.Ω, y)) (hy.trans hrr).le
    exact seedLinearizedFactor_eq q hab hb hd (p := (t • q.ε⁻¹ • q.Ω, y))
      (pow_le_pow_left₀ (norm_nonneg _) hy.le 2) h₂.2.1

end NLW
